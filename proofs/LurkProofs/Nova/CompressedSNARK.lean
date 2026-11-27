module

public import Lurk.Nova.CompressedSNARK
public import LurkProofs.Nova.CommitmentModel
public import LurkProofs.Nova.IPA
public import LurkProofs.Nova.IVC
public import LurkProofs.Nova.MLE
public import LurkProofs.Nova.PedersenBridge
public import LurkProofs.Nova.RelaxedNIFS
public import LurkProofs.Nova.Sumcheck

/-!
# Formal Verification of Nova `CompressedSNARK` (`Lurk/Nova/CompressedSNARK.lean`)

Formally verifies `CompressedSNARK` (`verify`, `verifyChecked`, `prove`, and Spartan/IPA
completeness & soundness) over the Pallas/Vesta curve cycle (`docs/compressed-snark-design.md`
§6, §9.1, §10.1 item 4, decision `D82`) with zero `sorry` and standard Lean axioms only.

- Named `Prop` spec structures (`IVCHeaderProp`, `CompressedVerifyProp`, `SpartanVerifySpec`)
  discharged via `Std.WP` `vcgen` (`experimental.vcgen`).
- Pallas & Vesta Pedersen padding/combining and Relaxed-R1CS Spartan completeness are proved
  generically over `[LawfulCommitmentCurve]` (`LurkProofs.Nova.CommitmentModel`) and specialized.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk.Nova

open Lurk Lurk.Nova.ArrayLemmas
open scoped Std.WP

/-! ## Section 1: Named Verification Specs (`Std.WP` `vcgen`) -/

section VerifySpec

/-- Named specification structure for `CompressedSNARK.validateIVCHeader`. -/
structure IVCHeaderProp {arity : Nat}
    (ppDigest : PPDigest) (numSteps : Nat)
    (z0 zi : Vector VestaFp arity)
    (rU1 : Pallas.RelaxedR1CSInstance) (rU2 : Vesta.RelaxedR1CSInstance)
    (l_u2 : Vesta.R1CSInstance) (ri1 : VestaFp) (ri2 : PallasFp) : Prop where
  step_pos : 0 < numSteps
  noWrap : numSteps * 2 ^ nifsChallBits < min Pasta.p Pasta.q
  l_u2_x_size : l_u2.x.size = 2
  rU1_x_size : rU1.x.size = 2
  rU2_x_size : rU2.x.size = 2
  rU1_u_lt : rU1.u.toNat < Pasta.p
  rU2_u_noWrap : rU2.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q
  rU1_commW_onCurve : rU1.commW.isOnCurve = true
  rU1_commE_onCurve : rU1.commE.isOnCurve = true
  rU2_commW_onCurve : rU2.commW.isOnCurve = true
  rU2_commE_onCurve : rU2.commE.isOnCurve = true
  l_u2_commW_onCurve : l_u2.commW.isOnCurve = true
  hash_primary : (l_u2.x.getD 0 0).toNat =
    (ivcHashPrimary ppDigest.primary numSteps z0 zi rU2.toCycleInstance ri1).toNat
  hash_secondary : l_u2.x.getD 1 0 =
    ivcHashSecondary ppDigest.secondary numSteps rU1.toCycleInstance ri2

/-- Exact iff characterization of `CompressedSNARK.validateIVCHeader` (via `Std.WP` `vcgen`). -/
theorem CompressedSNARK.validateIVCHeader_eq_ok_iff {arity : Nat}
    (ppDigest : PPDigest) (numSteps : Nat)
    (z0 zi : Vector VestaFp arity)
    (rU1 : Pallas.RelaxedR1CSInstance) (rU2 : Vesta.RelaxedR1CSInstance)
    (l_u2 : Vesta.R1CSInstance) (ri1 : VestaFp) (ri2 : PallasFp) :
    CompressedSNARK.validateIVCHeader ppDigest numSteps z0 zi rU1 rU2 l_u2 ri1 ri2 = .ok () ↔
      IVCHeaderProp ppDigest numSteps z0 zi rU1 rU2 l_u2 ri1 ri2 := by
  have hbang0 : l_u2.x[0]! = l_u2.x.getD 0 0 := getElemBang_eq_getD_zero (F := PallasFp) rfl l_u2.x 0
  have hbang1 : l_u2.x[1]! = l_u2.x.getD 1 0 := getElemBang_eq_getD_zero (F := PallasFp) rfl l_u2.x 1
  refine except_eq_ok_iff_of_triples
    (prog := CompressedSNARK.validateIVCHeader ppDigest numSteps z0 zi rU1 rU2 l_u2 ri1 ri2)
    (Q := fun _ => IVCHeaderProp ppDigest numSteps z0 zi rU1 rU2 l_u2 ri1 ri2)
    ?_ ?_ ()
  · unfold CompressedSNARK.validateIVCHeader
    rw [hbang0, hbang1]
    vcgen
    all_goals simp +zetaDelta only [Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
      Bool.not_eq_false, Classical.not_not, not_or, not_le] at *
    all_goals first
      | trivial
      | (rcases ‹rU1.x.size = 2 ∧ rU2.x.size = 2› with ⟨hr1, hr2⟩
         exact ⟨by omega, ‹_›, ‹_›, hr1, hr2, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩)
  · intro _ h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    unfold CompressedSNARK.validateIVCHeader
    rw [hbang0, hbang1]
    vcgen
    all_goals simp_all +zetaDelta
    all_goals omega

/-- Bridging helper: an `IVCHeaderProp` combined with valid extracted witnesses `(rW1, rW2, l_w2)`
satisfies `IVCVerifyProp` for the reconstructed `RecursiveSNARK`. -/
theorem IVCHeaderProp.to_IVCVerifyProp {arity : Nat} {UserH : Type}
    {pp : PublicParams arity UserH} {numSteps : Nat} {z0 zi : Vector VestaFp arity}
    {rU1 : Pallas.RelaxedR1CSInstance} {rU2 : Vesta.RelaxedR1CSInstance}
    {l_u2 : Vesta.R1CSInstance} {ri1 : VestaFp} {ri2 : PallasFp}
    (hdr : IVCHeaderProp pp.digest numSteps z0 zi rU1 rU2 l_u2 ri1 ri2)
    (rW1 : RelaxedR1CSWitness VestaFp) (rW2 : RelaxedR1CSWitness PallasFp)
    (l_w2 : R1CSWitness PallasFp)
    (hs1 : Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary rU1 rW1 = true)
    (hs2 : Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary rU2 rW2 = true)
    (hs3 : Vesta.isSat pp.shapeSecondary pp.ckSecondary l_u2 l_w2 = true) :
    IVCVerifyProp pp
      { rU1, rW1, rU2, rW2, l_u2, l_w2, z0, zi, i := numSteps, ri1, ri2 }
      numSteps z0 :=
  { step_pos := hdr.step_pos
    noWrap := hdr.noWrap
    step_eq := rfl
    z0_eq := rfl
    l_u2_x_size := hdr.l_u2_x_size
    rU1_x_size := hdr.rU1_x_size
    rU2_x_size := hdr.rU2_x_size
    rU1_u_lt := hdr.rU1_u_lt
    rU1_commW_onCurve := hdr.rU1_commW_onCurve
    rU1_commE_onCurve := hdr.rU1_commE_onCurve
    rU2_commW_onCurve := hdr.rU2_commW_onCurve
    rU2_commE_onCurve := hdr.rU2_commE_onCurve
    l_u2_commW_onCurve := hdr.l_u2_commW_onCurve
    hash_primary := hdr.hash_primary
    hash_secondary := hdr.hash_secondary
    sat_rU1 := hs1
    sat_rU2 := hs2
    sat_l_u2 := hs3 }

/-- Named specification structure for `CompressedSNARK.verify pp proof numSteps z0`. -/
structure CompressedVerifyProp {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) : Prop where
  header : IVCHeaderProp pp.digest numSteps z0 proof.zi
    proof.rU1 proof.rU2 proof.l_u2 proof.ri1 proof.ri2
  commT_onCurve : proof.nifsU2.commT.isOnCurve = true
  nifs_and_branches :
    let trBase := CompressedSNARK.initTranscript pp.digest numSteps z0 proof.zi
      proof.rU1 proof.rU2 proof.l_u2 proof.nifsU2 proof.ri1 proof.ri2
    let trPrim := trBase.absorbU64 "curve_branch" 0
    let trSec := trBase.absorbU64 "curve_branch" 1
    ∃ rU2',
      Vesta.NIFS.verify pp.digest.primary proof.rU2 proof.l_u2 proof.nifsU2 = .ok rU2' ∧
      (∃ u1Star trP1 trP2,
        Pallas.RelaxedNIFS.verify trPrim proof.rU1 proof.zkFoldPrimary = .ok (u1Star, trP1) ∧
        Pallas.RelaxedR1CSSNARK.verify pp.shapePrimary pp.ckPrimary trP1 u1Star proof.snarkPrimary = .ok trP2) ∧
      (∃ u2Star trS1 trS2,
        Vesta.RelaxedNIFS.verify trSec rU2' proof.zkFoldSecondary = .ok (u2Star, trS1) ∧
        Vesta.RelaxedR1CSSNARK.verify pp.shapeSecondary pp.ckSecondary trS1 u2Star proof.snarkSecondary = .ok trS2)

private theorem triple_self_top {ε α : Type} (prog : Except ε α) :
    Std.WP.Triple prog True (fun x => prog = .ok x) ⊤ := by
  refine ⟨fun _ => ?_⟩
  cases prog with
  | error _ => trivial
  | ok a => rfl

namespace CompressedSNARK

/-- Exact iff characterization of `CompressedSNARK.verify` (via `Std.WP` `vcgen`). -/
theorem verify_eq_ok_iff {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) (out : Vector VestaFp arity) :
    verify pp proof numSteps z0 = .ok out ↔
      CompressedVerifyProp pp proof numSteps z0 ∧ out = proof.zi := by
  let trBase := initTranscript pp.digest numSteps z0 proof.zi
    proof.rU1 proof.rU2 proof.l_u2 proof.nifsU2 proof.ri1 proof.ri2
  let trPrim := trBase.absorbU64 "curve_branch" 0
  let trSec := trBase.absorbU64 "curve_branch" 1
  have hPrimTask : ∀ (tp : ByteTranscript),
      (Task.spawn fun _ => do
        let (u1Star, trP1) ← Pallas.RelaxedNIFS.verify tp proof.rU1 proof.zkFoldPrimary
        let _ ← Pallas.RelaxedR1CSSNARK.verify pp.shapePrimary pp.ckPrimary trP1 u1Star proof.snarkPrimary
        pure ()).get =
      (do
        let (u1Star, trP1) ← Pallas.RelaxedNIFS.verify tp proof.rU1 proof.zkFoldPrimary
        let _ ← Pallas.RelaxedR1CSSNARK.verify pp.shapePrimary pp.ckPrimary trP1 u1Star proof.snarkPrimary
        pure ()) := fun _ => rfl
  refine except_eq_ok_iff_of_triples
    (prog := verify pp proof numSteps z0)
    (Q := fun v => CompressedVerifyProp pp proof numSteps z0 ∧ v = proof.zi)
    ?_ ?_ out
  · have hHdrSpec : Std.WP.Triple
        (validateIVCHeader pp.digest numSteps z0 proof.zi proof.rU1 proof.rU2 proof.l_u2 proof.ri1 proof.ri2)
        True (fun _ => IVCHeaderProp pp.digest numSteps z0 proof.zi
          proof.rU1 proof.rU2 proof.l_u2 proof.ri1 proof.ri2) ⊤ := by
      refine ⟨fun _ => ?_⟩
      cases h : validateIVCHeader pp.digest numSteps z0 proof.zi
          proof.rU1 proof.rU2 proof.l_u2 proof.ri1 proof.ri2 with
      | error _ => trivial
      | ok u => cases u; exact (validateIVCHeader_eq_ok_iff ..).mp h
    have hNifsSpec := triple_self_top (Vesta.NIFS.verify pp.digest.primary proof.rU2 proof.l_u2 proof.nifsU2)
    have hRN1Spec : ∀ tp, Std.WP.Triple
        (Pallas.RelaxedNIFS.verify tp proof.rU1 proof.zkFoldPrimary)
        True (fun p => Pallas.RelaxedNIFS.verify tp proof.rU1 proof.zkFoldPrimary = .ok p) ⊤ :=
      fun tp => triple_self_top _
    have hSp1Spec : ∀ trP1 u1Star, Std.WP.Triple
        (Pallas.RelaxedR1CSSNARK.verify pp.shapePrimary pp.ckPrimary trP1 u1Star proof.snarkPrimary)
        True (fun trP2 => Pallas.RelaxedR1CSSNARK.verify pp.shapePrimary pp.ckPrimary trP1 u1Star proof.snarkPrimary = .ok trP2) ⊤ :=
      fun trP1 u1Star => triple_self_top _
    have hRN2Spec : ∀ ts rU2', Std.WP.Triple
        (Vesta.RelaxedNIFS.verify ts rU2' proof.zkFoldSecondary)
        True (fun p => Vesta.RelaxedNIFS.verify ts rU2' proof.zkFoldSecondary = .ok p) ⊤ :=
      fun ts rU2' => triple_self_top _
    have hSp2Spec : ∀ trS1 u2Star, Std.WP.Triple
        (Vesta.RelaxedR1CSSNARK.verify pp.shapeSecondary pp.ckSecondary trS1 u2Star proof.snarkSecondary)
        True (fun trS2 => Vesta.RelaxedR1CSSNARK.verify pp.shapeSecondary pp.ckSecondary trS1 u2Star proof.snarkSecondary = .ok trS2) ⊤ :=
      fun trS1 u2Star => triple_self_top _
    unfold verify
    simp only [hPrimTask]
    vcgen [hHdrSpec, hNifsSpec, hRN1Spec, hSp1Spec, hRN2Spec, hSp2Spec]
    all_goals simp +zetaDelta only [Bool.not_eq_true', Bool.not_eq_false] at *
    all_goals first
      | trivial
      | exact ⟨‹_›, ‹_›, ⟨_, ‹_›, ⟨_, _, _, ‹_›, ‹_›⟩, ⟨_, _, _, ‹_›, ‹_›⟩⟩⟩
  · rintro out' ⟨⟨hHdrProp, hcT, rU2', hNifs,
      ⟨u1Star, trP1, trP2, hRN1, hSp1⟩,
      ⟨u2Star, trS1, trS2, hRN2, hSp2⟩⟩, rfl⟩
    have hHdrTrip : Std.WP.Triple
        (validateIVCHeader pp.digest numSteps z0 proof.zi proof.rU1 proof.rU2 proof.l_u2 proof.ri1 proof.ri2)
        True (fun _ => True) ⊥ := by
      rw [(validateIVCHeader_eq_ok_iff ..).mpr hHdrProp]; exact ⟨fun _ => trivial⟩
    have hNifsTrip : Std.WP.Triple
        (Vesta.NIFS.verify pp.digest.primary proof.rU2 proof.l_u2 proof.nifsU2)
        True (fun r => r = rU2') ⊥ := by rw [hNifs]; exact ⟨fun _ => rfl⟩
    have hRN1Trip : ∀ tp, tp = trPrim → Std.WP.Triple
        (Pallas.RelaxedNIFS.verify tp proof.rU1 proof.zkFoldPrimary)
        True (fun p => p = (u1Star, trP1)) ⊥ := by
      rintro _ rfl; rw [hRN1]; exact ⟨fun _ => rfl⟩
    have hSp1Trip : ∀ t u, t = trP1 → u = u1Star → Std.WP.Triple
        (Pallas.RelaxedR1CSSNARK.verify pp.shapePrimary pp.ckPrimary t u proof.snarkPrimary)
        True (fun r => r = trP2) ⊥ := by
      rintro _ _ rfl rfl; rw [hSp1]; exact ⟨fun _ => rfl⟩
    have hRN2Trip : ∀ ts r, ts = trSec → r = rU2' → Std.WP.Triple
        (Vesta.RelaxedNIFS.verify ts r proof.zkFoldSecondary)
        True (fun p => p = (u2Star, trS1)) ⊥ := by
      rintro _ _ rfl rfl; rw [hRN2]; exact ⟨fun _ => rfl⟩
    have hSp2Trip : ∀ t u, t = trS1 → u = u2Star → Std.WP.Triple
        (Vesta.RelaxedR1CSSNARK.verify pp.shapeSecondary pp.ckSecondary t u proof.snarkSecondary)
        True (fun r => r = trS2) ⊥ := by
      rintro _ _ rfl rfl; rw [hSp2]; exact ⟨fun _ => rfl⟩
    unfold verify
    simp only [hPrimTask]
    vcgen [hHdrTrip, hNifsTrip, hRN1Trip, hSp1Trip, hRN2Trip, hSp2Trip]
    all_goals simp_all +zetaDelta

/-- Exact iff characterization of `CompressedSNARK.verifyChecked`. -/
theorem verifyChecked_eq_ok_iff {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) (out : Vector VestaFp arity) :
    verifyChecked pp proof numSteps z0 = .ok out ↔
      pp.isValidForCompression = true ∧
      CompressedVerifyProp pp proof numSteps z0 ∧
      out = proof.zi := by
  unfold verifyChecked
  cases hv : pp.isValidForCompression
  · simp [throw, throwThe, MonadExceptOf.throw, except_error_bind]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    exact verify_eq_ok_iff pp proof numSteps z0 out

end CompressedSNARK

/-- Named specification structure for `SpartanCore.verifyWith`, referencing
`SpartanCore.initTranscript` directly. -/
structure SpartanVerifySpec {Affine Jacobian Scalar CK Inst : Type}
    [PrimeField Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst) (side : String)
    (shape : R1CSShape Scalar) (ck : CK) (tr : ByteTranscript)
    (U : Inst) (proof : RelaxedR1CSSNARK Affine Scalar) (trOut : ByteTranscript) : Prop where
  shape_wf : shape.isWellFormed = true
  x_size : (ops.instX U).size = shape.numPub
  ck_size : shape.ipaKeySize ≤ ops.ckGensSize ck
  commW_onCurve : ops.ipaOps.affineIsOnCurve (ops.instCommW U) = true
  commE_onCurve : ops.ipaOps.affineIsOnCurve (ops.instCommE U) = true
  stages :
    let tr0 := SpartanCore.initTranscript ops shape tr U
    let u := ops.instU U
    let x := ops.instX U
    ∃ rX tr2' r'Y tr4' rU tr6',
      SpartanCore.verifyOuterStage ops side shape tr0 u proof = .ok (rX, tr2') ∧
      SpartanCore.verifyInnerStage side shape tr2' u x rX proof = .ok (r'Y, tr4') ∧
      SpartanCore.verifyBatchStage side shape tr4' rX r'Y proof = .ok (rU, tr6') ∧
      SpartanCore.verifyIPAStage ops ck tr6' U rU proof = .ok trOut

/-- Exact iff characterization of `SpartanCore.checkVerifyInputs` (via `Std.WP` `vcgen`). -/
theorem SpartanCore.checkVerifyInputs_eq_ok_iff {Affine Jacobian Scalar CK Inst : Type}
    [Zero Scalar] (ops : SpartanOps Affine Jacobian Scalar CK Inst) (side : String)
    (shape : R1CSShape Scalar) (ck : CK) (U : Inst) :
    SpartanCore.checkVerifyInputs ops side shape ck U = .ok () ↔
      shape.isWellFormed = true ∧
      (ops.instX U).size = shape.numPub ∧
      shape.ipaKeySize ≤ ops.ckGensSize ck ∧
      ops.ipaOps.affineIsOnCurve (ops.instCommW U) = true ∧
      ops.ipaOps.affineIsOnCurve (ops.instCommE U) = true := by
  refine except_eq_ok_iff_of_triples
    (prog := SpartanCore.checkVerifyInputs ops side shape ck U)
    (Q := fun _ => shape.isWellFormed = true ∧ (ops.instX U).size = shape.numPub ∧
      shape.ipaKeySize ≤ ops.ckGensSize ck ∧
      ops.ipaOps.affineIsOnCurve (ops.instCommW U) = true ∧
      ops.ipaOps.affineIsOnCurve (ops.instCommE U) = true)
    ?_ ?_ ()
  · unfold SpartanCore.checkVerifyInputs
    vcgen
    all_goals simp +zetaDelta only [Bool.not_eq_true', bne_iff_ne, Bool.not_eq_false,
      Classical.not_not, not_lt] at *
    all_goals trivial
  · rintro _ ⟨h1, h2, h3, h4, h5⟩
    unfold SpartanCore.checkVerifyInputs
    vcgen
    all_goals simp_all +zetaDelta
    omega

/-- Exact iff characterization of `SpartanCore.verifyWith` via `SpartanVerifySpec` (`Std.WP` `vcgen`). -/
theorem SpartanCore.verifyWith_spec_iff {Affine Jacobian Scalar CK Inst : Type}
    [PrimeField Scalar] [TranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst) (side : String)
    (shape : R1CSShape Scalar) (ck : CK) (tr : ByteTranscript)
    (U : Inst) (proof : RelaxedR1CSSNARK Affine Scalar) (trOut : ByteTranscript) :
    SpartanCore.verifyWith ops side shape ck tr U proof = .ok trOut ↔
      SpartanVerifySpec ops side shape ck tr U proof trOut := by
  let tr0 := SpartanCore.initTranscript ops shape tr U
  let u := ops.instU U
  let x := ops.instX U
  refine except_eq_ok_iff_of_triples
    (prog := SpartanCore.verifyWith ops side shape ck tr U proof)
    (Q := fun v => SpartanVerifySpec ops side shape ck tr U proof v)
    ?_ ?_ trOut
  · have hChk : Std.WP.Triple (SpartanCore.checkVerifyInputs ops side shape ck U)
        True (fun _ => shape.isWellFormed = true ∧ (ops.instX U).size = shape.numPub ∧
          shape.ipaKeySize ≤ ops.ckGensSize ck ∧
          ops.ipaOps.affineIsOnCurve (ops.instCommW U) = true ∧
          ops.ipaOps.affineIsOnCurve (ops.instCommE U) = true) ⊤ := by
      refine ⟨fun _ => ?_⟩
      cases h : SpartanCore.checkVerifyInputs ops side shape ck U with
      | error _ => trivial
      | ok u => cases u; exact (SpartanCore.checkVerifyInputs_eq_ok_iff ..).mp h
    have hOut : ∀ t u', Std.WP.Triple (SpartanCore.verifyOuterStage ops side shape t u' proof)
        True (fun p => SpartanCore.verifyOuterStage ops side shape t u' proof = .ok p) ⊤ :=
      fun t u' => triple_self_top _
    have hIn : ∀ tr2' u' x' rX, Std.WP.Triple (SpartanCore.verifyInnerStage side shape tr2' u' x' rX proof)
        True (fun p => SpartanCore.verifyInnerStage side shape tr2' u' x' rX proof = .ok p) ⊤ :=
      fun tr2' u' x' rX => triple_self_top _
    have hBat : ∀ tr4' rX r'Y, Std.WP.Triple (SpartanCore.verifyBatchStage side shape tr4' rX r'Y proof)
        True (fun p => SpartanCore.verifyBatchStage side shape tr4' rX r'Y proof = .ok p) ⊤ :=
      fun tr4' rX r'Y => triple_self_top _
    have hIpa : ∀ tr6' rU, Std.WP.Triple (SpartanCore.verifyIPAStage ops ck tr6' U rU proof)
        True (fun t => SpartanCore.verifyIPAStage ops ck tr6' U rU proof = .ok t) ⊤ :=
      fun tr6' rU => triple_self_top _
    unfold SpartanCore.verifyWith
    vcgen [hChk, hOut, hIn, hBat, hIpa]
    rcases ‹shape.isWellFormed = true ∧ _› with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›⟩
  · rintro trOut' ⟨h1, h2, h3, h4, h5, rX, tr2', r'Y, tr4', rU, tr6', hOut, hIn, hBat, hIpa⟩
    have hChkT : Std.WP.Triple (SpartanCore.checkVerifyInputs ops side shape ck U)
        True (fun _ => True) ⊥ := by
      rw [(SpartanCore.checkVerifyInputs_eq_ok_iff ..).mpr ⟨h1, h2, h3, h4, h5⟩]
      exact ⟨fun _ => trivial⟩
    have hOutT : ∀ t u', t = tr0 → u' = u →
        Std.WP.Triple (SpartanCore.verifyOuterStage ops side shape t u' proof)
          True (fun p => p = (rX, tr2')) ⊥ := by
      rintro _ _ rfl rfl; rw [hOut]; exact ⟨fun _ => rfl⟩
    have hInT : ∀ t u' x' r, t = tr2' → u' = u → x' = x → r = rX →
        Std.WP.Triple (SpartanCore.verifyInnerStage side shape t u' x' r proof)
          True (fun p => p = (r'Y, tr4')) ⊥ := by
      rintro _ _ _ _ rfl rfl rfl rfl; rw [hIn]; exact ⟨fun _ => rfl⟩
    have hBatT : ∀ t r1 r2, t = tr4' → r1 = rX → r2 = r'Y →
        Std.WP.Triple (SpartanCore.verifyBatchStage side shape t r1 r2 proof)
          True (fun p => p = (rU, tr6')) ⊥ := by
      rintro _ _ _ rfl rfl rfl; rw [hBat]; exact ⟨fun _ => rfl⟩
    have hIpaT : ∀ t r, t = tr6' → r = rU →
        Std.WP.Triple (SpartanCore.verifyIPAStage ops ck t U r proof)
          True (fun v => v = trOut') ⊥ := by
      rintro _ _ rfl rfl; rw [hIpa]; exact ⟨fun _ => rfl⟩
    unfold SpartanCore.verifyWith
    vcgen [hChkT, hOutT, hInT, hBatT, hIpaT]
    all_goals simp_all +zetaDelta

end VerifySpec

/-! ## Section 2: Constructive Algebraic Soundness (`RelaxedR1CSSNARKExtractor` + `unwindIVCPadded`) -/

section Soundness

/-- Witness extractor for `Pallas.RelaxedR1CSSNARK` (`AUD-40`): given an accepting Spartan + ZK-IPA
proof against `(shape, ck, tr, U)`, extracts a padded satisfying witness `W` of length
`shape.ipaKeySize` (`Pallas.isSatRelaxedPadded shape ck U W`), matching the actual ZK-IPA polynomial
commitment opening length and avoiding vacuity on non-trivial slack coordinates (see
`Pallas.isSatRelaxedPadded_slack_nonvacuous`). -/
structure Pallas.RelaxedR1CSSNARK.Extractor
    (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams) : Type where
  extract :
    ∀ (tr tr' : ByteTranscript) (U : Pallas.RelaxedR1CSInstance)
      (proof : RelaxedR1CSSNARK Lurk.Pallas.Affine VestaFp),
      Pallas.RelaxedR1CSSNARK.verify shape ck tr U proof = .ok tr' →
      { W : RelaxedR1CSWitness VestaFp // Pallas.isSatRelaxedPadded shape ck U W }

/-- Witness extractor for `Vesta.RelaxedR1CSSNARK` (`AUD-40`): given an accepting Spartan + ZK-IPA
proof against `(shape, ck, tr, U)`, extracts a padded satisfying witness `W` of length
`shape.ipaKeySize` (`Vesta.isSatRelaxedPadded shape ck U W`), matching the actual ZK-IPA polynomial
commitment opening length and avoiding vacuity on non-trivial slack coordinates (see
`Vesta.isSatRelaxedPadded_slack_nonvacuous`). -/
structure Vesta.RelaxedR1CSSNARK.Extractor
    (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams) : Type where
  extract :
    ∀ (tr tr' : ByteTranscript) (U : Vesta.RelaxedR1CSInstance)
      (proof : RelaxedR1CSSNARK Lurk.Vesta.Affine PallasFp),
      Vesta.RelaxedR1CSSNARK.verify shape ck tr U proof = .ok tr' →
      { W : RelaxedR1CSWitness PallasFp // Vesta.isSatRelaxedPadded shape ck U W }

/-- Witness extractor for `Pallas.RelaxedNIFS` (`AUD-40`, modeling 3-challenge Fiat-Shamir rewinding
over `Pallas.RelaxedNIFS.extract_of_three_challenges_padded`): given an accepting
`RelaxedNIFS.verify` producing `UStar` and a padded satisfying folded witness `WStar`, extracts
padded pre-fold witnesses `(W1, W2)` satisfying `U1` and `proof.U2`. -/
structure Pallas.RelaxedNIFS.Extractor
    (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams) : Type where
  extract :
    ∀ (tr tr' : ByteTranscript) (U1 UStar : Pallas.RelaxedR1CSInstance)
      (proof : RelaxedNIFSProof Pallas.RelaxedR1CSInstance Lurk.Pallas.Affine)
      (WStar : RelaxedR1CSWitness VestaFp),
      Pallas.RelaxedNIFS.verify tr U1 proof = .ok (UStar, tr') →
      Pallas.isSatRelaxedPadded shape ck UStar WStar →
      { res : RelaxedR1CSWitness VestaFp × RelaxedR1CSWitness VestaFp //
        Pallas.isSatRelaxedPadded shape ck U1 res.1 ∧
        Pallas.isSatRelaxedPadded shape ck proof.U2 res.2 }

/-- Witness extractor for `Vesta.RelaxedNIFS` (`AUD-40`, modeling 3-challenge Fiat-Shamir rewinding
over `Vesta.RelaxedNIFS.extract_of_three_challenges_padded`). -/
structure Vesta.RelaxedNIFS.Extractor
    (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams) : Type where
  extract :
    ∀ (tr tr' : ByteTranscript) (U1 UStar : Vesta.RelaxedR1CSInstance)
      (proof : RelaxedNIFSProof Vesta.RelaxedR1CSInstance Lurk.Vesta.Affine)
      (WStar : RelaxedR1CSWitness PallasFp),
      Vesta.RelaxedNIFS.verify tr U1 proof = .ok (UStar, tr') →
      Vesta.isSatRelaxedPadded shape ck UStar WStar →
      { res : RelaxedR1CSWitness PallasFp × RelaxedR1CSWitness PallasFp //
        Vesta.isSatRelaxedPadded shape ck U1 res.1 ∧
        Vesta.isSatRelaxedPadded shape ck proof.U2 res.2 }

/-- Combined Spartan + ZK-IPA + `RelaxedNIFS` padded extractor bundle scoped to `pp` (`AUD-40`). -/
structure RelaxedR1CSSNARKExtractor {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) : Type where
  primarySNARK : Pallas.RelaxedR1CSSNARK.Extractor pp.shapePrimary pp.ckPrimary
  secondarySNARK : Vesta.RelaxedR1CSSNARK.Extractor pp.shapeSecondary pp.ckSecondary
  primaryRelaxedNIFS : Pallas.RelaxedNIFS.Extractor pp.shapePrimary pp.ckPrimary
  secondaryRelaxedNIFS : Vesta.RelaxedNIFS.Extractor pp.shapeSecondary pp.ckSecondary

/-- Concrete generator-level non-vacuity corollary (`AUD-40`, Pallas): without abstract
`PedersenHomomorphic`, a slack instance with `commW = ck.gens[shape.numAux]`, `commE = .inf`,
`u = 0`, `x = #[0, 0]` admits a valid `Pallas.isSatRelaxedPadded` witness of length
`shape.ipaKeySize`. -/
theorem Pallas.isSatRelaxedPadded_slack_nonvacuous_of_generators
    (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (hPacked : ck.isValidPackedBases = true)
    (hGens : ∀ (i : Nat) (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hH : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hOrd : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (hwf : shape.isWellFormed = true)
    (hPub : shape.numPub = 2)
    (hSlack : shape.numAux < shape.ipaKeySize)
    (hck : shape.ipaKeySize ≤ ck.gens.size) :
    ∃ W : RelaxedR1CSWitness VestaFp,
      Pallas.isSatRelaxedPadded shape ck
        { commW := ck.gens[shape.numAux]'(Nat.lt_of_lt_of_le hSlack hck),
          commE := .inf, u := 0, x := #[0, 0] } W :=
  Pallas.isSatRelaxedPadded_slack_nonvacuous
    (Pallas.mkPedersenHomomorphic ck hPacked hGens hH hUS hOrd) shape hwf hPub hSlack hck

/-- Concrete generator-level non-vacuity corollary (`AUD-40`, Vesta): without abstract
`PedersenHomomorphic`, a slack instance with `commW = ck.gens[shape.numAux]`, `commE = .inf`,
`u = 0`, `x = #[0, 0]` admits a valid `Vesta.isSatRelaxedPadded` witness of length
`shape.ipaKeySize`. -/
theorem Vesta.isSatRelaxedPadded_slack_nonvacuous_of_generators
    (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (hPacked : ck.isValidPackedBases = true)
    (hGens : ∀ (i : Nat) (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hH : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hOrd : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (hwf : shape.isWellFormed = true)
    (hPub : shape.numPub = 2)
    (hSlack : shape.numAux < shape.ipaKeySize)
    (hck : shape.ipaKeySize ≤ ck.gens.size) :
    ∃ W : RelaxedR1CSWitness PallasFp,
      Vesta.isSatRelaxedPadded shape ck
        { commW := ck.gens[shape.numAux]'(Nat.lt_of_lt_of_le hSlack hck),
          commE := .inf, u := 0, x := #[0, 0] } W :=
  Vesta.isSatRelaxedPadded_slack_nonvacuous
    (Vesta.mkPedersenHomomorphic ck hPacked hGens hH hUS hOrd) shape hwf hPub hSlack hck

namespace CompressedSNARK

/-- **Constructive inductive algebraic soundness of `CompressedSNARK.verify` (`AUD-40`)**:
given `CompiledPublicParams step pp`, `LawfulStepCircuit step stepSpec` (with initial precondition
`stepSpec.pre z0` preserved by `stepSpec.post`), a padded Spartan/`RelaxedNIFS` extractor
`extSNARK : RelaxedR1CSSNARKExtractor pp`, a padded NIFS extractor
`extNIFS : CompressedNIFSExtractor pp`, and an accepting verification
`CompressedSNARK.verify pp proof numSteps z0 = .ok zi`, unwinds
`u1Star → rU1` and `u2Star → rU2' → (rU2, l_u2)` into `unwindIVCPadded_sound`,
constructively producing EITHER:
- a full `numSteps`-step trace `StepChain stepSpec.post numSteps z0 zi`, OR
- a concrete colliding `(expected, extracted)` hash preimage pair (`PrimaryHashCollision` or
  `SecondaryHashCollision`) witnessed at a specific step `1 ≤ stepIdx ≤ numSteps`. -/
noncomputable def verify_sound {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (extSNARK : RelaxedR1CSSNARKExtractor pp) (extNIFS : CompressedNIFSExtractor pp)
    {proof : CompressedSNARK arity} {numSteps : Nat} {z0 zi : Vector VestaFp arity}
    (hver : verify pp proof numSteps z0 = .ok zi)
    (hPre0 : stepSpec.pre z0)
    (hPrePres : ∀ z z', stepSpec.pre z → stepSpec.post z z' → stepSpec.pre z') :
    SoundnessOutcome stepSpec.post numSteps z0 zi := by
  have hverPair := (verify_eq_ok_iff pp proof numSteps z0 zi).mp hver
  have hvp := hverPair.1
  have hzi : zi = proof.zi := hverPair.2
  subst hzi
  have hHdr := hvp.header
  have hCommT2On := hvp.commT_onCurve
  -- Extract concrete deterministic intermediates via `cases` on `Except` (Type-eliminating)
  cases hNifs : Vesta.NIFS.verify pp.digest.primary proof.rU2 proof.l_u2 proof.nifsU2 with
  | error e =>
      exfalso
      rcases hvp.nifs_and_branches with ⟨rU2', hN, _⟩
      rw [hNifs] at hN; cases hN
  | ok rU2' =>
      set trBase := initTranscript pp.digest numSteps z0 proof.zi
        proof.rU1 proof.rU2 proof.l_u2 proof.nifsU2 proof.ri1 proof.ri2
      set trPrim := trBase.absorbU64 "curve_branch" 0
      set trSec := trBase.absorbU64 "curve_branch" 1
      cases hRN1 : Pallas.RelaxedNIFS.verify trPrim proof.rU1 proof.zkFoldPrimary with
      | error e =>
          exfalso
          rcases hvp.nifs_and_branches with ⟨_, _, ⟨_, _, _, hR, _⟩, _⟩
          rw [hRN1] at hR; cases hR
      | ok p1 =>
          rcases p1 with ⟨u1Star, trP1⟩
          cases hSp1 : Pallas.RelaxedR1CSSNARK.verify pp.shapePrimary pp.ckPrimary trP1 u1Star proof.snarkPrimary with
          | error e =>
              exfalso
              rcases hvp.nifs_and_branches with ⟨_, _, ⟨_, _, _, hR, hS⟩, _⟩
              rw [hRN1] at hR; cases hR; rw [hSp1] at hS; cases hS
          | ok trP2 =>
              cases hRN2 : Vesta.RelaxedNIFS.verify trSec rU2' proof.zkFoldSecondary with
              | error e =>
                  exfalso
                  rcases hvp.nifs_and_branches with ⟨_, hN, _, ⟨_, _, _, hR, _⟩⟩
                  rw [hNifs] at hN; cases hN; rw [hRN2] at hR; cases hR
              | ok p2 =>
                  rcases p2 with ⟨u2Star, trS1⟩
                  cases hSp2 : Vesta.RelaxedR1CSSNARK.verify pp.shapeSecondary pp.ckSecondary trS1 u2Star proof.snarkSecondary with
                  | error e =>
                      exfalso
                      rcases hvp.nifs_and_branches with ⟨_, hN, _, ⟨_, _, _, hR, hS⟩⟩
                      rw [hNifs] at hN; cases hN; rw [hRN2] at hR; cases hR
                      rw [hSp2] at hS; cases hS
                  | ok trS2 =>
                      -- 1. Extract padded Primary witness rW1 via u1Star → rU1
                      let w1StarExt := extSNARK.primarySNARK.extract trP1 trP2 u1Star proof.snarkPrimary hSp1
                      let primExt := extSNARK.primaryRelaxedNIFS.extract trPrim trP1 proof.rU1 u1Star
                        proof.zkFoldPrimary w1StarExt.1 hRN1 w1StarExt.2
                      let rW1 := primExt.1.1
                      have hrW1 : Pallas.isSatRelaxedPadded pp.shapePrimary pp.ckPrimary proof.rU1 rW1 :=
                        primExt.2.1
                      -- 2. Extract padded Secondary folded witness rW2' via u2Star → rU2'
                      let w2StarExt := extSNARK.secondarySNARK.extract trS1 trS2 u2Star proof.snarkSecondary hSp2
                      let secExt := extSNARK.secondaryRelaxedNIFS.extract trSec trS1 rU2' u2Star
                        proof.zkFoldSecondary w2StarExt.1 hRN2 w2StarExt.2
                      let rW2' := secExt.1.1
                      have hrW2' : Vesta.isSatRelaxedPadded pp.shapeSecondary pp.ckSecondary rU2' rW2' :=
                        secExt.2.1
                      -- 3. Unwind rU2' → (proof.rU2, proof.l_u2) via extNIFS.extractSecondary
                      obtain ⟨hpos, hnw, hL2X, hR1X, hR2X, hR1U, _,
                        hR1OnW, hR1OnE, hR2OnW, hR2OnE, hL2On, hHash1, hHash2⟩ := hHdr
                      have hCycFold : CycleRunningValid Lurk.Vesta.b 64 proof.rU2.toCycleInstance →
                          rU2'.toCycleInstance =
                            primaryNIFSFold pp.digest.primary proof.rU2.toCycleInstance
                              proof.l_u2.toCycleInstance proof.nifsU2.commT.toCurvePoint := by
                        intro _
                        exact (Vesta.NIFS.toCycleInstanceWith_of_verify_ok (arity := 2) hR2X hNifs).2.2.2.2
                      let nifsRes :=
                        extNIFS.extractSecondary rU2' rW2'
                          proof.rU2.toCycleInstance proof.l_u2.toCycleInstance proof.nifsU2.commT.toCurvePoint
                          hrW2' (Vesta.onCurve_toCurvePoint hL2On) (Vesta.onCurve_toCurvePoint hCommT2On)
                          (Vesta.toCycleInstanceWith_r1cs_x_canonical proof.l_u2) hCycFold
                      let rU2_ext := nifsRes.1.1
                      let rW2 := nifsRes.1.2.1
                      let l_w2 := nifsRes.1.2.2
                      have hExtS := nifsRes.2
                      have hR2Eq : rU2_ext = proof.rU2 := by
                        have h1 := Vesta.ofCycleInstance_toCycleInstanceWith_relaxed hExtS.2.1 hExtS.2.2.1 hExtS.2.2.2.1
                        have h2 := Vesta.ofCycleInstance_toCycleInstanceWith_relaxed hR2OnW hR2OnE hR2X
                        have hcyc : rU2_ext.toCycleInstanceWith 2 = proof.rU2.toCycleInstanceWith 2 := hExtS.1
                        dsimp only [rU2_ext] at hcyc ⊢
                        rw [← h1, hcyc, h2]
                      have hL2Eq : Vesta.R1CSInstance.ofCycleInstance proof.l_u2.toCycleInstance = proof.l_u2 :=
                        Vesta.ofCycleInstance_toCycleInstanceWith_r1cs hL2On hL2X
                      have hrW2 : Vesta.isSatRelaxedPadded pp.shapeSecondary pp.ckSecondary proof.rU2 rW2 :=
                        hR2Eq ▸ hExtS.2.2.2.2.1
                      have hl_w2 : Vesta.isSatPadded pp.shapeSecondary pp.ckSecondary proof.l_u2 l_w2 :=
                        hL2Eq ▸ hExtS.2.2.2.2.2
                      -- 4. Unwind directly through padded IVC soundness (`unwindIVCPadded_sound`)
                      exact unwindIVCPadded_sound hComp hStep extNIFS
                        hpos hnw hL2X hR1X hR2X hR1U
                        hR1OnW hR1OnE hR2OnW hR2OnE hL2On hHash1 hHash2
                        hrW1 hrW2 hl_w2 hPre0 hPrePres

/-- **Constructive inductive algebraic soundness of `CompressedSNARK.verify` parameterized by
individual padded extractors (`AUD-40`)**. -/
noncomputable def verify_sound_of_extractors {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (extPrimSNARK : Pallas.RelaxedR1CSSNARK.Extractor pp.shapePrimary pp.ckPrimary)
    (extSecSNARK : Vesta.RelaxedR1CSSNARK.Extractor pp.shapeSecondary pp.ckSecondary)
    (extPrimRNIFS : Pallas.RelaxedNIFS.Extractor pp.shapePrimary pp.ckPrimary)
    (extSecRNIFS : Vesta.RelaxedNIFS.Extractor pp.shapeSecondary pp.ckSecondary)
    (extNIFS : CompressedNIFSExtractor pp)
    {proof : CompressedSNARK arity} {numSteps : Nat} {z0 zi : Vector VestaFp arity}
    (hver : verify pp proof numSteps z0 = .ok zi)
    (hPre0 : stepSpec.pre z0)
    (hPrePres : ∀ z z', stepSpec.pre z → stepSpec.post z z' → stepSpec.pre z') :
    SoundnessOutcome stepSpec.post numSteps z0 zi :=
  verify_sound hComp hStep ⟨extPrimSNARK, extSecSNARK, extPrimRNIFS, extSecRNIFS⟩ extNIFS
    hver hPre0 hPrePres

/-- **Constructive inductive algebraic soundness of `CompressedSNARK.verifyChecked` (`AUD-40`)**. -/
noncomputable def verifyChecked_sound {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (extSNARK : RelaxedR1CSSNARKExtractor pp) (extNIFS : CompressedNIFSExtractor pp)
    {proof : CompressedSNARK arity} {numSteps : Nat} {z0 zi : Vector VestaFp arity}
    (hver : verifyChecked pp proof numSteps z0 = .ok zi)
    (hPre0 : stepSpec.pre z0)
    (hPrePres : ∀ z z', stepSpec.pre z → stepSpec.post z z' → stepSpec.pre z') :
    SoundnessOutcome stepSpec.post numSteps z0 zi := by
  have ⟨_, hvp, hzi⟩ := (verifyChecked_eq_ok_iff pp proof numSteps z0 zi).mp hver
  exact verify_sound hComp hStep extSNARK extNIFS
    ((verify_eq_ok_iff ..).mpr ⟨hvp, hzi⟩) hPre0 hPrePres

end CompressedSNARK

end Soundness

/-! ## Section 3: Algebraic, MLE, and Pedersen Helpers for Completeness -/

section CompletenessHelpers

private theorem log2_two_pow_cs (k : Nat) : Nat.log2 (2 ^ k) = k := by
  rw [Nat.log2_eq_log_two]; exact Nat.log_pow (by decide) k

private theorem usize_size_le_cs : USize.size ≤ 2 ^ 64 := by
  cases System.Platform.numBits_eq with
  | inl h => simp [USize.size, h]
  | inr h => simp [USize.size, h]

private theorem two_pow_lt_two_pow_iff {a b : Nat} : 2 ^ a ≤ 2 ^ b ↔ a ≤ b :=
  Nat.pow_le_pow_iff_right (by decide : 1 < 2)

/-- Power-of-two size and round inequalities for `R1CSShape.ipaKeySize` and `numRoundsK`. -/
theorem R1CSShape.ipaKeySize_eq_pow2 {F : Type} (shape : R1CSShape F) :
    shape.ipaKeySize = 2 ^ shape.numRoundsK ∧
    shape.paddedCons ≤ shape.ipaKeySize ∧
    shape.paddedVarsHalf ≤ shape.ipaKeySize ∧
    2 ≤ shape.ipaKeySize ∧
    shape.numRoundsX ≤ shape.numRoundsK ∧
    shape.numRoundsW ≤ shape.numRoundsK ∧
    1 ≤ shape.numRoundsK := by
  have hcons := shape.paddedCons_eq_pow2
  have hvars := shape.paddedVarsHalf_eq_pow2
  have hk_pow : shape.ipaKeySize = 2 ^ shape.numRoundsK := by
    dsimp only [R1CSShape.ipaKeySize, R1CSShape.numRoundsK, log2Pow2]
    rw [hcons.1, hvars.1]
    by_cases hxw : shape.numRoundsX ≤ shape.numRoundsW
    · rw [max_eq_right (two_pow_lt_two_pow_iff.mpr hxw)]
      exact (congrArg (2 ^ ·) (log2_two_pow_cs shape.numRoundsW)).symm
    · rw [max_eq_left (two_pow_lt_two_pow_iff.mpr (Nat.le_of_not_le hxw))]
      exact (congrArg (2 ^ ·) (log2_two_pow_cs shape.numRoundsX)).symm
  have hpc_le : shape.paddedCons ≤ shape.ipaKeySize := paddedCons_le_ipaKeySize shape
  have hpv_le : shape.paddedVarsHalf ≤ shape.ipaKeySize := paddedVarsHalf_le_ipaKeySize shape
  have htwo_le : 2 ≤ shape.ipaKeySize := two_le_ipaKeySize shape
  have hx_le_k : shape.numRoundsX ≤ shape.numRoundsK := by
    rw [← two_pow_lt_two_pow_iff, ← hcons.1, ← hk_pow]; exact hpc_le
  have hw_le_k : shape.numRoundsW ≤ shape.numRoundsK := by
    rw [← two_pow_lt_two_pow_iff, ← hvars.1, ← hk_pow]; exact hpv_le
  have hk_pos : 1 ≤ shape.numRoundsK := by
    by_contra hk0
    have hkeq : shape.numRoundsK = 0 := by omega
    rw [hkeq, Nat.pow_zero] at hk_pow; omega
  exact ⟨hk_pow, hpc_le, hpv_le, htwo_le, hx_le_k, hw_le_k, hk_pos⟩

/-- `shape.numRoundsY ≥ 1` unconditionally (`numRoundsY = numRoundsW + 1`). -/
theorem R1CSShape.numRoundsY_pos {F : Type} (shape : R1CSShape F) : 1 ≤ shape.numRoundsY := by
  rw [R1CSShape.numRoundsY]; omega

/-- Under `shape.ipaKeySize ≤ gensSize` and `gensSize * 64 < USize.size`, `shape.numRoundsK ≤ 57 ≤ 62`. -/
theorem R1CSShape.numRoundsK_le_of_mul_64_lt_USize {F : Type} (shape : R1CSShape F)
    {gensSize : Nat} (hle : shape.ipaKeySize ≤ gensSize) (hUS : gensSize * 64 < USize.size) :
    shape.numRoundsK ≤ 57 := by
  have hk_pow : 2 ^ shape.numRoundsK = shape.ipaKeySize := shape.ipaKeySize_eq_pow2.1.symm
  have hlt : 2 ^ shape.numRoundsK * 64 < 2 ^ 64 :=
    calc 2 ^ shape.numRoundsK * 64 = shape.ipaKeySize * 64 := by rw [hk_pow]
      _ ≤ gensSize * 64 := Nat.mul_le_mul_right 64 hle
      _ < USize.size := hUS
      _ ≤ 2 ^ 64 := usize_size_le_cs
  have hlt58 : 2 ^ shape.numRoundsK < 2 ^ 58 := by
    have h64 : (2 ^ 64 : Nat) = 2 ^ 58 * 64 := by decide
    omega
  have hle58 : shape.numRoundsK < 58 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt58
  omega

/-- `(MLE.liftPointMSB k r).size = k` when `r.size ≤ k`. -/
theorem MLE.liftPointMSB_size {F : Type} [FieldModel F] (k : Nat) (r : Array F)
    (hrk : r.size ≤ k) : (MLE.liftPointMSB k r).size = k := by
  unfold MLE.liftPointMSB
  split_ifs with hlt
  · simp only [Array.size_append, Array.size_replicate]; omega
  · omega

/-- Entrywise specification of `MLE.padPow2Zero v m` for `i < m`. -/
theorem MLE.padPow2Zero_getElem_eq_getD {F : Type} [FieldModel F] (v : Array F) (m : Nat)
    {i : Nat} (hi : i < m) :
    (MLE.padPow2Zero v m)[i]'(by rw [MLE.padPow2Zero_size]; exact lt_of_lt_of_le hi (le_max_right _ _)) =
      v.getD i 0 := by
  by_cases hiv : i < v.size
  · rw [MLE.padPow2Zero_getElem_lt v m hiv]; simp [Array.getD, hiv]
  · rw [MLE.padPow2Zero_getElem_ge v m (Nat.le_of_not_lt hiv) hi]; simp [Array.getD, hiv]

/-- `MLE.eval (MLE.padPow2Zero v m) r = MLE.eval v r` whenever `v.size ≤ m ≤ 2 ^ r.size`. -/
theorem MLE.eval_padPow2Zero_self {F : Type} [FieldModel F] (v r : Array F) (m : Nat)
    (hv : v.size ≤ m) (hm : m ≤ 2 ^ r.size) :
    MLE.eval (MLE.padPow2Zero v m) r = MLE.eval v r := by
  have h := MLE.eval_padPow2Zero v r r.size m (le_trans hv hm) (le_refl _) hm
  have hlift : MLE.liftPointMSB r.size r = r := by unfold MLE.liftPointMSB; simp
  simpa [hlift] using h

/-- Linearity of `MLE.eval` under `vecAddScaled` when both vectors fit inside `2 ^ r.size`. -/
theorem MLE.eval_vecAddScaled {F : Type} [FieldModel F] (a b r : Array F) (alpha : F)
    (hab : a.size = b.size) (ha : a.size ≤ 2 ^ r.size) :
    MLE.eval (vecAddScaled a b alpha) r = MLE.eval a r + alpha * MLE.eval b r := by
  have hb : b.size ≤ 2 ^ r.size := hab ▸ ha
  have hsz : (vecAddScaled a b alpha).size = a.size := by rw [vecAddScaled_size, ← hab, max_self]
  have hvas : (vecAddScaled a b alpha).size ≤ 2 ^ r.size := hsz ▸ ha
  rw [MLE.eval_eq_dot_evals _ _ hvas, MLE.eval_eq_dot_evals _ _ ha, MLE.eval_eq_dot_evals _ _ hb,
    MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range]
  have he_sz : (EqPoly.evals r).size = 2 ^ r.size := EqPoly.evals_size r
  rw [show min (vecAddScaled a b alpha).size (EqPoly.evals r).size = a.size from by rw [hsz, he_sz]; exact min_eq_left ha,
    show min a.size (EqPoly.evals r).size = a.size from by rw [he_sz]; exact min_eq_left ha,
    show min b.size (EqPoly.evals r).size = a.size from by rw [← hab, he_sz]; exact min_eq_left ha,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vecAddScaled_getD a b alpha i]; ring

/-! ### Generic & Specialized Pedersen Padding / Combining via `LawfulCommitmentCurve` -/

private theorem generic_combineCommitments_vecAddScaled
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {shape : R1CSShape F} {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {U : RelInst} {W : RelaxedR1CSWitness F} (alpha : F)
    (hsat : C.isSatRelaxed shape ck U W = true) (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) :
    let kPow := shape.ipaKeySize
    let wPadK := MLE.padPow2Zero W.W kPow
    let ePadK := MLE.padPow2Zero W.E kPow
    SpartanCore.combineCommitments C.ipaOps (C.rnifsOps.instCommW U) (C.rnifsOps.instCommE U) alpha =
      C.commitBlindedAffine ck (vecAddScaled wPadK ePadK alpha) (W.rW + alpha * W.rE) := by
  dsimp only
  rcases (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hKey shape U W).mp hsat with
    ⟨_, _, _, hW, hE, _, hcw, hce⟩
  have hw_le : W.W.size ≤ shape.ipaKeySize := hW ▸ numAux_le_ipaKeySize shape
  have he_le : W.E.size ≤ shape.ipaKeySize := hE ▸ numCons_le_ipaKeySize shape
  have hwpad_sz : (MLE.padPow2Zero W.W shape.ipaKeySize).size = shape.ipaKeySize := by
    rw [MLE.padPow2Zero_size, max_eq_right hw_le]
  have hepad_sz : (MLE.padPow2Zero W.E shape.ipaKeySize).size = shape.ipaKeySize := by
    rw [MLE.padPow2Zero_size, max_eq_right he_le]
  rw [hcw, hce,
    ← CommitmentModel.commitBlindedAffine_padPow2Zero hKey W.W shape.ipaKeySize W.rW hw_le hck,
    ← CommitmentModel.commitBlindedAffine_padPow2Zero hKey W.E shape.ipaKeySize W.rE he_le hck]
  exact CommitmentModel.combineCommitments_vecAddScaled hKey W.rW W.rE alpha
    (hwpad_sz.trans hepad_sz.symm) (by rw [hwpad_sz]; exact hck)

/-- Padding a witness vector with trailing zeros leaves `Pallas.commitBlindedAffine` unchanged. -/
theorem Pallas.commitBlindedAffine_padPow2Zero {ck : Lurk.Pallas.GeneratorParams}
    (hPed : Pallas.PedersenHomomorphic ck) (v : Array VestaFp) (targetLen : Nat) (r : VestaFp)
    (hv : v.size ≤ targetLen) (ht : targetLen ≤ ck.gens.size) :
    Lurk.Pallas.commitBlindedAffine ck (MLE.padPow2Zero v targetLen) r =
      Lurk.Pallas.commitBlindedAffine ck v r :=
  CommitmentModel.commitBlindedAffine_padPow2Zero (C := instLawfulCommitmentCurvePallas) hPed v targetLen r hv ht

/-- Padding a witness vector with trailing zeros leaves `Vesta.commitBlindedAffine` unchanged. -/
theorem Vesta.commitBlindedAffine_padPow2Zero {ck : Lurk.Vesta.GeneratorParams}
    (hPed : Vesta.PedersenHomomorphic ck) (v : Array PallasFp) (targetLen : Nat) (r : PallasFp)
    (hv : v.size ≤ targetLen) (ht : targetLen ≤ ck.gens.size) :
    Lurk.Vesta.commitBlindedAffine ck (MLE.padPow2Zero v targetLen) r =
      Lurk.Vesta.commitBlindedAffine ck v r :=
  CommitmentModel.commitBlindedAffine_padPow2Zero (C := instLawfulCommitmentCurveVesta) hPed v targetLen r hv ht

/-- Curve validity and Mathlib specification of `SpartanCore.combineCommitments` on Pallas. -/
theorem Pallas.combineCommitments_spec (P Q : Lurk.Pallas.Affine) (alpha : VestaFp)
    (hP : P.isOnCurve = true) (hQ : Q.isOnCurve = true) :
    let c := SpartanCore.combineCommitments Pallas.IPA.ops P Q alpha
    c.isOnCurve = true ∧
      Pallas.toMathlib c = Pallas.toMathlib P + alpha.toNat • Pallas.toMathlib Q :=
  CommitmentModel.combineCommitments_spec (C := instLawfulCommitmentCurvePallas) P Q alpha hP hQ

/-- Curve validity and Mathlib specification of `SpartanCore.combineCommitments` on Vesta. -/
theorem Vesta.combineCommitments_spec (P Q : Lurk.Vesta.Affine) (alpha : PallasFp)
    (hP : P.isOnCurve = true) (hQ : Q.isOnCurve = true) :
    let c := SpartanCore.combineCommitments Vesta.IPA.ops P Q alpha
    c.isOnCurve = true ∧
      Vesta.toMathlib c = Vesta.toMathlib P + alpha.toNat • Vesta.toMathlib Q :=
  CommitmentModel.combineCommitments_spec (C := instLawfulCommitmentCurveVesta) P Q alpha hP hQ

/-- Combining `U.commW` and `U.commE` by `alpha` on Pallas equals the padded Pedersen
commitment to `vecAddScaled wPadK ePadK alpha` with blinding `W.rW + alpha * W.rE`. -/
theorem Pallas.combineCommitments_vecAddScaled
    {shape : R1CSShape VestaFp} {ck : Lurk.Pallas.GeneratorParams}
    (hPed : Pallas.PedersenHomomorphic ck)
    {U : Pallas.RelaxedR1CSInstance} {W : RelaxedR1CSWitness VestaFp} (alpha : VestaFp)
    (hsat : Pallas.isSatRelaxed shape ck U W = true) (hck : shape.ipaKeySize ≤ ck.gens.size) :
    let kPow := shape.ipaKeySize
    let wPadK := MLE.padPow2Zero W.W kPow
    let ePadK := MLE.padPow2Zero W.E kPow
    SpartanCore.combineCommitments Pallas.IPA.ops U.commW U.commE alpha =
      Lurk.Pallas.commitBlindedAffine ck (vecAddScaled wPadK ePadK alpha) (W.rW + alpha * W.rE) :=
  generic_combineCommitments_vecAddScaled (C := instLawfulCommitmentCurvePallas) hPed alpha hsat hck

/-- Combining `U.commW` and `U.commE` by `alpha` on Vesta equals the padded Pedersen
commitment to `vecAddScaled wPadK ePadK alpha` with blinding `W.rW + alpha * W.rE`. -/
theorem Vesta.combineCommitments_vecAddScaled
    {shape : R1CSShape PallasFp} {ck : Lurk.Vesta.GeneratorParams}
    (hPed : Vesta.PedersenHomomorphic ck)
    {U : Vesta.RelaxedR1CSInstance} {W : RelaxedR1CSWitness PallasFp} (alpha : PallasFp)
    (hsat : Vesta.isSatRelaxed shape ck U W = true) (hck : shape.ipaKeySize ≤ ck.gens.size) :
    let kPow := shape.ipaKeySize
    let wPadK := MLE.padPow2Zero W.W kPow
    let ePadK := MLE.padPow2Zero W.E kPow
    SpartanCore.combineCommitments Vesta.IPA.ops U.commW U.commE alpha =
      Lurk.Vesta.commitBlindedAffine ck (vecAddScaled wPadK ePadK alpha) (W.rW + alpha * W.rE) :=
  generic_combineCommitments_vecAddScaled (C := instLawfulCommitmentCurveVesta) hPed alpha hsat hck

/-- A `RandomRelaxedSeed` is valid for `shape` iff it is either the empty-zero seed or matches
`shape`'s auxiliary/public vector lengths. -/
def RandomRelaxedSeed.ValidFor {F : Type} [PrimeField F]
    (rnd : RandomRelaxedSeed F) (shape : R1CSShape F) : Prop :=
  (rnd.W.isEmpty && rnd.x.isEmpty && rnd.u == 0 && rnd.rW == 0 && rnd.rE == 0 && rnd.rT == 0) = true ∨
    (rnd.W.size = shape.numAux ∧ rnd.x.size = shape.numPub)

/-- `CompressRandomness` is valid for `(shapePrim, shapeSec)` iff both seeds are valid for their
respective R1CS shapes. -/
def CompressRandomness.ValidFor (rand : CompressRandomness)
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) : Prop :=
  RandomRelaxedSeed.ValidFor rand.randPrim shapePrim ∧
    RandomRelaxedSeed.ValidFor rand.randSec shapeSec

/-- The deterministic zero randomness `CompressRandomness.zero` satisfies `ValidFor` for any shapes. -/
theorem CompressRandomness.ValidFor_zero
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) :
    CompressRandomness.ValidFor CompressRandomness.zero shapePrim shapeSec :=
  ⟨Or.inl (by decide), Or.inl (by decide)⟩

/-- `SeededRNG.nextArrayWith` always returns an array of size `n`. -/
theorem SeededRNG.nextArrayWith_size {F : Type}
    (modLimbs : Lurk.Limbs4) (ofCanonical : Lurk.Limbs4 → F) (fallback : F)
    (rng : SeededRNG) (n : Nat) :
    (SeededRNG.nextArrayWith modLimbs ofCanonical fallback rng n).1.size = n := by
  unfold SeededRNG.nextArrayWith
  simpa using sampleArrayFromBase_size modLimbs ofCanonical fallback
    (expandSeedBase seededRngExpandDomainTag rng.seed) rng.counter n

/-- `SeededRNG.nextVestaArray` always returns an array of size `n`. -/
theorem SeededRNG.nextVestaArray_size (rng : SeededRNG) (n : Nat) :
    (rng.nextVestaArray n).1.size = n :=
  SeededRNG.nextArrayWith_size Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero rng n

/-- `SeededRNG.nextPallasArray` always returns an array of size `n`. -/
theorem SeededRNG.nextPallasArray_size (rng : SeededRNG) (n : Nat) :
    (rng.nextPallasArray n).1.size = n :=
  SeededRNG.nextArrayWith_size Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero rng n

/-- `RandomRelaxedSeed.sampleVesta` produces a seed valid for `shape`. -/
theorem RandomRelaxedSeed.sampleVesta_validFor
    (rng : SeededRNG) (shape : R1CSShape VestaFp) :
    RandomRelaxedSeed.ValidFor
      (RandomRelaxedSeed.sampleVesta rng shape.numAux shape.numPub).1 shape := by
  refine Or.inr ⟨?_, ?_⟩
  · unfold RandomRelaxedSeed.sampleVesta
    simpa using SeededRNG.nextVestaArray_size rng shape.numAux
  · unfold RandomRelaxedSeed.sampleVesta; dsimp only
    simpa using SeededRNG.nextVestaArray_size (rng.nextVestaArray shape.numAux).2.nextVesta.2 shape.numPub

/-- `RandomRelaxedSeed.samplePallas` produces a seed valid for `shape`. -/
theorem RandomRelaxedSeed.samplePallas_validFor
    (rng : SeededRNG) (shape : R1CSShape PallasFp) :
    RandomRelaxedSeed.ValidFor
      (RandomRelaxedSeed.samplePallas rng shape.numAux shape.numPub).1 shape := by
  refine Or.inr ⟨?_, ?_⟩
  · unfold RandomRelaxedSeed.samplePallas
    simpa using SeededRNG.nextPallasArray_size rng shape.numAux
  · unfold RandomRelaxedSeed.samplePallas; dsimp only
    simpa using SeededRNG.nextPallasArray_size (rng.nextPallasArray shape.numAux).2.nextPallas.2 shape.numPub

/-- `CompressRandomness.sample` satisfies `ValidFor` for `(shapePrim, shapeSec)`. -/
theorem CompressRandomness.ValidFor_sample (rng : SeededRNG)
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) :
    CompressRandomness.ValidFor
      (CompressRandomness.sample rng shapePrim shapeSec).1 shapePrim shapeSec := by
  unfold CompressRandomness.sample CompressRandomness.ValidFor
  exact ⟨RandomRelaxedSeed.sampleVesta_validFor rng.nextPallas.2 shapePrim,
    RandomRelaxedSeed.samplePallas_validFor
      (RandomRelaxedSeed.sampleVesta rng.nextPallas.2 shapePrim.numAux shapePrim.numPub).2 shapeSec⟩

/-- An `IVCInvariant` guarantees that `CompressedSNARK.validateIVCHeader` succeeds with `Except.ok ()`. -/
theorem IVCInvariant.to_validateIVCHeader_ok {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH} {z0 : Vector VestaFp arity}
    {k : Nat} {snark : RecursiveSNARK arity}
    (hinv : IVCInvariant stepSpec pp z0 k snark) :
    CompressedSNARK.validateIVCHeader pp.digest snark.i snark.z0 snark.zi
      snark.rU1 snark.rU2 snark.l_u2 snark.ri1 snark.ri2 = .ok () := by
  rw [CompressedSNARK.validateIVCHeader_eq_ok_iff]
  refine ⟨by rw [hinv.step_eq]; exact hinv.step_pos, ?_, hinv.l_u2_x_size, hinv.rU1_x_size,
    hinv.rU2_x_size, ?_, ?_, hinv.rU1_commW_onCurve, hinv.rU1_commE_onCurve,
    hinv.rU2_commW_onCurve, hinv.rU2_commE_onCurve, hinv.l_u2_commW_onCurve, ?_, ?_⟩
  · rw [hinv.step_eq]; exact hinv.noWrap_k
  · exact lt_of_lt_of_le (lt_trans hinv.rU1_u_lt hinv.noWrap_k) (min_le_left _ _)
  · have hk_pos := hinv.step_pos
    have hrU2 := hinv.rU2_u_le
    have hnoWrap := hinv.noWrap_k
    have hmul : (k - 1) * 2 ^ nifsChallBits + 2 ^ nifsChallBits = k * 2 ^ nifsChallBits := by
      calc (k - 1) * 2 ^ nifsChallBits + 2 ^ nifsChallBits
          = (k - 1 + 1) * 2 ^ nifsChallBits := by rw [Nat.add_mul, Nat.one_mul]
        _ = k * 2 ^ nifsChallBits := by rw [Nat.sub_add_cancel hk_pos]
    omega
  · rw [hinv.step_eq, hinv.z0_eq, hinv.hash_primary, PallasFp.toNat_natCast]
    have hlt250 : (ivcHashPrimary pp.digest.primary k z0 snark.zi
        snark.rU2.toCycleInstance snark.ri1).toNat < 2 ^ novaHashBits :=
      (primaryIVCHashOut_props pp.digest.primary (VestaFp.ofNat k) z0 snark.zi
        snark.rU2.toCycleInstance snark.ri1).2.2
    have h250p : 2 ^ novaHashBits < Pasta.p := by unfold novaHashBits Pasta.p; decide
    exact Nat.mod_eq_of_lt (lt_trans hlt250 h250p)
  · rw [hinv.step_eq, hinv.hash_secondary]

/-- `SpartanCore.checkProveInputs` succeeds whenever all prover input dimensions and shape checks hold. -/
theorem SpartanCore.checkProveInputs_ok {Affine Jacobian Scalar CK Inst : Type}
    [Zero Scalar] (ops : SpartanOps Affine Jacobian Scalar CK Inst) (side : String)
    (shape : R1CSShape Scalar) (ck : CK) (U : Inst) (W : RelaxedR1CSWitness Scalar)
    (hwf : shape.isWellFormed = true) (hx : (ops.instX U).size = shape.numPub)
    (hck : shape.ipaKeySize ≤ ops.ckGensSize ck)
    (hW : W.W.size = shape.numAux) (hE : W.E.size = shape.numCons) :
    SpartanCore.checkProveInputs ops side shape ck U W = .ok () := by
  unfold SpartanCore.checkProveInputs
  simp [hwf, hx, hW, hE, Nat.not_lt.mpr hck]; rfl

/-- `SpartanCore.checkVerifyInputs` succeeds whenever all verifier input checks hold. -/
theorem SpartanCore.checkVerifyInputs_ok {Affine Jacobian Scalar CK Inst : Type}
    [Zero Scalar] (ops : SpartanOps Affine Jacobian Scalar CK Inst) (side : String)
    (shape : R1CSShape Scalar) (ck : CK) (U : Inst)
    (hwf : shape.isWellFormed = true) (hx : (ops.instX U).size = shape.numPub)
    (hck : shape.ipaKeySize ≤ ops.ckGensSize ck)
    (hcw : ops.ipaOps.affineIsOnCurve (ops.instCommW U) = true)
    (hce : ops.ipaOps.affineIsOnCurve (ops.instCommE U) = true) :
    SpartanCore.checkVerifyInputs ops side shape ck U = .ok () :=
  (SpartanCore.checkVerifyInputs_eq_ok_iff ops side shape ck U).mpr ⟨hwf, hx, hck, hcw, hce⟩

private theorem assembleSplitZ_size_cs {F : Type} [FieldModel F] (shape : R1CSShape F)
    (W : Array F) (u : F) (x : Array F)
    (hW : W.size = shape.numAux) (hX : x.size = shape.numPub) :
    (MLE.assembleSplitZ shape W u x).size = 2 ^ shape.numRoundsY := by
  unfold MLE.assembleSplitZ
  have hp := shape.paddedVarsHalf_eq_pow2
  have h2 := shape.two_paddedVarsHalf_eq_pow2
  simp only [Array.size_append, MLE.padPow2Zero_size, hW, hX, List.size_toArray,
    List.length_cons, List.length_nil, zero_add]
  omega

/-- Stage-1 Spartan outer sumcheck initial sum vanishes on padded matrices for any satisfying
witness. -/
theorem spartan_outerSum_eq_zero {F : Type} [FieldModel F] (shape : R1CSShape F)
    (W : RelaxedR1CSWitness F) (u : F) (x tau : Array F)
    (hsat : shape.SatRelaxedConstraints W.W W.E u x)
    (htau : tau.size = shape.numRoundsX) :
    let sX := shape.numRoundsX
    let mPow := shape.paddedCons
    let eqTau := EqPoly.evals tau
    let z := R1CSShape.assembleRelaxed W.W u x
    let abc := shape.mulVecABC z
    let az := MLE.padPow2Zero abc.1 mPow
    let bz := MLE.padPow2Zero abc.2.1 mPow
    let cz := MLE.padPow2Zero abc.2.2 mPow
    let ePadM := MLE.padPow2Zero W.E mPow
    ∑ i : Fin (2 ^ sX),
      eqTau[i.val]'(by rw [EqPoly.evals_size, htau]; exact i.isLt) *
        (az[i.val]'(by rw [MLE.padPow2Zero_size]; exact lt_of_lt_of_le i.isLt (le_trans (le_of_eq shape.paddedCons_eq_pow2.1.symm) (le_max_right _ _))) *
         bz[i.val]'(by rw [MLE.padPow2Zero_size]; exact lt_of_lt_of_le i.isLt (le_trans (le_of_eq shape.paddedCons_eq_pow2.1.symm) (le_max_right _ _))) -
         u * cz[i.val]'(by rw [MLE.padPow2Zero_size]; exact lt_of_lt_of_le i.isLt (le_trans (le_of_eq shape.paddedCons_eq_pow2.1.symm) (le_max_right _ _))) -
         ePadM[i.val]'(by rw [MLE.padPow2Zero_size]; exact lt_of_lt_of_le i.isLt (le_trans (le_of_eq shape.paddedCons_eq_pow2.1.symm) (le_max_right _ _)))) = 0 := by
  dsimp only
  have hcons := shape.paddedCons_eq_pow2
  have hz := MLE.satRelaxed_outerSum_eq_zero shape W.W W.E u x tau hsat htau
  dsimp only at hz
  rw [← hz]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val < shape.paddedCons := by rw [hcons.1]; exact i.isLt
  rw [MLE.padPow2Zero_getElem_eq_getD _ shape.paddedCons hi,
    MLE.padPow2Zero_getElem_eq_getD _ shape.paddedCons hi,
    MLE.padPow2Zero_getElem_eq_getD _ shape.paddedCons hi,
    MLE.padPow2Zero_getElem_eq_getD _ shape.paddedCons hi]
  rfl

/-- Stage-2 Spartan inner sumcheck initial sum equals `vA + rIn * vB + rIn * rIn * vC`. -/
theorem spartan_innerSum_eq {F : Type} [FieldModel F] (shape : R1CSShape F)
    (W : RelaxedR1CSWitness F) (u : F) (x rX : Array F) (rIn : F)
    (hsat : shape.SatRelaxedConstraints W.W W.E u x)
    (hrx : rX.size = shape.numRoundsX) :
    let mPow := shape.paddedCons
    let sY := shape.numRoundsY
    let z := R1CSShape.assembleRelaxed W.W u x
    let abc := shape.mulVecABC z
    let vA := MLE.eval (MLE.padPow2Zero abc.1 mPow) rX
    let vB := MLE.eval (MLE.padPow2Zero abc.2.1 mPow) rX
    let vC := MLE.eval (MLE.padPow2Zero abc.2.2 mPow) rX
    let mRx := MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn
    let zPad := MLE.assembleSplitZ shape W.W u x
    ∑ i : Fin (2 ^ sY),
      mRx[i.val]'(by rw [MLE.buildBoundMatrixRowComb_size, shape.two_paddedVarsHalf_eq_pow2]; exact i.isLt) *
        zPad[i.val]'(by rw [assembleSplitZ_size_cs shape W.W u x hsat.2.1 hsat.2.2.2.1]; exact i.isLt) =
      vA + rIn * vB + rIn * rIn * vC := by
  dsimp only
  rcases hsat with ⟨hwf, hW, _, hX, _⟩
  rcases (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf with ⟨_, _, _, _, hab, hac, _⟩
  have hm_sz : (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn).size = 2 ^ shape.numRoundsY := by
    rw [MLE.buildBoundMatrixRowComb_size, shape.two_paddedVarsHalf_eq_pow2]
  have hz_sz : (MLE.assembleSplitZ shape W.W u x).size = 2 ^ shape.numRoundsY :=
    assembleSplitZ_size_cs shape W.W u x hW hX
  rw [← MLE.innerProd_eq_sum_of_size hm_sz hz_sz,
    MLE.sparseMat_sum_eq shape W.W u x rX rIn hwf hW hX hrx]
  have hcons := shape.paddedCons_eq_pow2
  have ha_le : (R1CSShape.mulVec shape.r1cs.a (R1CSShape.assembleRelaxed W.W u x)).size ≤ shape.paddedCons := by
    rw [R1CSShape.mulVec_size]; exact hcons.2.1
  have hb_le : (R1CSShape.mulVec shape.r1cs.b (R1CSShape.assembleRelaxed W.W u x)).size ≤ shape.paddedCons := by
    rw [R1CSShape.mulVec_size, ← hab]; exact hcons.2.1
  have hc_le : (R1CSShape.mulVec shape.r1cs.c (R1CSShape.assembleRelaxed W.W u x)).size ≤ shape.paddedCons := by
    rw [R1CSShape.mulVec_size, ← hac]; exact hcons.2.1
  have hm2 : shape.paddedCons ≤ 2 ^ rX.size := by rw [hrx, hcons.1]
  dsimp only [R1CSShape.mulVecABC]
  rw [MLE.eval_padPow2Zero_self _ rX shape.paddedCons ha_le hm2,
    MLE.eval_padPow2Zero_self _ rX shape.paddedCons hb_le hm2,
    MLE.eval_padPow2Zero_self _ rX shape.paddedCons hc_le hm2, pow_two]

/-- Stage-2 Spartan inner sumcheck final evaluation equality matching `verifyInnerStage`. -/
theorem spartan_innerFinal_eq {F : Type} [FieldModel F] (shape : R1CSShape F)
    (W : RelaxedR1CSWitness F) (u : F) (x rX rY : Array F) (rIn : F)
    (hsat : shape.SatRelaxedConstraints W.W W.E u x)
    (hrx : rX.size = shape.numRoundsX) (hry : rY.size = shape.numRoundsY) :
    let r0 := rY[0]'(by rw [hry]; exact shape.numRoundsY_pos)
    let r'Y := rY.extract 1
    let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
    let abc := MLE.evalSparseABC shape rX rY
    let vUX := MLE.evalUX u x r'Y
    MLE.eval (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn) rY *
        MLE.eval (MLE.assembleSplitZ shape W.W u x) rY =
      (abc.1 + rIn * abc.2.1 + rIn * rIn * abc.2.2) * ((1 - r0) * vW + r0 * vUX) := by
  dsimp only
  rcases hsat with ⟨hwf, hW, _, hX, _⟩
  have hvars := shape.paddedVarsHalf_eq_pow2
  have hWle : W.W.size ≤ shape.paddedVarsHalf := hW ▸ hvars.2.1
  have hUXle : 1 + x.size ≤ shape.paddedVarsHalf := hX ▸ hvars.2.2.1
  have hr'Y_sz : (rY.extract 1 rY.size).size = shape.numRoundsW := by
    simp [hry, R1CSShape.numRoundsY]
  have hvW : MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) (rY.extract 1 rY.size) =
      MLE.eval W.W (rY.extract 1 rY.size) :=
    MLE.eval_padPow2Zero_self W.W (rY.extract 1 rY.size) shape.paddedVarsHalf hWle (by rw [hr'Y_sz, hvars.1])
  have hid := MLE.eval_sparseABC_mul_splitZ shape W.W u x rX rY rIn hwf hWle hUXle hrx hry
  dsimp only at hid
  rw [hvW, ← pow_two]; exact hid.symm

/-- Stage-3 Spartan batch sumcheck initial sum equals `vW + beta * vE`. -/
theorem spartan_batchSum_eq {F : Type} [FieldModel F] (shape : R1CSShape F)
    (W : RelaxedR1CSWitness F) (u : F) (x rX r'Y : Array F) (beta : F)
    (hsat : shape.SatRelaxedConstraints W.W W.E u x)
    (hrx : rX.size = shape.numRoundsX) (hr'y : r'Y.size = shape.numRoundsW) :
    let k := shape.numRoundsK
    let kPow := shape.ipaKeySize
    let nW := shape.paddedVarsHalf
    let mPow := shape.paddedCons
    let vW := MLE.eval (MLE.padPow2Zero W.W nW) r'Y
    let vE := MLE.eval (MLE.padPow2Zero W.E mPow) rX
    let wPadK := MLE.padPow2Zero W.W kPow
    let ePadK := MLE.padPow2Zero W.E kPow
    let bW := EqPoly.evals (MLE.liftPointMSB k r'Y)
    let bE := EqPoly.evals (MLE.liftPointMSB k rX)
    ∑ i : Fin (2 ^ k),
      (wPadK[i.val]'(by rw [MLE.padPow2Zero_size]; exact lt_of_lt_of_le i.isLt (le_trans (le_of_eq shape.ipaKeySize_eq_pow2.1.symm) (le_max_right _ _))) *
         bW[i.val]'(by rw [EqPoly.evals_size, MLE.liftPointMSB_size k r'Y (hr'y ▸ shape.ipaKeySize_eq_pow2.2.2.2.2.2.1)]; exact i.isLt) +
       beta *
         (ePadK[i.val]'(by rw [MLE.padPow2Zero_size]; exact lt_of_lt_of_le i.isLt (le_trans (le_of_eq shape.ipaKeySize_eq_pow2.1.symm) (le_max_right _ _))) *
          bE[i.val]'(by rw [EqPoly.evals_size, MLE.liftPointMSB_size k rX (hrx ▸ shape.ipaKeySize_eq_pow2.2.2.2.2.1)]; exact i.isLt))) =
      vW + beta * vE := by
  dsimp only
  rcases hsat with ⟨_, hW, hE, _, _⟩
  have hk := shape.ipaKeySize_eq_pow2
  have hcons := shape.paddedCons_eq_pow2
  have hvars := shape.paddedVarsHalf_eq_pow2
  have hWle : W.W.size ≤ shape.paddedVarsHalf := hW ▸ hvars.2.1
  have hEle : W.E.size ≤ shape.paddedCons := hE ▸ hcons.2.1
  have hw_sz : (MLE.padPow2Zero W.W shape.ipaKeySize).size = 2 ^ shape.numRoundsK := by
    rw [MLE.padPow2Zero_size, ← hk.1, max_eq_right (le_trans hWle hk.2.2.1)]
  have he_sz : (MLE.padPow2Zero W.E shape.ipaKeySize).size = 2 ^ shape.numRoundsK := by
    rw [MLE.padPow2Zero_size, ← hk.1, max_eq_right (le_trans hEle hk.2.1)]
  have hbw_sz : (EqPoly.evals (MLE.liftPointMSB shape.numRoundsK r'Y)).size = 2 ^ shape.numRoundsK := by
    rw [EqPoly.evals_size, MLE.liftPointMSB_size _ _ (hr'y ▸ hk.2.2.2.2.2.1)]
  have hbe_sz : (EqPoly.evals (MLE.liftPointMSB shape.numRoundsK rX)).size = 2 ^ shape.numRoundsK := by
    rw [EqPoly.evals_size, MLE.liftPointMSB_size _ _ (hrx ▸ hk.2.2.2.2.1)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    ← MLE.innerProd_eq_sum_of_size hw_sz hbw_sz, ← MLE.innerProd_eq_sum_of_size he_sz hbe_sz]
  have hbw_le : (MLE.padPow2Zero W.W shape.ipaKeySize).size ≤
      2 ^ (MLE.liftPointMSB shape.numRoundsK r'Y).size := by
    rw [hw_sz, MLE.liftPointMSB_size _ _ (hr'y ▸ hk.2.2.2.2.2.1)]
  have hbe_le : (MLE.padPow2Zero W.E shape.ipaKeySize).size ≤
      2 ^ (MLE.liftPointMSB shape.numRoundsK rX).size := by
    rw [he_sz, MLE.liftPointMSB_size _ _ (hrx ▸ hk.2.2.2.2.1)]
  rw [← MLE.eval_eq_dot_evals _ _ hbw_le, ← MLE.eval_eq_dot_evals _ _ hbe_le,
    MLE.eval_padPow2Zero W.W r'Y shape.numRoundsK shape.ipaKeySize
      (by rw [hr'y, ← hvars.1]; exact hWle) (hr'y ▸ hk.2.2.2.2.2.1) (hk.1 ▸ le_refl _),
    MLE.eval_padPow2Zero W.E rX shape.numRoundsK shape.ipaKeySize
      (by rw [hrx, ← hcons.1]; exact hEle) (hrx ▸ hk.2.2.2.2.1) (hk.1 ▸ le_refl _),
    MLE.eval_padPow2Zero_self W.W r'Y shape.paddedVarsHalf hWle (by rw [hr'y, hvars.1]),
    MLE.eval_padPow2Zero_self W.E rX shape.paddedCons hEle (by rw [hrx, hcons.1])]

/-- Stage-3 Spartan batch sumcheck final check identity matching `verifyBatchStage`. -/
theorem spartan_batchFinal_eq {F : Type} [FieldModel F] (shape : R1CSShape F)
    (rX r'Y rU : Array F) (beta wU eU : F)
    (hrx : rX.size = shape.numRoundsX) (hr'y : r'Y.size = shape.numRoundsW)
    (hru : rU.size = shape.numRoundsK) :
    let k := shape.numRoundsK
    let rHatW := MLE.liftPointMSB k r'Y
    let rHatE := MLE.liftPointMSB k rX
    wU * MLE.eval (EqPoly.evals rHatW) rU + beta * eU * MLE.eval (EqPoly.evals rHatE) rU =
      wU * EqPoly.eval rHatW rU + beta * eU * EqPoly.eval rHatE rU := by
  dsimp only
  have hk := shape.ipaKeySize_eq_pow2
  rw [MLE.eval_eqPoly_evals _ _ (by rw [MLE.liftPointMSB_size _ _ (hr'y ▸ hk.2.2.2.2.2.1), hru]),
    MLE.eval_eqPoly_evals _ _ (by rw [MLE.liftPointMSB_size _ _ (hrx ▸ hk.2.2.2.2.1), hru])]

/-- Stage-2 inner product form matching `Sumcheck.proveProductDeg2_complete`. -/
theorem spartan_innerProd_eq {F : Type} [FieldModel F] (shape : R1CSShape F)
    (W : RelaxedR1CSWitness F) (u : F) (x rX : Array F) (rIn : F)
    (hsat : shape.SatRelaxedConstraints W.W W.E u x)
    (hrx : rX.size = shape.numRoundsX) :
    let mPow := shape.paddedCons
    let z := R1CSShape.assembleRelaxed W.W u x
    let abc := shape.mulVecABC z
    let vA := MLE.eval (MLE.padPow2Zero abc.1 mPow) rX
    let vB := MLE.eval (MLE.padPow2Zero abc.2.1 mPow) rX
    let vC := MLE.eval (MLE.padPow2Zero abc.2.2 mPow) rX
    MLE.innerProd (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn)
        (MLE.assembleSplitZ shape W.W u x) =
      vA + rIn * vB + rIn * rIn * vC := by
  dsimp only
  have hm_sz : (MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn).size = 2 ^ shape.numRoundsY := by
    rw [MLE.buildBoundMatrixRowComb_size, shape.two_paddedVarsHalf_eq_pow2]
  have hz_sz : (MLE.assembleSplitZ shape W.W u x).size = 2 ^ shape.numRoundsY :=
    assembleSplitZ_size_cs shape W.W u x hsat.2.1 hsat.2.2.2.1
  rw [MLE.innerProd_eq_sum_of_size hm_sz hz_sz]
  exact spartan_innerSum_eq shape W u x rX rIn hsat hrx

/-- Stage-3 inner product form matching `Sumcheck.proveBatchDeg2_complete`. -/
theorem spartan_batchInnerProd_eq {F : Type} [FieldModel F] (shape : R1CSShape F)
    (W : RelaxedR1CSWitness F) (u : F) (x rX r'Y : Array F) (beta : F)
    (hsat : shape.SatRelaxedConstraints W.W W.E u x)
    (hrx : rX.size = shape.numRoundsX) (hr'y : r'Y.size = shape.numRoundsW) :
    let k := shape.numRoundsK
    let kPow := shape.ipaKeySize
    let nW := shape.paddedVarsHalf
    let mPow := shape.paddedCons
    let vW := MLE.eval (MLE.padPow2Zero W.W nW) r'Y
    let vE := MLE.eval (MLE.padPow2Zero W.E mPow) rX
    let wPadK := MLE.padPow2Zero W.W kPow
    let ePadK := MLE.padPow2Zero W.E kPow
    let bW := EqPoly.evals (MLE.liftPointMSB k r'Y)
    let bE := EqPoly.evals (MLE.liftPointMSB k rX)
    MLE.innerProd wPadK bW + beta * MLE.innerProd ePadK bE = vW + beta * vE := by
  dsimp only
  rcases hsat with ⟨_, hW, hE, _, _⟩
  have hk := shape.ipaKeySize_eq_pow2
  have hcons := shape.paddedCons_eq_pow2
  have hvars := shape.paddedVarsHalf_eq_pow2
  have hWle : W.W.size ≤ shape.paddedVarsHalf := hW ▸ hvars.2.1
  have hEle : W.E.size ≤ shape.paddedCons := hE ▸ hcons.2.1
  have hw_sz : (MLE.padPow2Zero W.W shape.ipaKeySize).size = 2 ^ shape.numRoundsK := by
    rw [MLE.padPow2Zero_size, ← hk.1, max_eq_right (le_trans hWle hk.2.2.1)]
  have he_sz : (MLE.padPow2Zero W.E shape.ipaKeySize).size = 2 ^ shape.numRoundsK := by
    rw [MLE.padPow2Zero_size, ← hk.1, max_eq_right (le_trans hEle hk.2.1)]
  have hbw_le : (MLE.padPow2Zero W.W shape.ipaKeySize).size ≤
      2 ^ (MLE.liftPointMSB shape.numRoundsK r'Y).size := by
    rw [hw_sz, MLE.liftPointMSB_size _ _ (hr'y ▸ hk.2.2.2.2.2.1)]
  have hbe_le : (MLE.padPow2Zero W.E shape.ipaKeySize).size ≤
      2 ^ (MLE.liftPointMSB shape.numRoundsK rX).size := by
    rw [he_sz, MLE.liftPointMSB_size _ _ (hrx ▸ hk.2.2.2.2.1)]
  rw [← MLE.eval_eq_dot_evals _ _ hbw_le, ← MLE.eval_eq_dot_evals _ _ hbe_le,
    MLE.eval_padPow2Zero W.W r'Y shape.numRoundsK shape.ipaKeySize
      (by rw [hr'y, ← hvars.1]; exact hWle) (hr'y ▸ hk.2.2.2.2.2.1) (hk.1 ▸ le_refl _),
    MLE.eval_padPow2Zero W.E rX shape.numRoundsK shape.ipaKeySize
      (by rw [hrx, ← hcons.1]; exact hEle) (hrx ▸ hk.2.2.2.2.1) (hk.1 ▸ le_refl _),
    MLE.eval_padPow2Zero_self W.W r'Y shape.paddedVarsHalf hWle (by rw [hr'y, hvars.1]),
    MLE.eval_padPow2Zero_self W.E rX shape.paddedCons hEle (by rw [hrx, hcons.1])]

/-- Generic completeness reduction for Spartan stages 1–3 (`outer`, `inner`, `batch`) over any
`LawfulTranscriptField`, referencing `SpartanCore.initTranscript`. -/
theorem spartan_stages123_complete
    {Affine Jacobian Scalar CK Inst : Type}
    [FieldModel Scalar] [TranscriptField Scalar] [LawfulTranscriptField Scalar]
    (ops : SpartanOps Affine Jacobian Scalar CK Inst) (side : String)
    (shape : R1CSShape Scalar) (ck : CK) (tr : ByteTranscript)
    (U : Inst) (W : RelaxedR1CSWitness Scalar)
    (hsat : shape.SatRelaxedConstraints W.W W.E (ops.instU U) (ops.instX U))
    (hck : shape.ipaKeySize ≤ ops.ckGensSize ck)
    (hcw : ops.ipaOps.affineIsOnCurve (ops.instCommW U) = true)
    (hce : ops.ipaOps.affineIsOnCurve (ops.instCommE U) = true)
    (hSqSz : ∀ tr' label n, (ops.squeezeArray tr' label n).1.size = n) :
    ∃ (outerProof : SumcheckProofDeg3 Scalar) (vA vB vC vE : Scalar)
      (innerProof : SumcheckProofDeg2 Scalar) (vW : Scalar)
      (batchProof : SumcheckProofDeg2 Scalar) (wU eU : Scalar)
      (rU : Array Scalar) (tr7 : ByteTranscript) (alpha : Scalar),
      rU.size = shape.numRoundsK ∧
      wU = MLE.eval (MLE.padPow2Zero W.W shape.ipaKeySize) rU ∧
      eU = MLE.eval (MLE.padPow2Zero W.E shape.ipaKeySize) rU ∧
      (∀ ipaRand : IPARandomness Scalar,
        SpartanCore.proveWith ops side shape ck tr U W ipaRand =
          let c := SpartanCore.combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U) alpha
          let vU := wU + alpha * eU
          let aVec := vecAddScaled (MLE.padPow2Zero W.W shape.ipaKeySize)
            (MLE.padPow2Zero W.E shape.ipaKeySize) alpha
          let rA := W.rW + alpha * W.rE
          (do
            let (ipaProof, tr8) ← ops.ipaProve ck tr7 c rU vU aVec rA ipaRand
            pure (RelaxedR1CSSNARK.mk outerProof vA vB vC vE innerProof vW batchProof wU eU ipaProof, tr8))) ∧
      (∀ ipaProof : IPAProof Affine Scalar,
        SpartanCore.verifyWith ops side shape ck tr U
            (RelaxedR1CSSNARK.mk outerProof vA vB vC vE innerProof vW batchProof wU eU ipaProof) =
          let c := SpartanCore.combineCommitments ops.ipaOps (ops.instCommW U) (ops.instCommE U) alpha
          let vU := wU + alpha * eU
          ops.ipaVerify ck tr7 c rU vU ipaProof) := by
  rcases hsat with ⟨hwf, hW, hE, hX, hrows⟩
  have hsat' : shape.SatRelaxedConstraints W.W W.E (ops.instU U) (ops.instX U) :=
    ⟨hwf, hW, hE, hX, hrows⟩
  rcases (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf with ⟨_, _, _, _, hab, hac, _⟩
  have hk := shape.ipaKeySize_eq_pow2
  have hcons := shape.paddedCons_eq_pow2
  have hvars := shape.paddedVarsHalf_eq_pow2
  have hWle : W.W.size ≤ shape.paddedVarsHalf := hW ▸ hvars.2.1
  have hEle : W.E.size ≤ shape.paddedCons := hE ▸ hcons.2.1
  -- Bind O(1) shape dimensions and public instance U before squeezing tau
  let tr0 := SpartanCore.initTranscript ops shape tr U
  -- Stage 1: outer sumcheck
  let pTau := ops.squeezeArray tr0 "outer_tau" shape.numRoundsX
  let tau := pTau.1
  let tr1 := pTau.2
  have htau : tau.size = shape.numRoundsX := hSqSz tr0 "outer_tau" shape.numRoundsX
  let eqTau := EqPoly.evals tau
  let z := R1CSShape.assembleRelaxed W.W (ops.instU U) (ops.instX U)
  let abc := shape.mulVecABC z
  let az := MLE.padPow2Zero abc.1 shape.paddedCons
  let bz := MLE.padPow2Zero abc.2.1 shape.paddedCons
  let cz := MLE.padPow2Zero abc.2.2 shape.paddedCons
  let ePadM := MLE.padPow2Zero W.E shape.paddedCons
  have hq : eqTau.size = 2 ^ shape.numRoundsX := by rw [EqPoly.evals_size, htau]
  have ha_le : abc.1.size ≤ shape.paddedCons := by
    dsimp only [abc, R1CSShape.mulVecABC]; rw [R1CSShape.mulVec_size]; exact hcons.2.1
  have hb_le : abc.2.1.size ≤ shape.paddedCons := by
    dsimp only [abc, R1CSShape.mulVecABC]; rw [R1CSShape.mulVec_size, ← hab]; exact hcons.2.1
  have hc_le : abc.2.2.size ≤ shape.paddedCons := by
    dsimp only [abc, R1CSShape.mulVecABC]; rw [R1CSShape.mulVec_size, ← hac]; exact hcons.2.1
  have haz : az.size = 2 ^ shape.numRoundsX := by rw [MLE.padPow2Zero_size, max_eq_right ha_le, hcons.1]
  have hbz : bz.size = 2 ^ shape.numRoundsX := by rw [MLE.padPow2Zero_size, max_eq_right hb_le, hcons.1]
  have hcz : cz.size = 2 ^ shape.numRoundsX := by rw [MLE.padPow2Zero_size, max_eq_right hc_le, hcons.1]
  have heM : ePadM.size = 2 ^ shape.numRoundsX := by rw [MLE.padPow2Zero_size, max_eq_right hEle, hcons.1]
  obtain ⟨outerProof, rX, vA, vB, vC, vE, tr2, hOutProve, _, hrX, hvA, hvB, hvC, hvE, hOutVer⟩ :=
    Sumcheck.proveOuterDeg3_complete tr1 "outer" shape.numRoundsX
      eqTau az bz cz ePadM (ops.instU U) hq haz hbz hcz heM
  have hOutSum0 := spartan_outerSum_eq_zero shape W (ops.instU U) (ops.instX U) tau hsat' htau
  have hOutVer0 : Sumcheck.verifyDeg3 tr1 "outer" shape.numRoundsX 0 outerProof =
      .ok (rX, EqPoly.eval tau rX * (vA * vB - ops.instU U * vC - vE), tr2) := by
    have hsum_eq :
        (∑ i : Fin (2 ^ shape.numRoundsX),
          eqTau[i.val]'(by omega) *
            (az[i.val]'(by omega) * bz[i.val]'(by omega) -
              ops.instU U * cz[i.val]'(by omega) - ePadM[i.val]'(by omega))) = 0 := by
      convert hOutSum0 using 1
    rw [← hsum_eq, ← MLE.eval_eqPoly_evals tau rX (by rw [htau, hrX])]
    exact hOutVer
  -- Stage 2: inner sumcheck
  let tr2' := TranscriptField.absorbArray tr2 "outer_evals" #[vA, vB, vC, vE]
  let pIn := TranscriptField.squeeze (F := Scalar) tr2' "inner_r"
  let rIn := pIn.1
  let tr3 := pIn.2
  let mRx := MLE.buildBoundMatrixRowComb shape (EqPoly.evals rX) rIn
  let zPad := MLE.assembleSplitZ shape W.W (ops.instU U) (ops.instX U)
  have hmRx : mRx.size = 2 ^ shape.numRoundsY := by
    rw [MLE.buildBoundMatrixRowComb_size, shape.two_paddedVarsHalf_eq_pow2]
  have hzPad : zPad.size = 2 ^ shape.numRoundsY :=
    assembleSplitZ_size_cs shape W.W (ops.instU U) (ops.instX U) hW hX
  obtain ⟨innerProof, rY, aFinal, bFinal, tr4, hInProve, _, hrY, haFin, hbFin, hInVer⟩ :=
    Sumcheck.proveProductDeg2_complete tr3 "inner" shape.numRoundsY mRx zPad hmRx hzPad
  have hInSum : MLE.innerProd mRx zPad = vA + rIn * vB + rIn * rIn * vC := by
    rw [hvA, hvB, hvC]
    exact spartan_innerProd_eq shape W (ops.instU U) (ops.instX U) rX rIn hsat' hrX
  have hrY_pos : 0 < rY.size := by rw [hrY]; exact shape.numRoundsY_pos
  let r'Y := rY.extract 1
  have hr'Y : r'Y.size = shape.numRoundsW := by simp [r'Y, hrY, R1CSShape.numRoundsY]
  let vW := MLE.eval (MLE.padPow2Zero W.W shape.paddedVarsHalf) r'Y
  have hInFinal := spartan_innerFinal_eq shape W (ops.instU U) (ops.instX U) rX rY rIn hsat' hrX hrY
  -- Stage 3: batch sumcheck
  let tr4' := TranscriptField.absorb tr4 "inner_vW" vW
  let rHatW := MLE.liftPointMSB shape.numRoundsK r'Y
  let rHatE := MLE.liftPointMSB shape.numRoundsK rX
  let pBat := TranscriptField.squeeze (F := Scalar) tr4' "batch_beta"
  let beta := pBat.1
  let tr5 := pBat.2
  let wPadK := MLE.padPow2Zero W.W shape.ipaKeySize
  let ePadK := MLE.padPow2Zero W.E shape.ipaKeySize
  let bW := EqPoly.evals rHatW
  let bE := EqPoly.evals rHatE
  have hwK : wPadK.size = 2 ^ shape.numRoundsK := by
    rw [MLE.padPow2Zero_size, max_eq_right (le_trans hWle hk.2.2.1), hk.1]
  have heK : ePadK.size = 2 ^ shape.numRoundsK := by
    rw [MLE.padPow2Zero_size, max_eq_right (le_trans hEle hk.2.1), hk.1]
  have hbW : bW.size = 2 ^ shape.numRoundsK := by
    rw [EqPoly.evals_size, MLE.liftPointMSB_size _ _ (hr'Y ▸ hk.2.2.2.2.2.1)]
  have hbE : bE.size = 2 ^ shape.numRoundsK := by
    rw [EqPoly.evals_size, MLE.liftPointMSB_size _ _ (hrX ▸ hk.2.2.2.2.1)]
  obtain ⟨batchProof, rU, wU, eU, tr6, hBatProve, _, hrU, hwU, heU, hBatVer⟩ :=
    Sumcheck.proveBatchDeg2_complete tr5 "batch" shape.numRoundsK
      wPadK ePadK bW bE beta hwK heK hbW hbE
  have hBatSum : MLE.innerProd wPadK bW + beta * MLE.innerProd ePadK bE = vW + beta * vE := by
    rw [hvE]
    exact spartan_batchInnerProd_eq shape W (ops.instU U) (ops.instX U) rX r'Y beta hsat' hrX hr'Y
  have hBatFinal := spartan_batchFinal_eq shape rX r'Y rU beta wU eU hrX hr'Y hrU
  let tr6' := TranscriptField.absorbArray tr6 "batch_evals" #[wU, eU]
  let pAlpha := TranscriptField.squeeze (F := Scalar) tr6' "ipa_alpha"
  let alpha := pAlpha.1
  let tr7 := pAlpha.2
  refine ⟨outerProof, vA, vB, vC, vE, innerProof, vW, batchProof, wU, eU, rU, tr7, alpha,
    hrU, hwU, heU, ?_, ?_⟩
  · intro ipaRand
    unfold SpartanCore.proveWith
    rw [SpartanCore.checkProveInputs_ok ops side shape ck U W hwf hX hck hW hE]
    dsimp only [bind, Except.bind, pure, Except.pure]
    rw [show Sumcheck.proveOuterDeg3 (ops.squeezeArray tr0 "outer_tau" shape.numRoundsX).2 "outer"
        shape.numRoundsX eqTau az bz cz ePadM (ops.instU U) =
      .ok (outerProof, rX, vA, vB, vC, vE, tr2) from hOutProve]
    dsimp only
    erw [hInProve]; dsimp only; erw [hBatProve]
  · intro ipaProof
    let prf : RelaxedR1CSSNARK Affine Scalar :=
      RelaxedR1CSSNARK.mk outerProof vA vB vC vE innerProof vW batchProof wU eU ipaProof
    unfold SpartanCore.verifyWith
    rw [SpartanCore.checkVerifyInputs_ok ops side shape ck U hwf hX hck hcw hce]
    dsimp only [bind, Except.bind]
    have hStage1 : SpartanCore.verifyOuterStage ops side shape tr0 (ops.instU U) prf = .ok (rX, tr2') := by
      unfold SpartanCore.verifyOuterStage; dsimp only
      erw [hOutVer0]; dsimp only [bind, Except.bind]
      have hcmp :
          (EqPoly.eval tau rX * (vA * vB - ops.instU U * vC - vE) !=
            EqPoly.eval (ops.squeezeArray tr0 "outer_tau" shape.numRoundsX).1 rX *
              (prf.vA * prf.vB - ops.instU U * prf.vC - prf.vE)) = false := by
        change (EqPoly.eval tau rX * (vA * vB - ops.instU U * vC - vE) !=
          EqPoly.eval tau rX * (vA * vB - ops.instU U * vC - vE)) = false
        exact bne_self_eq_false _
      erw [hcmp]; simp [tr2']; rfl
    have hStage2 : SpartanCore.verifyInnerStage side shape tr2' (ops.instU U) (ops.instX U) rX prf =
        .ok (r'Y, tr4') := by
      unfold SpartanCore.verifyInnerStage; dsimp only
      rw [show TranscriptField.squeeze (F := Scalar) tr2' "inner_r" = (rIn, tr3) from Prod.eta _]
      dsimp only [bind, Except.bind]
      dsimp only at hInFinal
      rw [← hInSum, hInVer]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hrY_pos)]
      have heq : aFinal * bFinal =
          let abc := MLE.evalSparseABC shape rX rY
          let vUX := MLE.evalUX (ops.instU U) (ops.instX U) r'Y
          (abc.1 + rIn * abc.2.1 + rIn * rIn * abc.2.2) * ((1 - rY[0]) * vW + rY[0] * vUX) := by
        rw [haFin, hbFin]; simpa only [mRx, zPad, r'Y, vW, Nat.cast_one] using hInFinal
      simp [prf, heq, tr4', r'Y]; rfl
    have hStage3 : SpartanCore.verifyBatchStage side shape tr4' rX r'Y prf = .ok (rU, tr6') := by
      unfold SpartanCore.verifyBatchStage; dsimp only
      rw [show TranscriptField.squeeze (F := Scalar) tr4' "batch_beta" = (beta, tr5) from Prod.eta _]
      dsimp only [bind, Except.bind]
      dsimp only at hBatFinal
      rw [← hBatSum, hBatVer]; dsimp only
      simp [prf, bW, bE, rHatW, rHatE, hBatFinal, tr6']; rfl
    rw [hStage1]; dsimp only [bind, Except.bind]
    rw [hStage2]; dsimp only [bind, Except.bind]
    rw [hStage3]; dsimp only [bind, Except.bind, SpartanCore.verifyIPAStage]

/-- Completeness of `Pallas.sampleRandomSatisfyingRelaxed` for any seed satisfying `ValidFor`. -/
theorem Pallas.sampleRandomSatisfyingRelaxed_of_validFor {ck : Lurk.Pallas.GeneratorParams}
    (hPed : Pallas.PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size)
    (rnd : RandomRelaxedSeed VestaFp) (hvalid : RandomRelaxedSeed.ValidFor rnd shape) :
    ∃ (uRand : Pallas.RelaxedR1CSInstance) (wRand : RelaxedR1CSWitness VestaFp),
      Pallas.sampleRandomSatisfyingRelaxed shape ck rnd = .ok (uRand, wRand) ∧
      Pallas.isSatRelaxed shape ck uRand wRand = true := by
  rcases hvalid with hempty | ⟨hW, hX⟩
  · have hsat0 := Pallas.sampleRandomSatisfyingRelaxed_zero_complete hPed shape hwf hck
    refine ⟨Pallas.RelaxedR1CSInstance.default shape.numPub,
      RelaxedR1CSWitness.default shape, ?_, hsat0.2⟩
    have hempty' : rnd.W.isEmpty = true ∧ rnd.x.isEmpty = true ∧
        rnd.u = 0 ∧ rnd.rW = 0 ∧ rnd.rE = 0 ∧ rnd.rT = 0 := by
      simpa [Bool.and_eq_true, beq_iff_eq, and_assoc] using hempty
    rw [Pallas.sampleRandomSatisfyingRelaxed_eq_ok_iff]
    exact ⟨hwf, hck, Or.inl hempty', by simp [hempty]⟩
  · exact Pallas.sampleRandomSatisfyingRelaxed_complete hPed shape hwf hck rnd hW hX

/-- Completeness of `Vesta.sampleRandomSatisfyingRelaxed` for any seed satisfying `ValidFor`. -/
theorem Vesta.sampleRandomSatisfyingRelaxed_of_validFor {ck : Lurk.Vesta.GeneratorParams}
    (hPed : Vesta.PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size)
    (rnd : RandomRelaxedSeed PallasFp) (hvalid : RandomRelaxedSeed.ValidFor rnd shape) :
    ∃ (uRand : Vesta.RelaxedR1CSInstance) (wRand : RelaxedR1CSWitness PallasFp),
      Vesta.sampleRandomSatisfyingRelaxed shape ck rnd = .ok (uRand, wRand) ∧
      Vesta.isSatRelaxed shape ck uRand wRand = true := by
  rcases hvalid with hempty | ⟨hW, hX⟩
  · have hsat0 := Vesta.sampleRandomSatisfyingRelaxed_zero_complete hPed shape hwf hck
    refine ⟨Vesta.RelaxedR1CSInstance.default shape.numPub,
      RelaxedR1CSWitness.default shape, ?_, hsat0.2⟩
    have hempty' : rnd.W.isEmpty = true ∧ rnd.x.isEmpty = true ∧
        rnd.u = 0 ∧ rnd.rW = 0 ∧ rnd.rE = 0 ∧ rnd.rT = 0 := by
      simpa [Bool.and_eq_true, beq_iff_eq, and_assoc] using hempty
    rw [Vesta.sampleRandomSatisfyingRelaxed_eq_ok_iff]
    exact ⟨hwf, hck, Or.inl hempty', by simp [hempty]⟩
  · exact Vesta.sampleRandomSatisfyingRelaxed_complete hPed shape hwf hck rnd hW hX

private theorem ivcInvariant_rU2_noWrap {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH} {z0 : Vector VestaFp arity}
    {k : Nat} {snark : RecursiveSNARK arity}
    (hinv : IVCInvariant stepSpec pp z0 k snark) :
    snark.rU2.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
  have hk_pos := hinv.step_pos
  have hrU2 := hinv.rU2_u_le
  have hnoWrap := hinv.noWrap_k
  have hmul : (k - 1) * 2 ^ nifsChallBits + 2 ^ nifsChallBits = k * 2 ^ nifsChallBits := by
    calc (k - 1) * 2 ^ nifsChallBits + 2 ^ nifsChallBits
        = (k - 1 + 1) * 2 ^ nifsChallBits := by rw [Nat.add_mul, Nat.one_mul]
      _ = k * 2 ^ nifsChallBits := by rw [Nat.sub_add_cancel hk_pos]
  omega

end CompletenessHelpers

/-! ## Section 4: Generic & Specialized Completeness of `RelaxedR1CSSNARK` and `CompressedSNARK` -/

section Completeness

/-- Generic completeness of `SpartanCore.proveWith` and `SpartanCore.verifyWith` over any
`LawfulCommitmentCurve`, instantiated once for Pallas and once for Vesta. -/
private theorem generic_spartan_prove_complete
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [LawfulTranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (hSqSz : ∀ tr' label n, (C.spartanOps.squeezeArray tr' label n).1.size = n)
    (hIpaComplete : ∀ (tr : ByteTranscript) (comm : Comm) (rPoint : Array F)
        (vEval : F) (a : Array F) (rA : F) (ipaRand : IPARandomness F),
        1 ≤ rPoint.size → rPoint.size ≤ 62 → a.size = 2 ^ rPoint.size →
        2 ^ rPoint.size ≤ (C.ckGens ck).size → 2 ^ rPoint.size * 64 < USize.size →
        comm = C.commitBlindedAffine ck a rA →
        vEval = MLE.innerProd a (EqPoly.evals rPoint) →
        ∃ (ipaProof : IPAProof Comm F) (tr' : ByteTranscript),
          C.spartanOps.ipaProve ck tr comm rPoint vEval a rA ipaRand = .ok (ipaProof, tr') ∧
          C.spartanOps.ipaVerify ck tr comm rPoint vEval ipaProof = .ok tr')
    (shape : R1CSShape F) (tr : ByteTranscript)
    {U : RelInst} {W : RelaxedR1CSWitness F}
    (hsat : C.isSatRelaxed shape ck U W = true)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size)
    (hUS : shape.ipaKeySize * 64 < USize.size)
    (ipaRand : IPARandomness F) :
    ∃ (proof : RelaxedR1CSSNARK Comm F) (tr' : ByteTranscript),
      SpartanCore.proveWith C.spartanOps C.side shape ck tr U W ipaRand = .ok (proof, tr') ∧
      SpartanCore.verifyWith C.spartanOps C.side shape ck tr U proof = .ok tr' := by
  have hsat' := hsat
  rcases (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hKey shape U W).mp hsat with
    ⟨_, _, _, hW, hE, hsatC, hcw_eq, hce_eq⟩
  rw [extract_zero_of_size_eq W.W hW, extract_zero_of_size_eq W.E hE] at hsatC
  have hk := shape.ipaKeySize_eq_pow2
  have hw_le : W.W.size ≤ shape.ipaKeySize := hW ▸ numAux_le_ipaKeySize shape
  have he_le : W.E.size ≤ shape.ipaKeySize := hE ▸ numCons_le_ipaKeySize shape
  have hcw : C.spartanOps.ipaOps.affineIsOnCurve (C.spartanOps.instCommW U) = true := by
    rw [C.spartanOps_ipaOps, C.spartanOps_instCommW, hcw_eq]
    exact hKey.commitBlindedAffine_isOnCurve W.W W.rW (le_trans hw_le hck)
  have hce : C.spartanOps.ipaOps.affineIsOnCurve (C.spartanOps.instCommE U) = true := by
    rw [C.spartanOps_ipaOps, C.spartanOps_instCommE, hce_eq]
    exact hKey.commitBlindedAffine_isOnCurve W.E W.rE (le_trans he_le hck)
  obtain ⟨outerProof, vA, vB, vC, vE, innerProof, vW, batchProof, wU, eU,
      rU, tr7, alpha, hrU, hwU, heU, hProveEq, hVerifyEq⟩ :=
    spartan_stages123_complete C.spartanOps C.side shape ck tr U W
      (by rwa [C.spartanOps_instU, C.spartanOps_instX])
      (by rw [C.spartanOps_ckGensSize, ← C.ckGens_size ck]; exact hck) hcw hce hSqSz
  let wPadK := MLE.padPow2Zero W.W shape.ipaKeySize
  let ePadK := MLE.padPow2Zero W.E shape.ipaKeySize
  let aVec := vecAddScaled wPadK ePadK alpha
  let rA := W.rW + alpha * W.rE
  let c := SpartanCore.combineCommitments C.spartanOps.ipaOps (C.spartanOps.instCommW U) (C.spartanOps.instCommE U) alpha
  let vU := wU + alpha * eU
  have hk_pos : 1 ≤ rU.size := hrU ▸ hk.2.2.2.2.2.2
  have hk_le : rU.size ≤ 62 :=
    hrU ▸ le_trans (shape.numRoundsK_le_of_mul_64_lt_USize (le_refl _) hUS) (by decide)
  have hwpad_sz : wPadK.size = shape.ipaKeySize := by rw [MLE.padPow2Zero_size, max_eq_right hw_le]
  have hepad_sz : ePadK.size = shape.ipaKeySize := by rw [MLE.padPow2Zero_size, max_eq_right he_le]
  have ha_sz : aVec.size = 2 ^ rU.size := by
    rw [vecAddScaled_size, hwpad_sz, hepad_sz, max_self, hrU, hk.1]
  have hgens_le : 2 ^ rU.size ≤ (C.ckGens ck).size := by rw [hrU, ← hk.1]; exact hck
  have hUS' : 2 ^ rU.size * 64 < USize.size := by rw [hrU, ← hk.1]; exact hUS
  have hC : c = C.commitBlindedAffine ck aVec rA := by
    dsimp only [c]; rw [C.spartanOps_ipaOps, C.spartanOps_instCommW, C.spartanOps_instCommE]
    exact generic_combineCommitments_vecAddScaled (C := C) hKey alpha hsat' hck
  have hv_eq : vU = MLE.innerProd aVec (EqPoly.evals rU) := by
    rw [← MLE.eval_eq_dot_evals aVec rU (le_of_eq ha_sz)]
    dsimp only [vU, aVec]
    rw [MLE.eval_vecAddScaled wPadK ePadK rU alpha (hwpad_sz.trans hepad_sz.symm)
        (by rw [hwpad_sz, hrU, hk.1]), ← hwU, ← heU]
  obtain ⟨ipaProof, tr8, hIpaProve, hIpaVer⟩ :=
    hIpaComplete tr7 c rU vU aVec rA ipaRand hk_pos hk_le ha_sz hgens_le hUS' hC hv_eq
  let proof : RelaxedR1CSSNARK Comm F :=
    RelaxedR1CSSNARK.mk outerProof vA vB vC vE innerProof vW batchProof wU eU ipaProof
  refine ⟨proof, tr8, ?_, ?_⟩
  · rw [hProveEq ipaRand]
    dsimp only [bind, Except.bind, pure, Except.pure]
    erw [hIpaProve]
  · rw [hVerifyEq ipaProof]; exact hIpaVer

namespace Pallas.RelaxedR1CSSNARK

/-- Completeness of `Pallas.RelaxedR1CSSNARK.prove` and `Pallas.RelaxedR1CSSNARK.verify` over a
homomorphic Pedersen commitment key. -/
theorem prove_complete {ck : Lurk.Pallas.GeneratorParams}
    (hPed : Pallas.PedersenHomomorphic ck)
    (hU : Pallas.IPA.deriveU?.isSome = true)
    (shape : R1CSShape VestaFp) (tr : ByteTranscript)
    {U : Pallas.RelaxedR1CSInstance} {W : RelaxedR1CSWitness VestaFp}
    (hsat : Pallas.isSatRelaxed shape ck U W = true)
    (hck : shape.ipaKeySize ≤ ck.gens.size)
    (hUS : shape.ipaKeySize * 64 < USize.size)
    (ipaRand : IPARandomness VestaFp := {}) :
    ∃ (proof : RelaxedR1CSSNARK Lurk.Pallas.Affine VestaFp) (tr' : ByteTranscript),
      Pallas.RelaxedR1CSSNARK.prove shape ck tr U W ipaRand = .ok (proof, tr') ∧
      Pallas.RelaxedR1CSSNARK.verify shape ck tr U proof = .ok tr' :=
  generic_spartan_prove_complete (C := instLawfulCommitmentCurvePallas) hPed
    ByteTranscript.squeezeVestaArray_size
    (fun tr comm rPoint vEval a rA rand h1 h2 h3 h4 h5 h6 h7 => by
      obtain ⟨p, t, _, _, _, _, _, _, hp, hv, _⟩ :=
        Pallas.IPA.prove_complete hPed hU tr comm rPoint vEval a rA rand h1 h2 h3 h4 h5 h6 h7
      exact ⟨p, t, hp, hv⟩)
    shape tr hsat hck hUS ipaRand

/-- Concrete-generator completeness of `Pallas.RelaxedR1CSSNARK.prove` and
`Pallas.RelaxedR1CSSNARK.verify` via `PedersenBridge`. -/
theorem prove_complete_of_generators {ck : Lurk.Pallas.GeneratorParams}
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    (hU : Pallas.IPA.deriveU?.isSome = true)
    (shape : R1CSShape VestaFp) (tr : ByteTranscript)
    {U : Pallas.RelaxedR1CSInstance} {W : RelaxedR1CSWitness VestaFp}
    (hsat : Pallas.isSatRelaxed shape ck U W = true)
    (hck : shape.ipaKeySize ≤ ck.gens.size)
    (ipaRand : IPARandomness VestaFp := {}) :
    ∃ (proof : RelaxedR1CSSNARK Lurk.Pallas.Affine VestaFp) (tr' : ByteTranscript),
      Pallas.RelaxedR1CSSNARK.prove shape ck tr U W ipaRand = .ok (proof, tr') ∧
      Pallas.RelaxedR1CSSNARK.verify shape ck tr U proof = .ok tr' :=
  prove_complete (Pallas.mkPedersenHomomorphic ck hpacked hgens hh hUS hord) hU shape tr hsat hck
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hck) hUS) ipaRand

/-- Valid-parameter completeness of `Pallas.RelaxedR1CSSNARK.prove` and `verify` via
`PedersenBridge`. -/
theorem prove_complete_of_valid {ck : Lurk.Pallas.GeneratorParams}
    (hv : ck.Valid)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    (hU : Pallas.IPA.deriveU?.isSome = true)
    (shape : R1CSShape VestaFp) (tr : ByteTranscript)
    {U : Pallas.RelaxedR1CSInstance} {W : RelaxedR1CSWitness VestaFp}
    (hsat : Pallas.isSatRelaxed shape ck U W = true)
    (hck : shape.ipaKeySize ≤ ck.gens.size)
    (ipaRand : IPARandomness VestaFp := {}) :
    ∃ (proof : RelaxedR1CSSNARK Lurk.Pallas.Affine VestaFp) (tr' : ByteTranscript),
      Pallas.RelaxedR1CSSNARK.prove shape ck tr U W ipaRand = .ok (proof, tr') ∧
      Pallas.RelaxedR1CSSNARK.verify shape ck tr U proof = .ok tr' :=
  prove_complete (Pallas.mkPedersenHomomorphic_of_valid ck hv hUS hord) hU shape tr hsat hck
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hck) hUS) ipaRand

end Pallas.RelaxedR1CSSNARK

namespace Vesta.RelaxedR1CSSNARK

/-- Completeness of `Vesta.RelaxedR1CSSNARK.prove` and `Vesta.RelaxedR1CSSNARK.verify` over a
homomorphic Pedersen commitment key. -/
theorem prove_complete {ck : Lurk.Vesta.GeneratorParams}
    (hPed : Vesta.PedersenHomomorphic ck)
    (hU : Vesta.IPA.deriveU?.isSome = true)
    (shape : R1CSShape PallasFp) (tr : ByteTranscript)
    {U : Vesta.RelaxedR1CSInstance} {W : RelaxedR1CSWitness PallasFp}
    (hsat : Vesta.isSatRelaxed shape ck U W = true)
    (hck : shape.ipaKeySize ≤ ck.gens.size)
    (hUS : shape.ipaKeySize * 64 < USize.size)
    (ipaRand : IPARandomness PallasFp := {}) :
    ∃ (proof : RelaxedR1CSSNARK Lurk.Vesta.Affine PallasFp) (tr' : ByteTranscript),
      Vesta.RelaxedR1CSSNARK.prove shape ck tr U W ipaRand = .ok (proof, tr') ∧
      Vesta.RelaxedR1CSSNARK.verify shape ck tr U proof = .ok tr' :=
  generic_spartan_prove_complete (C := instLawfulCommitmentCurveVesta) hPed
    ByteTranscript.squeezePallasArray_size
    (fun tr comm rPoint vEval a rA rand h1 h2 h3 h4 h5 h6 h7 => by
      obtain ⟨p, t, _, _, _, _, _, _, hp, hv, _⟩ :=
        Vesta.IPA.prove_complete hPed hU tr comm rPoint vEval a rA rand h1 h2 h3 h4 h5 h6 h7
      exact ⟨p, t, hp, hv⟩)
    shape tr hsat hck hUS ipaRand

/-- Concrete-generator completeness of `Vesta.RelaxedR1CSSNARK.prove` and
`Vesta.RelaxedR1CSSNARK.verify` via `PedersenBridge`. -/
theorem prove_complete_of_generators {ck : Lurk.Vesta.GeneratorParams}
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    (hU : Vesta.IPA.deriveU?.isSome = true)
    (shape : R1CSShape PallasFp) (tr : ByteTranscript)
    {U : Vesta.RelaxedR1CSInstance} {W : RelaxedR1CSWitness PallasFp}
    (hsat : Vesta.isSatRelaxed shape ck U W = true)
    (hck : shape.ipaKeySize ≤ ck.gens.size)
    (ipaRand : IPARandomness PallasFp := {}) :
    ∃ (proof : RelaxedR1CSSNARK Lurk.Vesta.Affine PallasFp) (tr' : ByteTranscript),
      Vesta.RelaxedR1CSSNARK.prove shape ck tr U W ipaRand = .ok (proof, tr') ∧
      Vesta.RelaxedR1CSSNARK.verify shape ck tr U proof = .ok tr' :=
  prove_complete (Vesta.mkPedersenHomomorphic ck hpacked hgens hh hUS hord) hU shape tr hsat hck
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hck) hUS) ipaRand

/-- Valid-parameter completeness of `Vesta.RelaxedR1CSSNARK.prove` and `verify` via
`PedersenBridge`. -/
theorem prove_complete_of_valid {ck : Lurk.Vesta.GeneratorParams}
    (hv : ck.Valid)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    (hU : Vesta.IPA.deriveU?.isSome = true)
    (shape : R1CSShape PallasFp) (tr : ByteTranscript)
    {U : Vesta.RelaxedR1CSInstance} {W : RelaxedR1CSWitness PallasFp}
    (hsat : Vesta.isSatRelaxed shape ck U W = true)
    (hck : shape.ipaKeySize ≤ ck.gens.size)
    (ipaRand : IPARandomness PallasFp := {}) :
    ∃ (proof : RelaxedR1CSSNARK Lurk.Vesta.Affine PallasFp) (tr' : ByteTranscript),
      Vesta.RelaxedR1CSSNARK.prove shape ck tr U W ipaRand = .ok (proof, tr') ∧
      Vesta.RelaxedR1CSSNARK.verify shape ck tr U proof = .ok tr' :=
  prove_complete (Vesta.mkPedersenHomomorphic_of_valid ck hv hUS hord) hU shape tr hsat hck
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hck) hUS) ipaRand

end Vesta.RelaxedR1CSSNARK

namespace CompressedSNARK

/-- Completeness of `CompressedSNARK.prove`, `CompressedSNARK.verify`, and
`CompressedSNARK.verifyChecked` from an `IVCInvariant` and compression-valid `PublicParams` over
homomorphic Pedersen keys. -/
theorem prove_complete {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH} {z0 : Vector VestaFp arity}
    {k : Nat} {recSnark : RecursiveSNARK arity}
    (hComp : pp.isValidForCompression = true)
    (hPed1 : Pallas.PedersenHomomorphic pp.ckPrimary)
    (hUS1 : pp.ckPrimary.gens.size * 64 < USize.size)
    (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    (hUS2 : pp.ckSecondary.gens.size * 64 < USize.size)
    (hUPallas : Pallas.IPA.deriveU?.isSome = true)
    (hUVesta : Vesta.IPA.deriveU?.isSome = true)
    (hinv : IVCInvariant stepSpec pp z0 k recSnark)
    (rand : CompressRandomness)
    (hrand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary) :
    ∃ proof : CompressedSNARK arity,
      CompressedSNARK.prove pp recSnark rand = .ok proof ∧
      proof.zi = recSnark.zi ∧
      CompressedSNARK.verify pp proof recSnark.i recSnark.z0 = .ok recSnark.zi ∧
      CompressedSNARK.verifyChecked pp proof recSnark.i recSnark.z0 = .ok recSnark.zi := by
  have hCompV := (PublicParams.isValidForCompression_iff pp).mp hComp
  have hValidV := (PublicParams.isValid_iff pp).mp hCompV.isValid
  have hValOk :
      CompressedSNARK.validateIVCHeader pp.digest recSnark.i recSnark.z0 recSnark.zi
        recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2 = .ok () :=
    IVCInvariant.to_validateIVCHeader_ok hinv
  have hHeader := (CompressedSNARK.validateIVCHeader_eq_ok_iff ..).mp hValOk
  have hNoWrap_rU2 := ivcInvariant_rU2_noWrap hinv
  let nifsRes := Vesta.NIFS.prove pp.digest.primary pp.shapeSecondary pp.ckSecondary
    recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rand.rTnifsU2
  let nifsU2 := nifsRes.1
  let rU2' := nifsRes.2.1
  let rW2' := nifsRes.2.2
  have hNifs' :=
    Vesta.NIFS.prove_verify_complete hPed2 pp.digest.primary pp.shapeSecondary
      hinv.sat_rU2 hinv.sat_l_u2 hNoWrap_rU2 rand.rTnifsU2
  have hNifsProve :
      Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary pp.ckSecondary
        recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rand.rTnifsU2 = .ok (nifsU2, rU2', rW2') :=
    hNifs'.1
  have hNifsVerify :
      Vesta.NIFS.verify pp.digest.primary recSnark.rU2 recSnark.l_u2 nifsU2 = .ok rU2' :=
    hNifs'.2.1
  have hSat_rU2' : Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary rU2' rW2' = true :=
    hNifs'.2.2.1
  let trBase := CompressedSNARK.initTranscript pp.digest recSnark.i recSnark.z0 recSnark.zi
    recSnark.rU1 recSnark.rU2 recSnark.l_u2 nifsU2 recSnark.ri1 recSnark.ri2
  let trPrim := trBase.absorbU64 "curve_branch" 0
  let trSec := trBase.absorbU64 "curve_branch" 1
  obtain ⟨uRand1, wRand1, hSamp1, hSatRand1⟩ :=
    Pallas.sampleRandomSatisfyingRelaxed_of_validFor hPed1 pp.shapePrimary
      hValidV.shapePrimary_wf hValidV.ckPrimary_min rand.randPrim hrand.1
  obtain ⟨zkFoldPrimary, u1Star, w1Star, trP1, hRNProve1, hRNVer1, hSat1Star⟩ :=
    Pallas.RelaxedNIFS.prove_complete hPed1 pp.shapePrimary trPrim
      hinv.sat_rU1 hSatRand1 rand.randPrim.rT
  obtain ⟨snarkPrimary, trP2, hSpProve1, hSpVer1⟩ :=
    Pallas.RelaxedR1CSSNARK.prove_complete hPed1 hUPallas pp.shapePrimary trP1 hSat1Star hCompV.ckPrimary_ipa
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hCompV.ckPrimary_ipa) hUS1) rand.ipaPrim
  obtain ⟨uRand2, wRand2, hSamp2, hSatRand2⟩ :=
    Vesta.sampleRandomSatisfyingRelaxed_of_validFor hPed2 pp.shapeSecondary
      hValidV.shapeSecondary_wf hValidV.ckSecondary_min rand.randSec hrand.2
  obtain ⟨zkFoldSecondary, u2Star, w2Star, trS1, hRNProve2, hRNVer2, hSat2Star⟩ :=
    Vesta.RelaxedNIFS.prove_complete hPed2 pp.shapeSecondary trSec
      hSat_rU2' hSatRand2 rand.randSec.rT
  obtain ⟨snarkSecondary, trS2, hSpProve2, hSpVer2⟩ :=
    Vesta.RelaxedR1CSSNARK.prove_complete hPed2 hUVesta pp.shapeSecondary trS1 hSat2Star hCompV.ckSecondary_ipa
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hCompV.ckSecondary_ipa) hUS2) rand.ipaSec
  let proof : CompressedSNARK arity :=
    { rU1 := recSnark.rU1, rU2 := recSnark.rU2, l_u2 := recSnark.l_u2, nifsU2 := nifsU2
      zkFoldPrimary := zkFoldPrimary, zkFoldSecondary := zkFoldSecondary
      snarkPrimary := snarkPrimary, snarkSecondary := snarkSecondary
      zi := recSnark.zi, ri1 := recSnark.ri1, ri2 := recSnark.ri2 }
  have hProveOk : CompressedSNARK.prove pp recSnark rand = .ok proof := by
    unfold CompressedSNARK.prove
    simp only [hComp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hValOk]; dsimp only [bind, Except.bind]
    rw [hNifsProve]; dsimp only
    have hPrimBranch :
        (Task.spawn fun _ => do
          let __x ← Pallas.sampleRandomSatisfyingRelaxed pp.shapePrimary pp.ckPrimary rand.randPrim
          match __x with
          | (uRand1, wRand1) => do
            let __x ← Pallas.RelaxedNIFS.prove pp.shapePrimary pp.ckPrimary trPrim
              recSnark.rU1 recSnark.rW1 uRand1 wRand1 rand.randPrim.rT
            match __x with
            | (zkFoldPrimary, u1Star, w1Star, trP1) => do
              let __x ← Pallas.RelaxedR1CSSNARK.prove pp.shapePrimary pp.ckPrimary trP1
                u1Star w1Star rand.ipaPrim
              match __x with
              | (snarkPrimary, _) => pure (zkFoldPrimary, snarkPrimary)).get =
        .ok (zkFoldPrimary, snarkPrimary) := by
      dsimp only [bind, Except.bind, pure, Except.pure]
      erw [hSamp1]; dsimp only; erw [hRNProve1]; dsimp only; erw [hSpProve1]; rfl
    dsimp only [bind, Except.bind, pure, Except.pure]
    erw [hPrimBranch]; dsimp only; erw [hSamp2]; dsimp only; erw [hRNProve2]; dsimp only; erw [hSpProve2]
  have hnifsCommT : nifsU2.commT.isOnCurve = true :=
    ((Vesta.NIFS.verify_eq_ok_iff pp.digest.primary recSnark.rU2 recSnark.l_u2 nifsU2 rU2').mp
      hNifsVerify).2.2.2.1
  have hVerProp : CompressedVerifyProp pp proof recSnark.i recSnark.z0 :=
    ⟨hHeader, hnifsCommT, rU2', hNifsVerify,
      ⟨u1Star, trP1, trP2, hRNVer1, hSpVer1⟩,
      ⟨u2Star, trS1, trS2, hRNVer2, hSpVer2⟩⟩
  refine ⟨proof, hProveOk, rfl,
    (CompressedSNARK.verify_eq_ok_iff pp proof recSnark.i recSnark.z0 recSnark.zi).mpr ⟨hVerProp, rfl⟩,
    (CompressedSNARK.verifyChecked_eq_ok_iff pp proof recSnark.i recSnark.z0 recSnark.zi).mpr ⟨hComp, hVerProp, rfl⟩⟩

/-- Completeness of `CompressedSNARK.prove`, `CompressedSNARK.verify`, and
`CompressedSNARK.verifyChecked` discharged from concrete generator checks via `PedersenBridge`
(zero abstract `PedersenHomomorphic` hypotheses). -/
theorem prove_complete_of_generators {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH} {z0 : Vector VestaFp arity}
    {k : Nat} {recSnark : RecursiveSNARK arity}
    (hComp : pp.isValidForCompression = true)
    (hGens1 : ∀ (i : Nat) (hi : i < pp.ckPrimary.gens.size), pp.ckPrimary.gens[i].isOnCurve = true)
    (hH1 : pp.ckPrimary.h.isOnCurve = true)
    (hUS1 : pp.ckPrimary.gens.size * 64 < USize.size)
    (hOrd1 : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (hGens2 : ∀ (i : Nat) (hi : i < pp.ckSecondary.gens.size), pp.ckSecondary.gens[i].isOnCurve = true)
    (hH2 : pp.ckSecondary.h.isOnCurve = true)
    (hUS2 : pp.ckSecondary.gens.size * 64 < USize.size)
    (hOrd2 : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (hUPallas : Pallas.IPA.deriveU?.isSome = true)
    (hUVesta : Vesta.IPA.deriveU?.isSome = true)
    (hinv : IVCInvariant stepSpec pp z0 k recSnark)
    (rand : CompressRandomness)
    (hrand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary) :
    ∃ proof : CompressedSNARK arity,
      CompressedSNARK.prove pp recSnark rand = .ok proof ∧
      proof.zi = recSnark.zi ∧
      CompressedSNARK.verify pp proof recSnark.i recSnark.z0 = .ok recSnark.zi ∧
      CompressedSNARK.verifyChecked pp proof recSnark.i recSnark.z0 = .ok recSnark.zi := by
  have hValidV := (PublicParams.isValid_iff pp).mp
    ((PublicParams.isValidForCompression_iff pp).mp hComp).isValid
  exact prove_complete hComp
    (Pallas.mkPedersenHomomorphic pp.ckPrimary hValidV.ckPrimary_packed hGens1 hH1 hUS1 hOrd1) hUS1
    (Vesta.mkPedersenHomomorphic pp.ckSecondary hValidV.ckSecondary_packed hGens2 hH2 hUS2 hOrd2) hUS2
    hUPallas hUVesta hinv rand hrand

/-- Completeness of `CompressedSNARK.prove`, `CompressedSNARK.verify`, and
`CompressedSNARK.verifyChecked` specialized to `CompressRandomness.zero` (the default randomness
used by `compressProof`). -/
theorem prove_complete_zero_of_generators {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH} {z0 : Vector VestaFp arity}
    {k : Nat} {recSnark : RecursiveSNARK arity}
    (hComp : pp.isValidForCompression = true)
    (hGens1 : ∀ (i : Nat) (hi : i < pp.ckPrimary.gens.size), pp.ckPrimary.gens[i].isOnCurve = true)
    (hH1 : pp.ckPrimary.h.isOnCurve = true)
    (hUS1 : pp.ckPrimary.gens.size * 64 < USize.size)
    (hOrd1 : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (hGens2 : ∀ (i : Nat) (hi : i < pp.ckSecondary.gens.size), pp.ckSecondary.gens[i].isOnCurve = true)
    (hH2 : pp.ckSecondary.h.isOnCurve = true)
    (hUS2 : pp.ckSecondary.gens.size * 64 < USize.size)
    (hOrd2 : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (hUPallas : Pallas.IPA.deriveU?.isSome = true)
    (hUVesta : Vesta.IPA.deriveU?.isSome = true)
    (hinv : IVCInvariant stepSpec pp z0 k recSnark) :
    ∃ proof : CompressedSNARK arity,
      CompressedSNARK.prove pp recSnark CompressRandomness.zero = .ok proof ∧
      proof.zi = recSnark.zi ∧
      CompressedSNARK.verify pp proof recSnark.i recSnark.z0 = .ok recSnark.zi ∧
      CompressedSNARK.verifyChecked pp proof recSnark.i recSnark.z0 = .ok recSnark.zi :=
  prove_complete_of_generators hComp
    hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2
    hUPallas hUVesta hinv CompressRandomness.zero
    (CompressRandomness.ValidFor_zero pp.shapePrimary pp.shapeSecondary)

/-- End-to-end IVC + compression completeness from a concrete `ExactHonestStep` trajectory via
`RecursiveSNARK.proveSteps_complete_exact_of_generators` and `CompressedSNARK.prove_complete_of_generators`. -/
theorem proveSteps_complete_of_generators {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hCompPP : pp.isValidForCompression = true)
    (hGens1 : ∀ (i : Nat) (hi : i < pp.ckPrimary.gens.size), pp.ckPrimary.gens[i].isOnCurve = true)
    (hH1 : pp.ckPrimary.h.isOnCurve = true)
    (hUS1 : pp.ckPrimary.gens.size * 64 < USize.size)
    (hOrd1 : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (hGens2 : ∀ (i : Nat) (hi : i < pp.ckSecondary.gens.size), pp.ckSecondary.gens[i].isOnCurve = true)
    (hH2 : pp.ckSecondary.h.isOnCurve = true)
    (hUS2 : pp.ckSecondary.gens.size * 64 < USize.size)
    (hOrd2 : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (hUPallas : Pallas.IPA.deriveU?.isSome = true)
    (hUVesta : Vesta.IPA.deriveU?.isSome = true)
    (traj : Nat → Vector VestaFp arity) (advs : Nat → UserH)
    (blinds : Nat → BlindingSchedule) (extraSteps : Nat)
    (hPre : ∀ j ≤ extraSteps, stepSpec.pre (traj j))
    (hExact : ∀ j ≤ extraSteps, ExactHonestStep step (advs j) (traj j) (traj (j + 1)))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (rand : CompressRandomness)
    (hrand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary) :
    ∃ (recSnark : RecursiveSNARK arity) (proof : CompressedSNARK arity),
      RecursiveSNARK.proveSteps pp (traj 0) advs blinds extraSteps = .ok recSnark ∧
      CompressedSNARK.prove pp recSnark rand = .ok proof ∧
      recSnark.zi = traj (extraSteps + 1) ∧
      proof.zi = traj (extraSteps + 1) ∧
      CompressedSNARK.verify pp proof (extraSteps + 1) (traj 0) = .ok (traj (extraSteps + 1)) ∧
      CompressedSNARK.verifyChecked pp proof (extraSteps + 1) (traj 0) = .ok (traj (extraSteps + 1)) := by
  obtain ⟨recSnark, hRecOk, hzi, hinv, _, _⟩ :=
    RecursiveSNARK.proveSteps_complete_exact_of_generators hComp hStep
      hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2
      traj advs blinds extraSteps hPre hExact hNoWrap
  obtain ⟨proof, hCompOk, hProofZi, hVerOk, hVerCheckedOk⟩ :=
    prove_complete_of_generators hCompPP
      hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2
      hUPallas hUVesta hinv rand hrand
  rw [hinv.step_eq, hinv.z0_eq, hzi] at hVerOk hVerCheckedOk
  exact ⟨recSnark, proof, hRecOk, hCompOk, hzi, hProofZi.trans hzi, hVerOk, hVerCheckedOk⟩

end CompressedSNARK

end Completeness

end Lurk.Nova

end
