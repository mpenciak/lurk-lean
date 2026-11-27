module

public import LurkProofs.VM.NovaComposition
public import LurkProofs.Nova.CompressedSNARK

/-!
# End-to-End Lurk-in-Nova `CompressedSNARK` Composition (`E8e`, `D83`, `D88`)

Connects the verified Lurk CEK step circuits (`lurkStepCircuit` for `rc = 1` and
`lurkMultiStepCircuit rc` for arbitrary `rc ≥ 1`) to the verified Pallas/Vesta Nova
`CompressedSNARK` stack (`LurkProofs.Nova.CompressedSNARK`), reusing `LurkStepMode`, `ClaimTarget`,
`MatchesClaimTarget`, `cek_terminal_matches_claimTarget`, and `ValidNovaCompressionGenerators` from
`LurkProofs.VM.NovaComposition`:

1. **Section 1 — Compression Setup Bridges**:
   - `lurkStep_setup_isValidForCompression` and `lurkMultiStep_setupWithRC_isValidForCompression`.
2. **Section 2 — Master Compressed Soundness & Corollaries**:
   - Proves the master Compressed soundness theorem `lurk_compressed_verifyClaim_sound_master` and
     derives all 8 public Compressed claim soundness theorems as 3–5 line corollaries.
3. **Section 3 — Master Compressed Completeness & Corollaries**:
   - Proves the master Compressed completeness theorem `lurk_compressed_verifyClaim_complete_master`
     over `ValidNovaCompressionGenerators pp` and derives all 8 public Compressed claim
     completeness theorems as 3–5 line corollaries.
-/

@[expose] public section

namespace LurkProofs.VM

open Lurk Lurk.VM Lurk.Nova

/-! ## Section 1: Compression Setup Bridges -/

section CompressionSetup

/-- Successful `Lurk.VM.setup` produces compression-valid parameters
(`pp.isValidForCompression = true`). -/
theorem lurkStep_setup_isValidForCompression {pp : Lurk.Nova.PublicParams 6 Store}
    (h : Lurk.VM.setup = .ok pp) :
    pp.isValidForCompression = true :=
  Lurk.Nova.PublicParams.setupWithAdvice_isValidForCompression
    (lurkStepCircuit_lawful (fun _ => none) commOracle_empty_wf) (by decide) h

/-- Successful `Lurk.VM.setupWithRC rc` produces compression-valid parameters
(`pp.isValidForCompression = true`). -/
theorem lurkMultiStep_setupWithRC_isValidForCompression {rc : Nat}
    {pp : Lurk.Nova.PublicParams 6 Store}
    (h : Lurk.VM.setupWithRC rc = .ok pp) :
    pp.isValidForCompression = true := by
  unfold Lurk.VM.setupWithRC at h
  by_cases hrc : rc == 0
  · simp [hrc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hrc, Bool.false_eq_true, ↓reduceIte] at h
    exact Lurk.Nova.PublicParams.setupWithAdvice_isValidForCompression
      (lurkMultiStepCircuit_lawful (fun _ => none) commOracle_empty_wf rc) (by decide) h

end CompressionSetup

/-! ## Section 2: Master Compressed Soundness & Public Corollaries -/

section CompressedSoundness

/-- Unified CompressedSNARK claim verification predicate factoring value (`some v`) vs. error
(`none`) and unchecked (`false`) vs. checked (`true`) verification. -/
def VerifyCompressedClaim (checked : Bool) (target : ClaimTarget)
    (pp : PublicParams 6 Store) (proof : LurkCompressedProof) (expr : Lang.Expr) : Prop :=
  match checked, target with
  | false, some v => Lurk.VM.verifyCompressedClaim pp proof expr v = true
  | true,  some v => Lurk.VM.verifyCompressedClaimChecked pp proof expr v = .ok ()
  | false, none   => Lurk.VM.verifyCompressedErrorClaim pp proof expr = true
  | true,  none   => Lurk.VM.verifyCompressedErrorClaimChecked pp proof expr = .ok ()

private theorem verifyCompressedClaim_unpack {checked : Bool} {target : ClaimTarget}
    {pp : PublicParams 6 Store} {proof : LurkCompressedProof} {expr : Lang.Expr}
    (h : VerifyCompressedClaim checked target pp proof expr) :
    Lang.Expr.WellFormed expr ∧ Expr.ShortSyms expr ∧
    target.WellFormed ∧ target.ShortSyms ∧
    proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
    proof.zOut = target.encodeOut ∧
    proof.snark.verify pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok target.encodeOut := by
  cases checked with
  | false =>
    cases target with
    | some v =>
      unfold VerifyCompressedClaim Lurk.VM.verifyCompressedClaim at h
      by_cases h0 : proof.numCycles ≥ UInt64.size
      · simp [h0] at h
      · simp only [h0, decide_false, Bool.false_or] at h
        cases h1 : expr.isWellFormed <;> simp [h1] at h
        cases h2 : expr.hasShortSyms <;> simp [h2] at h
        cases h3 : v.isWellFormed <;> simp [h3] at h
        cases h4 : v.hasShortSyms <;> simp [h4] at h
        rcases h with ⟨⟨hz0, hzOut⟩, hver⟩
        cases hsn : proof.snark.verify pp proof.numCycles
            (Lang.encodeState (Lang.State.init expr)) with
        | error _ => rw [hsn] at hver; cases hver
        | ok zi =>
          rw [hsn] at hver
          have hzi : zi = encodeTerminalState v := beq_iff_eq.mp hver
          subst hzi
          exact ⟨(expr_isWellFormed_eq_true_iff expr).mp h1,
                 (expr_hasShortSyms_eq_true_iff expr).mp h2,
                 (val_isWellFormed_eq_true_iff v).mp h3,
                 (val_hasShortSyms_eq_true_iff v).mp h4, hz0, hzOut, rfl⟩
    | none =>
      unfold VerifyCompressedClaim Lurk.VM.verifyCompressedErrorClaim at h
      by_cases h0 : proof.numCycles ≥ UInt64.size
      · simp [h0] at h
      · simp only [h0, decide_false, Bool.false_or] at h
        cases h1 : expr.isWellFormed <;> simp [h1] at h
        cases h2 : expr.hasShortSyms <;> simp [h2] at h
        rcases h with ⟨⟨hz0, hzOut⟩, hver⟩
        cases hsn : proof.snark.verify pp proof.numCycles
            (Lang.encodeState (Lang.State.init expr)) with
        | error _ => rw [hsn] at hver; cases hver
        | ok zi =>
          rw [hsn] at hver
          have hzi : zi = Lang.encodeState Lang.State.errorState := beq_iff_eq.mp hver
          subst hzi
          exact ⟨(expr_isWellFormed_eq_true_iff expr).mp h1,
                 (expr_hasShortSyms_eq_true_iff expr).mp h2, trivial, trivial, hz0, hzOut, rfl⟩
  | true =>
    cases target with
    | some v =>
      unfold VerifyCompressedClaim Lurk.VM.verifyCompressedClaimChecked at h
      by_cases h0 : proof.numCycles ≥ UInt64.size
      · simp [h0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · simp only [h0, ↓reduceIte] at h
        cases h1 : expr.isWellFormed
        · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases h2 : expr.hasShortSyms
          · simp [h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases h3 : v.isWellFormed
            · simp [h3, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases h4 : v.hasShortSyms
              · simp [h4, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
              · simp only [h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                cases h5 : (proof.z0 == Lang.encodeState (Lang.State.init expr))
                · simp [h5, bne, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
                · simp only [h5, bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases h6 : (proof.zOut == encodeTerminalState v)
                  · simp [h6, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
                  · simp only [h6, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      bind, Except.bind] at h
                    cases hsn : proof.snark.verifyChecked pp proof.numCycles
                        (Lang.encodeState (Lang.State.init expr)) with
                    | error _ => rw [hsn] at h; cases h
                    | ok zi =>
                      rw [hsn] at h
                      cases h7 : (zi == encodeTerminalState v)
                      · simp [h7, throw, throwThe, MonadExceptOf.throw] at h
                      · have hzi : zi = encodeTerminalState v := beq_iff_eq.mp h7
                        subst hzi
                        have ⟨_, hvp, hziEq⟩ :=
                          (Lurk.Nova.CompressedSNARK.verifyChecked_eq_ok_iff ..).mp hsn
                        exact ⟨(expr_isWellFormed_eq_true_iff expr).mp h1,
                               (expr_hasShortSyms_eq_true_iff expr).mp h2,
                               (val_isWellFormed_eq_true_iff v).mp h3,
                               (val_hasShortSyms_eq_true_iff v).mp h4,
                               beq_iff_eq.mp h5, beq_iff_eq.mp h6,
                               (Lurk.Nova.CompressedSNARK.verify_eq_ok_iff ..).mpr ⟨hvp, hziEq⟩⟩
    | none =>
      unfold VerifyCompressedClaim Lurk.VM.verifyCompressedErrorClaimChecked at h
      by_cases h0 : proof.numCycles ≥ UInt64.size
      · simp [h0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · simp only [h0, ↓reduceIte] at h
        cases h1 : expr.isWellFormed
        · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases h2 : expr.hasShortSyms
          · simp [h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases h3 : (proof.z0 == Lang.encodeState (Lang.State.init expr))
            · simp [h3, bne, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            · simp only [h3, bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases h4 : (proof.zOut == Lang.encodeState Lang.State.errorState)
              · simp [h4, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
              · simp only [h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  bind, Except.bind] at h
                cases hsn : proof.snark.verifyChecked pp proof.numCycles
                    (Lang.encodeState (Lang.State.init expr)) with
                | error _ => rw [hsn] at h; cases h
                | ok zi =>
                  rw [hsn] at h
                  cases h5 : (zi == Lang.encodeState Lang.State.errorState)
                  · simp [h5, throw, throwThe, MonadExceptOf.throw] at h
                  · have hzi : zi = Lang.encodeState Lang.State.errorState := beq_iff_eq.mp h5
                    subst hzi
                    have ⟨_, hvp, hziEq⟩ :=
                      (Lurk.Nova.CompressedSNARK.verifyChecked_eq_ok_iff ..).mp hsn
                    exact ⟨(expr_isWellFormed_eq_true_iff expr).mp h1,
                           (expr_hasShortSyms_eq_true_iff expr).mp h2,
                           trivial, trivial, beq_iff_eq.mp h3, beq_iff_eq.mp h4,
                           (Lurk.Nova.CompressedSNARK.verify_eq_ok_iff ..).mpr ⟨hvp, hziEq⟩⟩

/-- Unified Lurk-in-Nova Compressed CEK soundness over `LurkStepMode`. -/
theorem lurk_compressed_verify_sound_cek_master (mode : LurkStepMode)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams mode.circuit pp)
    (extSNARK : Lurk.Nova.RelaxedR1CSSNARKExtractor pp)
    (extNIFS : Lurk.Nova.CompressedNIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {snark : Lurk.Nova.CompressedSNARK 6} {numCycles : Nat}
    {st0 : Lang.State} {zi : Vector VestaFp 6}
    (hwf0 : State.WellFormed st0) (hss0 : State.ShortSyms st0)
    (hver : snark.verify pp numCycles (Lang.encodeState st0) = .ok zi) :
    NovaIVCHashCollision numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles * mode.rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ mode.witnessCollision co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ stEnd : Lang.State, State.WellFormed stEnd ∧ State.ShortSyms stEnd ∧
        Lang.CEK.Steps co' (numCycles * mode.rc) st0 stEnd ∧ zi = Lang.encodeState stEnd) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles * mode.rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK) := by
  have hpre : (mode.spec co).pre (Lang.encodeState st0) := by cases mode <;> trivial
  have hpres : ∀ a b, (mode.spec co).pre a → (mode.spec co).post a b → (mode.spec co).pre b := by
    cases mode <;> intro _ _ _ _ <;> trivial
  match Lurk.Nova.CompressedSNARK.verify_sound hComp (mode.lawful co hCoWF)
      extSNARK extNIFS hver hpre hpres with
  | .valid hChain =>
    exact Or.inr (mode.stepChain_sound hChain hCoWF st0 hwf0 hss0 rfl)
  | .primaryCollision idx hidx a b hcoll =>
    exact Or.inl (Or.inl ⟨idx, a, b, hidx, hcoll⟩)
  | .secondaryCollision idx hidx a b hcoll =>
    exact Or.inl (Or.inr ⟨idx, a, b, hidx, hcoll⟩)

/-- **End-to-End Lurk-in-Nova Compressed CEK Soundness (`lurkMultiStepCircuit rc`, `verify`)**. -/
theorem lurkMultiStep_compressed_verify_sound_cek (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (extSNARK : Lurk.Nova.RelaxedR1CSSNARKExtractor pp)
    (extNIFS : Lurk.Nova.CompressedNIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {snark : Lurk.Nova.CompressedSNARK 6} {numCycles : Nat}
    {st0 : Lang.State} {zi : Vector VestaFp 6}
    (hwf0 : State.WellFormed st0) (hss0 : State.ShortSyms st0)
    (hver : snark.verify pp numCycles (Lang.encodeState st0) = .ok zi) :
    NovaIVCHashCollision numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ LurkMultiStepWitnessCollision rc co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ stEnd : Lang.State, State.WellFormed stEnd ∧ State.ShortSyms stEnd ∧
        Lang.CEK.Steps co' (numCycles * rc) st0 stEnd ∧ zi = Lang.encodeState stEnd) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK) :=
  lurk_compressed_verify_sound_cek_master (.multi rc) hComp extSNARK extNIFS co hCoWF hwf0 hss0 hver

/-- **End-to-End Lurk-in-Nova Compressed CEK Soundness (`lurkMultiStepCircuit rc`,
`verifyChecked`)**. -/
theorem lurkMultiStep_compressed_verifyChecked_sound_cek (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (extSNARK : Lurk.Nova.RelaxedR1CSSNARKExtractor pp)
    (extNIFS : Lurk.Nova.CompressedNIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {snark : Lurk.Nova.CompressedSNARK 6} {numCycles : Nat}
    {st0 : Lang.State} {zi : Vector VestaFp 6}
    (hwf0 : State.WellFormed st0) (hss0 : State.ShortSyms st0)
    (hver : snark.verifyChecked pp numCycles (Lang.encodeState st0) = .ok zi) :
    NovaIVCHashCollision numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ LurkMultiStepWitnessCollision rc co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ stEnd : Lang.State, State.WellFormed stEnd ∧ State.ShortSyms stEnd ∧
        Lang.CEK.Steps co' (numCycles * rc) st0 stEnd ∧ zi = Lang.encodeState stEnd) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK) := by
  have ⟨_, hvp, hzi⟩ := (Lurk.Nova.CompressedSNARK.verifyChecked_eq_ok_iff ..).mp hver
  exact lurkMultiStep_compressed_verify_sound_cek rc hComp extSNARK extNIFS co hCoWF hwf0 hss0
    ((Lurk.Nova.CompressedSNARK.verify_eq_ok_iff ..).mpr ⟨hvp, hzi⟩)

/-- **End-to-End Lurk-in-Nova Compressed CEK Soundness (`lurkStepCircuit`, `rc = 1`, `verify`)**. -/
theorem lurkStep_compressed_verify_sound_cek
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (extSNARK : Lurk.Nova.RelaxedR1CSSNARKExtractor pp)
    (extNIFS : Lurk.Nova.CompressedNIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {snark : Lurk.Nova.CompressedSNARK 6} {numCycles : Nat}
    {st0 : Lang.State} {zi : Vector VestaFp 6}
    (hwf0 : State.WellFormed st0) (hss0 : State.ShortSyms st0)
    (hver : snark.verify pp numCycles (Lang.encodeState st0) = .ok zi) :
    NovaIVCHashCollision numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ LurkStepWitnessCollision co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ stEnd : Lang.State, State.WellFormed stEnd ∧ State.ShortSyms stEnd ∧
        Lang.CEK.Steps co' numCycles st0 stEnd ∧ zi = Lang.encodeState stEnd) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK) := by
  simpa [LurkStepMode.rc, LurkStepMode.witnessCollision, Nat.mul_one] using
    lurk_compressed_verify_sound_cek_master .single hComp extSNARK extNIFS co hCoWF hwf0 hss0 hver

/-- **End-to-End Lurk-in-Nova Compressed CEK Soundness (`lurkStepCircuit`, `rc = 1`,
`verifyChecked`)**. -/
theorem lurkStep_compressed_verifyChecked_sound_cek
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (extSNARK : Lurk.Nova.RelaxedR1CSSNARKExtractor pp)
    (extNIFS : Lurk.Nova.CompressedNIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {snark : Lurk.Nova.CompressedSNARK 6} {numCycles : Nat}
    {st0 : Lang.State} {zi : Vector VestaFp 6}
    (hwf0 : State.WellFormed st0) (hss0 : State.ShortSyms st0)
    (hver : snark.verifyChecked pp numCycles (Lang.encodeState st0) = .ok zi) :
    NovaIVCHashCollision numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ LurkStepWitnessCollision co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ stEnd : Lang.State, State.WellFormed stEnd ∧ State.ShortSyms stEnd ∧
        Lang.CEK.Steps co' numCycles st0 stEnd ∧ zi = Lang.encodeState stEnd) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK) := by
  have ⟨_, hvp, hzi⟩ := (Lurk.Nova.CompressedSNARK.verifyChecked_eq_ok_iff ..).mp hver
  exact lurkStep_compressed_verify_sound_cek hComp extSNARK extNIFS co hCoWF hwf0 hss0
    ((Lurk.Nova.CompressedSNARK.verify_eq_ok_iff ..).mpr ⟨hvp, hzi⟩)

/-- **Master Compressed Claim Soundness Theorem**: unifies
`{lurkStepCircuit, lurkMultiStepCircuit rc}` × `{verifyCompressedClaim, verifyCompressedErrorClaim}`
× `{unchecked, checked}` into a single theorem. -/
theorem lurk_compressed_verifyClaim_sound_master (mode : LurkStepMode) (checked : Bool)
    (target : ClaimTarget)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams mode.circuit pp)
    (extSNARK : Lurk.Nova.RelaxedR1CSSNARKExtractor pp)
    (extNIFS : Lurk.Nova.CompressedNIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkCompressedProof} {expr : Lang.Expr}
    (hclaim : VerifyCompressedClaim checked target pp proof expr) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * mode.rc, ∃ stK : Lang.State,
        State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧
        mode.witnessCollision co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ MatchesClaimTarget co' expr target) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * mode.rc, ∃ stK : Lang.State,
        State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧
        StepOpensOpaqueCompound co' stK) := by
  obtain ⟨heWF, heSS, htWF, htSS, _, _, hsn⟩ := verifyCompressedClaim_unpack hclaim
  rcases lurk_compressed_verify_sound_cek_master mode hComp extSNARK extNIFS co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, hwfE, hssE, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF',
      cek_terminal_matches_claimTarget htWF htSS hwfE hssE hsteps hzE⟩))
  · exact Or.inr (Or.inr (Or.inr hop))

/-- **End-to-End Lurk-in-Nova Compressed Value Claim Soundness (`lurkMultiStepCircuit rc`,
`verifyCompressedClaim`)**. -/
theorem lurkMultiStep_verifyCompressedClaim_sound (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (extSNARK : Lurk.Nova.RelaxedR1CSSNARKExtractor pp)
    (extNIFS : Lurk.Nova.CompressedNIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkCompressedProof} {expr : Lang.Expr} {v : Lang.Val}
    (hclaim : Lurk.VM.verifyCompressedClaim pp proof expr v = true) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧
        LurkMultiStepWitnessCollision rc co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ vActual : Lang.Val, Lang.Val.WellFormed vActual ∧ Val.ShortSyms vActual ∧
        LurkProofs.Lang.BigStep co' [] expr (.val vActual) ∧
        HasLane1Collision (valQueries vActual ++ valQueries v)) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] expr (.val v)) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) := by
  rcases lurk_compressed_verifyClaim_sound_master (.multi rc) false (some v) hComp extSNARK extNIFS
      co hCoWF hclaim with h1 | h2 | ⟨co', hext, hwf', hbig | hcol⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨co', hext, hwf', hbig⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hwf', hcol⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- **End-to-End Lurk-in-Nova Compressed Value Claim Soundness (`lurkMultiStepCircuit rc`,
`verifyCompressedClaimChecked`)**. -/
theorem lurkMultiStep_verifyCompressedClaimChecked_sound (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (extSNARK : Lurk.Nova.RelaxedR1CSSNARKExtractor pp)
    (extNIFS : Lurk.Nova.CompressedNIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkCompressedProof} {expr : Lang.Expr} {v : Lang.Val}
    (hclaim : Lurk.VM.verifyCompressedClaimChecked pp proof expr v = .ok ()) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧
        LurkMultiStepWitnessCollision rc co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ vActual : Lang.Val, Lang.Val.WellFormed vActual ∧ Val.ShortSyms vActual ∧
        LurkProofs.Lang.BigStep co' [] expr (.val vActual) ∧
        HasLane1Collision (valQueries vActual ++ valQueries v)) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] expr (.val v)) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) := by
  rcases lurk_compressed_verifyClaim_sound_master (.multi rc) true (some v) hComp extSNARK extNIFS
      co hCoWF hclaim with h1 | h2 | ⟨co', hext, hwf', hbig | hcol⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨co', hext, hwf', hbig⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hwf', hcol⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- **End-to-End Lurk-in-Nova Compressed Error Claim Soundness (`lurkMultiStepCircuit rc`,
`verifyCompressedErrorClaim`)**. -/
theorem lurkMultiStep_verifyCompressedErrorClaim_sound (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (extSNARK : Lurk.Nova.RelaxedR1CSSNARKExtractor pp)
    (extNIFS : Lurk.Nova.CompressedNIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkCompressedProof} {expr : Lang.Expr}
    (hclaim : Lurk.VM.verifyCompressedErrorClaim pp proof expr = true) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧
        LurkMultiStepWitnessCollision rc co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] expr .err) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) :=
  lurk_compressed_verifyClaim_sound_master (.multi rc) false none hComp extSNARK extNIFS co hCoWF
    hclaim

/-- **End-to-End Lurk-in-Nova Compressed Error Claim Soundness (`lurkMultiStepCircuit rc`,
`verifyCompressedErrorClaimChecked`)**. -/
theorem lurkMultiStep_verifyCompressedErrorClaimChecked_sound (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (extSNARK : Lurk.Nova.RelaxedR1CSSNARKExtractor pp)
    (extNIFS : Lurk.Nova.CompressedNIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkCompressedProof} {expr : Lang.Expr}
    (hclaim : Lurk.VM.verifyCompressedErrorClaimChecked pp proof expr = .ok ()) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧
        LurkMultiStepWitnessCollision rc co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] expr .err) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) :=
  lurk_compressed_verifyClaim_sound_master (.multi rc) true none hComp extSNARK extNIFS co hCoWF
    hclaim

/-- **End-to-End Lurk-in-Nova Compressed Value Claim Soundness (`lurkStepCircuit`, `rc = 1`,
`verifyCompressedClaim`)**. -/
theorem lurkStep_verifyCompressedClaim_sound
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (extSNARK : Lurk.Nova.RelaxedR1CSSNARKExtractor pp)
    (extNIFS : Lurk.Nova.CompressedNIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkCompressedProof} {expr : Lang.Expr} {v : Lang.Val}
    (hclaim : Lurk.VM.verifyCompressedClaim pp proof expr v = true) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ LurkStepWitnessCollision co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ vActual : Lang.Val, Lang.Val.WellFormed vActual ∧ Val.ShortSyms vActual ∧
        LurkProofs.Lang.BigStep co' [] expr (.val vActual) ∧
        HasLane1Collision (valQueries vActual ++ valQueries v)) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] expr (.val v)) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) := by
  rcases lurk_compressed_verifyClaim_sound_master .single false (some v) hComp extSNARK extNIFS
      co hCoWF hclaim with h1 | h2 | ⟨co', hext, hwf', hbig | hcol⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl (by simpa [LurkStepMode.rc, LurkStepMode.witnessCollision] using h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨co', hext, hwf', hbig⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hwf', hcol⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [LurkStepMode.rc] using h5))))

/-- **End-to-End Lurk-in-Nova Compressed Value Claim Soundness (`lurkStepCircuit`, `rc = 1`,
`verifyCompressedClaimChecked`)**. -/
theorem lurkStep_verifyCompressedClaimChecked_sound
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (extSNARK : Lurk.Nova.RelaxedR1CSSNARKExtractor pp)
    (extNIFS : Lurk.Nova.CompressedNIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkCompressedProof} {expr : Lang.Expr} {v : Lang.Val}
    (hclaim : Lurk.VM.verifyCompressedClaimChecked pp proof expr v = .ok ()) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ LurkStepWitnessCollision co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ vActual : Lang.Val, Lang.Val.WellFormed vActual ∧ Val.ShortSyms vActual ∧
        LurkProofs.Lang.BigStep co' [] expr (.val vActual) ∧
        HasLane1Collision (valQueries vActual ++ valQueries v)) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] expr (.val v)) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) := by
  rcases lurk_compressed_verifyClaim_sound_master .single true (some v) hComp extSNARK extNIFS
      co hCoWF hclaim with h1 | h2 | ⟨co', hext, hwf', hbig | hcol⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl (by simpa [LurkStepMode.rc, LurkStepMode.witnessCollision] using h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨co', hext, hwf', hbig⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hwf', hcol⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [LurkStepMode.rc] using h5))))

/-- **End-to-End Lurk-in-Nova Compressed Error Claim Soundness (`lurkStepCircuit`, `rc = 1`,
`verifyCompressedErrorClaim`)**. -/
theorem lurkStep_verifyCompressedErrorClaim_sound
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (extSNARK : Lurk.Nova.RelaxedR1CSSNARKExtractor pp)
    (extNIFS : Lurk.Nova.CompressedNIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkCompressedProof} {expr : Lang.Expr}
    (hclaim : Lurk.VM.verifyCompressedErrorClaim pp proof expr = true) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ LurkStepWitnessCollision co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] expr .err) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) := by
  simpa [LurkStepMode.rc, LurkStepMode.witnessCollision, MatchesClaimTarget, Nat.mul_one] using
    lurk_compressed_verifyClaim_sound_master .single false none hComp extSNARK extNIFS co hCoWF
      hclaim

/-- **End-to-End Lurk-in-Nova Compressed Error Claim Soundness (`lurkStepCircuit`, `rc = 1`,
`verifyCompressedErrorClaimChecked`)**. -/
theorem lurkStep_verifyCompressedErrorClaimChecked_sound
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (extSNARK : Lurk.Nova.RelaxedR1CSSNARKExtractor pp)
    (extNIFS : Lurk.Nova.CompressedNIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkCompressedProof} {expr : Lang.Expr}
    (hclaim : Lurk.VM.verifyCompressedErrorClaimChecked pp proof expr = .ok ()) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ LurkStepWitnessCollision co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] expr .err) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) := by
  simpa [LurkStepMode.rc, LurkStepMode.witnessCollision, MatchesClaimTarget, Nat.mul_one] using
    lurk_compressed_verifyClaim_sound_master .single true none hComp extSNARK extNIFS co hCoWF
      hclaim

end CompressedSoundness

/-! ## Section 3: Master Compressed Completeness & Public Corollaries -/

section CompressedCompleteness

private theorem compressProof_of_ok {pp : PublicParams 6 Store}
    {recSnark : RecursiveSNARK 6} {csSnark : CompressedSNARK 6}
    {z0 zOut : Vector VestaFp 6} {numCycles : Nat} {rand : CompressRandomness}
    (hSteps : recSnark.i = numCycles)
    (hZi : recSnark.zi = zOut)
    (hCycles : numCycles < UInt64.size)
    (hProve : CompressedSNARK.prove pp recSnark rand = .ok csSnark) :
    let recProof : LurkProof := { snark := recSnark, z0, zOut, numCycles }
    let compProof : LurkCompressedProof := { snark := csSnark, z0, zOut, numCycles }
    Lurk.VM.compressProof pp recProof rand = .ok compProof := by
  intro recProof compProof
  unfold Lurk.VM.compressProof
  have hbeqI : (recSnark.i == numCycles) = true := beq_iff_eq.mpr hSteps
  have hbeqZi : (recSnark.zi == zOut) = true := beq_iff_eq.mpr hZi
  have hNotGe : ¬ numCycles ≥ UInt64.size := Nat.not_le.mpr hCycles
  dsimp only [recProof, compProof]
  simp only [bne, hbeqI, hbeqZi, hNotGe, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hProve]
  rfl

private theorem verifyCompressedClaim_of_snark_ok {target : ClaimTarget}
    {pp : PublicParams 6 Store} {snark : CompressedSNARK 6}
    {numCycles : Nat} {expr : Lang.Expr}
    (hCycles : numCycles < UInt64.size)
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (htWF : target.WellFormed) (htSS : target.ShortSyms)
    (hver : snark.verify pp numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok target.encodeOut)
    (hverChk : snark.verifyChecked pp numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok target.encodeOut) :
    let proof : LurkCompressedProof := {
      snark
      z0 := Lang.encodeState (Lang.State.init expr)
      zOut := target.encodeOut
      numCycles
    }
    VerifyCompressedClaim false target pp proof expr ∧
    VerifyCompressedClaim true target pp proof expr := by
  intro proof
  have hNotGe : ¬ proof.numCycles ≥ UInt64.size := Nat.not_le.mpr hCycles
  have heWFB : expr.isWellFormed = true := (expr_isWellFormed_eq_true_iff expr).mpr heWF
  have heSSB : expr.hasShortSyms = true := (expr_hasShortSyms_eq_true_iff expr).mpr heSS
  have hbeq0 : (proof.z0 == Lang.encodeState (Lang.State.init expr)) = true := beq_self_eq_true _
  cases target with
  | some v =>
    have hvWFB : v.isWellFormed = true := (val_isWellFormed_eq_true_iff v).mpr htWF
    have hvSSB : v.hasShortSyms = true := (val_hasShortSyms_eq_true_iff v).mpr htSS
    have hbeqOut : (proof.zOut == encodeTerminalState v) = true := beq_self_eq_true _
    have hbeqOut' : (encodeTerminalState v == encodeTerminalState v) = true := beq_self_eq_true _
    constructor
    · unfold VerifyCompressedClaim Lurk.VM.verifyCompressedClaim
      simp only [hNotGe, decide_false, heWFB, heSSB, hvWFB, hvSSB, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, bne, hbeq0, hbeqOut]
      change (match snark.verify pp numCycles (Lang.encodeState (Lang.State.init expr)) with
        | .ok zi => zi == encodeTerminalState v | .error _ => false) = true
      rw [hver]; exact hbeqOut'
    · unfold VerifyCompressedClaim Lurk.VM.verifyCompressedClaimChecked
      simp only [hNotGe, heWFB, heSSB, hvWFB, hvSSB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bne, hbeq0, hbeqOut, bind, Except.bind]
      have hsn : proof.snark.verifyChecked pp proof.numCycles
          (Lang.encodeState (Lang.State.init expr)) = .ok (encodeTerminalState v) := hverChk
      rw [hsn]
      simp only [hbeqOut', Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
  | none =>
    have hbeqOut : (proof.zOut == Lang.encodeState Lang.State.errorState) = true :=
      beq_self_eq_true _
    have hbeqOut' : (Lang.encodeState Lang.State.errorState ==
        Lang.encodeState Lang.State.errorState) = true := beq_self_eq_true _
    constructor
    · unfold VerifyCompressedClaim Lurk.VM.verifyCompressedErrorClaim
      simp only [hNotGe, decide_false, heWFB, heSSB, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, bne, hbeq0, hbeqOut]
      change (match snark.verify pp numCycles (Lang.encodeState (Lang.State.init expr)) with
        | .ok zi => zi == Lang.encodeState Lang.State.errorState | .error _ => false) = true
      rw [hver]; exact hbeqOut'
    · unfold VerifyCompressedClaim Lurk.VM.verifyCompressedErrorClaimChecked
      simp only [hNotGe, heWFB, heSSB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bne, hbeq0, hbeqOut, bind, Except.bind]
      have hsn : proof.snark.verifyChecked pp proof.numCycles
          (Lang.encodeState (Lang.State.init expr)) =
          .ok (Lang.encodeState Lang.State.errorState) := hverChk
      rw [hsn]
      simp only [hbeqOut', Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]

/-- Unified multi-cycle CompressedSNARK completeness over `LurkStepMode` and
`ValidNovaCompressionGenerators pp`. -/
theorem lurk_compressed_prove_complete_master (mode : LurkStepMode)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams mode.circuit pp)
    (hGen : ValidNovaCompressionGenerators pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hsteps : ∀ j, j ≤ extraSteps → Lang.CEK.Steps co mode.rc (st j) (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (cekEqTraceQueries co mode.rc (st j)))
    (hready : ∀ j, j ≤ extraSteps → ∀ (k : Nat) (st' : Lang.State), k < mode.rc →
      Lang.CEK.Steps co k (st j) st' → StepStoreReady (advs j) co st')
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (rand : CompressRandomness)
    (hrand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary) :
    ∃ (recSnark : RecursiveSNARK 6) (csSnark : CompressedSNARK 6),
      RecursiveSNARK.proveSteps pp (Lang.encodeState (st 0)) advs blinds extraSteps = .ok recSnark ∧
      CompressedSNARK.prove pp recSnark rand = .ok csSnark ∧
      recSnark.i = extraSteps + 1 ∧
      recSnark.zi = Lang.encodeState (st (extraSteps + 1)) ∧
      csSnark.zi = Lang.encodeState (st (extraSteps + 1)) ∧
      csSnark.verify pp (extraSteps + 1) (Lang.encodeState (st 0)) =
        .ok (Lang.encodeState (st (extraSteps + 1))) ∧
      csSnark.verifyChecked pp (extraSteps + 1) (Lang.encodeState (st 0)) =
        .ok (Lang.encodeState (st (extraSteps + 1))) := by
  obtain ⟨recSnark, hRecOk, hRecZi, hinv, _, _⟩ :=
    lurk_ivc_proveSteps_complete_master mode hComp hGen.toValidNovaGenerators
      co hCoWF st advs blinds extraSteps hwf hss hsteps hNoEq hready hNoWrap
  obtain ⟨csSnark, hCompOk, hCsZi, hVer, hVerChk⟩ :=
    CompressedSNARK.prove_complete_of_generators hGen.isValidForCompression
      hGen.gensPrimary hGen.hPrimary hGen.usizePrimary hGen.orderPrimary
      hGen.gensSecondary hGen.hSecondary hGen.usizeSecondary hGen.orderSecondary
      hGen.uPallas hGen.uVesta hinv rand hrand
  rw [hinv.step_eq, hinv.z0_eq, hRecZi] at hVer hVerChk
  exact ⟨recSnark, csSnark, hRecOk, hCompOk, hinv.step_eq, hRecZi, hCsZi.trans hRecZi, hVer, hVerChk⟩

/-- **End-to-End Lurk-in-Nova Multi-Cycle Compressed Completeness (`lurkMultiStepCircuit rc`)**. -/
theorem lurkMultiStep_compressed_prove_complete (rc : Nat)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (hCompPP : pp.isValidForCompression = true)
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
    (hUPallas : Pallas.IPA.deriveU?.isSome = true)
    (hUVesta : Vesta.IPA.deriveU?.isSome = true)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hsteps : ∀ j, j ≤ extraSteps → Lang.CEK.Steps co rc (st j) (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (cekEqTraceQueries co rc (st j)))
    (hready : ∀ j, j ≤ extraSteps → ∀ (k : Nat) (st' : Lang.State), k < rc →
      Lang.CEK.Steps co k (st j) st' → StepStoreReady (advs j) co st')
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (rand : CompressRandomness)
    (hrand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary) :
    ∃ (recSnark : RecursiveSNARK 6) (csSnark : CompressedSNARK 6),
      RecursiveSNARK.proveSteps pp (Lang.encodeState (st 0)) advs blinds extraSteps = .ok recSnark ∧
      CompressedSNARK.prove pp recSnark rand = .ok csSnark ∧
      recSnark.i = extraSteps + 1 ∧
      recSnark.zi = Lang.encodeState (st (extraSteps + 1)) ∧
      csSnark.zi = Lang.encodeState (st (extraSteps + 1)) ∧
      csSnark.verify pp (extraSteps + 1) (Lang.encodeState (st 0)) =
        .ok (Lang.encodeState (st (extraSteps + 1))) ∧
      csSnark.verifyChecked pp (extraSteps + 1) (Lang.encodeState (st 0)) =
        .ok (Lang.encodeState (st (extraSteps + 1))) :=
  lurk_compressed_prove_complete_master (.multi rc) hComp
    ⟨⟨hGens1, hH1, hUS1, hOrd1, hGens2, hH2, hUS2, hOrd2⟩, hCompPP, hUPallas, hUVesta⟩
    co hCoWF st advs blinds extraSteps hwf hss hsteps hNoEq hready hNoWrap rand hrand

/-- **End-to-End Lurk-in-Nova Multi-Cycle Compressed Completeness (`lurkStepCircuit`, `rc = 1`)**. -/
theorem lurkStep_compressed_prove_complete
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams lurkStepCircuit pp)
    (hCompPP : pp.isValidForCompression = true)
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
    (hUPallas : Pallas.IPA.deriveU?.isSome = true)
    (hUVesta : Vesta.IPA.deriveU?.isSome = true)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hstep : ∀ j, j ≤ extraSteps → Lang.CEK.step? co (st j) = some (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (eqStepQueries (st j)))
    (hready : ∀ j, j ≤ extraSteps → StepStoreReady (advs j) co (st j))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (rand : CompressRandomness)
    (hrand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary) :
    ∃ (recSnark : RecursiveSNARK 6) (csSnark : CompressedSNARK 6),
      RecursiveSNARK.proveSteps pp (Lang.encodeState (st 0)) advs blinds extraSteps = .ok recSnark ∧
      CompressedSNARK.prove pp recSnark rand = .ok csSnark ∧
      recSnark.i = extraSteps + 1 ∧
      recSnark.zi = Lang.encodeState (st (extraSteps + 1)) ∧
      csSnark.zi = Lang.encodeState (st (extraSteps + 1)) ∧
      csSnark.verify pp (extraSteps + 1) (Lang.encodeState (st 0)) =
        .ok (Lang.encodeState (st (extraSteps + 1))) ∧
      csSnark.verifyChecked pp (extraSteps + 1) (Lang.encodeState (st 0)) =
        .ok (Lang.encodeState (st (extraSteps + 1))) :=
  lurk_compressed_prove_complete_master .single hComp
    ⟨⟨hGens1, hH1, hUS1, hOrd1, hGens2, hH2, hUS2, hOrd2⟩, hCompPP, hUPallas, hUVesta⟩
    co hCoWF st advs blinds extraSteps hwf hss
    (fun j hj => cek_steps_one_iff_step?.mpr (hstep j hj))
    (fun j hj => by simpa [LurkStepMode.rc, cekEqTraceQueries_one] using hNoEq j hj)
    (fun j hj k st' hk hs => by
      have hk0 : k = 0 := by simp [LurkStepMode.rc] at hk; omega
      subst hk0; cases hs; exact hready j hj)
    hNoWrap rand hrand

/-- **Master Compressed Claim Completeness Theorem**: unifies
`{lurkStepCircuit, lurkMultiStepCircuit rc}` × `{verifyCompressedClaim, verifyCompressedErrorClaim}`
× `{unchecked, checked}` into a single theorem over `ValidNovaCompressionGenerators pp`. -/
theorem lurk_compressed_verifyClaim_complete_master (mode : LurkStepMode) (target : ClaimTarget)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams mode.circuit pp)
    (hGen : ValidNovaCompressionGenerators pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {expr : Lang.Expr}
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (htWF : target.WellFormed) (htSS : target.ShortSyms)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hst0 : st 0 = Lang.State.init expr)
    (hstEnd : st (extraSteps + 1) = target.toState)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hsteps : ∀ j, j ≤ extraSteps → Lang.CEK.Steps co mode.rc (st j) (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (cekEqTraceQueries co mode.rc (st j)))
    (hready : ∀ j, j ≤ extraSteps → ∀ (k : Nat) (st' : Lang.State), k < mode.rc →
      Lang.CEK.Steps co k (st j) st' → StepStoreReady (advs j) co st')
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (hCycles : extraSteps + 1 < UInt64.size)
    (rand : CompressRandomness)
    (hrand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary) :
    ∃ (recProof : LurkProof) (proof : LurkCompressedProof),
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok recProof.snark ∧
      Lurk.VM.compressProof pp recProof rand = .ok proof ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = target.encodeOut ∧
      proof.numCycles = extraSteps + 1 ∧
      VerifyCompressedClaim false target pp proof expr ∧
      VerifyCompressedClaim true target pp proof expr := by
  obtain ⟨recSnark, csSnark, hRecOk, hCompOk, hSteps, hRecZi, _, hver, hverChk⟩ :=
    lurk_compressed_prove_complete_master mode hComp hGen
      co hCoWF st advs blinds extraSteps hwf hss hsteps hNoEq hready hNoWrap rand hrand
  rw [hst0] at hRecOk hver hverChk
  rw [hstEnd, ← target.encodeOut_eq_encodeState] at hRecZi hver hverChk
  have hCompress := compressProof_of_ok (z0 := Lang.encodeState (Lang.State.init expr))
    hSteps hRecZi hCycles hCompOk
  have ⟨hv1, hv2⟩ := verifyCompressedClaim_of_snark_ok hCycles heWF heSS htWF htSS hver hverChk
  exact ⟨⟨recSnark, Lang.encodeState (Lang.State.init expr), target.encodeOut, extraSteps + 1⟩,
    ⟨csSnark, Lang.encodeState (Lang.State.init expr), target.encodeOut, extraSteps + 1⟩,
    hRecOk, hCompress, rfl, rfl, rfl, hv1, hv2⟩

/-- **End-to-End Lurk-in-Nova `verifyCompressedClaim` / `verifyCompressedClaimChecked` Completeness
(`lurkMultiStepCircuit rc`)**. -/
theorem lurkMultiStep_verifyCompressedClaim_complete (rc : Nat)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (hCompPP : pp.isValidForCompression = true)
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
    (hUPallas : Pallas.IPA.deriveU?.isSome = true)
    (hUVesta : Vesta.IPA.deriveU?.isSome = true)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {expr : Lang.Expr} {v : Lang.Val}
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (hvWF : Lang.Val.WellFormed v) (hvSS : Val.ShortSyms v)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hst0 : st 0 = Lang.State.init expr)
    (hstEnd : st (extraSteps + 1) = ⟨.expr (.val v), [], .terminal⟩)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hsteps : ∀ j, j ≤ extraSteps → Lang.CEK.Steps co rc (st j) (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (cekEqTraceQueries co rc (st j)))
    (hready : ∀ j, j ≤ extraSteps → ∀ (k : Nat) (st' : Lang.State), k < rc →
      Lang.CEK.Steps co k (st j) st' → StepStoreReady (advs j) co st')
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (hCycles : extraSteps + 1 < UInt64.size)
    (rand : CompressRandomness)
    (hrand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary) :
    ∃ (recProof : LurkProof) (proof : LurkCompressedProof),
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok recProof.snark ∧
      Lurk.VM.compressProof pp recProof rand = .ok proof ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = encodeTerminalState v ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyCompressedClaim pp proof expr v = true ∧
      Lurk.VM.verifyCompressedClaimChecked pp proof expr v = .ok () :=
  lurk_compressed_verifyClaim_complete_master (.multi rc) (some v) hComp
    ⟨⟨hGens1, hH1, hUS1, hOrd1, hGens2, hH2, hUS2, hOrd2⟩, hCompPP, hUPallas, hUVesta⟩
    co hCoWF heWF heSS hvWF hvSS st advs blinds extraSteps hst0 hstEnd
    hwf hss hsteps hNoEq hready hNoWrap hCycles rand hrand

/-- Checked corollary of `lurkMultiStep_verifyCompressedClaim_complete`. -/
theorem lurkMultiStep_verifyCompressedClaimChecked_complete (rc : Nat)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (hCompPP : pp.isValidForCompression = true)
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
    (hUPallas : Pallas.IPA.deriveU?.isSome = true)
    (hUVesta : Vesta.IPA.deriveU?.isSome = true)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {expr : Lang.Expr} {v : Lang.Val}
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (hvWF : Lang.Val.WellFormed v) (hvSS : Val.ShortSyms v)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hst0 : st 0 = Lang.State.init expr)
    (hstEnd : st (extraSteps + 1) = ⟨.expr (.val v), [], .terminal⟩)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hsteps : ∀ j, j ≤ extraSteps → Lang.CEK.Steps co rc (st j) (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (cekEqTraceQueries co rc (st j)))
    (hready : ∀ j, j ≤ extraSteps → ∀ (k : Nat) (st' : Lang.State), k < rc →
      Lang.CEK.Steps co k (st j) st' → StepStoreReady (advs j) co st')
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (hCycles : extraSteps + 1 < UInt64.size)
    (rand : CompressRandomness)
    (hrand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary) :
    ∃ (recProof : LurkProof) (proof : LurkCompressedProof),
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok recProof.snark ∧
      Lurk.VM.compressProof pp recProof rand = .ok proof ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = encodeTerminalState v ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyCompressedClaimChecked pp proof expr v = .ok () := by
  obtain ⟨recProof, proof, h1, h2, h3, h4, h5, _, h6⟩ :=
    lurkMultiStep_verifyCompressedClaim_complete rc hComp hCompPP
      hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2 hUPallas hUVesta
      co hCoWF heWF heSS hvWF hvSS st advs blinds extraSteps hst0 hstEnd
      hwf hss hsteps hNoEq hready hNoWrap hCycles rand hrand
  exact ⟨recProof, proof, h1, h2, h3, h4, h5, h6⟩

/-- **End-to-End Lurk-in-Nova `verifyCompressedErrorClaim` / `verifyCompressedErrorClaimChecked`
Completeness (`lurkMultiStepCircuit rc`)**. -/
theorem lurkMultiStep_verifyCompressedErrorClaim_complete (rc : Nat)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (hCompPP : pp.isValidForCompression = true)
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
    (hUPallas : Pallas.IPA.deriveU?.isSome = true)
    (hUVesta : Vesta.IPA.deriveU?.isSome = true)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {expr : Lang.Expr}
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hst0 : st 0 = Lang.State.init expr)
    (hstEnd : st (extraSteps + 1) = Lang.State.errorState)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hsteps : ∀ j, j ≤ extraSteps → Lang.CEK.Steps co rc (st j) (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (cekEqTraceQueries co rc (st j)))
    (hready : ∀ j, j ≤ extraSteps → ∀ (k : Nat) (st' : Lang.State), k < rc →
      Lang.CEK.Steps co k (st j) st' → StepStoreReady (advs j) co st')
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (hCycles : extraSteps + 1 < UInt64.size)
    (rand : CompressRandomness)
    (hrand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary) :
    ∃ (recProof : LurkProof) (proof : LurkCompressedProof),
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok recProof.snark ∧
      Lurk.VM.compressProof pp recProof rand = .ok proof ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = Lang.encodeState Lang.State.errorState ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyCompressedErrorClaim pp proof expr = true ∧
      Lurk.VM.verifyCompressedErrorClaimChecked pp proof expr = .ok () :=
  lurk_compressed_verifyClaim_complete_master (.multi rc) none hComp
    ⟨⟨hGens1, hH1, hUS1, hOrd1, hGens2, hH2, hUS2, hOrd2⟩, hCompPP, hUPallas, hUVesta⟩
    co hCoWF heWF heSS trivial trivial st advs blinds extraSteps hst0 hstEnd
    hwf hss hsteps hNoEq hready hNoWrap hCycles rand hrand

/-- Checked corollary of `lurkMultiStep_verifyCompressedErrorClaim_complete`. -/
theorem lurkMultiStep_verifyCompressedErrorClaimChecked_complete (rc : Nat)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (hCompPP : pp.isValidForCompression = true)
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
    (hUPallas : Pallas.IPA.deriveU?.isSome = true)
    (hUVesta : Vesta.IPA.deriveU?.isSome = true)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {expr : Lang.Expr}
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hst0 : st 0 = Lang.State.init expr)
    (hstEnd : st (extraSteps + 1) = Lang.State.errorState)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hsteps : ∀ j, j ≤ extraSteps → Lang.CEK.Steps co rc (st j) (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (cekEqTraceQueries co rc (st j)))
    (hready : ∀ j, j ≤ extraSteps → ∀ (k : Nat) (st' : Lang.State), k < rc →
      Lang.CEK.Steps co k (st j) st' → StepStoreReady (advs j) co st')
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (hCycles : extraSteps + 1 < UInt64.size)
    (rand : CompressRandomness)
    (hrand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary) :
    ∃ (recProof : LurkProof) (proof : LurkCompressedProof),
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok recProof.snark ∧
      Lurk.VM.compressProof pp recProof rand = .ok proof ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = Lang.encodeState Lang.State.errorState ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyCompressedErrorClaimChecked pp proof expr = .ok () := by
  obtain ⟨recProof, proof, h1, h2, h3, h4, h5, _, h6⟩ :=
    lurkMultiStep_verifyCompressedErrorClaim_complete rc hComp hCompPP
      hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2 hUPallas hUVesta
      co hCoWF heWF heSS st advs blinds extraSteps hst0 hstEnd
      hwf hss hsteps hNoEq hready hNoWrap hCycles rand hrand
  exact ⟨recProof, proof, h1, h2, h3, h4, h5, h6⟩

/-- **End-to-End Lurk-in-Nova `verifyCompressedClaim` / `verifyCompressedClaimChecked` Completeness
(`lurkStepCircuit`, `rc = 1`)**. -/
theorem lurkStep_verifyCompressedClaim_complete
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams lurkStepCircuit pp)
    (hCompPP : pp.isValidForCompression = true)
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
    (hUPallas : Pallas.IPA.deriveU?.isSome = true)
    (hUVesta : Vesta.IPA.deriveU?.isSome = true)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {expr : Lang.Expr} {v : Lang.Val}
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (hvWF : Lang.Val.WellFormed v) (hvSS : Val.ShortSyms v)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hst0 : st 0 = Lang.State.init expr)
    (hstEnd : st (extraSteps + 1) = ⟨.expr (.val v), [], .terminal⟩)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hstep : ∀ j, j ≤ extraSteps → Lang.CEK.step? co (st j) = some (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (eqStepQueries (st j)))
    (hready : ∀ j, j ≤ extraSteps → StepStoreReady (advs j) co (st j))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (hCycles : extraSteps + 1 < UInt64.size)
    (rand : CompressRandomness)
    (hrand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary) :
    ∃ (recProof : LurkProof) (proof : LurkCompressedProof),
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok recProof.snark ∧
      Lurk.VM.compressProof pp recProof rand = .ok proof ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = encodeTerminalState v ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyCompressedClaim pp proof expr v = true ∧
      Lurk.VM.verifyCompressedClaimChecked pp proof expr v = .ok () :=
  lurk_compressed_verifyClaim_complete_master .single (some v) hComp
    ⟨⟨hGens1, hH1, hUS1, hOrd1, hGens2, hH2, hUS2, hOrd2⟩, hCompPP, hUPallas, hUVesta⟩
    co hCoWF heWF heSS hvWF hvSS st advs blinds extraSteps hst0 hstEnd hwf hss
    (fun j hj => cek_steps_one_iff_step?.mpr (hstep j hj))
    (fun j hj => by simpa [LurkStepMode.rc, cekEqTraceQueries_one] using hNoEq j hj)
    (fun j hj k st' hk hs => by
      have hk0 : k = 0 := by simp [LurkStepMode.rc] at hk; omega
      subst hk0; cases hs; exact hready j hj)
    hNoWrap hCycles rand hrand

/-- Checked corollary of `lurkStep_verifyCompressedClaim_complete`. -/
theorem lurkStep_verifyCompressedClaimChecked_complete
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams lurkStepCircuit pp)
    (hCompPP : pp.isValidForCompression = true)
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
    (hUPallas : Pallas.IPA.deriveU?.isSome = true)
    (hUVesta : Vesta.IPA.deriveU?.isSome = true)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {expr : Lang.Expr} {v : Lang.Val}
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (hvWF : Lang.Val.WellFormed v) (hvSS : Val.ShortSyms v)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hst0 : st 0 = Lang.State.init expr)
    (hstEnd : st (extraSteps + 1) = ⟨.expr (.val v), [], .terminal⟩)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hstep : ∀ j, j ≤ extraSteps → Lang.CEK.step? co (st j) = some (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (eqStepQueries (st j)))
    (hready : ∀ j, j ≤ extraSteps → StepStoreReady (advs j) co (st j))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (hCycles : extraSteps + 1 < UInt64.size)
    (rand : CompressRandomness)
    (hrand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary) :
    ∃ (recProof : LurkProof) (proof : LurkCompressedProof),
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok recProof.snark ∧
      Lurk.VM.compressProof pp recProof rand = .ok proof ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = encodeTerminalState v ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyCompressedClaimChecked pp proof expr v = .ok () := by
  obtain ⟨recProof, proof, h1, h2, h3, h4, h5, _, h6⟩ :=
    lurkStep_verifyCompressedClaim_complete hComp hCompPP
      hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2 hUPallas hUVesta
      co hCoWF heWF heSS hvWF hvSS st advs blinds extraSteps hst0 hstEnd
      hwf hss hstep hNoEq hready hNoWrap hCycles rand hrand
  exact ⟨recProof, proof, h1, h2, h3, h4, h5, h6⟩

/-- **End-to-End Lurk-in-Nova `verifyCompressedErrorClaim` / `verifyCompressedErrorClaimChecked`
Completeness (`lurkStepCircuit`, `rc = 1`)**. -/
theorem lurkStep_verifyCompressedErrorClaim_complete
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams lurkStepCircuit pp)
    (hCompPP : pp.isValidForCompression = true)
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
    (hUPallas : Pallas.IPA.deriveU?.isSome = true)
    (hUVesta : Vesta.IPA.deriveU?.isSome = true)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {expr : Lang.Expr}
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hst0 : st 0 = Lang.State.init expr)
    (hstEnd : st (extraSteps + 1) = Lang.State.errorState)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hstep : ∀ j, j ≤ extraSteps → Lang.CEK.step? co (st j) = some (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (eqStepQueries (st j)))
    (hready : ∀ j, j ≤ extraSteps → StepStoreReady (advs j) co (st j))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (hCycles : extraSteps + 1 < UInt64.size)
    (rand : CompressRandomness)
    (hrand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary) :
    ∃ (recProof : LurkProof) (proof : LurkCompressedProof),
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok recProof.snark ∧
      Lurk.VM.compressProof pp recProof rand = .ok proof ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = Lang.encodeState Lang.State.errorState ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyCompressedErrorClaim pp proof expr = true ∧
      Lurk.VM.verifyCompressedErrorClaimChecked pp proof expr = .ok () :=
  lurk_compressed_verifyClaim_complete_master .single none hComp
    ⟨⟨hGens1, hH1, hUS1, hOrd1, hGens2, hH2, hUS2, hOrd2⟩, hCompPP, hUPallas, hUVesta⟩
    co hCoWF heWF heSS trivial trivial st advs blinds extraSteps hst0 hstEnd hwf hss
    (fun j hj => cek_steps_one_iff_step?.mpr (hstep j hj))
    (fun j hj => by simpa [LurkStepMode.rc, cekEqTraceQueries_one] using hNoEq j hj)
    (fun j hj k st' hk hs => by
      have hk0 : k = 0 := by simp [LurkStepMode.rc] at hk; omega
      subst hk0; cases hs; exact hready j hj)
    hNoWrap hCycles rand hrand

/-- Checked corollary of `lurkStep_verifyCompressedErrorClaim_complete`. -/
theorem lurkStep_verifyCompressedErrorClaimChecked_complete
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams lurkStepCircuit pp)
    (hCompPP : pp.isValidForCompression = true)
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
    (hUPallas : Pallas.IPA.deriveU?.isSome = true)
    (hUVesta : Vesta.IPA.deriveU?.isSome = true)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {expr : Lang.Expr}
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hst0 : st 0 = Lang.State.init expr)
    (hstEnd : st (extraSteps + 1) = Lang.State.errorState)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hstep : ∀ j, j ≤ extraSteps → Lang.CEK.step? co (st j) = some (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (eqStepQueries (st j)))
    (hready : ∀ j, j ≤ extraSteps → StepStoreReady (advs j) co (st j))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (hCycles : extraSteps + 1 < UInt64.size)
    (rand : CompressRandomness)
    (hrand : CompressRandomness.ValidFor rand pp.shapePrimary pp.shapeSecondary) :
    ∃ (recProof : LurkProof) (proof : LurkCompressedProof),
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok recProof.snark ∧
      Lurk.VM.compressProof pp recProof rand = .ok proof ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = Lang.encodeState Lang.State.errorState ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyCompressedErrorClaimChecked pp proof expr = .ok () := by
  obtain ⟨recProof, proof, h1, h2, h3, h4, h5, _, h6⟩ :=
    lurkStep_verifyCompressedErrorClaim_complete hComp hCompPP
      hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2 hUPallas hUVesta
      co hCoWF heWF heSS st advs blinds extraSteps hst0 hstEnd
      hwf hss hstep hNoEq hready hNoWrap hCycles rand hrand
  exact ⟨recProof, proof, h1, h2, h3, h4, h5, h6⟩

end CompressedCompleteness

end LurkProofs.VM
