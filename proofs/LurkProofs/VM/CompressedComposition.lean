module

public import LurkProofs.VM.NovaComposition
public import LurkProofs.Nova.CompressedSNARK

/-!
# End-to-End Lurk-in-Nova `CompressedSNARK` Composition (`E8e`, `D83`)

Connects the verified Lurk CEK step circuits (`lurkStepCircuit` for `rc = 1` and
`lurkMultiStepCircuit rc` for arbitrary `rc ≥ 1`) to the verified Pallas/Vesta Nova
`CompressedSNARK` stack (`LurkProofs.Nova.CompressedSNARK`):

1. **Section 1 — Compression Setup Bridges**:
   - `lurkStep_setup_isValidForCompression` and `lurkMultiStep_setupWithRC_isValidForCompression`
     (`pp.isValidForCompression = true` from `Lurk.VM.setup` / `Lurk.VM.setupWithRC`).
2. **Section 2 — End-to-End Lurk `CompressedSNARK` Soundness**:
   - Connects `Lurk.VM.verifyCompressedClaim`, `Lurk.VM.verifyCompressedClaimChecked`,
     `Lurk.VM.verifyCompressedErrorClaim`, and `Lurk.VM.verifyCompressedErrorClaimChecked`
     directly to `LurkProofs.Lang.BigStep` (and `CEK.Steps`) for both `lurkMultiStepCircuit rc`
     and `lurkStepCircuit`, parameterized by `RelaxedR1CSSNARKExtractor pp` and
     `CompressedNIFSExtractor pp` (`AUD-40` padded witnesses), matching `NovaComposition.lean`'s
     exact collision disjunctions.
3. **Section 3 — End-to-End Lurk `CompressedSNARK` Completeness**:
   - Connects `RecursiveSNARK.proveSteps_complete_exact_of_generators` +
     `CompressedSNARK.prove_complete_of_generators` to `Lurk.VM.compressProof`,
     `Lurk.VM.verifyCompressedClaim{,Checked}`, and `Lurk.VM.verifyCompressedErrorClaim{,Checked}`
     for both `lurkMultiStepCircuit rc` and `lurkStepCircuit`, with zero abstract
     `PedersenHomomorphic` hypotheses.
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

/-! ## Section 2: End-to-End Lurk `CompressedSNARK` Soundness -/

section CompressedSoundness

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
        Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK) := by
  match Lurk.Nova.CompressedSNARK.verify_sound hComp (lurkMultiStepCircuit_lawful co hCoWF rc)
      extSNARK extNIFS hver trivial (fun _ _ _ _ => trivial) with
  | .valid hChain =>
    exact Or.inr (stepChain_lurkMultiStepBodyRel_sound rc hChain co hCoWF st0 hwf0 hss0 rfl)
  | .primaryCollision idx hidx a b hcoll =>
    exact Or.inl (Or.inl ⟨idx, a, b, hidx, hcoll⟩)
  | .secondaryCollision idx hidx a b hcoll =>
    exact Or.inl (Or.inr ⟨idx, a, b, hidx, hcoll⟩)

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
  match Lurk.Nova.CompressedSNARK.verify_sound hComp (lurkStepCircuit_lawful co hCoWF)
      extSNARK extNIFS hver trivial (fun _ _ _ _ => trivial) with
  | .valid hChain =>
    exact Or.inr (stepChain_lurkStepBodyRel_sound hChain co hCoWF st0 hwf0 hss0 rfl)
  | .primaryCollision idx hidx a b hcoll =>
    exact Or.inl (Or.inl ⟨idx, a, b, hidx, hcoll⟩)
  | .secondaryCollision idx hidx a b hcoll =>
    exact Or.inl (Or.inr ⟨idx, a, b, hidx, hcoll⟩)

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

private theorem verifyCompressedClaim_unpack {pp : Lurk.Nova.PublicParams 6 Store}
    {proof : LurkCompressedProof} {expr : Lang.Expr} {v : Lang.Val}
    (h : Lurk.VM.verifyCompressedClaim pp proof expr v = true) :
    Lang.Expr.WellFormed expr ∧ Expr.ShortSyms expr ∧
    Lang.Val.WellFormed v ∧ Val.ShortSyms v ∧
    proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
    proof.zOut = encodeTerminalState v ∧
    proof.snark.verify pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok (encodeTerminalState v) := by
  unfold Lurk.VM.verifyCompressedClaim at h
  by_cases h0 : proof.numCycles ≥ UInt64.size
  · simp [h0] at h
  · simp only [h0, decide_false, Bool.false_or] at h
    cases h1 : expr.isWellFormed <;> simp [h1] at h
    cases h2 : expr.hasShortSyms <;> simp [h2] at h
    cases h3 : v.isWellFormed <;> simp [h3] at h
    cases h4 : v.hasShortSyms <;> simp [h4] at h
    rcases h with ⟨⟨hz0, hzOut⟩, hver⟩
    cases hsn : proof.snark.verify pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) with
    | error _ => rw [hsn] at hver; cases hver
    | ok zi =>
      rw [hsn] at hver
      have hzi : zi = encodeTerminalState v := beq_iff_eq.mp hver
      subst hzi
      exact ⟨(expr_isWellFormed_eq_true_iff expr).mp h1,
             (expr_hasShortSyms_eq_true_iff expr).mp h2,
             (val_isWellFormed_eq_true_iff v).mp h3,
             (val_hasShortSyms_eq_true_iff v).mp h4,
             hz0, hzOut, rfl⟩

private theorem verifyCompressedClaimChecked_unpack {pp : Lurk.Nova.PublicParams 6 Store}
    {proof : LurkCompressedProof} {expr : Lang.Expr} {v : Lang.Val}
    (h : Lurk.VM.verifyCompressedClaimChecked pp proof expr v = .ok ()) :
    Lang.Expr.WellFormed expr ∧ Expr.ShortSyms expr ∧
    Lang.Val.WellFormed v ∧ Val.ShortSyms v ∧
    proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
    proof.zOut = encodeTerminalState v ∧
    proof.snark.verifyChecked pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok (encodeTerminalState v) := by
  unfold Lurk.VM.verifyCompressedClaimChecked at h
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
              · simp only [h6, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
                cases hsn : proof.snark.verifyChecked pp proof.numCycles
                    (Lang.encodeState (Lang.State.init expr)) with
                | error e => rw [hsn] at h; cases h
                | ok zi =>
                  rw [hsn] at h
                  cases h7 : (zi == encodeTerminalState v)
                  · simp [h7, throw, throwThe, MonadExceptOf.throw] at h
                  · have hzi : zi = encodeTerminalState v := beq_iff_eq.mp h7
                    subst hzi
                    exact ⟨(expr_isWellFormed_eq_true_iff expr).mp h1,
                           (expr_hasShortSyms_eq_true_iff expr).mp h2,
                           (val_isWellFormed_eq_true_iff v).mp h3,
                           (val_hasShortSyms_eq_true_iff v).mp h4,
                           beq_iff_eq.mp h5, beq_iff_eq.mp h6, rfl⟩

private theorem verifyCompressedErrorClaim_unpack {pp : Lurk.Nova.PublicParams 6 Store}
    {proof : LurkCompressedProof} {expr : Lang.Expr}
    (h : Lurk.VM.verifyCompressedErrorClaim pp proof expr = true) :
    Lang.Expr.WellFormed expr ∧ Expr.ShortSyms expr ∧
    proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
    proof.zOut = Lang.encodeState Lang.State.errorState ∧
    proof.snark.verify pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok (Lang.encodeState Lang.State.errorState) := by
  unfold Lurk.VM.verifyCompressedErrorClaim at h
  by_cases h0 : proof.numCycles ≥ UInt64.size
  · simp [h0] at h
  · simp only [h0, decide_false, Bool.false_or] at h
    cases h1 : expr.isWellFormed <;> simp [h1] at h
    cases h2 : expr.hasShortSyms <;> simp [h2] at h
    rcases h with ⟨⟨hz0, hzOut⟩, hver⟩
    cases hsn : proof.snark.verify pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) with
    | error _ => rw [hsn] at hver; cases hver
    | ok zi =>
      rw [hsn] at hver
      have hzi : zi = Lang.encodeState Lang.State.errorState := beq_iff_eq.mp hver
      subst hzi
      exact ⟨(expr_isWellFormed_eq_true_iff expr).mp h1,
             (expr_hasShortSyms_eq_true_iff expr).mp h2,
             hz0, hzOut, rfl⟩

private theorem verifyCompressedErrorClaimChecked_unpack {pp : Lurk.Nova.PublicParams 6 Store}
    {proof : LurkCompressedProof} {expr : Lang.Expr}
    (h : Lurk.VM.verifyCompressedErrorClaimChecked pp proof expr = .ok ()) :
    Lang.Expr.WellFormed expr ∧ Expr.ShortSyms expr ∧
    proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
    proof.zOut = Lang.encodeState Lang.State.errorState ∧
    proof.snark.verifyChecked pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok (Lang.encodeState Lang.State.errorState) := by
  unfold Lurk.VM.verifyCompressedErrorClaimChecked at h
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
          · simp only [h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
            cases hsn : proof.snark.verifyChecked pp proof.numCycles
                (Lang.encodeState (Lang.State.init expr)) with
            | error e => rw [hsn] at h; cases h
            | ok zi =>
              rw [hsn] at h
              cases h5 : (zi == Lang.encodeState Lang.State.errorState)
              · simp [h5, throw, throwThe, MonadExceptOf.throw] at h
              · have hzi : zi = Lang.encodeState Lang.State.errorState := beq_iff_eq.mp h5
                subst hzi
                exact ⟨(expr_isWellFormed_eq_true_iff expr).mp h1,
                       (expr_hasShortSyms_eq_true_iff expr).mp h2,
                       beq_iff_eq.mp h3, beq_iff_eq.mp h4, rfl⟩

private theorem contIsInner_ne_terminal {k : Lang.Cont} (h : LurkProofs.Lang.ContIsInner k) :
    k ≠ .terminal := by
  intro heq; subst heq; exact h

private theorem cek_steps_terminal_has_val' {co : Lang.CommOracle} {N : Nat} {s1 s2 : Lang.State}
    (hvalid : LurkProofs.Lang.ContValid s1.cont)
    (hTerm : s1.cont = .terminal → ∃ v, s1.control = .expr (.val v))
    (hsteps : Lang.CEK.Steps co N s1 s2) :
    s2.cont = .terminal → ∃ v, s2.control = .expr (.val v) := by
  induction hsteps with
  | refl => exact hTerm
  | @step n sa sb sc hstep _ ih =>
    have hvalid' : LurkProofs.Lang.ContValid sb.cont := by
      rcases sa with ⟨ctrl, sEnv, k⟩
      rcases hvalid with rfl | rfl | hinner
      · simp [Lang.CEK.step?] at hstep; subst hstep; exact Or.inl rfl
      · simp [Lang.CEK.step?] at hstep; subst hstep; exact Or.inr (Or.inl rfl)
      · cases ctrl with
        | expr e =>
          cases e with
          | val v =>
            cases k with
            | terminal => exact False.elim hinner
            | error => exact False.elim hinner
            | outermost => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inl rfl
            | arg _ _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inr hinner)
            | func fv _ =>
              cases fv with
              | closure _ _ | recClosure _ _ =>
                simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inr hinner)
              | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inl rfl)
            | let_ _ _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inr hinner)
            | if_ _ _ _ _ =>
              simp only [Lang.CEK.step?] at hstep
              split at hstep <;> (cases hstep; exact Or.inr (Or.inr hinner))
            | unop op _ =>
              simp only [Lang.CEK.step?] at hstep
              cases hop : Lang.evalOp1 co op v <;> rw [hop] at hstep <;> cases hstep
              · exact Or.inr (Or.inr hinner)
              · exact Or.inr (Or.inl rfl)
            | binop1 _ _ _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inr hinner)
            | binop2 op v1 _ =>
              simp only [Lang.CEK.step?] at hstep
              cases hop : Lang.evalOp2 op v1 v <;> rw [hop] at hstep <;> cases hstep
              · exact Or.inr (Or.inr hinner)
              · exact Or.inr (Or.inl rfl)
            | lookup _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inl rfl)
          | var _ =>
            cases k with
            | terminal => exact False.elim hinner
            | error => exact False.elim hinner
            | _ =>
              simp only [Lang.CEK.step?] at hstep
              split at hstep <;> cases hstep
              · exact Or.inr (Or.inr hinner)
              · exact Or.inr (Or.inr hinner)
              · exact Or.inr (Or.inr hinner)
              · exact Or.inr (Or.inr hinner)
              · exact Or.inr (Or.inr hinner)
              · exact Or.inr (Or.inl rfl)
          | lam _ | letrec _ _ | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
            cases k with
            | terminal => exact False.elim hinner
            | error => exact False.elim hinner
            | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inr hinner)
        | lookup _ =>
          cases k with
          | terminal => exact False.elim hinner
          | error => exact False.elim hinner
          | lookup _ _ =>
            simp only [Lang.CEK.step?] at hstep
            split at hstep <;> cases hstep
            · exact Or.inr (Or.inr hinner)
            · exact Or.inr (Or.inr hinner)
            · exact Or.inr (Or.inr hinner)
            · exact Or.inr (Or.inr hinner)
            · exact Or.inr (Or.inr hinner)
            · exact Or.inr (Or.inl rfl)
          | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inl rfl)
    have hTerm' : sb.cont = .terminal → ∃ v, sb.control = .expr (.val v) := by
      intro hsbT
      rcases sa with ⟨ctrl, sEnv, k⟩
      rcases hvalid with rfl | rfl | hinner
      · simp [Lang.CEK.step?] at hstep; subst hstep; exact hTerm rfl
      · simp [Lang.CEK.step?] at hstep; subst hstep; cases hsbT
      · cases ctrl with
        | expr e =>
          cases e with
          | val v =>
            cases k with
            | terminal => exact False.elim hinner
            | error => exact False.elim hinner
            | outermost => simp only [Lang.CEK.step?] at hstep; cases hstep; exact ⟨v, rfl⟩
            | arg _ _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hsbT
            | func fv k' =>
              cases fv with
              | closure _ _ | recClosure _ _ =>
                simp only [Lang.CEK.step?] at hstep; cases hstep
                exact absurd hsbT (contIsInner_ne_terminal hinner)
              | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hsbT
            | let_ _ _ k' =>
              simp only [Lang.CEK.step?] at hstep; cases hstep
              exact absurd hsbT (contIsInner_ne_terminal hinner)
            | if_ _ _ _ k' =>
              simp only [Lang.CEK.step?] at hstep
              split at hstep <;> (cases hstep; exact absurd hsbT (contIsInner_ne_terminal hinner))
            | unop op k' =>
              simp only [Lang.CEK.step?] at hstep
              cases hop : Lang.evalOp1 co op v <;> rw [hop] at hstep <;> cases hstep
              · exact absurd hsbT (contIsInner_ne_terminal hinner)
              · cases hsbT
            | binop1 _ _ _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hsbT
            | binop2 op v1 k' =>
              simp only [Lang.CEK.step?] at hstep
              cases hop : Lang.evalOp2 op v1 v <;> rw [hop] at hstep <;> cases hstep
              · exact absurd hsbT (contIsInner_ne_terminal hinner)
              · cases hsbT
            | lookup _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hsbT
          | var _ =>
            cases k with
            | terminal => exact False.elim hinner
            | error => exact False.elim hinner
            | _ =>
              simp only [Lang.CEK.step?] at hstep
              split at hstep <;> cases hstep
              · exact absurd hsbT (contIsInner_ne_terminal hinner)
              · exact absurd hsbT (contIsInner_ne_terminal hinner)
              · exact absurd hsbT (contIsInner_ne_terminal hinner)
              · exact absurd hsbT (contIsInner_ne_terminal hinner)
              · cases hsbT
              · cases hsbT
          | lam _ | letrec _ _ =>
            cases k with
            | terminal => exact False.elim hinner
            | error => exact False.elim hinner
            | _ =>
              simp only [Lang.CEK.step?] at hstep; cases hstep
              exact absurd hsbT (contIsInner_ne_terminal hinner)
          | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
            cases k with
            | terminal => exact False.elim hinner
            | error => exact False.elim hinner
            | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hsbT
        | lookup _ =>
          cases k with
          | terminal => exact False.elim hinner
          | error => exact False.elim hinner
          | lookup _ origCont =>
            simp only [Lang.CEK.step?] at hstep
            split at hstep <;> cases hstep
            · exact absurd hsbT (contIsInner_ne_terminal hinner)
            · exact absurd hsbT (contIsInner_ne_terminal hinner)
            · exact absurd hsbT (contIsInner_ne_terminal hinner)
            · exact absurd hsbT (contIsInner_ne_terminal hinner)
            · cases hsbT
            · cases hsbT
          | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hsbT
    exact ih hvalid' hTerm'

private theorem cek_terminal_matches_claimed_val {co' : Lang.CommOracle} {steps : Nat}
    {expr : Lang.Expr} {v : Lang.Val} {stEnd : Lang.State}
    (hvWF : Lang.Val.WellFormed v) (hvSS : Val.ShortSyms v)
    (hwfE : State.WellFormed stEnd) (hssE : State.ShortSyms stEnd)
    (hsteps : Lang.CEK.Steps co' steps (Lang.State.init expr) stEnd)
    (hz : encodeTerminalState v = Lang.encodeState stEnd) :
    LurkProofs.Lang.BigStep co' [] expr (.val v) ∨
    (∃ vActual : Lang.Val, Lang.Val.WellFormed vActual ∧ Val.ShortSyms vActual ∧
      LurkProofs.Lang.BigStep co' [] expr (.val vActual) ∧
      HasLane1Collision (valQueries vActual ++ valQueries v)) := by
  have heqVec : Lang.encodeState stEnd =
      #v[(Lang.encodeVal v).tag, (Lang.encodeVal v).hash, Tag.envEmpty, 0, Tag.terminal, 0] := by
    simpa [encodeTerminalState, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr,
      Lang.encodeEnv, Lang.encodeCont, envEmptyPtr, terminalPtr] using hz.symm
  have hcontEq : Lang.encodeCont stEnd.cont = ⟨Tag.terminal, 0⟩ := by
    have h4 := congrArg (fun w : Vector VestaFp 6 => w[4]) heqVec
    have h5 := congrArg (fun w : Vector VestaFp 6 => w[5]) heqVec
    cases hk : Lang.encodeCont stEnd.cont
    simp only [Lang.encodeState, hk] at h4 h5
    congr
  have henvEq : Lang.encodeEnv stEnd.env = ⟨Tag.envEmpty, 0⟩ := by
    have h2 := congrArg (fun w : Vector VestaFp 6 => w[2]) heqVec
    have h3 := congrArg (fun w : Vector VestaFp 6 => w[3]) heqVec
    cases he : Lang.encodeEnv stEnd.env
    simp only [Lang.encodeState, he] at h2 h3
    congr
  have hkTerm : stEnd.cont = .terminal := (encodeCont_eq_terminal hcontEq).1
  have henvNil : stEnd.env = [] := (encodeEnv_eq_empty henvEq).1
  obtain ⟨vActual, hvCtrl⟩ := cek_steps_terminal_has_val' (s1 := Lang.State.init expr)
    (Or.inr (Or.inr trivial)) (fun h => by cases h) hsteps hkTerm
  have hstEq : stEnd = ⟨.expr (.val vActual), [], .terminal⟩ := by
    cases stEnd; simp only at hvCtrl henvNil hkTerm; subst hvCtrl henvNil hkTerm; rfl
  subst hstEq
  have hvPtrEq : Lang.encodeVal vActual = Lang.encodeVal v := by
    have h0 := congrArg (fun w : Vector VestaFp 6 => w[0]) heqVec
    have h1 := congrArg (fun w : Vector VestaFp 6 => w[1]) heqVec
    cases h1p : Lang.encodeVal vActual; cases h2p : Lang.encodeVal v
    simp only [Lang.encodeState, Lang.encodeControl, Lang.encodeExpr, h1p, h2p] at h0 h1
    congr
  have hbig : LurkProofs.Lang.BigStep co' [] expr (.val vActual) :=
    LurkProofs.Lang.BigStep.ofCEK_val hsteps
  rcases encodeVal_eq_imp_eq_or_collision hwfE.1 hvWF hssE.1 hvSS hvPtrEq with
    rfl | hcol
  · exact Or.inl hbig
  · exact Or.inr ⟨vActual, hwfE.1, hssE.1, hbig, hcol⟩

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
  obtain ⟨heWF, heSS, hvWF, hvSS, _, _, hsn⟩ := verifyCompressedClaim_unpack hclaim
  rcases lurkMultiStep_compressed_verify_sound_cek rc hComp extSNARK extNIFS co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, hwfE, hssE, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · rcases cek_terminal_matches_claimed_val hvWF hvSS hwfE hssE hsteps hzE with hbig | hvalCol
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', hbig⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', hvalCol⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hop)))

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
  obtain ⟨heWF, heSS, hvWF, hvSS, _, _, hsn⟩ := verifyCompressedClaimChecked_unpack hclaim
  rcases lurkMultiStep_compressed_verifyChecked_sound_cek rc hComp extSNARK extNIFS co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, hwfE, hssE, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · rcases cek_terminal_matches_claimed_val hvWF hvSS hwfE hssE hsteps hzE with hbig | hvalCol
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', hbig⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', hvalCol⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hop)))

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
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) := by
  obtain ⟨heWF, heSS, _, _, hsn⟩ := verifyCompressedErrorClaim_unpack hclaim
  rcases lurkMultiStep_compressed_verify_sound_cek rc hComp extSNARK extNIFS co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, _, _, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · have hstErr : stEnd = Lang.State.errorState := encodeState_eq_errorState hzE.symm
    subst hstErr
    exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', LurkProofs.Lang.BigStep.ofCEK_err hsteps⟩))
  · exact Or.inr (Or.inr (Or.inr hop))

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
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) := by
  obtain ⟨heWF, heSS, _, _, hsn⟩ := verifyCompressedErrorClaimChecked_unpack hclaim
  rcases lurkMultiStep_compressed_verifyChecked_sound_cek rc hComp extSNARK extNIFS co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, _, _, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · have hstErr : stEnd = Lang.State.errorState := encodeState_eq_errorState hzE.symm
    subst hstErr
    exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', LurkProofs.Lang.BigStep.ofCEK_err hsteps⟩))
  · exact Or.inr (Or.inr (Or.inr hop))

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
  obtain ⟨heWF, heSS, hvWF, hvSS, _, _, hsn⟩ := verifyCompressedClaim_unpack hclaim
  rcases lurkStep_compressed_verify_sound_cek hComp extSNARK extNIFS co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, hwfE, hssE, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · rcases cek_terminal_matches_claimed_val hvWF hvSS hwfE hssE hsteps hzE with hbig | hvalCol
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', hbig⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', hvalCol⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hop)))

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
  obtain ⟨heWF, heSS, hvWF, hvSS, _, _, hsn⟩ := verifyCompressedClaimChecked_unpack hclaim
  rcases lurkStep_compressed_verifyChecked_sound_cek hComp extSNARK extNIFS co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, hwfE, hssE, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · rcases cek_terminal_matches_claimed_val hvWF hvSS hwfE hssE hsteps hzE with hbig | hvalCol
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', hbig⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', hvalCol⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hop)))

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
  obtain ⟨heWF, heSS, _, _, hsn⟩ := verifyCompressedErrorClaim_unpack hclaim
  rcases lurkStep_compressed_verify_sound_cek hComp extSNARK extNIFS co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, _, _, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · have hstErr : stEnd = Lang.State.errorState := encodeState_eq_errorState hzE.symm
    subst hstErr
    exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', LurkProofs.Lang.BigStep.ofCEK_err hsteps⟩))
  · exact Or.inr (Or.inr (Or.inr hop))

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
  obtain ⟨heWF, heSS, _, _, hsn⟩ := verifyCompressedErrorClaimChecked_unpack hclaim
  rcases lurkStep_compressed_verifyChecked_sound_cek hComp extSNARK extNIFS co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, _, _, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · have hstErr : stEnd = Lang.State.errorState := encodeState_eq_errorState hzE.symm
    subst hstErr
    exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', LurkProofs.Lang.BigStep.ofCEK_err hsteps⟩))
  · exact Or.inr (Or.inr (Or.inr hop))

end CompressedSoundness

/-! ## Section 3: End-to-End Lurk `CompressedSNARK` Completeness -/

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

private theorem verifyCompressedClaim_of_snark_ok {pp : PublicParams 6 Store}
    {snark : CompressedSNARK 6} {numCycles : Nat} {expr : Lang.Expr} {v : Lang.Val}
    (hCycles : numCycles < UInt64.size)
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (hvWF : Lang.Val.WellFormed v) (hvSS : Val.ShortSyms v)
    (hver : snark.verify pp numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok (encodeTerminalState v))
    (hverChk : snark.verifyChecked pp numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok (encodeTerminalState v)) :
    let proof : LurkCompressedProof := {
      snark
      z0 := Lang.encodeState (Lang.State.init expr)
      zOut := encodeTerminalState v
      numCycles
    }
    Lurk.VM.verifyCompressedClaim pp proof expr v = true ∧
    Lurk.VM.verifyCompressedClaimChecked pp proof expr v = .ok () := by
  intro proof
  have hNotGe : ¬ proof.numCycles ≥ UInt64.size := Nat.not_le.mpr hCycles
  have heWFB : expr.isWellFormed = true := (expr_isWellFormed_eq_true_iff expr).mpr heWF
  have heSSB : expr.hasShortSyms = true := (expr_hasShortSyms_eq_true_iff expr).mpr heSS
  have hvWFB : v.isWellFormed = true := (val_isWellFormed_eq_true_iff v).mpr hvWF
  have hvSSB : v.hasShortSyms = true := (val_hasShortSyms_eq_true_iff v).mpr hvSS
  have hbeq0 : (proof.z0 == Lang.encodeState (Lang.State.init expr)) = true := beq_self_eq_true _
  have hbeqOut : (proof.zOut == encodeTerminalState v) = true := beq_self_eq_true _
  have hbeqOut' : (encodeTerminalState v == encodeTerminalState v) = true := beq_self_eq_true _
  constructor
  · unfold Lurk.VM.verifyCompressedClaim
    simp only [hNotGe, decide_false, heWFB, heSSB, hvWFB, hvSSB, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, bne, hbeq0, hbeqOut]
    change (match snark.verify pp numCycles (Lang.encodeState (Lang.State.init expr)) with
      | .ok zi => zi == encodeTerminalState v | .error _ => false) = true
    rw [hver]
    exact hbeqOut'
  · unfold Lurk.VM.verifyCompressedClaimChecked
    simp only [hNotGe, heWFB, heSSB, hvWFB, hvSSB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bne, hbeq0, hbeqOut, bind, Except.bind]
    have hsn : proof.snark.verifyChecked pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) =
        Except.ok (encodeTerminalState v) := hverChk
    rw [hsn]
    simp only [hbeqOut', Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]

private theorem verifyCompressedErrorClaim_of_snark_ok {pp : PublicParams 6 Store}
    {snark : CompressedSNARK 6} {numCycles : Nat} {expr : Lang.Expr}
    (hCycles : numCycles < UInt64.size)
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (hver : snark.verify pp numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok (Lang.encodeState Lang.State.errorState))
    (hverChk : snark.verifyChecked pp numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok (Lang.encodeState Lang.State.errorState)) :
    let proof : LurkCompressedProof := {
      snark
      z0 := Lang.encodeState (Lang.State.init expr)
      zOut := Lang.encodeState Lang.State.errorState
      numCycles
    }
    Lurk.VM.verifyCompressedErrorClaim pp proof expr = true ∧
    Lurk.VM.verifyCompressedErrorClaimChecked pp proof expr = .ok () := by
  intro proof
  have hNotGe : ¬ proof.numCycles ≥ UInt64.size := Nat.not_le.mpr hCycles
  have heWFB : expr.isWellFormed = true := (expr_isWellFormed_eq_true_iff expr).mpr heWF
  have heSSB : expr.hasShortSyms = true := (expr_hasShortSyms_eq_true_iff expr).mpr heSS
  have hbeq0 : (proof.z0 == Lang.encodeState (Lang.State.init expr)) = true := beq_self_eq_true _
  have hbeqOut : (proof.zOut == Lang.encodeState Lang.State.errorState) = true := beq_self_eq_true _
  have hbeqOut' : (Lang.encodeState Lang.State.errorState == Lang.encodeState Lang.State.errorState) = true :=
    beq_self_eq_true _
  constructor
  · unfold Lurk.VM.verifyCompressedErrorClaim
    simp only [hNotGe, decide_false, heWFB, heSSB, Bool.not_true, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, bne, hbeq0, hbeqOut]
    change (match snark.verify pp numCycles (Lang.encodeState (Lang.State.init expr)) with
      | .ok zi => zi == Lang.encodeState Lang.State.errorState | .error _ => false) = true
    rw [hver]
    exact hbeqOut'
  · unfold Lurk.VM.verifyCompressedErrorClaimChecked
    simp only [hNotGe, heWFB, heSSB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bne, hbeq0, hbeqOut, bind, Except.bind]
    have hsn : proof.snark.verifyChecked pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) =
        Except.ok (Lang.encodeState Lang.State.errorState) := hverChk
    rw [hsn]
    simp only [hbeqOut', Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]

/-- **End-to-End Lurk-in-Nova Multi-Cycle Compressed Completeness (`lurkMultiStepCircuit rc`)**
(discharging `PedersenHomomorphic` from concrete generator checks via `PedersenBridge`). -/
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
        .ok (Lang.encodeState (st (extraSteps + 1))) := by
  obtain ⟨recSnark, hRecOk, hRecZi, hinv, _, _⟩ :=
    RecursiveSNARK.proveSteps_complete_exact_of_generators hComp
      (lurkMultiStepCircuit_lawful co hCoWF rc)
      hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2
      (fun j => Lang.encodeState (st j)) advs blinds extraSteps
      (fun _ _ => trivial)
      (fun j hj => exactHonestStep_lurkMultiStep hCoWF (hwf j hj) (hss j hj)
        (hsteps j hj) (hNoEq j hj) (hready j hj))
      hNoWrap
  obtain ⟨csSnark, hCompOk, hCsZi, hVer, hVerChk⟩ :=
    CompressedSNARK.prove_complete_of_generators hCompPP
      hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2
      hUPallas hUVesta hinv rand hrand
  rw [hinv.step_eq, hinv.z0_eq, hRecZi] at hVer hVerChk
  exact ⟨recSnark, csSnark, hRecOk, hCompOk, hinv.step_eq, hRecZi, hCsZi.trans hRecZi, hVer, hVerChk⟩

/-- **End-to-End Lurk-in-Nova Multi-Cycle Compressed Completeness (`lurkStepCircuit`, `rc = 1`)**
(discharging `PedersenHomomorphic` from concrete generator checks via `PedersenBridge`). -/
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
        .ok (Lang.encodeState (st (extraSteps + 1))) := by
  obtain ⟨recSnark, hRecOk, hRecZi, hinv, _, _⟩ :=
    RecursiveSNARK.proveSteps_complete_exact_of_generators hComp
      (lurkStepCircuit_lawful co hCoWF)
      hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2
      (fun j => Lang.encodeState (st j)) advs blinds extraSteps
      (fun _ _ => trivial)
      (fun j hj => exactHonestStep_lurkStep hCoWF (hwf j hj) (hss j hj)
        (hstep j hj) (hNoEq j hj) (hready j hj))
      hNoWrap
  obtain ⟨csSnark, hCompOk, hCsZi, hVer, hVerChk⟩ :=
    CompressedSNARK.prove_complete_of_generators hCompPP
      hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2
      hUPallas hUVesta hinv rand hrand
  rw [hinv.step_eq, hinv.z0_eq, hRecZi] at hVer hVerChk
  exact ⟨recSnark, csSnark, hRecOk, hCompOk, hinv.step_eq, hRecZi, hCsZi.trans hRecZi, hVer, hVerChk⟩

/-- **End-to-End Lurk-in-Nova `verifyCompressedClaim` / `verifyCompressedClaimChecked` Completeness
(`lurkMultiStepCircuit rc`)** with zero abstract `PedersenHomomorphic` hypotheses. -/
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
      Lurk.VM.verifyCompressedClaimChecked pp proof expr v = .ok () := by
  obtain ⟨recSnark, csSnark, hRecOk, hCompOk, hSteps, hRecZi, _, hver, hverChk⟩ :=
    lurkMultiStep_compressed_prove_complete rc hComp hCompPP
      hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2 hUPallas hUVesta
      co hCoWF st advs blinds extraSteps hwf hss hsteps hNoEq hready hNoWrap rand hrand
  rw [hst0] at hRecOk hver hverChk
  rw [hstEnd] at hRecZi hver hverChk
  have hCompress := compressProof_of_ok (z0 := Lang.encodeState (Lang.State.init expr)) hSteps hRecZi hCycles hCompOk
  have ⟨hv1, hv2⟩ := verifyCompressedClaim_of_snark_ok hCycles heWF heSS hvWF hvSS hver hverChk
  exact ⟨⟨recSnark, Lang.encodeState (Lang.State.init expr), encodeTerminalState v, extraSteps + 1⟩,
    ⟨csSnark, Lang.encodeState (Lang.State.init expr), encodeTerminalState v, extraSteps + 1⟩,
    hRecOk, hCompress, rfl, rfl, rfl, hv1, hv2⟩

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
Completeness (`lurkMultiStepCircuit rc`)** with zero abstract `PedersenHomomorphic` hypotheses. -/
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
      Lurk.VM.verifyCompressedErrorClaimChecked pp proof expr = .ok () := by
  obtain ⟨recSnark, csSnark, hRecOk, hCompOk, hSteps, hRecZi, _, hver, hverChk⟩ :=
    lurkMultiStep_compressed_prove_complete rc hComp hCompPP
      hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2 hUPallas hUVesta
      co hCoWF st advs blinds extraSteps hwf hss hsteps hNoEq hready hNoWrap rand hrand
  rw [hst0] at hRecOk hver hverChk
  rw [hstEnd] at hRecZi hver hverChk
  have hCompress := compressProof_of_ok (z0 := Lang.encodeState (Lang.State.init expr)) hSteps hRecZi hCycles hCompOk
  have ⟨hv1, hv2⟩ := verifyCompressedErrorClaim_of_snark_ok hCycles heWF heSS hver hverChk
  exact ⟨⟨recSnark, Lang.encodeState (Lang.State.init expr), Lang.encodeState Lang.State.errorState,
      extraSteps + 1⟩,
    ⟨csSnark, Lang.encodeState (Lang.State.init expr), Lang.encodeState Lang.State.errorState,
      extraSteps + 1⟩,
    hRecOk, hCompress, rfl, rfl, rfl, hv1, hv2⟩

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
(`lurkStepCircuit`, `rc = 1`)** with zero abstract `PedersenHomomorphic` hypotheses. -/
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
      Lurk.VM.verifyCompressedClaimChecked pp proof expr v = .ok () := by
  obtain ⟨recSnark, csSnark, hRecOk, hCompOk, hSteps, hRecZi, _, hver, hverChk⟩ :=
    lurkStep_compressed_prove_complete hComp hCompPP
      hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2 hUPallas hUVesta
      co hCoWF st advs blinds extraSteps hwf hss hstep hNoEq hready hNoWrap rand hrand
  rw [hst0] at hRecOk hver hverChk
  rw [hstEnd] at hRecZi hver hverChk
  have hCompress := compressProof_of_ok (z0 := Lang.encodeState (Lang.State.init expr)) hSteps hRecZi hCycles hCompOk
  have ⟨hv1, hv2⟩ := verifyCompressedClaim_of_snark_ok hCycles heWF heSS hvWF hvSS hver hverChk
  exact ⟨⟨recSnark, Lang.encodeState (Lang.State.init expr), encodeTerminalState v, extraSteps + 1⟩,
    ⟨csSnark, Lang.encodeState (Lang.State.init expr), encodeTerminalState v, extraSteps + 1⟩,
    hRecOk, hCompress, rfl, rfl, rfl, hv1, hv2⟩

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
Completeness (`lurkStepCircuit`, `rc = 1`)** with zero abstract `PedersenHomomorphic` hypotheses. -/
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
      Lurk.VM.verifyCompressedErrorClaimChecked pp proof expr = .ok () := by
  obtain ⟨recSnark, csSnark, hRecOk, hCompOk, hSteps, hRecZi, _, hver, hverChk⟩ :=
    lurkStep_compressed_prove_complete hComp hCompPP
      hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2 hUPallas hUVesta
      co hCoWF st advs blinds extraSteps hwf hss hstep hNoEq hready hNoWrap rand hrand
  rw [hst0] at hRecOk hver hverChk
  rw [hstEnd] at hRecZi hver hverChk
  have hCompress := compressProof_of_ok (z0 := Lang.encodeState (Lang.State.init expr)) hSteps hRecZi hCycles hCompOk
  have ⟨hv1, hv2⟩ := verifyCompressedErrorClaim_of_snark_ok hCycles heWF heSS hver hverChk
  exact ⟨⟨recSnark, Lang.encodeState (Lang.State.init expr), Lang.encodeState Lang.State.errorState,
      extraSteps + 1⟩,
    ⟨csSnark, Lang.encodeState (Lang.State.init expr), Lang.encodeState Lang.State.errorState,
      extraSteps + 1⟩,
    hRecOk, hCompress, rfl, rfl, rfl, hv1, hv2⟩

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
