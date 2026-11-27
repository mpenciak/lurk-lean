module

public import LurkProofs.VM.StepSoundness
public import LurkProofs.Nova.StepContract
public import LurkProofs.Nova.Augmented
public import LurkProofs.Nova.IVC
public import LurkProofs.Nova.PedersenBridge

/-!
# End-to-End Lurk-in-Nova IVC Composition (`AUD-31`, `D88`)

Connects the verified Lurk CEK step circuits (`lurkStepCircuit` for `rc = 1` and
`lurkMultiStepCircuit rc` for arbitrary `rc ≥ 1`) directly to the verified Pallas/Vesta Nova IVC
stack (`LurkProofs.Nova.{StepContract,Augmented,IVC}`):

1. **Section 1 — Direct Relocation & Aux-Only Causality Bridge (`Reloc.* → Nova.*`)**:
   Derives `Lurk.Nova.OpsNoPub`, `Lurk.Nova.OpsAuxOnlyCausal`, and `.pub`-free output bounds for
   `lurkStepBody` and `lurkMultiStepBody` directly from the `.causal true` mode of
   `VMWP.lurkStepBody_vmTriple`, replacing the legacy `RelocMode` duplication.
2. **Section 2 — `LawfulStepCircuit`, `lurkStepCircuit ↔ lurkMultiStepCircuit 1`, and Setup Bridges**:
   - `lurkStepCircuit_lawful`, `lurkMultiStepCircuit_lawful`, `validateNoPub_ok`, `setup*`, and
     `compilePrimaryAugmented_sound`.
   - Equivalence bridging `lurkStepCircuit` and `lurkMultiStepCircuit 1` (`LurkStepBodyRel`,
     `LurkStepWitnessCollision`, `ExactHonestStep`, `CEK.Steps`, `cekEqTraceQueries`).
3. **Section 3 — Shared Claim Abstractions**:
   - `LurkStepMode`, `ClaimTarget := Option Lang.Val`, `MatchesClaimTarget`,
     `ValidNovaGenerators`, `ValidNovaCompressionGenerators`, and unified `VerifyIVCClaim`
     using the canonical `LurkProofs.Lang.cek_steps_terminal_has_val`.
4. **Section 4 — Master IVC Soundness & Corollaries**:
   - Proves the master IVC soundness theorem `lurk_ivc_verifyClaim_sound_master` and derives all
     8 public IVC claim soundness theorems as 3–5 line corollaries.
5. **Section 5 — Master IVC Completeness & Corollaries**:
   - Proves the master IVC completeness theorem `lurk_ivc_verifyClaim_complete_master` (via
     `ExactHonestStep` + `PedersenBridge`, without `StepDeterministic`) and derives all 8 public
     IVC claim completeness theorems as 3–5 line corollaries.
-/

@[expose] public section

namespace LurkProofs.VM

open Lurk Lurk.VM Lurk.Nova
open scoped Std.WP VMWP

/-! ## Section 1: Direct Relocation & Aux-Only Causality Bridge (`Reloc.* → Nova.*`) -/

section RelocBridge

private theorem lin_noPub_iff_linHasPub_eq_false {F : Type} (l : Lin F) :
    l.noPub ↔ linHasPub l = false := by
  induction l with
  | var v => cases v <;> simp [Lin.noPub, linHasPub]
  | const _ => simp [Lin.noPub, linHasPub]
  | add a b iha ihb => simp [Lin.noPub, linHasPub, Bool.or_eq_false_iff, iha, ihb]
  | sub a b iha ihb => simp [Lin.noPub, linHasPub, Bool.or_eq_false_iff, iha, ihb]
  | neg a iha => simp [Lin.noPub, linHasPub, iha]
  | scale _ a iha => simp [Lin.noPub, linHasPub, iha]

private theorem relocOpsNoPub_to_nova {F H : Type} {ops : List (Op F H)}
    (h : Lurk.Reloc.OpsNoPub ops) : Lurk.Nova.OpsNoPub ops := by
  induction ops with
  | nil => exact Lurk.Nova.opsNoPub_nil
  | cons op rest ih =>
    rcases h with ⟨hop, hrest⟩
    refine (Lurk.Nova.opsNoPub_cons op rest).mpr ⟨?_, ih hrest⟩
    cases op with
    | enforce a b c l =>
      rcases hop with ⟨ha, hb, hc⟩
      simp only [opHasPub_enforce, Bool.or_eq_false_iff]
      exact ⟨⟨(lin_noPub_iff_linHasPub_eq_false a).mp ha,
              (lin_noPub_iff_linHasPub_eq_false b).mp hb⟩,
             (lin_noPub_iff_linHasPub_eq_false c).mp hc⟩
    | alloc _ | allocN _ _ | enter _ | exit | fail _ => rfl

private theorem relocOpsAuxOnlyCausal_to_nova {F H : Type} {n : Nat} {ops : List (Op F H)}
    (h : Lurk.Reloc.OpsAuxOnlyCausal n ops) : Lurk.Nova.OpsAuxOnlyCausal n ops := by
  induction ops generalizing n with
  | nil => trivial
  | cons op rest ih =>
    cases op with
    | alloc _ => exact ⟨h.1, ih h.2⟩
    | allocN _ _ => exact ⟨h.1, ih h.2⟩
    | enforce _ _ _ _ | enter _ | exit | fail _ => exact ih h

private theorem lurkStepBody_reloc {H : Type} (proj : H → Store) (n : Nat)
    (zIn : Vector (Lin VestaFp) 6)
    (hzi : ∀ (i : Nat) (hi : i < 6), zIn[i].auxBelow n ∧ linHasPub zIn[i] = false) :
    Lurk.Nova.OpsNoPub ((lurkStepBody proj zIn).ops n) ∧
    Lurk.Nova.OpsAuxOnlyCausal n ((lurkStepBody proj zIn).ops n) ∧
    ∀ (i : Nat) (hi : i < 6),
      ((lurkStepBody proj zIn).output n)[i].auxBelow (n + (lurkStepBody proj zIn).size n) ∧
      linHasPub ((lurkStepBody proj zIn).output n)[i] = false := by
  have hpre : AllWires.all (T := Vec 6) (Lin.wfBelow true n) zIn := by
    intro i hi
    exact ⟨(lin_noPub_iff_linHasPub_eq_false _).mpr (hzi i hi).2, (hzi i hi).1⟩
  have ht := (VMWP.lurkStepBody_vmTriple proj zIn
    (fun out _ m => AllWires.all (T := Vec 6) (Lin.wfBelow true m) out)
    Std.WP.EStackEnd.mk).1 (.causal true) n ⟨hpre, fun _ _ _ hout => hout⟩
  rcases ht with ⟨hnp, haux, hout⟩
  refine ⟨relocOpsNoPub_to_nova hnp, relocOpsAuxOnlyCausal_to_nova haux, fun i hi => ?_⟩
  exact ⟨(hout i hi).2, (lin_noPub_iff_linHasPub_eq_false _).mp (hout i hi).1⟩

private theorem lurkMultiStepBody_reloc {H : Type} (proj : H → Store) :
    ∀ (rc n : Nat) (zIn : Vector (Lin VestaFp) 6),
      (∀ (i : Nat) (hi : i < 6), zIn[i].auxBelow n ∧ linHasPub zIn[i] = false) →
      Lurk.Nova.OpsNoPub ((lurkMultiStepBody proj rc zIn).ops n) ∧
      Lurk.Nova.OpsAuxOnlyCausal n ((lurkMultiStepBody proj rc zIn).ops n) ∧
      ∀ (i : Nat) (hi : i < 6),
        ((lurkMultiStepBody proj rc zIn).output n)[i].auxBelow
          (n + (lurkMultiStepBody proj rc zIn).size n) ∧
        linHasPub ((lurkMultiStepBody proj rc zIn).output n)[i] = false
  | 0, n, zIn, hzi => by
    simp only [lurkMultiStepBody, opsNoPub_pure, opsAuxOnlyCausal_pure, Circuit.output_pure,
      Circuit.size_pure, Nat.add_zero, true_and]
    exact hzi
  | k + 1, n, zIn, hzi => by
    have ⟨hnp1, haux1, hout1⟩ := lurkStepBody_reloc proj n zIn hzi
    have ⟨hnp2, haux2, hout2⟩ := lurkMultiStepBody_reloc proj k
      (n + (lurkStepBody proj zIn).size n) ((lurkStepBody proj zIn).output n) hout1
    simp only [lurkMultiStepBody, opsNoPub_bind, opsNoPub_scope, opsAuxOnlyCausal_bind,
      opsAuxOnlyCausal_scope, Circuit.output_bind, output_scope, Circuit.size_bind, size_scope]
    refine ⟨⟨hnp1, hnp2⟩, ⟨haux1, haux2⟩, ?_⟩
    rw [← Nat.add_assoc]
    exact hout2

end RelocBridge

/-! ## Section 2: `LawfulStepCircuit`, `rc = 1` Equivalence, and Setup Bridges -/

section LawfulStep

/-- `lurkStepCircuit` (`rc = 1`) satisfies Nova's `LawfulStepCircuit` contract (`AUD-22`, `AUD-31`)
against `lurkStepBodySpec id co` for any well-formed commitment oracle `co`. -/
theorem lurkStepCircuit_lawful (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co) :
    Lurk.Nova.LawfulStepCircuit lurkStepCircuit (lurkStepBodySpec id co) where
  verified proj := lurkStepBody_verified proj co hCoWF
  noPub_ops proj n zIn hzi := (lurkStepBody_reloc proj n zIn hzi).1
  noPub_out proj n zIn hzi i hi := ((lurkStepBody_reloc proj n zIn hzi).2.2 i hi).2
  auxOnlyCausal proj n zIn hzi := (lurkStepBody_reloc proj n zIn hzi).2.1

/-- `lurkMultiStepCircuit rc` (`rc` CEK frames per Nova cycle) satisfies Nova's `LawfulStepCircuit`
contract (`AUD-22`, `AUD-31`) against `lurkMultiStepBodySpec id co rc` for any well-formed
commitment oracle `co`. -/
theorem lurkMultiStepCircuit_lawful (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (rc : Nat) :
    Lurk.Nova.LawfulStepCircuit (lurkMultiStepCircuit rc) (lurkMultiStepBodySpec id co rc) where
  verified proj := lurkMultiStepBody_verified proj co hCoWF rc
  noPub_ops proj n zIn hzi := (lurkMultiStepBody_reloc proj rc n zIn hzi).1
  noPub_out proj n zIn hzi i hi := ((lurkMultiStepBody_reloc proj rc n zIn hzi).2.2 i hi).2
  auxOnlyCausal proj n zIn hzi := (lurkMultiStepBody_reloc proj rc n zIn hzi).2.1

/-- Empty commitment oracle is trivially well-formed (useful for pure syntactic corollaries). -/
theorem commOracle_empty_wf : CommOracle.WellFormed (fun _ => none) :=
  And.intro (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)

/-- `lurkStepCircuit` unconditionally passes Nova's build-time `validateNoPub` check. -/
theorem lurkStepCircuit_validateNoPub_ok : lurkStepCircuit.validateNoPub = .ok () :=
  (lurkStepCircuit_lawful (fun _ => none) commOracle_empty_wf).validateNoPub_ok

/-- `lurkMultiStepCircuit rc` unconditionally passes Nova's build-time `validateNoPub` check. -/
theorem lurkMultiStepCircuit_validateNoPub_ok (rc : Nat) :
    (lurkMultiStepCircuit rc).validateNoPub = .ok () :=
  (lurkMultiStepCircuit_lawful (fun _ => none) commOracle_empty_wf rc).validateNoPub_ok

/-- Successful `Lurk.VM.setup` produces `CompiledPublicParams lurkStepCircuit pp`. -/
theorem lurkStep_setup_compiled {pp : Lurk.Nova.PublicParams 6 Store}
    (h : Lurk.VM.setup = .ok pp) :
    Lurk.Nova.CompiledPublicParams lurkStepCircuit pp :=
  Lurk.Nova.PublicParams.setupWithAdvice_compiled
    (lurkStepCircuit_lawful (fun _ => none) commOracle_empty_wf) h

/-- Successful `Lurk.VM.setupWithRC rc` ensures `0 < rc` and produces
`CompiledPublicParams (lurkMultiStepCircuit rc) pp`. -/
theorem lurkMultiStep_setupWithRC_compiled {rc : Nat} {pp : Lurk.Nova.PublicParams 6 Store}
    (h : Lurk.VM.setupWithRC rc = .ok pp) :
    0 < rc ∧ Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp := by
  unfold Lurk.VM.setupWithRC at h
  by_cases hrc : rc == 0
  · simp [hrc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hrc, Bool.false_eq_true, ↓reduceIte] at h
    have hpos : 0 < rc := by
      cases rc with
      | zero => simp at hrc
      | succ _ => exact Nat.succ_pos _
    exact ⟨hpos, Lurk.Nova.PublicParams.setupWithAdvice_compiled
      (lurkMultiStepCircuit_lawful (fun _ => none) commOracle_empty_wf rc) h⟩

/-- Direct Primary augmented-circuit soundness bridge for `lurkStepCircuit` via
`compilePrimaryAugmented_sound`. -/
theorem lurkStepCircuit_compilePrimaryAugmented_sound
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {c : Compiled VestaFp (Lurk.Nova.PrimaryAdvice 6 Store)}
    (hcomp : Lurk.Nova.compilePrimaryAugmented lurkStepCircuit = .ok c)
    {aux : Array VestaFp} {pubIO : Vector VestaFp 2}
    (haux : aux.size = c.shape.numAux)
    (hsat : c.shape.isSat (R1CS.assemble aux (PubShape.encodePub (T := Vec 2) pubIO)) = true) :
    Lurk.Nova.primaryAugmentedProp (lurkStepBodySpec id co) pubIO :=
  Lurk.Nova.compilePrimaryAugmented_sound (lurkStepCircuit_lawful co hCoWF) hcomp haux hsat

/-- Direct Primary augmented-circuit soundness bridge for `lurkMultiStepCircuit rc` via
`compilePrimaryAugmented_sound`. -/
theorem lurkMultiStepCircuit_compilePrimaryAugmented_sound
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co) (rc : Nat)
    {c : Compiled VestaFp (Lurk.Nova.PrimaryAdvice 6 Store)}
    (hcomp : Lurk.Nova.compilePrimaryAugmented (lurkMultiStepCircuit rc) = .ok c)
    {aux : Array VestaFp} {pubIO : Vector VestaFp 2}
    (haux : aux.size = c.shape.numAux)
    (hsat : c.shape.isSat (R1CS.assemble aux (PubShape.encodePub (T := Vec 2) pubIO)) = true) :
    Lurk.Nova.primaryAugmentedProp (lurkMultiStepBodySpec id co rc) pubIO :=
  Lurk.Nova.compilePrimaryAugmented_sound (lurkMultiStepCircuit_lawful co hCoWF rc) hcomp haux hsat

end LawfulStep

/-! ## Section 3: `lurkStepCircuit ↔ lurkMultiStepCircuit 1` & Shared Claim Abstractions -/

section SharedAbstractions

/-- Concrete finite-query Lurk Poseidon lane-1 collision witnessed by an actual satisfying
`lurkMultiStepBody proj' rc` witness at a reachable state `stK`. -/
def LurkMultiStepWitnessCollision (rc : Nat) (co' : Lang.CommOracle) (stK : Lang.State) : Prop :=
  ∃ (H' : Type) (proj' : H' → Store) (n : Nat) (zInW : Vector (Lin VestaFp) 6) (env : Env VestaFp),
    ConstraintsHold env ((lurkMultiStepBody proj' rc zInW).ops n) ∧
    HasLane1Collision
      (stateQueries stK ++ oracleStepQueries co' stK ++
        circuitPoseidonQueries env ((lurkMultiStepBody proj' rc zInW).ops n))

/-- Concrete finite-query Lurk Poseidon lane-1 collision witnessed by an actual satisfying
`lurkStepBody proj'` witness at a reachable state `stK`. -/
def LurkStepWitnessCollision (co' : Lang.CommOracle) (stK : Lang.State) : Prop :=
  ∃ (H' : Type) (proj' : H' → Store) (n : Nat) (zInW : Vector (Lin VestaFp) 6) (env : Env VestaFp),
    ConstraintsHold env ((lurkStepBody proj' zInW).ops n) ∧
    HasLane1Collision
      (stateQueries stK ++ oracleStepQueries co' stK ++
        circuitPoseidonQueries env ((lurkStepBody proj' zInW).ops n))

/-- Concrete Nova IVC hash collision (either Primary or Secondary) witnessed at some cycle
`1 ≤ stepIdx ≤ numCycles`. -/
def NovaIVCHashCollision (numCycles : Nat) : Prop :=
  (∃ (stepIdx : Nat) (expected extracted : IVCStateHashInput 6 2 4 VestaFp),
    (1 ≤ stepIdx ∧ stepIdx ≤ numCycles) ∧ Lurk.Nova.PrimaryHashCollision expected extracted) ∨
  (∃ (stepIdx : Nat) (expected extracted : IVCStateHashInput 0 2 4 PallasFp),
    (1 ≤ stepIdx ∧ stepIdx ≤ numCycles) ∧ Lurk.Nova.SecondaryHashCollision expected extracted)

/-- Exact honest completeness of `step.synthesize` at a concrete `(adv, z, zNext)` transition (`D78`),
re-exported from `Lurk.Nova.ExactHonestStep`. -/
abbrev ExactHonestStep {arity : Nat} {UserH : Type}
    (step : StepCircuitWithAdvice arity UserH)
    (adv : UserH) (z zNext : Vector VestaFp arity) : Prop :=
  Lurk.Nova.ExactHonestStep step adv z zNext

/-! ### `lurkStepCircuit` ↔ `lurkMultiStepCircuit 1` Equivalence -/

private theorem extractPoseidon5At_append_exit {H : Type} (env : Env VestaFp)
    (ops : List (Op VestaFp H)) :
    extractPoseidon5At env (ops ++ [.exit]) = extractPoseidon5At env ops := by
  unfold extractPoseidon5At
  rw [enforceAs_append]
  simp [enforceAs]

private theorem circuitPoseidonQueries_append_exit {H : Type} (env : Env VestaFp)
    (ops : List (Op VestaFp H)) :
    circuitPoseidonQueries env (ops ++ [.exit]) = circuitPoseidonQueries env ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append]
    cases op with
    | enter name =>
      simp only [circuitPoseidonQueries]
      split
      · rw [extractPoseidon5At_append_exit, ih]
      · exact ih
    | _ => exact ih

theorem lurkMultiStepBody_one_constraintsHold_iff {H : Type} (proj : H → Store)
    (n : Nat) (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6) :
    ConstraintsHold env ((lurkMultiStepBody proj 1 zIn).ops n) ↔
    ConstraintsHold env ((lurkStepBody proj zIn).ops n) := by
  simp [lurkMultiStepBody, ops_scope]

theorem lurkMultiStepBody_one_honest_iff {H : Type} (proj : H → Store)
    (n : Nat) (h : H) (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6) :
    Honest h env n ((lurkMultiStepBody proj 1 zIn).ops n) ↔
    Honest h env n ((lurkStepBody proj zIn).ops n) := by
  simp [lurkMultiStepBody, ops_scope]

theorem lurkMultiStepBody_one_output {H : Type} (proj : H → Store)
    (n : Nat) (zIn : Vector (Lin VestaFp) 6) :
    (lurkMultiStepBody proj 1 zIn).output n = (lurkStepBody proj zIn).output n := by
  simp [lurkMultiStepBody, output_scope]

theorem lurkMultiStepBody_one_queries {H : Type} (proj : H → Store)
    (n : Nat) (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6) :
    circuitPoseidonQueries env ((lurkMultiStepBody proj 1 zIn).ops n) =
    circuitPoseidonQueries env ((lurkStepBody proj zIn).ops n) := by
  simp only [lurkMultiStepBody, Circuit.ops_bind, ops_scope, Circuit.ops_pure, List.append_nil]
  change circuitPoseidonQueries env (((lurkStepBody proj zIn).ops n) ++ [.exit]) = _
  exact circuitPoseidonQueries_append_exit env ((lurkStepBody proj zIn).ops n)

/-- Semantic equivalence bridging `LurkStepBodyRel` (`rc = 1`) and `LurkMultiStepBodyRel 1`. -/
theorem lurkStepBodyRel_iff_multiStep_one (zIn zOut : Vector VestaFp 6) :
    LurkStepBodyRel zIn zOut ↔ LurkMultiStepBodyRel 1 zIn zOut := by
  constructor <;> rintro ⟨H', proj', n, zInW, env, hzIn, hc, hout⟩
  · exact ⟨H', proj', n, zInW, env, hzIn,
      (lurkMultiStepBody_one_constraintsHold_iff proj' n env zInW).mpr hc,
      by rw [lurkMultiStepBody_one_output]; exact hout⟩
  · exact ⟨H', proj', n, zInW, env, hzIn,
      (lurkMultiStepBody_one_constraintsHold_iff proj' n env zInW).mp hc,
      by rw [← lurkMultiStepBody_one_output]; exact hout⟩

/-- Witness-collision equivalence bridging `LurkStepWitnessCollision` (`rc = 1`) and
`LurkMultiStepWitnessCollision 1`. -/
theorem lurkStepWitnessCollision_iff_multiStep_one (co' : Lang.CommOracle) (stK : Lang.State) :
    LurkStepWitnessCollision co' stK ↔ LurkMultiStepWitnessCollision 1 co' stK := by
  constructor <;> rintro ⟨H', proj', n, zInW, env, hc, hcol⟩
  · refine ⟨H', proj', n, zInW, env,
      (lurkMultiStepBody_one_constraintsHold_iff proj' n env zInW).mpr hc, ?_⟩
    rwa [lurkMultiStepBody_one_queries]
  · refine ⟨H', proj', n, zInW, env,
      (lurkMultiStepBody_one_constraintsHold_iff proj' n env zInW).mp hc, ?_⟩
    rwa [← lurkMultiStepBody_one_queries]

/-- `ExactHonestStep` equivalence bridging `lurkStepCircuit` (`rc = 1`) and
`lurkMultiStepCircuit 1`. -/
theorem exactHonestStep_lurkStep_iff_multiStep_one (adv : Store) (z zNext : Vector VestaFp 6) :
    ExactHonestStep lurkStepCircuit adv z zNext ↔
    ExactHonestStep (lurkMultiStepCircuit 1) adv z zNext := by
  constructor <;> intro hex H proj n h env zi hproj hzi hh
  · obtain ⟨hc, hout⟩ := hex proj n h env zi hproj hzi
      ((lurkMultiStepBody_one_honest_iff proj n h env zi).mp hh)
    exact ⟨(lurkMultiStepBody_one_constraintsHold_iff proj n env zi).mpr hc,
      by simpa [lurkMultiStepCircuit, lurkStepCircuit, lurkMultiStepBody_one_output] using hout⟩
  · obtain ⟨hc, hout⟩ := hex proj n h env zi hproj hzi
      ((lurkMultiStepBody_one_honest_iff proj n h env zi).mpr hh)
    exact ⟨(lurkMultiStepBody_one_constraintsHold_iff proj n env zi).mp hc,
      by simpa [lurkMultiStepCircuit, lurkStepCircuit, lurkMultiStepBody_one_output] using hout⟩

theorem cek_steps_one_iff_step? {co : Lang.CommOracle} {st st' : Lang.State} :
    Lang.CEK.Steps co 1 st st' ↔ Lang.CEK.step? co st = some st' := by
  constructor
  · intro h; cases h with
    | step hs hrest => cases hrest; exact hs
  · intro h; exact Lang.CEK.Steps.step h (Lang.CEK.Steps.refl st')

theorem cekEqTraceQueries_one (co : Lang.CommOracle) (st : Lang.State) :
    cekEqTraceQueries co 1 st = eqStepQueries st := by
  unfold cekEqTraceQueries
  cases Lang.CEK.step? co st <;> simp [cekEqTraceQueries]

/-! ### Step Mode, Claim Target, and Bundled Nova Generator Hypotheses -/

/-- Selects either the single-frame circuit `lurkStepCircuit` (`rc = 1`) or the batched
`rc`-frame circuit `lurkMultiStepCircuit rc`. -/
inductive LurkStepMode where
  | single
  | multi (rc : Nat)

def LurkStepMode.rc : LurkStepMode → Nat
  | .single => 1
  | .multi rc => rc

def LurkStepMode.circuit : LurkStepMode → StepCircuitWithAdvice 6 Store
  | .single => lurkStepCircuit
  | .multi rc => lurkMultiStepCircuit rc

def LurkStepMode.spec (co : Lang.CommOracle) : LurkStepMode → Spec VestaFp Store (Vec 6) (Vec 6)
  | .single => lurkStepBodySpec id co
  | .multi rc => lurkMultiStepBodySpec id co rc

def LurkStepMode.witnessCollision : LurkStepMode → Lang.CommOracle → Lang.State → Prop
  | .single => LurkStepWitnessCollision
  | .multi rc => LurkMultiStepWitnessCollision rc

theorem LurkStepMode.lawful (mode : LurkStepMode) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co) :
    Lurk.Nova.LawfulStepCircuit mode.circuit (mode.spec co) := by
  cases mode with
  | single => exact lurkStepCircuit_lawful co hCoWF
  | multi rc => exact lurkMultiStepCircuit_lawful co hCoWF rc

/-- Unified claim target for Lurk evaluation proofs: `some v` for a value claim and `none` for an
error claim. -/
abbrev ClaimTarget := Option Lang.Val

def ClaimTarget.WellFormed : ClaimTarget → Prop
  | some v => Lang.Val.WellFormed v
  | none => True

def ClaimTarget.ShortSyms : ClaimTarget → Prop
  | some v => Val.ShortSyms v
  | none => True

def ClaimTarget.toState : ClaimTarget → Lang.State
  | some v => ⟨.expr (.val v), [], .terminal⟩
  | none => Lang.State.errorState

def ClaimTarget.encodeOut : ClaimTarget → Vector VestaFp 6
  | some v => encodeTerminalState v
  | none => Lang.encodeState Lang.State.errorState

theorem ClaimTarget.encodeOut_eq_encodeState (target : ClaimTarget) :
    target.encodeOut = Lang.encodeState target.toState := by
  cases target <;> rfl

/-- Unified semantic outcome of a verified Lurk claim against `target : ClaimTarget`.
For `some v`: either `BigStep co' [] expr (.val v)` or a finite-query collision on
`valQueries vActual ++ valQueries v`. For `none`: `BigStep co' [] expr .err` (zero extra
terminal collision disjunct). -/
def MatchesClaimTarget (co' : Lang.CommOracle) (expr : Lang.Expr) : ClaimTarget → Prop
  | some v =>
      LurkProofs.Lang.BigStep co' [] expr (.val v) ∨
      (∃ vActual : Lang.Val, Lang.Val.WellFormed vActual ∧ Val.ShortSyms vActual ∧
        LurkProofs.Lang.BigStep co' [] expr (.val vActual) ∧
        HasLane1Collision (valQueries vActual ++ valQueries v))
  | none => LurkProofs.Lang.BigStep co' [] expr .err

/-- Unified terminal-state classifier bridging a `CEK.Steps` endpoint whose encoding equals
`target.encodeOut` to `MatchesClaimTarget`, using canonical
`LurkProofs.Lang.cek_steps_terminal_has_val`. -/
theorem cek_terminal_matches_claimTarget {co' : Lang.CommOracle} {steps : Nat}
    {expr : Lang.Expr} {target : ClaimTarget} {stEnd : Lang.State}
    (htWF : target.WellFormed) (htSS : target.ShortSyms)
    (hwfE : State.WellFormed stEnd) (hssE : State.ShortSyms stEnd)
    (hsteps : Lang.CEK.Steps co' steps (Lang.State.init expr) stEnd)
    (hz : target.encodeOut = Lang.encodeState stEnd) :
    MatchesClaimTarget co' expr target := by
  cases target with
  | none =>
    have hstErr : stEnd = Lang.State.errorState := encodeState_eq_errorState hz.symm
    subst hstErr
    exact LurkProofs.Lang.BigStep.ofCEK_err hsteps
  | some v =>
    have heqVec : Lang.encodeState stEnd =
        #v[(Lang.encodeVal v).tag, (Lang.encodeVal v).hash, Tag.envEmpty, 0, Tag.terminal, 0] := by
      simpa [ClaimTarget.encodeOut, encodeTerminalState, Lang.encodeState, Lang.encodeControl,
        Lang.encodeExpr, Lang.encodeEnv, Lang.encodeCont, envEmptyPtr, terminalPtr] using hz.symm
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
    obtain ⟨vActual, hvCtrl⟩ := LurkProofs.Lang.cek_steps_terminal_has_val
      (s1 := Lang.State.init expr) (Or.inr (Or.inr trivial)) (fun h => by cases h) hsteps hkTerm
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
    rcases encodeVal_eq_imp_eq_or_collision hwfE.1 htWF hssE.1 htSS hvPtrEq with rfl | hcol
    · exact Or.inl hbig
    · exact Or.inr ⟨vActual, hwfE.1, hssE.1, hbig, hcol⟩

/-- Bundled concrete generator-validity and Pasta curve group-order hypotheses required to
discharge `PedersenHomomorphic` on both `pp.ckPrimary` (Pallas) and `pp.ckSecondary` (Vesta) via
`LurkProofs.Nova.PedersenBridge`. -/
structure ValidNovaGenerators (pp : PublicParams 6 Store) : Prop where
  gensPrimary : ∀ i (hi : i < pp.ckPrimary.gens.size), pp.ckPrimary.gens[i].isOnCurve = true
  hPrimary : pp.ckPrimary.h.isOnCurve = true
  usizePrimary : pp.ckPrimary.gens.size * 64 < USize.size
  orderPrimary : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
    Pasta.q • P.toWeierstrass hP = 0
  gensSecondary : ∀ i (hi : i < pp.ckSecondary.gens.size), pp.ckSecondary.gens[i].isOnCurve = true
  hSecondary : pp.ckSecondary.h.isOnCurve = true
  usizeSecondary : pp.ckSecondary.gens.size * 64 < USize.size
  orderSecondary : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
    Pasta.p • P.toWeierstrass hP = 0

/-- Extended generator-validity bundle for `CompressedSNARK` completeness (`pp.isValidForCompression`,
`ValidNovaGenerators pp`, and IPA `deriveU?` existence on both curves). -/
structure ValidNovaCompressionGenerators (pp : PublicParams 6 Store) : Prop extends
    ValidNovaGenerators pp where
  isValidForCompression : pp.isValidForCompression = true
  uPallas : Pallas.IPA.deriveU?.isSome = true
  uVesta : Vesta.IPA.deriveU?.isSome = true

/-- Unified IVC claim verification predicate factoring value (`some v`) vs. error (`none`) and
unchecked (`false`) vs. checked (`true`) verification. -/
def VerifyIVCClaim (checked : Bool) (target : ClaimTarget)
    (pp : PublicParams 6 Store) (proof : LurkProof) (expr : Lang.Expr) : Prop :=
  match checked, target with
  | false, some v => Lurk.VM.verifyClaim pp proof expr v = true
  | true,  some v => Lurk.VM.verifyClaimChecked pp proof expr v = .ok ()
  | false, none   => Lurk.VM.verifyErrorClaim pp proof expr = true
  | true,  none   => Lurk.VM.verifyErrorClaimChecked pp proof expr = .ok ()

private theorem verifyIVCClaim_unpack {checked : Bool} {target : ClaimTarget}
    {pp : PublicParams 6 Store} {proof : LurkProof} {expr : Lang.Expr}
    (h : VerifyIVCClaim checked target pp proof expr) :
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
      unfold VerifyIVCClaim Lurk.VM.verifyClaim at h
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
               (val_hasShortSyms_eq_true_iff v).mp h4, hz0, hzOut, rfl⟩
    | none =>
      unfold VerifyIVCClaim Lurk.VM.verifyErrorClaim at h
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
               (expr_hasShortSyms_eq_true_iff expr).mp h2, trivial, trivial, hz0, hzOut, rfl⟩
  | true =>
    cases target with
    | some v =>
      unfold VerifyIVCClaim Lurk.VM.verifyClaimChecked at h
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
                  | error _ => rw [hsn] at h; cases h
                  | ok zi =>
                    rw [hsn] at h
                    cases h7 : (zi == encodeTerminalState v)
                    · simp [h7, throw, throwThe, MonadExceptOf.throw] at h
                    · have hzi : zi = encodeTerminalState v := beq_iff_eq.mp h7
                      subst hzi
                      have ⟨_, hvp, hziEq⟩ :=
                        (Lurk.Nova.RecursiveSNARK.verifyChecked_eq_ok_iff ..).mp hsn
                      exact ⟨(expr_isWellFormed_eq_true_iff expr).mp h1,
                             (expr_hasShortSyms_eq_true_iff expr).mp h2,
                             (val_isWellFormed_eq_true_iff v).mp h3,
                             (val_hasShortSyms_eq_true_iff v).mp h4,
                             beq_iff_eq.mp h5, beq_iff_eq.mp h6,
                             (Lurk.Nova.RecursiveSNARK.verify_eq_ok_iff ..).mpr ⟨hvp, hziEq⟩⟩
    | none =>
      unfold VerifyIVCClaim Lurk.VM.verifyErrorClaimChecked at h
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
              | error _ => rw [hsn] at h; cases h
              | ok zi =>
                rw [hsn] at h
                cases h5 : (zi == Lang.encodeState Lang.State.errorState)
                · simp [h5, throw, throwThe, MonadExceptOf.throw] at h
                · have hzi : zi = Lang.encodeState Lang.State.errorState := beq_iff_eq.mp h5
                  subst hzi
                  have ⟨_, hvp, hziEq⟩ :=
                    (Lurk.Nova.RecursiveSNARK.verifyChecked_eq_ok_iff ..).mp hsn
                  exact ⟨(expr_isWellFormed_eq_true_iff expr).mp h1,
                         (expr_hasShortSyms_eq_true_iff expr).mp h2,
                         trivial, trivial, beq_iff_eq.mp h3, beq_iff_eq.mp h4,
                         (Lurk.Nova.RecursiveSNARK.verify_eq_ok_iff ..).mpr ⟨hvp, hziEq⟩⟩

private theorem verifyIVCClaim_of_snark_ok {target : ClaimTarget} {pp : PublicParams 6 Store}
    {snark : RecursiveSNARK 6} {numCycles : Nat} {expr : Lang.Expr}
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (htWF : target.WellFormed) (htSS : target.ShortSyms)
    (hver : snark.verify pp numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok target.encodeOut)
    (hverChk : snark.verifyChecked pp numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok target.encodeOut) :
    let proof : LurkProof := {
      snark
      z0 := Lang.encodeState (Lang.State.init expr)
      zOut := target.encodeOut
      numCycles
    }
    VerifyIVCClaim false target pp proof expr ∧ VerifyIVCClaim true target pp proof expr := by
  intro proof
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
    · unfold VerifyIVCClaim Lurk.VM.verifyClaim
      simp only [heWFB, heSSB, hvWFB, hvSSB, Bool.not_true, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, bne, hbeq0, hbeqOut]
      change (match snark.verify pp numCycles (Lang.encodeState (Lang.State.init expr)) with
        | .ok zi => zi == encodeTerminalState v | .error _ => false) = true
      rw [hver]; exact hbeqOut'
    · unfold VerifyIVCClaim Lurk.VM.verifyClaimChecked
      simp only [heWFB, heSSB, hvWFB, hvSSB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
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
    · unfold VerifyIVCClaim Lurk.VM.verifyErrorClaim
      simp only [heWFB, heSSB, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        bne, hbeq0, hbeqOut]
      change (match snark.verify pp numCycles (Lang.encodeState (Lang.State.init expr)) with
        | .ok zi => zi == Lang.encodeState Lang.State.errorState | .error _ => false) = true
      rw [hver]; exact hbeqOut'
    · unfold VerifyIVCClaim Lurk.VM.verifyErrorClaimChecked
      simp only [heWFB, heSSB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bne, hbeq0, hbeqOut, bind, Except.bind]
      have hsn : proof.snark.verifyChecked pp proof.numCycles
          (Lang.encodeState (Lang.State.init expr)) =
          .ok (Lang.encodeState Lang.State.errorState) := hverChk
      rw [hsn]
      simp only [hbeqOut', Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]

end SharedAbstractions

/-! ## Section 4: Master IVC Soundness & Public Corollaries -/

section NovaSoundness

private theorem stepChain_map {α : Type} {R S : α → α → Prop}
    (h : ∀ a b, R a b → S a b) :
    ∀ {n : Nat} {a b : α}, Lurk.Nova.StepChain R n a b → Lurk.Nova.StepChain S n a b
  | _, _, _, .zero z => .zero z
  | _, _, _, .succ hp hl => .succ (stepChain_map h hp) (h _ _ hl)

/-- Unwind an inductive `StepChain (LurkMultiStepBodyRel rc) numCycles` starting from an encoded
well-formed short-symbol state `st0`. -/
theorem stepChain_lurkMultiStepBodyRel_sound (rc : Nat) :
    ∀ {numCycles : Nat} {z0 zi : Vector VestaFp 6},
      Lurk.Nova.StepChain (LurkMultiStepBodyRel rc) numCycles z0 zi →
      ∀ (co : Lang.CommOracle), CommOracle.WellFormed co →
      ∀ (st0 : Lang.State), State.WellFormed st0 → State.ShortSyms st0 →
        z0 = Lang.encodeState st0 →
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
            Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK)
  | 0, _, _, .zero _, co, hCoWF, st0, hwf0, hss0, hz0 =>
    Or.inr (Or.inl ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF,
      st0, hwf0, hss0, by simpa using Lang.CEK.Steps.refl st0, hz0⟩)
  | m + 1, z0, zNext, .succ hPrev hLast, co, hCoWF, st0, hwf0, hss0, hz0 => by
    rcases stepChain_lurkMultiStepBodyRel_sound rc hPrev co hCoWF st0 hwf0 hss0 hz0 with
      ⟨co1, hext1, hCoWF1, k, hk, stK, hwfK, hssK, hstepsK, hcolK⟩ |
      ⟨co1, hext1, hCoWF1, stMid, hwfM, hssM, hstepsM, hzMid⟩ |
      ⟨co1, hext1, hCoWF1, k, hk, stK, hwfK, hssK, hstepsK, hopK⟩
    · refine Or.inl ⟨co1, hext1, hCoWF1, k, ?_, stK, hwfK, hssK, hstepsK, hcolK⟩
      have hmul : (m + 1) * rc = m * rc + rc := Nat.succ_mul m rc; omega
    · rcases hLast with ⟨H', proj', n, zInW, env, hzInW, hc, hout⟩
      have hzInEq : evalShape (In := Vec 6) env zInW = Lang.encodeState stMid := hzInW.trans hzMid
      rcases lurkMultiStepBody_sound_queries proj' rc co1 hCoWF1 n env zInW stMid
          hwfM hssM hzInEq hc with
        ⟨co2, hext12, hCoWF2, j, hj, stJ, hwfJ, hssJ, hstepsJ, hcolJ⟩ |
        ⟨co2, hext12, hCoWF2, stEnd, hwfE, hssE, hstepsE, hzE⟩ |
        ⟨co2, hext12, hCoWF2, j, hj, stJ, hwfJ, hssJ, hstepsJ, hopJ⟩
      · refine Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext1 hext12, hCoWF2,
          m * rc + j, ?_, stJ, hwfJ, hssJ,
          cek_steps_trans (LurkProofs.Lang.CEK.Steps.mono hext12 hstepsM) hstepsJ,
          ⟨H', proj', n, zInW, env, hc, hcolJ⟩⟩
        have hmul : (m + 1) * rc = m * rc + rc := Nat.succ_mul m rc; omega
      · refine Or.inr (Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext1 hext12, hCoWF2,
          stEnd, hwfE, hssE, ?_, hout.symm.trans hzE⟩)
        rw [Nat.succ_mul]
        exact cek_steps_trans (LurkProofs.Lang.CEK.Steps.mono hext12 hstepsM) hstepsE
      · refine Or.inr (Or.inr ⟨co2, LurkProofs.Lang.OracleExtends.trans hext1 hext12, hCoWF2,
          m * rc + j, ?_, stJ, hwfJ, hssJ,
          cek_steps_trans (LurkProofs.Lang.CEK.Steps.mono hext12 hstepsM) hstepsJ, hopJ⟩)
        have hmul : (m + 1) * rc = m * rc + rc := Nat.succ_mul m rc; omega
    · refine Or.inr (Or.inr ⟨co1, hext1, hCoWF1, k, ?_, stK, hwfK, hssK, hstepsK, hopK⟩)
      have hmul : (m + 1) * rc = m * rc + rc := Nat.succ_mul m rc; omega

/-- Unwind an inductive `StepChain LurkStepBodyRel numCycles` (`rc = 1`), derived directly from
`stepChain_lurkMultiStepBodyRel_sound 1` via `lurkStepBodyRel_iff_multiStep_one`. -/
theorem stepChain_lurkStepBodyRel_sound
    {numCycles : Nat} {z0 zi : Vector VestaFp 6}
    (hChain : Lurk.Nova.StepChain LurkStepBodyRel numCycles z0 zi)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (st0 : Lang.State) (hwf0 : State.WellFormed st0) (hss0 : State.ShortSyms st0)
    (hz0 : z0 = Lang.encodeState st0) :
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
  have hM := stepChain_map (fun _ _ => (lurkStepBodyRel_iff_multiStep_one _ _).mp) hChain
  rcases stepChain_lurkMultiStepBodyRel_sound 1 hM co hCoWF st0 hwf0 hss0 hz0 with
    ⟨co', hext, hwf', k, hk, stK, hwfK, hssK, hsteps, hcol⟩ | hok | hop
  · exact Or.inl ⟨co', hext, hwf', k, by simpa using hk, stK, hwfK, hssK, hsteps,
      (lurkStepWitnessCollision_iff_multiStep_one co' stK).mpr hcol⟩
  · exact Or.inr (Or.inl (by simpa using hok))
  · exact Or.inr (Or.inr (by simpa using hop))

/-- Unified `StepChain` unwinding over `LurkStepMode`. -/
theorem LurkStepMode.stepChain_sound (mode : LurkStepMode) {co : Lang.CommOracle}
    {numCycles : Nat} {z0 zi : Vector VestaFp 6}
    (hChain : Lurk.Nova.StepChain (mode.spec co).post numCycles z0 zi)
    (hCoWF : CommOracle.WellFormed co)
    (st0 : Lang.State) (hwf0 : State.WellFormed st0) (hss0 : State.ShortSyms st0)
    (hz0 : z0 = Lang.encodeState st0) :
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
  cases mode with
  | multi rc => exact stepChain_lurkMultiStepBodyRel_sound rc hChain co hCoWF st0 hwf0 hss0 hz0
  | single =>
    simpa [LurkStepMode.rc, LurkStepMode.witnessCollision, Nat.mul_one] using
      stepChain_lurkStepBodyRel_sound hChain co hCoWF st0 hwf0 hss0 hz0

/-- Unified Lurk-in-Nova CEK soundness over `LurkStepMode`. -/
theorem lurk_ivc_verify_sound_cek_master (mode : LurkStepMode)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams mode.circuit pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {snark : Lurk.Nova.RecursiveSNARK 6} {numCycles : Nat}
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
  match Lurk.Nova.RecursiveSNARK.verify_sound hComp (mode.lawful co hCoWF)
      ext hver hpre hpres with
  | .valid hChain =>
    exact Or.inr (mode.stepChain_sound hChain hCoWF st0 hwf0 hss0 rfl)
  | .primaryCollision idx hidx a b hcoll =>
    exact Or.inl (Or.inl ⟨idx, a, b, hidx, hcoll⟩)
  | .secondaryCollision idx hidx a b hcoll =>
    exact Or.inl (Or.inr ⟨idx, a, b, hidx, hcoll⟩)

/-- **End-to-end Lurk-in-Nova CEK Soundness (`lurkMultiStepCircuit rc`, `verify`)**. -/
theorem lurkMultiStep_nova_verify_sound_cek (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {snark : Lurk.Nova.RecursiveSNARK 6} {numCycles : Nat}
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
  lurk_ivc_verify_sound_cek_master (.multi rc) hComp ext co hCoWF hwf0 hss0 hver

/-- **End-to-end Lurk-in-Nova CEK Soundness (`lurkMultiStepCircuit rc`, `verifyChecked`)**. -/
theorem lurkMultiStep_nova_verifyChecked_sound_cek (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {snark : Lurk.Nova.RecursiveSNARK 6} {numCycles : Nat}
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
  have ⟨_, hvp, hzi⟩ := (Lurk.Nova.RecursiveSNARK.verifyChecked_eq_ok_iff ..).mp hver
  exact lurkMultiStep_nova_verify_sound_cek rc hComp ext co hCoWF hwf0 hss0
    ((Lurk.Nova.RecursiveSNARK.verify_eq_ok_iff ..).mpr ⟨hvp, hzi⟩)

/-- **End-to-end Lurk-in-Nova CEK Soundness (`lurkStepCircuit`, `rc = 1`, `verify`)**. -/
theorem lurkStep_nova_verify_sound_cek
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {snark : Lurk.Nova.RecursiveSNARK 6} {numCycles : Nat}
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
    lurk_ivc_verify_sound_cek_master .single hComp ext co hCoWF hwf0 hss0 hver

/-- **End-to-end Lurk-in-Nova CEK Soundness (`lurkStepCircuit`, `rc = 1`, `verifyChecked`)**. -/
theorem lurkStep_nova_verifyChecked_sound_cek
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {snark : Lurk.Nova.RecursiveSNARK 6} {numCycles : Nat}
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
  have ⟨_, hvp, hzi⟩ := (Lurk.Nova.RecursiveSNARK.verifyChecked_eq_ok_iff ..).mp hver
  exact lurkStep_nova_verify_sound_cek hComp ext co hCoWF hwf0 hss0
    ((Lurk.Nova.RecursiveSNARK.verify_eq_ok_iff ..).mpr ⟨hvp, hzi⟩)

/-- **Master IVC Claim Soundness Theorem**: unifies `{lurkStepCircuit, lurkMultiStepCircuit rc}` ×
`{verifyClaim, verifyErrorClaim}` × `{unchecked, checked}` into a single theorem. -/
theorem lurk_ivc_verifyClaim_sound_master (mode : LurkStepMode) (checked : Bool)
    (target : ClaimTarget)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams mode.circuit pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr}
    (hclaim : VerifyIVCClaim checked target pp proof expr) :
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
  obtain ⟨heWF, heSS, htWF, htSS, _, _, hsn⟩ := verifyIVCClaim_unpack hclaim
  rcases lurk_ivc_verify_sound_cek_master mode hComp ext co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, hwfE, hssE, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF',
      cek_terminal_matches_claimTarget htWF htSS hwfE hssE hsteps hzE⟩))
  · exact Or.inr (Or.inr (Or.inr hop))

/-- **End-to-End Lurk-in-Nova Value Claim Soundness (`lurkMultiStepCircuit rc`, `verifyClaim`)**. -/
theorem lurkMultiStep_verifyClaim_sound (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr} {v : Lang.Val}
    (hclaim : Lurk.VM.verifyClaim pp proof expr v = true) :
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
  rcases lurk_ivc_verifyClaim_sound_master (.multi rc) false (some v) hComp ext co hCoWF hclaim with
    h1 | h2 | ⟨co', hext, hwf', hbig | hcol⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨co', hext, hwf', hbig⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hwf', hcol⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- **End-to-End Lurk-in-Nova Value Claim Soundness (`lurkMultiStepCircuit rc`, `verifyClaimChecked`)**. -/
theorem lurkMultiStep_verifyClaimChecked_sound (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr} {v : Lang.Val}
    (hclaim : Lurk.VM.verifyClaimChecked pp proof expr v = .ok ()) :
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
  rcases lurk_ivc_verifyClaim_sound_master (.multi rc) true (some v) hComp ext co hCoWF hclaim with
    h1 | h2 | ⟨co', hext, hwf', hbig | hcol⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨co', hext, hwf', hbig⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hwf', hcol⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- **End-to-End Lurk-in-Nova Error Claim Soundness (`lurkMultiStepCircuit rc`, `verifyErrorClaim`)**. -/
theorem lurkMultiStep_verifyErrorClaim_sound (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr}
    (hclaim : Lurk.VM.verifyErrorClaim pp proof expr = true) :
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
  lurk_ivc_verifyClaim_sound_master (.multi rc) false none hComp ext co hCoWF hclaim

/-- **End-to-End Lurk-in-Nova Error Claim Soundness (`lurkMultiStepCircuit rc`, `verifyErrorClaimChecked`)**. -/
theorem lurkMultiStep_verifyErrorClaimChecked_sound (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr}
    (hclaim : Lurk.VM.verifyErrorClaimChecked pp proof expr = .ok ()) :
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
  lurk_ivc_verifyClaim_sound_master (.multi rc) true none hComp ext co hCoWF hclaim

/-- **End-to-End Lurk-in-Nova Value Claim Soundness (`lurkStepCircuit`, `rc = 1`, `verifyClaim`)**. -/
theorem lurkStep_verifyClaim_sound
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr} {v : Lang.Val}
    (hclaim : Lurk.VM.verifyClaim pp proof expr v = true) :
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
  rcases lurk_ivc_verifyClaim_sound_master .single false (some v) hComp ext co hCoWF hclaim with
    h1 | h2 | ⟨co', hext, hwf', hbig | hcol⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl (by simpa [LurkStepMode.rc, LurkStepMode.witnessCollision] using h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨co', hext, hwf', hbig⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hwf', hcol⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [LurkStepMode.rc] using h5))))

/-- **End-to-End Lurk-in-Nova Value Claim Soundness (`lurkStepCircuit`, `rc = 1`, `verifyClaimChecked`)**. -/
theorem lurkStep_verifyClaimChecked_sound
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr} {v : Lang.Val}
    (hclaim : Lurk.VM.verifyClaimChecked pp proof expr v = .ok ()) :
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
  rcases lurk_ivc_verifyClaim_sound_master .single true (some v) hComp ext co hCoWF hclaim with
    h1 | h2 | ⟨co', hext, hwf', hbig | hcol⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl (by simpa [LurkStepMode.rc, LurkStepMode.witnessCollision] using h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨co', hext, hwf', hbig⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hwf', hcol⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [LurkStepMode.rc] using h5))))

/-- **End-to-End Lurk-in-Nova Error Claim Soundness (`lurkStepCircuit`, `rc = 1`, `verifyErrorClaim`)**. -/
theorem lurkStep_verifyErrorClaim_sound
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr}
    (hclaim : Lurk.VM.verifyErrorClaim pp proof expr = true) :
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
    lurk_ivc_verifyClaim_sound_master .single false none hComp ext co hCoWF hclaim

/-- **End-to-End Lurk-in-Nova Error Claim Soundness (`lurkStepCircuit`, `rc = 1`, `verifyErrorClaimChecked`)**. -/
theorem lurkStep_verifyErrorClaimChecked_sound
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr}
    (hclaim : Lurk.VM.verifyErrorClaimChecked pp proof expr = .ok ()) :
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
    lurk_ivc_verifyClaim_sound_master .single true none hComp ext co hCoWF hclaim

end NovaSoundness

/-! ## Section 5: Master IVC Completeness & Public Corollaries -/

section NovaCompleteness

private theorem cek_steps_det {co : Lang.CommOracle} :
    ∀ {n : Nat} {st st1 st2 : Lang.State},
      Lang.CEK.Steps co n st st1 → Lang.CEK.Steps co n st st2 → st1 = st2
  | 0, _, _, _, .refl _, .refl _ => rfl
  | _ + 1, _, _, _, .step h1 r1, .step h2 r2 => by
    have hmid : _ = _ := Option.some.inj (h1.symm.trans h2)
    subst hmid
    exact cek_steps_det r1 r2

/-- `lurkMultiStepCircuit rc` satisfies `ExactHonestStep` on any valid `rc`-step CEK trace
`CEK.Steps co rc st stNext` with ready `store` along `< rc` steps and no finite-query `eq`
collision (`¬ HasLane1Collision (cekEqTraceQueries co rc st)`). -/
theorem exactHonestStep_lurkMultiStep {co : Lang.CommOracle} (hCoWF : CommOracle.WellFormed co)
    {rc : Nat} {store : Store} {st stNext : Lang.State}
    (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hsteps : Lang.CEK.Steps co rc st stNext)
    (hNoEq : ¬ HasLane1Collision (cekEqTraceQueries co rc st))
    (hready : ∀ (k : Nat) (st' : Lang.State), k < rc → Lang.CEK.Steps co k st st' →
      StepStoreReady store co st') :
    ExactHonestStep (lurkMultiStepCircuit rc) store (Lang.encodeState st) (Lang.encodeState stNext) := by
  intro H proj n h env zi hproj hzi hh
  have hNoEqPrev : ¬ HasLane1Collision (cekEqTraceQueries co (rc - 1) st) := by
    cases rc with
    | zero => exact not_hasLane1Collision_cekEqTraceQueries_zero co st
    | succ k =>
      intro hcol
      apply hNoEq
      have hsub : ∀ {m : Nat} {s : Lang.State} {q : Vector VestaFp 5},
          q ∈ cekEqTraceQueries co m s → q ∈ cekEqTraceQueries co (m + 1) s := by
        intro m
        induction m with
        | zero => intro s q hq; cases hq
        | succ m' ih =>
          intro s q hq
          unfold cekEqTraceQueries at hq ⊢
          rcases List.mem_append.mp hq with h1 | h2
          · exact List.mem_append_left _ h1
          · cases hs : Lang.CEK.step? co s with
            | none => simp [hs] at h2
            | some s' =>
              simp only [hs] at h2 ⊢
              exact List.mem_append_right _ (ih h2)
      exact hcol.mono (fun _ hq => hsub hq)
  have hready' : ∀ (k : Nat) (st' : Lang.State), k < rc → Lang.CEK.Steps co k st st' →
      StepStoreReady (proj h) co st' := fun k st' hk hs => hproj ▸ hready k st' hk hs
  obtain ⟨hc, hres⟩ := lurkMultiStepBody_complete_exact proj co hCoWF rc n h env zi st
    hwf hss hzi hNoEqPrev hready' hh
  rcases hres with hcol | ⟨st1, _, _, hsteps1, hout1⟩
  · exact absurd hcol hNoEq
  · have hstEq : st1 = stNext := cek_steps_det hsteps1 hsteps
    subst hstEq
    exact ⟨hc, hout1⟩

/-- `lurkStepCircuit` (`rc = 1`) satisfies `ExactHonestStep`, derived from
`exactHonestStep_lurkMultiStep (rc := 1)` via `exactHonestStep_lurkStep_iff_multiStep_one`. -/
theorem exactHonestStep_lurkStep {co : Lang.CommOracle} (hCoWF : CommOracle.WellFormed co)
    {store : Store} {st stNext : Lang.State}
    (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hstep : Lang.CEK.step? co st = some stNext)
    (hNoEq : ¬ HasLane1Collision (eqStepQueries st))
    (hready : StepStoreReady store co st) :
    ExactHonestStep lurkStepCircuit store (Lang.encodeState st) (Lang.encodeState stNext) :=
  (exactHonestStep_lurkStep_iff_multiStep_one store _ _).mpr <|
    exactHonestStep_lurkMultiStep hCoWF (rc := 1) hwf hss
      (cek_steps_one_iff_step?.mpr hstep)
      (by rwa [cekEqTraceQueries_one])
      (fun k st' hk hs => by
        have hk0 : k = 0 := by omega
        subst hk0; cases hs; exact hready)

theorem LurkStepMode.exactHonestStep (mode : LurkStepMode) {co : Lang.CommOracle}
    (hCoWF : CommOracle.WellFormed co) {store : Store} {st stNext : Lang.State}
    (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hsteps : Lang.CEK.Steps co mode.rc st stNext)
    (hNoEq : ¬ HasLane1Collision (cekEqTraceQueries co mode.rc st))
    (hready : ∀ (k : Nat) (st' : Lang.State), k < mode.rc → Lang.CEK.Steps co k st st' →
      StepStoreReady store co st') :
    ExactHonestStep mode.circuit store (Lang.encodeState st) (Lang.encodeState stNext) := by
  cases mode with
  | multi rc => exact exactHonestStep_lurkMultiStep hCoWF hwf hss hsteps hNoEq hready
  | single =>
    exact (exactHonestStep_lurkStep_iff_multiStep_one store _ _).mpr
      (exactHonestStep_lurkMultiStep hCoWF (rc := 1) hwf hss hsteps hNoEq hready)

/-- Under `CompiledPublicParams step pp` and `LawfulStepCircuit step stepSpec`, any
`ExactHonestStep step adv z zNext` implies `pp.evalStep adv z = zNext` (and `stepSpec.post z zNext`
when `stepSpec.pre z` holds). -/
theorem exactHonestStep_evalStep_eq {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    {adv : UserH} {z zNext : Vector VestaFp arity}
    (hExact : ExactHonestStep step adv z zNext) :
    pp.evalStep adv z = zNext ∧ (stepSpec.pre z → stepSpec.post z zNext) :=
  PublicParams.evalStep_exact hComp hStep hExact

/-- Base-step (`0 → 1`) completeness of `RecursiveSNARK.init` under `ExactHonestStep`. -/
theorem exactNova_init_complete {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hPed1 : Lurk.Nova.Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Lurk.Nova.Vesta.PedersenHomomorphic pp.ckSecondary)
    (z0 z1 : Vector VestaFp arity) (userAdvice : UserH)
    (hPre : stepSpec.pre z0)
    (hExact : ExactHonestStep step userAdvice z0 z1)
    (blinding : BlindingSchedule := {}) :
    ∃ snark : RecursiveSNARK arity,
      RecursiveSNARK.init pp z0 userAdvice blinding = .ok snark ∧
      snark.zi = z1 ∧
      IVCInvariant stepSpec pp z0 1 snark :=
  RecursiveSNARK.init_complete_exact hComp hStep hPed1 hPed2 z0 z1 userAdvice hPre hExact blinding

/-- Recursive-step (`k → k + 1`) completeness of `RecursiveSNARK.step` under `ExactHonestStep`. -/
theorem exactNova_step_complete {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hPed1 : Lurk.Nova.Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Lurk.Nova.Vesta.PedersenHomomorphic pp.ckSecondary)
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
      IVCInvariant stepSpec pp z0 (k + 1) snark' :=
  RecursiveSNARK.step_complete_exact hComp hStep hPed1 hPed2 hinv hNoWrapNext userAdvice
    hPre hExact blinding

/-- Multi-step completeness of `RecursiveSNARK.proveSteps` along any trajectory satisfying
`ExactHonestStep` at each cycle `j ≤ extraSteps`. -/
theorem exactNova_proveSteps_complete {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hPed1 : Lurk.Nova.Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Lurk.Nova.Vesta.PedersenHomomorphic pp.ckSecondary)
    (traj : Nat → Vector VestaFp arity)
    (advs : Nat → UserH) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hPre : ∀ j, j ≤ extraSteps → stepSpec.pre (traj j))
    (hExact : ∀ j, j ≤ extraSteps → ExactHonestStep step (advs j) (traj j) (traj (j + 1)))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ snark : RecursiveSNARK arity,
      RecursiveSNARK.proveSteps pp (traj 0) advs blinds extraSteps = .ok snark ∧
      snark.zi = traj (extraSteps + 1) ∧
      IVCInvariant stepSpec pp (traj 0) (extraSteps + 1) snark ∧
      snark.verify pp (extraSteps + 1) (traj 0) = .ok (traj (extraSteps + 1)) ∧
      snark.verifyChecked pp (extraSteps + 1) (traj 0) = .ok (traj (extraSteps + 1)) :=
  RecursiveSNARK.proveSteps_complete_exact hComp hStep hPed1 hPed2 traj advs blinds extraSteps
    hPre hExact hNoWrap

/-- Unified multi-cycle IVC completeness over `LurkStepMode` and `ValidNovaGenerators pp`. -/
theorem lurk_ivc_proveSteps_complete_master (mode : LurkStepMode)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams mode.circuit pp)
    (hGen : ValidNovaGenerators pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hsteps : ∀ j, j ≤ extraSteps → Lang.CEK.Steps co mode.rc (st j) (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (cekEqTraceQueries co mode.rc (st j)))
    (hready : ∀ j, j ≤ extraSteps → ∀ (k : Nat) (st' : Lang.State), k < mode.rc →
      Lang.CEK.Steps co k (st j) st' → StepStoreReady (advs j) co st')
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ snark : RecursiveSNARK 6,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (st 0)) advs blinds extraSteps = .ok snark ∧
      snark.zi = Lang.encodeState (st (extraSteps + 1)) ∧
      IVCInvariant (mode.spec co) pp (Lang.encodeState (st 0)) (extraSteps + 1) snark ∧
      snark.verify pp (extraSteps + 1) (Lang.encodeState (st 0)) =
        .ok (Lang.encodeState (st (extraSteps + 1))) ∧
      snark.verifyChecked pp (extraSteps + 1) (Lang.encodeState (st 0)) =
        .ok (Lang.encodeState (st (extraSteps + 1))) :=
  RecursiveSNARK.proveSteps_complete_exact_of_generators hComp (mode.lawful co hCoWF)
    hGen.gensPrimary hGen.hPrimary hGen.usizePrimary hGen.orderPrimary
    hGen.gensSecondary hGen.hSecondary hGen.usizeSecondary hGen.orderSecondary
    (fun j => Lang.encodeState (st j)) advs blinds extraSteps
    (fun _ _ => by cases mode <;> trivial)
    (fun j hj => mode.exactHonestStep hCoWF (hwf j hj) (hss j hj)
      (hsteps j hj) (hNoEq j hj) (hready j hj))
    hNoWrap

/-- **End-to-End Lurk-in-Nova Multi-Cycle Completeness (`lurkMultiStepCircuit rc`)**. -/
theorem lurkMultiStep_nova_proveSteps_complete (rc : Nat)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams (lurkMultiStepCircuit rc) pp)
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
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hsteps : ∀ j, j ≤ extraSteps → Lang.CEK.Steps co rc (st j) (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (cekEqTraceQueries co rc (st j)))
    (hready : ∀ j, j ≤ extraSteps → ∀ (k : Nat) (st' : Lang.State), k < rc →
      Lang.CEK.Steps co k (st j) st' → StepStoreReady (advs j) co st')
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ snark : RecursiveSNARK 6,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (st 0)) advs blinds extraSteps = .ok snark ∧
      snark.zi = Lang.encodeState (st (extraSteps + 1)) ∧
      snark.verify pp (extraSteps + 1) (Lang.encodeState (st 0)) =
        .ok (Lang.encodeState (st (extraSteps + 1))) ∧
      snark.verifyChecked pp (extraSteps + 1) (Lang.encodeState (st 0)) =
        .ok (Lang.encodeState (st (extraSteps + 1))) := by
  obtain ⟨snark, hok, hzi, _, hver, hverChk⟩ :=
    lurk_ivc_proveSteps_complete_master (.multi rc) hComp
      ⟨hGens1, hH1, hUS1, hOrd1, hGens2, hH2, hUS2, hOrd2⟩
      co hCoWF st advs blinds extraSteps hwf hss hsteps hNoEq hready hNoWrap
  exact ⟨snark, hok, hzi, hver, hverChk⟩

/-- **End-to-End Lurk-in-Nova Multi-Cycle Completeness (`lurkStepCircuit`, `rc = 1`)**. -/
theorem lurkStep_nova_proveSteps_complete
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams lurkStepCircuit pp)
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
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hstep : ∀ j, j ≤ extraSteps → Lang.CEK.step? co (st j) = some (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (eqStepQueries (st j)))
    (hready : ∀ j, j ≤ extraSteps → StepStoreReady (advs j) co (st j))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ snark : RecursiveSNARK 6,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (st 0)) advs blinds extraSteps = .ok snark ∧
      snark.zi = Lang.encodeState (st (extraSteps + 1)) ∧
      snark.verify pp (extraSteps + 1) (Lang.encodeState (st 0)) =
        .ok (Lang.encodeState (st (extraSteps + 1))) ∧
      snark.verifyChecked pp (extraSteps + 1) (Lang.encodeState (st 0)) =
        .ok (Lang.encodeState (st (extraSteps + 1))) := by
  obtain ⟨snark, hok, hzi, _, hver, hverChk⟩ :=
    lurk_ivc_proveSteps_complete_master .single hComp
      ⟨hGens1, hH1, hUS1, hOrd1, hGens2, hH2, hUS2, hOrd2⟩
      co hCoWF st advs blinds extraSteps hwf hss
      (fun j hj => cek_steps_one_iff_step?.mpr (hstep j hj))
      (fun j hj => by simpa [LurkStepMode.rc, cekEqTraceQueries_one] using hNoEq j hj)
      (fun j hj k st' hk hs => by
        have hk0 : k = 0 := by simp [LurkStepMode.rc] at hk; omega
        subst hk0; cases hs; exact hready j hj)
      hNoWrap
  exact ⟨snark, hok, hzi, hver, hverChk⟩

/-- **Master IVC Claim Completeness Theorem**: unifies `{lurkStepCircuit, lurkMultiStepCircuit rc}`
× `{verifyClaim, verifyErrorClaim}` × `{unchecked, checked}` into a single theorem over
`ValidNovaGenerators pp`. -/
theorem lurk_ivc_verifyClaim_complete_master (mode : LurkStepMode) (target : ClaimTarget)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams mode.circuit pp)
    (hGen : ValidNovaGenerators pp)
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
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ proof : LurkProof,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok proof.snark ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = target.encodeOut ∧
      proof.numCycles = extraSteps + 1 ∧
      VerifyIVCClaim false target pp proof expr ∧
      VerifyIVCClaim true target pp proof expr := by
  obtain ⟨snark, hok, _, _, hver, hverChk⟩ :=
    lurk_ivc_proveSteps_complete_master mode hComp hGen
      co hCoWF st advs blinds extraSteps hwf hss hsteps hNoEq hready hNoWrap
  rw [hst0] at hok hver hverChk
  rw [hstEnd, ← target.encodeOut_eq_encodeState] at hver hverChk
  have ⟨hv1, hv2⟩ := verifyIVCClaim_of_snark_ok heWF heSS htWF htSS hver hverChk
  exact ⟨⟨snark, Lang.encodeState (Lang.State.init expr), target.encodeOut, extraSteps + 1⟩,
    hok, rfl, rfl, rfl, hv1, hv2⟩

/-- **End-to-End Lurk-in-Nova `verifyClaim` / `verifyClaimChecked` Completeness
(`lurkMultiStepCircuit rc`)**. -/
theorem lurkMultiStep_verifyClaim_complete (rc : Nat)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams (lurkMultiStepCircuit rc) pp)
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
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ proof : LurkProof,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok proof.snark ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = encodeTerminalState v ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyClaim pp proof expr v = true ∧
      Lurk.VM.verifyClaimChecked pp proof expr v = .ok () :=
  lurk_ivc_verifyClaim_complete_master (.multi rc) (some v) hComp
    ⟨hGens1, hH1, hUS1, hOrd1, hGens2, hH2, hUS2, hOrd2⟩ co hCoWF
    heWF heSS hvWF hvSS st advs blinds extraSteps hst0 hstEnd hwf hss hsteps hNoEq hready hNoWrap

/-- Checked corollary of `lurkMultiStep_verifyClaim_complete`. -/
theorem lurkMultiStep_verifyClaimChecked_complete (rc : Nat)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams (lurkMultiStepCircuit rc) pp)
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
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ proof : LurkProof,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok proof.snark ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = encodeTerminalState v ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyClaimChecked pp proof expr v = .ok () := by
  obtain ⟨proof, h1, h2, h3, h4, _, h5⟩ :=
    lurk_ivc_verifyClaim_complete_master (.multi rc) (some v) hComp
      ⟨hGens1, hH1, hUS1, hOrd1, hGens2, hH2, hUS2, hOrd2⟩ co hCoWF
      heWF heSS hvWF hvSS st advs blinds extraSteps hst0 hstEnd hwf hss hsteps hNoEq hready hNoWrap
  exact ⟨proof, h1, h2, h3, h4, h5⟩

/-- **End-to-End Lurk-in-Nova `verifyErrorClaim` / `verifyErrorClaimChecked` Completeness
(`lurkMultiStepCircuit rc`)**. -/
theorem lurkMultiStep_verifyErrorClaim_complete (rc : Nat)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams (lurkMultiStepCircuit rc) pp)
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
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ proof : LurkProof,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok proof.snark ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = Lang.encodeState Lang.State.errorState ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyErrorClaim pp proof expr = true ∧
      Lurk.VM.verifyErrorClaimChecked pp proof expr = .ok () :=
  lurk_ivc_verifyClaim_complete_master (.multi rc) none hComp
    ⟨hGens1, hH1, hUS1, hOrd1, hGens2, hH2, hUS2, hOrd2⟩ co hCoWF
    heWF heSS trivial trivial st advs blinds extraSteps hst0 hstEnd hwf hss hsteps hNoEq hready hNoWrap

/-- Checked corollary of `lurkMultiStep_verifyErrorClaim_complete`. -/
theorem lurkMultiStep_verifyErrorClaimChecked_complete (rc : Nat)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams (lurkMultiStepCircuit rc) pp)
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
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ proof : LurkProof,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok proof.snark ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = Lang.encodeState Lang.State.errorState ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyErrorClaimChecked pp proof expr = .ok () := by
  obtain ⟨proof, h1, h2, h3, h4, _, h5⟩ :=
    lurk_ivc_verifyClaim_complete_master (.multi rc) none hComp
      ⟨hGens1, hH1, hUS1, hOrd1, hGens2, hH2, hUS2, hOrd2⟩ co hCoWF
      heWF heSS trivial trivial st advs blinds extraSteps hst0 hstEnd hwf hss hsteps hNoEq hready hNoWrap
  exact ⟨proof, h1, h2, h3, h4, h5⟩

/-- **End-to-End Lurk-in-Nova `verifyClaim` / `verifyClaimChecked` Completeness
(`lurkStepCircuit`, `rc = 1`)**. -/
theorem lurkStep_verifyClaim_complete
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams lurkStepCircuit pp)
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
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ proof : LurkProof,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok proof.snark ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = encodeTerminalState v ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyClaim pp proof expr v = true ∧
      Lurk.VM.verifyClaimChecked pp proof expr v = .ok () :=
  lurk_ivc_verifyClaim_complete_master .single (some v) hComp
    ⟨hGens1, hH1, hUS1, hOrd1, hGens2, hH2, hUS2, hOrd2⟩ co hCoWF
    heWF heSS hvWF hvSS st advs blinds extraSteps hst0 hstEnd hwf hss
    (fun j hj => cek_steps_one_iff_step?.mpr (hstep j hj))
    (fun j hj => by simpa [LurkStepMode.rc, cekEqTraceQueries_one] using hNoEq j hj)
    (fun j hj k st' hk hs => by
      have hk0 : k = 0 := by simp [LurkStepMode.rc] at hk; omega
      subst hk0; cases hs; exact hready j hj)
    hNoWrap

/-- Checked corollary of `lurkStep_verifyClaim_complete`. -/
theorem lurkStep_verifyClaimChecked_complete
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams lurkStepCircuit pp)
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
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ proof : LurkProof,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok proof.snark ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = encodeTerminalState v ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyClaimChecked pp proof expr v = .ok () := by
  obtain ⟨proof, h1, h2, h3, h4, _, h5⟩ :=
    lurkStep_verifyClaim_complete hComp hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2
      co hCoWF heWF heSS hvWF hvSS st advs blinds extraSteps hst0 hstEnd
      hwf hss hstep hNoEq hready hNoWrap
  exact ⟨proof, h1, h2, h3, h4, h5⟩

/-- **End-to-End Lurk-in-Nova `verifyErrorClaim` / `verifyErrorClaimChecked` Completeness
(`lurkStepCircuit`, `rc = 1`)**. -/
theorem lurkStep_verifyErrorClaim_complete
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams lurkStepCircuit pp)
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
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ proof : LurkProof,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok proof.snark ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = Lang.encodeState Lang.State.errorState ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyErrorClaim pp proof expr = true ∧
      Lurk.VM.verifyErrorClaimChecked pp proof expr = .ok () :=
  lurk_ivc_verifyClaim_complete_master .single none hComp
    ⟨hGens1, hH1, hUS1, hOrd1, hGens2, hH2, hUS2, hOrd2⟩ co hCoWF
    heWF heSS trivial trivial st advs blinds extraSteps hst0 hstEnd hwf hss
    (fun j hj => cek_steps_one_iff_step?.mpr (hstep j hj))
    (fun j hj => by simpa [LurkStepMode.rc, cekEqTraceQueries_one] using hNoEq j hj)
    (fun j hj k st' hk hs => by
      have hk0 : k = 0 := by simp [LurkStepMode.rc] at hk; omega
      subst hk0; cases hs; exact hready j hj)
    hNoWrap

/-- Checked corollary of `lurkStep_verifyErrorClaim_complete`. -/
theorem lurkStep_verifyErrorClaimChecked_complete
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams lurkStepCircuit pp)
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
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ proof : LurkProof,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok proof.snark ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = Lang.encodeState Lang.State.errorState ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyErrorClaimChecked pp proof expr = .ok () := by
  obtain ⟨proof, h1, h2, h3, h4, _, h5⟩ :=
    lurkStep_verifyErrorClaim_complete hComp hGens1 hH1 hUS1 hOrd1 hGens2 hH2 hUS2 hOrd2
      co hCoWF heWF heSS st advs blinds extraSteps hst0 hstEnd
      hwf hss hstep hNoEq hready hNoWrap
  exact ⟨proof, h1, h2, h3, h4, h5⟩

end NovaCompleteness

end LurkProofs.VM
