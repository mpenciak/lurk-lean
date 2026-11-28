# Review guide

A per-commit checklist of the top-level items that warrant human verification and validation
(decision [D15](decisions.md#d15-every-commit-comes-with-a-review-guide-decided-2026-11-20)).

Because agents write most of the implementation and reviewing thousands of lines of code is not
feasible, each commit records a short list of the highest-leverage items to inspect:

- **Top-level specifications** — both in prose (`docs/`) and in Lean (`Spec`s, theorem statements,
  preconditions/assumptions, trusted boundaries, and especially ZK circuit specifications).
- **Design choices and trade-offs** — new or revised decisions and unreviewed implementation choices
  (`I` entries).
- **Library structure and infrastructure** — package/module layout, public APIs, typeclass
  boundaries, build/CI configuration, and `@[extern]` primitives.
- **Other correctness-critical items** — subtle soundness boundaries, known gaps, or non-obvious
  assumptions.

## Conventions

- Entries are tagged sequentially (`RG-1`, `RG-2`, …; numbers are never reused) and ordered
  **newest first**.
- Each commit includes a `Review-Guide: RG-<n>` trailer in its commit message so commits and entries
  cross-reference cleanly.
- Historical commits prior to `RG-1` (before D15) are backfilled below `RG-1` in reverse
  chronological order tagged by their short commit SHA (`[<short-sha>]`), while commits from D15
  onward use sequential `RG-<n>` tags with `Review-Guide: RG-<n>` commit trailers.
- Point directly to the exact files, declarations, or doc entries to check, and explain briefly what
  to verify. Skip routine boilerplate and tactic-level proof bodies.

---

## [RG-176] Sync docs/README.md and docs/log.md for curve maxRecDepth, RelaxedR1CS, and tactics cleanup (2026-11-27)

Documentation only (`docs/{README,log,review-guide}.md`; zero changes to `Lurk/`, `Tests/`, or `proofs/`).

- **Updated proof-suite metrics & hygiene summary (`docs/README.md`, `docs/log.md`)**:
  Verify the recorded `proofs/` totals (`57` files, `59,813` lines, `4,387` `--wfail` jobs; `-1,764L` across `RG-173`–`RG-175` and `-36.7%` vs. post-`G3` `94,541L`), `1,796/1,796` `lake test` checks, and repo-wide zero `maxHeartbeats`/`maxRecDepth`/`zeta := false`/`hygiene false`/`sorry`/`admit`/`native_decide`/`bv_decide`/custom `axiom`s status match `HEAD`.

## [RG-175] Remove obsolete pre-modernization circuit tactics and hygiene overrides (2026-11-27)

Proofs only (`proofs/LurkProofs/{Shape,Tactics,Tactics/Sym}.lean`, deleted `proofs/LurkProofs/Tactics/{Causality,Loops}.lean`; `-1,734` LOC net; zero changes to `Lurk/` or `Tests/`).

- **Deleted obsolete pre-modernization tactic modules (`proofs/LurkProofs/Tactics/{Causality,Loops}.lean`)**:
  Verify both deleted files (`590` and `242` LOC) had zero remaining active callers after Milestone `G` migrated all circuit proofs to single-pass 4-mode `Std.WP`/`vcgen`/`circuit_verify`.
- **Cleaned `proofs/LurkProofs/Tactics.lean` & removed all `set_option hygiene false` overrides**:
  Verify deletion of all 10 retired 3-pass tactics (`circuit_sound[!]`, `circuit_complete[!]`, `circuit_implements[!]`, `circuit_grind`, `circuit_split`, `circuit_use`, `circuit_step`), dead `TacticMeta`/`Composition` helpers, and all 7 repo-wide `set_option hygiene false` overrides, while preserving `@[lurk_circuit]`, hygiene-clean `circuit_simp`, core `Bind`/`SeqRight`/`scope` `SimpLemmas`, active `@[grind]` field/R1CS helpers, and `Tactics/Sym.lean` re-exports.
- **Minor cleanup (`proofs/LurkProofs/{Shape,Tactics/Sym}.lean`)**:
  Verify removal of dead `Tactics.{Loops,Causality}` imports in `Tactics/Sym.lean` and stale `Causality.NovaAugmented`/`Wave 2a` docstrings and obsolete `(priority := low)` annotations on `instAllWiresIVCStateHashInputShape` and `instAllWiresIVCHashOutShape` in `Shape.lean`.

## [RG-174] Replace HashToCurveMeta zeta workaround with direct forIn early-return lemma (2026-11-27)

Proofs only (`proofs/LurkProofs/Nova/RelaxedR1CS.lean`; zero changes to `Lurk/` or `Tests/`).

- **Deleted meta/zeta workaround (`proofs/LurkProofs/Nova/RelaxedR1CS.lean`)**:
  Verify removal of `section HashToCurveMeta`, `apply_forIn_let2` (`Expr.letE` scraping), and `solve_hashToCurve` (`simp (config := { zeta := false })`), replaced by a clean `private theorem id_run_forIn_earlyReturn_some` and direct proofs of `pallas_hashToCurveWithParams_isOnCurve` and `vesta_hashToCurveWithParams_isOnCurve` (`-24` LOC net).
- **Preserved specifications & axioms**:
  Verify all public theorem signatures in `LurkProofs.Nova.RelaxedR1CS` remain unchanged with zero `zeta := false`/`maxHeartbeats`/`maxRecDepth`/`sorry` and `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

## [RG-173] Remove maxRecDepth overrides from Pasta Jacobian.add and FlatXYZZ.add (2026-11-27)

Runtime curve code (`Lurk/Curve/MSM.lean`, `Lurk/Curve/Pasta.lean`) and matching curve proof (`proofs/LurkProofs/Curve/Pasta.lean`).

- **Removed all 4 runtime `set_option maxRecDepth` overrides (`Lurk/Curve/MSM.lean`, `Lurk/Curve/Pasta.lean`)**:
  Verify `Pallas.FlatXYZZ.add` / `Vesta.FlatXYZZ.add` drop their `set_option maxRecDepth 8000 in` overrides directly (Lean `v4.36.0` LCNF handles them under default depth) and `Pallas.Jacobian.add` / `Vesta.Jacobian.add` eliminate `set_option maxRecDepth 20000 in` by splitting the non-degenerate `h ≠ 0` tail into `@[noinline] def addFinish (p : Jacobian) (q : @& Jacobian)`.
- **Performance & RC layout (`Lurk/Curve/Pasta.lean`)**:
  Verify `addFinish` takes `p` owned, `q` borrowed (`@&`), and the 6 intermediate `Limbs4` values unboxed as 24 `UInt64` arguments (with erased canonical `< Pasta.p`/`q` proof parameters) so `add` tail-calls `addFinish` with zero intermediate `Limbs4` heap allocations, zero typeclasses in hot loops (`D4`/`D87`), and preserved in-place `ResetReuse` on `p`.
- **Proof alignment (`proofs/LurkProofs/Curve/Pasta.lean`)**:
  Verify `Pallas.Jacobian.add_eq_jacAdd` and `Vesta.Jacobian.add_eq_jacAdd` (and all public curve/MSM theorem statements) remain unchanged with standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## [RG-172] Sync docs/README.md and docs/log.md for proof compression wave and AGENTS.md guidelines (2026-11-27)

Documentation only (`docs/{README,log,review-guide}.md`; zero changes to `Lurk/`, `Tests/`, or `proofs/`).

- **Updated proof-suite metrics & log (`docs/README.md`, `docs/log.md`)**:
  Verify the recorded post-compression `proofs/` totals (`59` files, `61,577` lines, `4,391` `--wfail` jobs; `-32,964L` / `-34.9%` vs. post-G3 `94,541L` and `-32,795L` / `-34.8%` vs. pre-G `94,372L`) and cross-references to `AGENTS.md` (`RG-168`) and `RG-169`–`RG-171` match `HEAD`.

## [RG-171] Compress Lang and VM proofs (-12,248 LOC) (2026-11-27)

Proofs only (`proofs/LurkProofs/Lang/BigStep.lean` and `proofs/LurkProofs/VM/{Collision,PointerStep,CircuitGadgets,StepOps,StepRules,StepSoundness}.lean`; zero changes to `Lurk/` or `Tests/`).

- **Big-step & CEK equivalence (`proofs/LurkProofs/Lang/BigStep.lean`, `2,593 → 995` LOC)**:
  Verify `bigStep_val_iff_cek`, `bigStep_err_iff_cek`, and `cek_steps_terminal_has_val` retain identical statements and are proved directly via the omni-WP CEK characterization (with redundant legacy `ContBigStep` proof bodies deleted and public compatibility declarations preserved).
- **Collision & pointer-VM execution (`proofs/LurkProofs/VM/{Collision,PointerStep}.lean`, `5,403 → 2,383` LOC)**:
  Verify the public collision/query API (`HasLane1Collision`, `QuerySub`, `AllActiveDomainTags`, `encode*_eq_imp_eq_or_collision`) and pointer-VM agreement/consistency theorems (`ptrStep_consistent`, `ptrStep_agrees_cek`, `prepareTrace_consistent`, `prepareTrace_exactHonestStep`, `lurk{Step,MultiStep}_exactHonestStep`) retain identical statements and standard axioms.
- **VM circuit soundness, completeness & end-to-end compatibility (`proofs/LurkProofs/VM/{CircuitGadgets,StepOps,StepRules,StepSoundness}.lean`, `18,928 → 11,298` LOC)**:
  Verify single-pass `VMMode`/`vcgen` specs and top-level `lurkStep_*` / `lurkMultiStep_*` theorems (`lurkStepBody_{sound_queries,complete_exact,verified}`, `lurkStep_compile_{sound,complete}`, `lurkStep_multistep_bigStep_{val,err}`, `lurkMultiStep_bigStep_{val,err}`) preserve all external signatures consumed by untouched `NovaComposition`, `CompressedComposition`, `ReifySoundness`, and `LurkProofs.lean`, with zero `maxHeartbeats`/`maxRecDepth`/`bv_decide`/`sorry` and `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

## [RG-170] Compress Curve/MSM and Nova proofs (-11,824 LOC) (2026-11-27)

Proofs only (`proofs/LurkProofs/Curve/{Model,Pasta,MSM}.lean` and `proofs/LurkProofs/Nova/{CommitmentModel,RelaxedR1CS,NIFS,RelaxedNIFS,IPA,IVC,CompressedSNARK,MLE,Sumcheck}.lean`; zero changes to `Lurk/` or `Tests/`).

- **Preserved specifications, encapsulation & public API**:
  Verify no Curve/MSM/Pedersen or Nova/IPA/Spartan/IVC/`CompressedSNARK` specification predicates, `LawfulCommitmentCurve`/`LawfulCommitmentKey` fields, plain `public section` encapsulation (`IVC.lean`, `RelaxedNIFS.lean`), or externally referenced theorem statements changed across the 12 modified modules (`30,307 → 18,483` LOC, `-11,824L` / `-39.0%`).
- **Curve & MSM unification (`proofs/LurkProofs/Curve/{Model,Pasta,MSM}.lean`, `9,458 → 5,221` LOC)**:
  Spot-check reduction of `jacAddMixed`/`xyzzAddMixed` to full addition, transparent named loop helpers (`limbs4ScalarMulLoop`, `batchToAffineLoop`, `packParLoop`, `bucketReduceLoop`, `combineWindowsLoop`, `seqWindowLoop`, `parWindowLoop`, `splitSubWindowLoop`, `parOrSplitWindowsLoop`, `msmWindowLoop`), and unified `FlatMSMModel` proofs (only unreferenced per-curve inner Pippenger sub-step wrapper duplicates were removed, kept generically on `FlatMSMModel`).
- **Nova unification (`proofs/LurkProofs/Nova/{CommitmentModel,RelaxedR1CS,NIFS,RelaxedNIFS,IPA,IVC,CompressedSNARK,MLE,Sumcheck}.lean`, `20,849 → 13,262` LOC)**:
  Spot-check new generic proof helpers (`CommitmentModel.{relFold_spec,isSatRelaxed_iff_constraints}`, `RelaxedR1CS` `PastaCycleUnified` & 4-limb kernel unification, `NIFS` generic cycle folding, `IVC` `GenericNIFSExtractor`/`unwind_to_soundness`, `IPA` direct `Nova.MLE` import & transparent `ConcreteIPA` `abbrev`s, `RelaxedNIFS` transparent spec `abbrev`s & Vandermonde helpers, `CompressedSNARK` `Std.WP.Triple` & `ProveCompleteProp` helpers, and `MLE`/`Sumcheck` unified accumulator & `verifyAux_eq_ok_iff` proofs). Zero trusted-boundary changes; `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

## [RG-169] Compress gadget verification proofs by 50% (17,812 → 8,920 LOC) (2026-11-27)

Proofs only (`proofs/LurkProofs/Gadgets/*.lean`; zero changes to `Lurk/`, `Tests/`, or public specs).

- **Preserved specifications & public API (`proofs/LurkProofs/Gadgets/*.lean`)**:
  Verify no `Spec` / `AssertSpec` definitions, `*_relocVerified` / `*_fp_endToEnd_*` theorem statements, or native algebraic/bijectivity/`IOPattern` laws were weakened or altered across the 14 modified gadget proof files (`17,812 → 8,920` LOC, `-8,892L` / `-49.9%`).
- **Pruned unused legacy projections**:
  Verify only externally unreferenced legacy `*_causal` / `*_sound` / `*_complete` / `*_implements` / `*_verified` wrappers were removed while all downstream-referenced projections and `@[spec]` triples remain intact (all downstream `Nova/*`, `VM/*`, `Curve/*`, and `Examples/*` modules build unchanged under `lake build --wfail`).
- **Proof-compression helpers & hygiene**:
  Spot-check private helpers (`forVec_assert_all`, `euclid_honest_check`, `wSum` linearity & `superCol_*` in `NonNative.lean`; unified `vcgen` + `grind` patterns in `NovaFold.lean`, `NovaAugmented.lean`, `Bits.lean`, `Poseidon.lean`, `Transcript.lean`, `Curve.lean`, `CurveGroup.lean`); zero `sorry`/`admit`/`native_decide`/`bv_decide`/`maxHeartbeats`/`maxRecDepth`, and `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

## [RG-168] Document modernized Lean v4.36.0 proof authoring guidelines in AGENTS.md (2026-11-27)

Documentation only (zero changes to `Lurk/`, `Tests/`, or `proofs/`).

- **Agent proof-authoring guidelines (`AGENTS.md`, "Before you start" & "Proof authoring guidelines (Modern Lean `v4.36.0` infrastructure)")**:
  Verify the new section accurately codifies `D41` and `D85`–`D88`: subtractive proof-refactoring quality bar, zero `sorry`/`admit`/`native_decide`/`bv_decide`/custom `axiom`/`maxHeartbeats`/`maxRecDepth` policy, single-pass `CircuitWP` (`RelocVerified`), the 5 mandatory `Std.WP`/`vcgen` rules and anti-mode-splitting guidance, active `@[grind]` rule sets & kernel-only `bv_normalize`, opaque-`n` `ZMod n` hygiene, and proof-only curve/Nova/VM unification boundaries.

## [RG-167] Complete Milestone G3: unify end-to-end claims, retire Causality/* & RelocMode, close G docs (2026-11-27)

Proofs and documentation only (zero changes to `Lurk/` or `Tests/`).

- **Relocation-safety contract alignment (`proofs/LurkProofs/Nova/StepContract.lean`)**:
  Verify adding `zi[i].auxBelow n` alongside `linHasPub zi[i] = false` in `LawfulStepCircuit.{noPub_ops,noPub_out}` matches `validateNoPub`'s `dummyZi` and `RelocVerified`, with no soundness weakening.
- **Single-pass augmented circuit verification (`proofs/LurkProofs/Nova/Augmented.lean`)**:
  Verify `secondaryAugmentedBody_relocVerified`, `primaryAugmentedBody_triple`, and `compile{Secondary,Primary}Augmented_{sound,complete}` preserve all public specifications consumed by `Nova/IVC.lean` with zero `Causality*` imports.
- **End-to-end IVC & `CompressedSNARK` master theorems & `RelocMode` deletion (`proofs/LurkProofs/VM/{NovaComposition,CompressedComposition}.lean`)**:
  Verify deletion of `RelocMode` (`~1,834L`) and all `*_ok` re-proofs (deriving `LawfulStepCircuit` directly from `.causal true` of `VMWP.lurkStepBody_vmTriple`), the `lurkStepCircuit ↔ lurkMultiStepCircuit 1` equivalence, `LurkStepMode`, `ClaimTarget := Option Lang.Val` / `MatchesClaimTarget`, `ValidNovaGenerators` / `ValidNovaCompressionGenerators`, the 4 master theorems (`lurk_{ivc,compressed}_verifyClaim_{sound,complete}_master`), and all 32 public claim corollaries (`lurk{Step,MultiStep}_verify{,Compressed}{,Error}Claim{,Checked}_{sound,complete}`).
- **`Causality/*` retirement & Milestone `G` closure (`proofs/LurkProofs.lean`, `proofs/LurkProofs/{Witness,PublicInput,Shape,Examples/Refinement}.lean`, `docs/{README,TODO,log}.md`)**:
  Verify all 15 `Causality*` files are deleted with zero remaining `Causality` imports across `proofs/`, moved `AllWires`/causality helpers and `*_fp_endToEnd_*` examples remain intact, zero `maxHeartbeats`/`maxRecDepth`/`sorry` overrides exist repo-wide, and `docs/{README,TODO,log}.md` accurately record Milestone `G` closure.

## [RG-166] Modernize VM/Lang proofs (G2d): grind Collision, verified PointerStep, omni-WP BigStep, single-pass vcgen StepSoundness (2026-11-26)

Proofs only (`Lurk/` completely untouched — exact `6,228` R1CS constraints, `6,235` aux, `0` `blowupWarnings` preserved).

- **Declarative `@[grind]` collision & oracle rules (`proofs/LurkProofs/VM/Collision.lean`, `proofs/LurkProofs/Lang/BigStep.lean`)**:
  Verify `QuerySub` (`@[grind]` refl/trans/append/sub), `@[grind]` annotations on `Ptr.ext`, `Tag` distinctness, `hashPair_inj_or_col`, `mkPair_inj_or_col`, `poseidonCommHash_inj_or_col`, and `OracleExtends.{refl,trans}`.
- **Verified pointer-VM interpreter & trace preparation (`proofs/LurkProofs/VM/PointerStep.lean`, `proofs/LurkProofs.lean`)**:
  Verify `Except`/`Option` WP (`PointerWP`/`exceptWP`) `@[spec]`s for `unpair`, `Store.internPair`, `Store.openComm`, and `checkWellFormedValPtr`, plus top-level `ptrStep_consistent`, `ptrStep_agrees_cek` (agreement with `CEK.step?` up to finite-query `HasLane1Collision`), `lurkStep_exactHonestStep`, `lurkMultiStep_exactHonestStep`, `ptrRunCheckpoints_consistent`, `prepareTrace_consistent`, and `prepareTrace_exactHonestStep` (`D78`).
- **`BigStep` omni-semantics `Std.WP.WP` (`proofs/LurkProofs/Lang/BigStep.lean`)**:
  Verify `instWPEvalExpr`, `instWPContFrame`, and `instWPState` with compositional `@[spec]` Hoare triples (`bigStepWP_*`, `stateWP_of_steps`), plus the single canonical `LurkProofs.Lang.cek_steps_terminal_has_val` (duplicate deleted from `StepSoundness.lean`).
- **Single-pass `RelocVerified` VM gadgets & thin causality stub (`proofs/LurkProofs/VM/CircuitGadgets.lean`, `proofs/LurkProofs/Causality/VMGadgets.lean`)**:
  Verify single-pass `cwp_to_relocVerified` + `vcgen` specs consuming `g2a-gadgets`'s canonical `*_relocVerified` / `@[spec]` rules directly, and the thin 11-line re-export stub in `Causality/VMGadgets.lean` preserving all `VM/NovaComposition` names.
- **Query-logged `VMMode` `vcgen` & semantic `PoseidonPort` specs (`proofs/LurkProofs/VM/{StepOps,StepRules,StepSoundness}.lean`)**:
  Verify compositional `PoseidonPort` coprocessor `@[scoped spec]` triples (`poseidonPermCompactGadget_vmSpec`, `poseidonHashPtrsCompact_vmSpec`, `poseidonCommHashCompact_vmSpec`, `condOp1Poseidon_vmSpec`) isolate all `Op.enforce` bridging to the single primitive `poseidonPermCompactGadget_query_mem`, verify single-pass `vcgen` across `stepOp1`/`stepOp2`/`stepValCont`/`stepVarLookup`/`stepCompoundExpr`/`lurkStepBody` covering active + inactive + causal + relocation `.causal true`, and confirm removal of all 5 `maxHeartbeats` overrides (`4,800,000 → 0`).

## [RG-165] Migrate gadgets to single-pass RelocVerified and stub Causality/* (2026-11-26)

Proofs only (zero runtime `Lurk/` changes; `-3,330` net LOC across 29 owned proof files).

- **`LawfulPubShape` isomorphism & public-input specs (`proofs/LurkProofs/PublicInput.lean`)**:
  Verify `lawfulPubShape_of_iso` assumptions and the simplified `LawfulPubShape` instances for `Ptr`, `CurvePoint`, `R1CSInstance`, `RelaxedR1CSInstance`, `CycleR1CSInstance`, and `CycleRelaxedR1CSInstance` preserve `encodePub`/`decodePub`/`pubWires` offset alignment.
- **Domain `@[grind]` rules (`proofs/LurkProofs/Gadgets/{Basic,Transcript,CurveGroup}.lean`)**:
  Verify `@[grind =]` on `IsBool`, `IOPattern.stepAbsorbN_mkAbsorb` / `stepSqueezeN_mkSqueeze` (replacing manual `hr0..hr9` SAFE stepping in `NovaFold` / `NovaAugmented`), and `toWeierstrassPoint_*` (`@[grind =]` / `@[grind inj]` / `@[grind →]`) introduce no unintended e-matching blowup or soundness gaps.
- **Single-pass 4-mode `RelocVerified` gadget specs (`proofs/LurkProofs/Gadgets/{Poseidon,NonNative,NovaFold,NovaAugmented,Basic,Bool,Bits,Mux,Cons,Curve,CurveGroup,IsZero,IsEqual,Merkle,Transcript}.lean`)**:
  Verify top-level `*_relocVerified` signatures (`poseidonPermCompactGadget_relocVerified`, `poseidonSpongeGadget_relocVerified`, `scalarMulBitsFast_relocVerified`, `limbsMulAddModFast_relocVerified`, `{cycleNova,nova}NIFSVerifyCheckedCompact_relocVerified`, `ivcStateHashCompact_relocVerified`, `assertNativeMatchesLimbs_relocVerified`) and confirm preserved `*_verified` / `*_causal` projections remain compatible with `Nova/Augmented.lean` and `VM/*` until Wave 3.
- **`Causality/*` retirement stubs (`proofs/LurkProofs/Causality/*.lean`, `proofs/LurkProofs/Causality.lean`)**:
  Verify all 12 owned gadget causality modules are thin re-export stubs, all 3 copy-pasted `mergeSortedAux_auxBelow` proofs are removed in favor of `Lin.varPred_compact` / `Lin.wfBelow_compact`, and `Causality/Helpers.lean` + `Causality.VMGadgets` re-export remain intact for Wave 2d and Wave 3.

## [RG-164] Factor Pasta field, sqrt, curve, and MSM proofs via shared proof-side models (2026-11-26)

Proofs only (zero runtime `Lurk/` changes; concrete `Limbs4`/`PallasFp`/`VestaFp`/`Jacobian`/`FlatXYZZ` layouts untouched per `D87`).

- **Shared CIOS Montgomery model (`proofs/LurkProofs/PastaField.lean`)**:
  Verify `MontLimbs4Model` preserves opaque-`n` `ZMod n` bridge lemmas (never unfolding 255-bit moduli in `whnf`) and that `PallasFp.instFieldModel` / `VestaFp.instFieldModel` retain direct runtime data-field projections (`primeField_from_fieldModel_eq_runtime := rfl`) while delegating ring/field laws to `MontLimbs4Model.toFieldModel`.
- **Shared Tonelli-Shanks `sqrt` model (`proofs/LurkProofs/Field/Sqrt.lean`)**:
  Verify `TonelliSqrtModel` factors `rootTable`, `mulRootPow` (including early `ForInStep.done` exit via `Std.WP` `vcgen`), `sqrt`, `sqrtCanonical`, and `isSquare` for both `PallasFp` and `VestaFp` with zero `__do_jp` references.
- **Proof-side flat curve & XYZZ model (`proofs/LurkProofs/Curve/Model.lean`, `proofs/LurkProofs.lean`)**:
  Verify `FpBridgeModel`, `GenericJacobian` (`dbl-2009-l`, `madd-2007-bl`, `add-2007-bl`), `GenericXYZZ` (using `sym_lift_lets`, zero `maxRecDepth` / `zeta := false`), `GenericLoops` (`scalarMul`, `batchToAffine` via `Std.WP` `vcgen`), `FlatCurveModel`, and `FlatXYZZModel`.
- **Unified Pallas/Vesta curve & MSM specializations (`proofs/LurkProofs/Curve/{Pasta,MSM}.lean`)**:
  Verify `Pallas`/`Vesta` `curveModel`/`xyzzModel`/`msmModel` instances, unified `FlatMSMModel` (`accumBytesLoop` unifying `accumChunk`/`accumPrepackedChunk`, `msmWindowLoop`, `parOrSplitWindows`), `Std.WP` `vcgen` loop specs, kernel-only `bv_normalize` + `grind` in `uint64_reconstruct_le` (strictly zero `bv_decide` / `Lean.ofReduceBool`), and preservation of all public Pallas/Vesta curve, MSM, and Pedersen theorem signatures.

## [RG-163] Modernize Nova runtime helpers and proofs via LawfulCommitmentCurve and Std.WP vcgen (G2c) (2026-11-26)

- **Unified curve-cycle & padded/unpadded commitment model (`proofs/LurkProofs/Nova/CommitmentModel.lean`, `proofs/LurkProofs.lean`)**:
  Verify `LawfulCommitmentCurve`, `LawfulCommitmentKey`, and `(wLen, eLen)`-parameterized `SatAt` / `SatRelaxedAt` (checking R1CS constraints on `W.extract 0 shape.numAux` and `E.extract 0 shape.numCons`) accurately capture both unpadded IVC `(numAux, numCons)` and padded `CompressedSNARK` `(ipaKeySize, ipaKeySize)` openings (`AUD-40` / `D87`), and verify `except_eq_ok_iff_of_triples` soundly bridges `Std.WP.Triple` (`⊤`/`⊥`) to `Except.ok`.
- **Runtime `initTranscript` helpers & `Lurk.Util.Parallel` adoption (`Lurk/Nova/{IPA,RelaxedNIFS,Spartan,RelaxedR1CS}.lean`)**:
  Verify `IPACore.initTranscript`, `RelaxedNIFSCore.initTranscript`, and `SpartanCore.initTranscript` preserve the exact Fiat-Shamir byte stream and that `Lurk.Util.Parallel` adoption leaves hot inner loops (`evalRow{Vesta,Pallas}Loop`, `evalRowDual{Vesta,Pallas}Loop`, `computeCrossTermAndSatFast`) untouched with zero Mathlib or `@[extern]` additions.
- **Named `Prop` spec structures & `Except` `vcgen` (`proofs/LurkProofs/Nova/{IVC,IPA,CompressedSNARK}.lean`)**:
  Verify `PublicParams.Valid`, `PublicParams.ValidForCompression`, `IVCVerifyProp`, `IPAVerifySpec`, `IVCHeaderProp`, `CompressedVerifyProp`, and `SpartanVerifySpec` discharged via `Std.WP` `vcgen`, backwards-compatible `*_iff` corollaries, and `unwindIVCGeneric` unifying unpadded & padded IVC soundness unwinding.
- **Generic curve-cycle theorem specializations (`proofs/LurkProofs/Nova/{RelaxedR1CS,NIFS,RelaxedNIFS,IPA,CompressedSNARK,PedersenBridge,MLE,Sumcheck}.lean`)**:
  Verify Pallas/Vesta `LawfulCommitmentCurve` instances and `PedersenBridge.lean` `LawfulCommitmentKey` discharge specialize folding, 3-challenge Vandermonde extraction, OTP bijection, blinded Schnorr ZK-IPA, and Spartan completeness with standard Lean axioms only and zero downstream breakage.

## [RG-162] Add 4-mode Circuit WPMonad, LawfulShape, and SymM verification tactics (2026-11-26)

- **4-mode `Circuit` WP semantics & `RelocVerified` specs (`proofs/LurkProofs/CircuitWP.lean`, `proofs/LurkProofs.lean`)**:
  Verify `CMode`, `cwp`, `instWPMonadCircuit`, `Spec.RelocVerified`, `AssertSpec.RelocVerified` (and `.verified` projections), `cwp_to_relocVerified` / `cwp_to_assert_relocVerified`, and the `@[spec]` library (core primitives, `for*`/`fold*`/`map*` collection combinators, child gadget lifters, and `LawfulShapeOps` generic shape specs). Confirm all four modes (`.sound`, `.complete`, `.causal false`, `.causal true`) accurately capture soundness, completeness, gadget causality, and relocation safety (`.pub`-free + aux-only causal), and that `@[spec]` preconditions keep `∧` and `∀ out m, n ≤ m → ...` outside `match mode with` (§3.3).
- **Witness `@[grind]` & relocation predicates (`proofs/LurkProofs/Witness.lean`)**:
  Verify `@[grind =]` rules on `Env.get_{pub,aux}` / `Lin.eval_*`, `@[grind →]` on `Lin.{auxBelow,wfBelow}_mono`, `Lin.noPub`, `Lin.wfBelow`, `Lurk.Reloc.{OpNoPub,OpsNoPub,AgreeAuxBelow,GenAuxOnlyCausal,OpsAuxOnlyCausal}` (matching `Lurk.Nova.Ops{NoPub,AuxOnlyCausal}` semantics without name collisions), and `GenWf`.
- **`LawfulShape` & generic shape traversals (`proofs/LurkProofs/Shape.lean`, `proofs/LurkProofs.lean`)**:
  Verify `LawfulShape` laws and instances across all Lurk/Nova shapes, `LawfulPubShape` offset/`wfBelow` lemmas, and `ShapeOps` generic operations (`assertShapeEq`, `condAssertShapeEq`, `selectShape`).
- **`SymM` verification pipeline & boolean `@[grind]` helpers (`proofs/LurkProofs/Tactics/Sym.lean`, `proofs/LurkProofs/Tactics.lean`, `proofs/LurkProofs.lean`)**:
  Verify `register_sym_simp lurk_sym_simp` (confirming `lurk_sym_circuit` excludes `Std.WP.WP.wp` / `cwp`), `sym_lift_lets`, `split_cmode`, `circuit_verify`, and that `isBool_mul_zero_of_sum_isBool` explicitly requires `(2 : F) ≠ 0`.
- **Single-pass 4-mode end-to-end validation (`proofs/LurkProofs/Examples/Refinement.lean`)**:
  Verify `isZeroNaive_relocVerified`, `isEqualWith_relocVerified`, `isEqualNaive_relocVerified`, and structured-shape `ptrMuxChecked_relocVerified` discharge all 4 modes in a single `vcgen`/`circuit_verify` + `grind` pass with standard Lean axioms only.

## [RG-161] Modernize Wave 1 core foundations (G1a, ArrayLemmas, Util.Parallel) (2026-11-26)

- **`TranscriptField` typeclass diamond fix (`Lurk/Nova/Transcript.lean`, `Lurk/Nova/{Sumcheck,IPA,Spartan}.lean`, `Tests/Nova{Sumcheck,IPA,Compressed}.lean`, `proofs/LurkProofs/Nova/{Sumcheck,IPA,CompressedSNARK}.lean`)**:
  Verify changing `class TranscriptField (F : Type) extends PrimeField F` to `class TranscriptField (F : Type) [PrimeField F]` breaks the `[PrimeField F]`/`[FieldModel F]` instance diamond (eliminating `primeField_eq`/`toPrimeField`/`subst hpf` workarounds in Nova proofs) without changing transcript methods or runtime behavior.
- **`FieldModel.charP` instance & `@[grind]` API (`proofs/LurkProofs/Field.lean`)**:
  Verify replacing `Mathlib.Algebra.CharP.Defs` with `Mathlib.Algebra.CharP.Basic`, promoting `FieldModel.instCharP : CharP F (modulus F)`, and adding `@[grind hom_pred]` on `toNat_lt`, `@[simp, grind =]` on `toNat_{zero,one}`, `@[grind =]` on `toNat_{add_of_lt,mul_of_lt,natCast_of_lt}`, and `@[grind →]` on `natCast_injective_of_lt`.
- **`Lin.compact` typeclass scope & `@[lurk_circuit, grind =]` (`proofs/LurkProofs/Compiler.lean`, `proofs/LurkProofs/Gadgets/NonNative.lean`)**:
  Verify `Lin.eval_compact` / `Lin.eval_compactIfLarge` carry `@[simp, lurk_circuit, grind =]`, `Lin.auxBelow_compact` / `Lin.auxBelow_compactIfLarge` are weakened to `[PrimeField F]` via generic `Lin.varPred` / `Lin.varPred_compact`, and the 5-site `circuit_simp` adjustment in `Gadgets/NonNative.lean` preserves all top-level specs.
- **Nova array/padding `@[grind]` lemmas (`proofs/LurkProofs/Nova/ArrayLemmas.lean`, `proofs/LurkProofs.lean`)**:
  Verify leaf `@[grind =]` / `@[grind .]` rules for `Array.getInternal`/`getD`, `MLE.padPow2Zero`, `extract`, and `R1CSShape` padding bounds (`numAux_le_ipaKeySize`, `numCons_le_ipaKeySize`, `minGenerators_le_ipaKeySize`).
- **Shared parallel chunking & equivalence proofs (`Lurk/Util/Parallel.lean`, `Lurk.lean`, `proofs/LurkProofs/Util/Parallel.lean`, `proofs/LurkProofs.lean`)**:
  Verify `@[inline, specialize]` combinators (`mapRange`, `allRange`, `parallelChunks`, `parallelChunkAll`, `parallelMap`, `parallelAll`) introduce zero Mathlib/external/`@[extern]` dependencies, and verify observational-equivalence theorem statements `parallelChunks_eq_seq`, `parallelChunkAll_eq_seq`, `parallelMap_eq_ofFn`, and `parallelAll_eq_true_iff`.

## [RG-160] Add proof modernization design and decisions D85–D88 (2026-11-26)

Documentation only (no code or proof changes).

- **Confirmed proof-modernization decisions `D85`–`D88` (`docs/decisions.md`)**:
  Verify settled decisions `D85` (single-pass 4-mode `Std.WP.WPMonad (Circuit F H)` + `SymM` `vcgen` / `register_sym_simp` + `LawfulShape`, retiring `Causality/*` and `RelocMode`), `D86` (project-wide `@[grind hom]` / `@[grind hom_pred]` + kernel-only `bv_normalize`, explicitly rejecting `bv_decide` to preserve `D41` standard axioms, promoting `FieldModel.charP` to `instance`, and switching `TranscriptField` to a `[PrimeField F]` parameter), `D87` (proof-only `FlatCurveModel` and `(wLen, eLen)`-parameterized `LawfulCommitmentCurve` leaving concrete runtime `UInt64` layouts untouched for zero runtime overhead), and `D88` (`Except`/`Id` `vcgen`/`mvcgen`, verified `PointerStep.ptrStep`/`prepareTrace`, `PoseidonPort` coprocessor specs, `BigStep` omni-WP, and `ClaimTarget` / `rc = 1` claim-matrix unification).
- **Authoritative implementation blueprint & wave topology (`docs/proof-modernization-design.md`)**:
  Verify fixed invariants (§1.2: zero runtime slowdown, `[propext, Classical.choice, Quot.sound]` axioms only, Lean `module` encapsulation, top-level theorem preservation), `CMode` / `Std.WP` + `vcgen` technical rules (§3.1–§3.3), `@[grind]` & `SymM` specifications (§4–§5), proof-side curve/protocol/VM abstractions (§6–§7), and the strictly disjoint 3-wave file-ownership table (`G1` → `G2a`/`G2b`/`G2c`/`G2d` → `G3` in §8).
- **Backlog & design-doc index sync (`docs/TODO.md`, `docs/README.md`, `docs/log.md`)**:
  Verify Milestone `G` (`G1`, `G2a`–`G2d`, `G3`) in `docs/TODO.md`, the `proof-modernization-design.md` index entry in `docs/README.md`, and the `2026-11-26` session entry in `docs/log.md`.

## [RG-159] Close E8 CompressedSNARK audit (C9) and confirm D84 (2026-11-26)

Documentation only (no code or proof changes).

- **Confirmed design decision `D84` (`docs/decisions.md`, `docs/open-questions.md`)**:
  Verify promotion of `I37` (`"curve_branch"` `0`/`1` shared-transcript fork in `CompressedSNARK`) to settled decision `D84` (Decided, 2026-11-26), clearing all pending `I` entries in `docs/open-questions.md`.
- **Audit closure & spec alignment (`docs/audit-2026-11-26.md`, `docs/compressed-snark-design.md`)**:
  Verify `docs/audit-2026-11-26.md` is marked **Closed** with resolution tags (`AUD-38`: `RG-156` `fcd050e`; `AUD-39`/`AUD-41`/`AUD-42`: `RG-157` `ca8b6c4`; `AUD-40`: `RG-158` `6ee1b1b`; `I37` → `D84`: `RG-159`), and verify `docs/compressed-snark-design.md` (§1, §3.1, §4, §5.2, §6.2, §7, §9.1–§9.2, §10.1) accurately reflects standalone transcript binding, `rTnifsU2` blinding, `proveIO`/`compressProofIO` unblinded-IVC guards, `VestaFp.ofNat numSteps` / `arity < UInt32.size` / `numCycles < UInt64.size` header bounds, `D84`, and padded `isSatRelaxedPadded` / `CompressedNIFSExtractor pp` / `U_slack` non-vacuity proofs.
- **Design-doc index & backlog sync (`docs/TODO.md`, `docs/README.md`, `docs/log.md`)**:
  Verify deletion of finished `C9` in `docs/TODO.md`, updated status/counts in `docs/README.md` (`1,796/1,796` `lake test` checks, `4,403` `proofs/` jobs, all audits closed), and the `C9` + `D84` closure entry in `docs/log.md`.

## [RG-158] Refine CompressedSNARK extractors to padded ipaKeySize witness satisfaction (2026-11-26)

- **Padded satisfaction predicates & `U_slack` non-vacuity (`AUD-40`, `proofs/LurkProofs/Nova/RelaxedR1CS.lean`, `proofs/LurkProofs/Nova/CompressedSNARK.lean`)**:
  Verify `{Pallas,Vesta}.{isSatPadded,isSatRelaxedPadded}` (requiring length-`shape.ipaKeySize` Pedersen openings paired with `SatConstraints`/`SatRelaxedConstraints` on `extract 0 shape.numAux` and `extract 0 shape.numCons`), upward lifts `{Pallas,Vesta}.{isSat_to_isSatPadded,isSatRelaxed_to_isSatRelaxedPadded}`, and machine-checked non-vacuity lemmas `{Pallas,Vesta}.isSatRelaxedPadded_slack_nonvacuous{,_of_generators}` confirming `U_slack = { commW := ck.gens[shape.numAux], commE := .inf, u := 0, x := #[0, 0] }` admits a valid padded witness whenever `shape.numAux < shape.ipaKeySize ≤ ck.gens.size`.
- **Padded 3-challenge `RelaxedNIFS` Vandermonde extraction (`proofs/LurkProofs/Nova/RelaxedNIFS.lean`)**:
  Verify `{Pallas,Vesta}.RelaxedNIFS.{ExtractOutcomePadded,extract_of_three_challenges_padded{,_of_binding,_prop,_folded,_of_generators,_of_valid}}` extract `isSatRelaxedPadded` witnesses or a concrete `PedersenCollision ck`.
- **Scoped padded extractors & end-to-end unwinding (`proofs/LurkProofs/Nova/{IVC,CompressedSNARK}.lean`, `proofs/LurkProofs/VM/CompressedComposition.lean`)**:
  Verify `CompressedNIFSExtractor pp`, `unwindIVCPadded`, and `Lurk.Nova.unwindIVCPadded_sound` (preserving existing `NIFSExtractor`/`unwindIVC`/`RecursiveSNARK.{verify,verifyChecked}_sound` unchanged), updated `{Pallas,Vesta}.{RelaxedR1CSSNARK,RelaxedNIFS}.Extractor` bundled in `RelaxedR1CSSNARKExtractor pp`, and all 12 updated compressed soundness theorems (`CompressedSNARK.{verify_sound,verify_sound_of_extractors,verifyChecked_sound}`, 4 `*_compressed_verify*_sound_cek`, and 8 `lurk*_verifyCompressed*Claim*_sound`). Verified: `lake build --wfail` (149 jobs), `lake test` (`1,796` `ok` checks), and `cd proofs && lake build --wfail` (4,403 jobs, 0 warnings, zero `sorry`/axioms, `[propext, Classical.choice, Quot.sound]` only).

## [RG-157] Blind nifsU2.commT, guard unblinded compress IO, and enforce header width bounds (2026-11-26)

- **Blinded `nifsU2.commT` (`AUD-39`, `Lurk/Nova/CompressedSNARK.lean`)**:
  Verify `CompressRandomness.rTnifsU2 : PallasFp := 0` (sampled via `rng.nextPallas` in `CompressRandomness.sample`, `0` in `CompressRandomness.zero`) is passed to `Vesta.NIFS.proveChecked` in `CompressedSNARK.prove`, eliminating unblinded `rT = 0` leakage and `proveIO` linkability on `numSteps ≥ 2`.
- **Unblinded-IVC guards on IO compression (`AUD-41`, `Lurk/Nova/CompressedSNARK.lean`, `Lurk/VM/StepCircuit.lean`)**:
  Verify `CompressedSNARK.proveIO` and `Lurk.VM.compressProofIO` reject unblinded IVC inputs (`ri1 == 0 || ri2 == 0 || rW1.rW == 0 || l_w2.rW == 0`) with an actionable `Except.error`, while pure `CompressedSNARK.prove` and `Lurk.VM.compressProof` continue to accept arbitrary schedules for deterministic tests and completeness theorems.
- **Header integer-width bounds (`AUD-42`, `Lurk/Nova/CompressedSNARK.lean`, `Lurk/Nova/IVC.lean`, `Lurk/VM/StepCircuit.lean`)**:
  Verify `CompressedSNARK.initTranscript` absorbs `VestaFp.ofNat numSteps` (`absorbVesta "num_steps"`) without `UInt64` truncation across `numSteps * 2^128 < min(p, q)`, `PublicParams.isValidForCompression` enforces `arity < UInt32.size` (matching `CompressedSNARK.toBytes`), and `LurkCompressedProof.verify`, `compressProof{,IO}`, and `verifyCompressed{,Error}Claim{,Checked}` enforce `numCycles < UInt64.size` (matching `LurkCompressedProof.toBytes`).
- **Regression tests & formal proof updates (`Tests/NovaCompressed.lean`, `Tests/LurkCompressed.lean`, `proofs/LurkProofs/Nova/{IVC,CompressedSNARK}.lean`, `proofs/LurkProofs/VM/CompressedComposition.lean`)**:
  Verify `AUD-39` (`nifsU2.commT != .inf` at 1 step and distinct across independent 2-step `proveIO` runs), `AUD-41` (rejection of zero schedule and individual zero `ri1`/`ri2`/`rW1.rW`/`l_w2.rW`), and `AUD-42` (`initTranscript` distinguishing `2` vs `2 + UInt64.size`, `arity ≥ 2^32`, `numCycles ≥ UInt64.size`), plus updated theorem statements for `PublicParams.isValidForCompression_eq_true_iff`, `PublicParams.setupWithAdvice_isValidForCompression` (`hArity : arity < UInt32.size`), `CompressedSNARK.prove_complete` (arbitrary `rand.rTnifsU2`), `CompressRandomness.ValidFor_sample`, and `lurk{MultiStep,Step}_verifyCompressed{,Error}Claim{,Checked}_complete` (`hCycles : extraSteps + 1 < UInt64.size`). Verified: `lake build --wfail` (149 jobs), `lurk` (227 jobs), `bench` (214 jobs), `lake test` (`1,796` `ok` checks), and `cd proofs && lake build --wfail` (4,403 jobs, 0 warnings, zero `sorry`/axioms).

## [RG-156] Bind public instances in standalone IPA, RelaxedNIFS, and Spartan transcripts (2026-11-26)

- **Standalone Fiat-Shamir public-instance binding (`AUD-38`, `Lurk/Nova/{IPA,RelaxedNIFS,Spartan}.lean`)**:
  - `Lurk/Nova/IPA.lean`: verify `IPACore.{proveWith,replayVerifyTranscript}` absorb `rPoint` via `TranscriptField.absorbArray … "ipa_r" rPoint` between `"ipa_C"` and `"ipa_v"` before squeezing `"ipa_u_scale"` (closing the standalone hyperbola evaluation-point forgery).
  - `Lurk/Nova/RelaxedNIFS.lean`: verify `RelaxedNIFSCore.challenge` and `{Pallas,Vesta}.RelaxedNIFS.challenge` take `U1` and absorb `"rnifs_U1_commW"`, `"rnifs_U1_commE"`, `"rnifs_U1_u"`, `"rnifs_U1_x"` before `U2` and `commT` (matching `microsoft/Nova`'s `NIFSRelaxed` and closing the standalone `U1 = -ρ · U2` forgery).
  - `Lurk/Nova/Spartan.lean`: verify `SpartanCore.absorbStatement` absorbs `O(1)` shape dimensions (`"spartan_numCons"`, `"spartan_numAux"`, `"spartan_numPub"` as `UInt64`) and `U` (`"spartan_U_commW"`, `"spartan_U_commE"`, `"spartan_U_u"`, `"spartan_U_x"`) in `SpartanCore.{proveWith,verifyWith}` after `check*Inputs` and before squeezing `"outer_tau"` (closing the post-`α` commitment cancellation and pre-`τ` standalone forgeries).
- **Standalone forgery regression tests (`Tests/NovaIPA.lean`, `Tests/NovaCompressed.lean`)**:
  Verify the 6 new `AUD-38` negative regression checks covering Pallas/Vesta IPA hyperbola `rPoint' ≠ rPoint` with identical `computeFinalB`, `RelaxedNIFS` `U1 = -ρ · U2` + per-field `U1` challenge binding, and `Spartan` post-`α` `commW = α · P, commE = -P` cancellation, tampered `U`, and `shape.numCons` binding (`1,791` `ok` checks in `lake test`, `lake build --wfail` 149 jobs, 0 warnings).
- **Formal transcript-spec & completeness updates (`proofs/LurkProofs/Nova/{IPA,RelaxedNIFS,CompressedSNARK}.lean`)**:
  Verify updated statements for `replayVerifyTranscript_spec`, `proveWith_complete`, `verifyWith_{eq_ok_iff,toMathlib_of_ok}`, `{Pallas,Vesta}.IPA.{verify_eq_ok_iff,verify_toMathlib_of_ok,prove_complete}*`, `{Pallas,Vesta}.RelaxedNIFS.{challenge_ne_zero,verify_eq_ok_iff}`, `core_{verify_eq_ok_iff,prove_complete}`, and `spartan_stages123_complete` (`cd proofs && lake build --wfail`: 4,403 jobs, 0 warnings, zero `sorry`/axioms).

## [RG-155] Record E8 CompressedSNARK cryptographic audit (AUD-38–AUD-42) (2026-11-26)

- **Audit report & `microsoft/Nova` parity matrix (`docs/audit-2026-11-26.md`)**:
  Verify findings `AUD-38` (standalone `Spartan`/`RelaxedNIFS`/`IPA` Fiat-Shamir instance binding), `AUD-39` (`nifsU2.commT` unblinded `rT = 0` in `CompressedSNARK.prove`), `AUD-40` (uninhabited unpadded `RelaxedR1CSSNARKExtractor` hypothesis in `proofs/` due to `numAux < ipaKeySize` slack generators and `∀ tr` quantification), `AUD-41` (`proveIO` / `compressProofIO` unblinded-IVC ZK footgun), and `AUD-42` (`initTranscript` `numSteps.toUInt64` and `toBytes` `arity.toUInt32` bounds), plus the verification note confirming `I37`.
- **Design-doc index & backlog updates (`docs/README.md`, `docs/TODO.md`, `docs/open-questions.md`, `docs/log.md`)**:
  Verify `C9` in `docs/TODO.md`, the `I37` audit note in `docs/open-questions.md`, and the open-audit status in `docs/README.md` (`Where things stand` and `Files in this directory`).

## [RG-154] Update docs to close E8 CompressedSNARK milestone (2026-11-25)

- **Design-doc closure (`docs/README.md`, `docs/TODO.md`, `docs/log.md`)**:
  Verify `docs/README.md` (`Where things stand`, `Code layout`, `Files in this directory`, `1,786/1,786` `lake test` checks, `4,403` `proofs/` jobs), deletion of finished `E8a`–`E8e` items in `docs/TODO.md` (leaving `E9` and `F5`), and the `E8a`–`E8e` summary entry in `docs/log.md` (noting pending `I37` review).

## [RG-153] Add formal verification of Nova CompressedSNARK and Lurk claims (E8e) (2026-11-25)

- **MSB-first MLE & Sumcheck proofs (`proofs/LurkProofs/Nova/MLE.lean`, `proofs/LurkProofs/Nova/Sumcheck.lean`)**:
  Verify `EqPoly.{evals_get_bool,evals_getElem_eq_evalBits,sum_evals}`, `MLE.{eval_bindFirst,eval_eq_dot_evals,eval_padPow2Zero,eval_splitZ,sparseMat_sum_eq,eval_sparseABC_mul_splitZ,satRelaxed_outerSum_eq_zero}`, `UniPolyDeg2`/`UniPolyDeg3.fromEvals_spec` + `toPolynomial_fromEvals_eq`, `Sumcheck.{proveProductDeg2_complete,proveBatchDeg2_complete,proveOuterDeg3_complete}`, and Schwartz-Zippel round-disjunct soundness `outerDeg3_soundness_step_disjunct`.
- **ZK `RelaxedNIFS` proofs (`proofs/LurkProofs/Nova/RelaxedNIFS.lean`)**:
  Verify `Pallas`/`Vesta` `computeCrossTermGeneralFast_eq`, `computeRandE_eq`, `sampleRandomSatisfyingRelaxed_complete_of_generators`, constructive 3-challenge extraction `RelaxedNIFS.extract_of_three_challenges` (returning either `(W1, W2, T, rT)` or a concrete `PedersenCollision ck` witness, plus `_of_binding` and `_folded`), `RelaxedNIFS.prove_complete_of_generators`, and `RelaxedNIFS.otp_bijection`.
- **ZK-IPA proofs (`proofs/LurkProofs/Nova/IPA.lean`)**:
  Verify `Pallas`/`Vesta.IPA` `batchInvert_spec`, `computeFinalB_eq`, `proveRoundsLoop_round_step`, `verify_eq_ok_iff`, `verify_toMathlib_of_ok`, and `prove_complete_of_generators` (note explicit `deriveU?.isSome = true` hypotheses carried because kernel `decide` stalls on Poseidon hash-to-curve).
- **Spartan & `CompressedSNARK` proofs (`proofs/LurkProofs/Nova/CompressedSNARK.lean`)**:
  Verify `Pallas`/`Vesta.RelaxedR1CSSNARK.prove_complete_of_generators`, `RelaxedR1CSSNARKExtractor` (bundling `RelaxedR1CSSNARK.Extractor` + `RelaxedNIFS.Extractor`), `CompressedSNARK.{verify_eq_ok_iff,verifyChecked_eq_ok_iff,prove_complete_of_generators,proveSteps_complete_of_generators}`, and `CompressedSNARK.{verify_sound,verifyChecked_sound}` unwinding into `unwindIVC`.
- **Lurk compressed claim composition & exports (`proofs/LurkProofs/VM/CompressedComposition.lean`, `proofs/LurkProofs.lean`)**:
  Verify `lurkStep_setup_isValidForCompression`, `lurkMultiStep_setupWithRC_isValidForCompression`, `lurk{MultiStep,Step}_verifyCompressed{,Error}Claim{,Checked}_{sound,complete}` (zero `PedersenHomomorphic` hypotheses on completeness), zero `sorry`/`admit`/`axiom`/`native_decide`, `[propext, Classical.choice, Quot.sound]` axioms verified, and `cd proofs && lake build --wfail` (4,403 jobs) + `lake test` (`1,786/1,786` checks) clean.

## [RG-152] Add LurkCompressedProof, CLI --compress, and compression benchmarks (E8d) (2026-11-25)

- **`LurkCompressedProof`, per-cycle OS blinding, & claim-bound verification (`Lurk/VM/StepCircuit.lean`)**:
  Verify `proveTraceWithBlinding` (independent per-cycle `BlindingSchedule`s sampled via `SeededRNG.fromOS` / `sampleBlindingScheduleArray` in `proveTraceCompressedIO` and `proveCompressed{,WithRC}IO`), `LurkCompressedProof` (`"LRK2LC01"` 8B magic + 8B LE `numCycles` + `z0` + `zOut` + 4B LE `snarkLen` + `snark.toBytes`, bounded `4MB` check, exact EOF), `compressProof{,IO}`, and `D83` claim-bound verifiers (`verifyCompressedClaim{,Checked}`, `verifyCompressedErrorClaim{,Checked}`).
- **CLI `--compress` & REPL `!(prove-compressed ...)` (`Lurk/CLI.lean`)**:
  Verify `--compress` on `evalCmd`, `proveCmd`, and `lurkCmd` (with `--compress` implying prove on `eval`/`lurk`), `ProveReport` fields (`compress`, `compressMs?`, `compressedVerifyMs?`, `compressedBytes?`), `proveAndVerifyExpr` rejecting `!pp.isValidForCompression`, sampling per-cycle OS `BlindingSchedule`s via `proveTraceWithBlinding`, verifying via `verifyCompressed{,Error}ClaimChecked`, `formatProveReport` printing `Compress    : prove=<ms> ms, verify=<ms> ms, size=<bytes> B`, and `evalMetaCmd` / `replHelpText` for `!(prove-compressed <expr>)`.
- **Compression tests (`Tests/LurkCompressed.lean`, `Tests/LurkCLI.lean`, `Tests/Main.lean`)**:
  Verify `Tests.LurkCompressed.run` (`rc = 1` & `rc = 3` pure/IO proofs, `(hide ...)` / `(open ...)` functional commitments, error claims, `"LRK2LC01"` malleability rejections, negative claim/`PublicParams` rejections) and CLI/REPL `--compress` & `!(prove-compressed ...)` fail-closed tests (`1,786/1,786` `lake test` checks, `lake build --wfail`, `lurk`, `bench`, and `cd proofs && lake build --wfail` (4,391 jobs) clean with zero warnings).
- **End-to-end benchmarks (`Tests/NovaBench.lean`, `Tests/LurkBench.lean`, `bench/lurk_beta_compare.rs`, `docs/benchmarks.md`)**:
  Verify `ipaKeySize` setup / OS-blinded `CompressedSNARK` benchmark paths and `docs/benchmarks.md` Section `RG-152` tables (`10,192 B` `cubicStep`; `10,352 B` / `947.81 ms` prove / `116.00 ms` verify at `rc = 1`; `10,932 B` / `2,653.19 ms` prove / `370.54 ms` verify at `rc = 10` vs. Rust `lurk-beta` `10,512 B` / `11,136 B`).

## [RG-151] Add ZK RelaxedNIFS, Relaxed-R1CS Spartan, and CompressedSNARK with serialization (E8c) (2026-11-25)

- **Zero-knowledge `RelaxedNIFS` & random-instance sampling (`Lurk/Nova/RelaxedNIFS.lean`)**:
  Verify `RandomRelaxedSeed`, `sampleRandomSatisfyingRelaxed` (`ERand = Az ∘ Bz - u · Cz`, zero-seed fast path, shape/key/length checks), and `Pallas`/`Vesta.RelaxedNIFS.{prove,verify}` (`E* = E1 + ρ · T + ρ² · E2`, `commE* = commE1 + [ρ] · commT + [ρ²] · commE2`, `isOnCurve` on all 5 commitments, arity match, and `ρ ≠ 0`).
- **Relaxed-R1CS Spartan SNARK (`Lurk/Nova/Spartan.lean`)**:
  Verify `SpartanCore.{checkProveInputs,checkVerifyInputs,verifyOuterStage,verifyInnerStage,verifyBatchStage,verifyIPAStage,proveWith,verifyWith}` and `Pallas`/`Vesta.RelaxedR1CSSNARK` against `docs/compressed-snark-design.md` §6.2–§6.4 (`shape.isWellFormed`, `gens.size ≥ ipaKeySize`, `isOnCurve` on `commW`/`commE`, split-`Z` `evalSparseABC` + `evalUX`, MSB-first `liftPointMSB` batching, and single `commW + [α] · commE` IPA opening).
- **`CompressedSNARK`, `I37` transcript fork, & 33B wire codec (`Lurk/Nova/CompressedSNARK.lean`, `docs/open-questions.md`)**:
  Verify `validateIVCHeader` parity with `RecursiveSNARK.verify` (`D39`, `rU1.u < Pasta.p`, `rU2.u + 2^128 < min(p, q)`, curve checks, `ivcHashPrimary`/`ivcHashSecondary`), `Vesta.NIFS` fold, unreviewed choice **`I37`** (`"curve_branch"` `0`/`1` transcript fork enabling concurrent `Task.spawn` proving/verifying), `isValidForCompression` in `prove`/`verifyChecked`, and non-malleable `"LRK2CS01"` binary serialization (`< modulus`, canonical `0x00`/`0x01`/`0x80` point flags rejecting `flag == 0x01 && yEven == 0` and non-zero `0x80`, pre-allocation length bounds, and zero trailing bytes).
- **Exports & tests (`Lurk.lean`, `Tests/NovaCompressed.lean`, `Tests/Main.lean`)**:
  Verify `Tests.NovaCompressed` coverage across `RelaxedNIFS`, asymmetric `s_x ≠ s_w` `Spartan`, `cubicStep` (1/2/5 steps, `10,192 B` binary round-trip, witness-hiding `proveIO`), `fibStep` (`arity = 2`), `sqrtHintStep` advice, and negative tamper/malleability/OOM rejections (`lake build --wfail`, `1,741/1,741` `lake test` checks, and `cd proofs && lake build --wfail` clean).

## [RG-150] Add ipaKeySize setup, U_ipa domain tags, and blinded Schnorr ZK-IPA (E8b) (2026-11-25)

- **`DomainTag` `U_ipa` tags & `ipaKeySize` setup upgrade (`Lurk/Gadgets/DomainTag.lean`, `Lurk/Nova/IVC.lean`)**:
  Verify `ipaInnerProdPallasTag := customTag 8` and `ipaInnerProdVestaTag := customTag 9` in `customTags` (`customTags_distinct` and `registryTags_distinct` pass `decide`), confirm `PublicParams.setupWithAdvice` generates `shapePrimary.ipaKeySize` / `shapeSecondary.ipaKeySize` keys while keeping `PublicParams.isValid` and `PublicParams.fromComponents` backwards-compatible (`minGenerators`, D80), and check `PublicParams.isValidForCompression` enforces `gens.size ≥ ipaKeySize`.
- **Blinded Schnorr ZK-IPA (`Lurk/Nova/IPA.lean`)**:
  Verify `batchInvert` (single inversion, zero-preserving), `IPARandomness.{zero,sampleVesta,samplePallas}`, MSB-first `foldGenScalars` and `computeFinalB`, and `Pallas.IPA` / `Vesta.IPA` (`deriveU?`, `prove`, `verify`) against `docs/compressed-snark-design.md` §7: exact transcript labels (`"ipa_U"`, `"ipa_C"`, `"ipa_v"`, `"ipa_u_scale"`, `"ipa_L"`, `"ipa_R"`, `"ipa_round"`, `"ipa_schnorr"`), `1 ≤ k ≤ 62`, `2^k ≤ gens.size`, `isOnCurve` checks on `U`, `ck.h`, `C`, `rSchnorr`, every `L[j]` and `R[j]`, and single-MSM `ck.commitChecked s'`.
- **Formal `IVC` setup proofs (`proofs/LurkProofs/Nova/IVC.lean`)**:
  Verify `R1CSShape.minGenerators_le_ipaKeySize`, `PublicParams.isValidForCompression_eq_true_iff`, `PublicParams.setupWithAdvice_isValidForCompression`, and the `ipaKeySize` update in `PublicParams.setupWithAdvice_compiled` (preserving signature, zero `sorry`, standard Lean axioms only).
- **Exports & tests (`Lurk.lean`, `Tests/NovaIPA.lean`, `Tests/NovaIVC.lean`, `Tests/Main.lean`)**:
  Verify `Tests.NovaIPA` positive/negative suites (`k = 1..10`, zero/random-blinded, oversized key prefix slicing) and the `Tests/NovaIVC.lean` update (`shortCkP`/`shortCkS` using `.extract 0 (minGenerators - 1)` instead of `.pop` plus the `D80` `isValid` vs `isValidForCompression` check; `lake build --wfail`, `1,706/1,706` `lake test` checks, and `cd proofs && lake build --wfail` clean).

## [RG-149] Add SHA-256 ByteTranscript, MSB-first MLE, and Sumcheck (E8a) (2026-11-25)

- **Power-of-two `R1CSShape` sizing & MSB-first split-`Z` MLE (`Lurk/Nova/RelaxedR1CS.lean`, `Lurk/Nova/MLE.lean`)**:
  Verify `nextPow2`, `log2Pow2`, `R1CSShape.{paddedCons,paddedVarsHalf,ipaKeySize,numRoundsX,numRoundsW,numRoundsY,numRoundsK,spartanCol}` match `docs/compressed-snark-design.md` §3.1/§3.3 (`spartanCol` mapping `W` to `[0, N_W)` and `(u, X)` to `[N_W, 2 N_W)`), and confirm `EqPoly.{eval,evalBits,evals}` (recursive `evalsFrom` keeping `r[0]` as outermost split) and `MLE.{bindFirst,eval,padPow2Zero,liftPointMSB,assembleSplitZ,evalUX,evalSparseABC,buildBoundMatrixRowComb}` strictly enforce MSB-first indexing.
- **Domain-separated SHA-256 `ByteTranscript`, `TranscriptField`, & `SeededRNG` (`Lurk/Nova/Transcript.lean`)**:
  Verify `ByteTranscript` wire tags (`0x00` init, `0x01..0x05` scalars/points, `0x10 ||| elemTag` arrays, `0xFE` ratchet), 8B LE length framing, `"lurk2/nova/tr_ratchet/v1"` / `"lurk2/nova/tr_expand/v01"` domain separators, canonical 65B point encoding (`isInf` forcing `(0, 0)`), `byte[31] &&& 0x7f` rejection sampling (`≠ 0` for `squeezeNonZero*`), Montgomery-form entry via `Limbs4.montMul` with `qR2Mod`/`pR2Mod`, `decide`-proved `vestaInv2`/`vestaInv6`/`pallasInv2`/`pallasInv6`, and `SeededRNG.fromOS`.
- **Compressed Sumcheck polynomials & provers/verifiers (`Lurk/Nova/Sumcheck.lean`)**:
  Verify `UniPolyDeg2.{c1,eval,fromEvals}` and `UniPolyDeg3.{c1,eval,fromEvals}` match §6.1, and `Sumcheck.{proveProductDeg2,proveBatchDeg2,proveOuterDeg3,verifyDeg2,verifyDeg3}` enforce array/round length checks and share identical `roundLabel` (`s!"{label}_{round}"`) and `#[c0, c2[, c3]]` transcript absorption.
- **Exports, module encapsulation, & tests (`Lurk.lean`, `Tests/NovaSumcheck.lean`, `Tests/Main.lean`)**:
  Confirm all new `.lean` files start with `module` (D31) with zero Mathlib imports (D4) and zero new `@[extern]` primitives (D2/D40), and check `Tests.NovaSumcheck` coverage across both `VestaFp` and `PallasFp` (`1,681/1,681` `lake test` checks, `lake build --wfail` and `cd proofs && lake build --wfail` clean).

## [RG-148] Add Nova CompressedSNARK design (E8) (2026-11-25)

Documentation only (no code or proof changes).

- **Authoritative `E8` design blueprint (`docs/compressed-snark-design.md`)**: Verify the end-to-end
  Nova `CompressedSNARK` specification before implementation (`E8a`–`E8e`):
  - *MSB-first indexing & split-`Z` layout* (§3): uniform big-endian variable convention across
    `MLE`, `EqPoly`, `Sumcheck`, and `IPA` (`Z*_pad = W*_pad ++ UX*_pad`, `spartanCol` column
    remapping, and zero-padded `ipaKeySize` compatibility with `PublicParams.isValid`).
  - *Off-circuit Fiat-Shamir & ZK random folding* (§4–§5): type-tagged, length-framed SHA-256
    `ByteTranscript` with unbiased rejection-sampled challenges (`F` / `Fˣ`), per-cycle IVC
    `BlindingSchedule.sampleIO` (closing `AUD-18`/`AUD-33`), and general `RelaxedNIFS` folding with
    `sampleRandomSatisfyingRelaxed` before Spartan.
  - *Spartan sumchecks, 1-IPA batching, & serialization* (§6–§9): compressed `UniPolyDeg2`/
    `UniPolyDeg3`, outer (deg-3) + inner (deg-2) + shared-point evaluation-batching (deg-2)
    sumchecks, blinded Schnorr ZK-IPA with single-`msmPrepacked` verification (`customTag 8..9` for
    `U_ipa`), non-malleable 33-byte point-compressed wire format (`"LRK2CS01"`), and
    `LurkCompressedProof` / `verifyCompressedClaim*` / CLI `--compress` interfaces.
  - *Formal `proofs/` targets* (§10): `MLE`/`Sumcheck` laws, `RelaxedNIFS` 3-challenge extraction +
    one-time-pad witness-hiding bijection, `IPA`/`Spartan`/`CompressedSNARK` completeness, and
    `verifyCompressedClaim*` ↔ `BigStep` composition (deferring probabilistic rewinding to `E9`).
- **Confirmed decisions, roadmap, & log (`docs/decisions.md` `D79`–`D83`, `docs/TODO.md`, `docs/README.md`, `docs/log.md`)**:
  Verify `D79`–`D83` record the five confirmed choices and rejected alternatives, `TODO.md` splits
  `E8` into `E8a`–`E8e`, and `README.md` / `log.md` link `compressed-snark-design.md`.

## [RG-147] Deduplicate `ExactHonestStep` completeness and wire `PedersenBridge` in Lurk completeness (C8) (2026-11-24)

- **Shared `ExactHonestStep` Nova completeness core (`proofs/LurkProofs/Nova/{StepContract,Augmented,IVC}.lean`)**:
  Verify `ExactHonestStep` and `LawfulStepCircuit.exactHonestStep_of_det` (`StepContract.lean`),
  `exactPrimaryAdvice` / `compilePrimaryAugmented_complete_exact` (`Augmented.lean`), and
  `PublicParams.evalStep_exact` / `RecursiveSNARK.{init,step,proveSteps}_complete_exact`
  (`IVC.lean`), confirming that all existing `StepDeterministic` completeness signatures
  (`RecursiveSNARK.{init,step,proveSteps}_complete`) are preserved unchanged as short corollaries.
- **Concrete `GeneratorParams` completeness bridge (`proofs/LurkProofs/Nova/PedersenBridge.lean`)**:
  Verify `RecursiveSNARK.{init,step,proveSteps}_complete_exact_of_generators` discharge
  `PedersenHomomorphic` directly from `CompiledPublicParams.valid` (`isValidPackedBases`),
  on-curve generator checks, `gens.size * 64 < USize.size`, and the Pasta curve group-order
  identities (`Pasta.q • P = 0` on Pallas, `Pasta.p • P = 0` on Vesta).
- **Deduplicated Lurk-in-Nova completeness (`proofs/LurkProofs/VM/NovaComposition.lean`)**:
  Confirm Section 4 removes ~1,130 duplicated lines (preserving `ExactHonestStep` as an `abbrev`
  and `exactHonestStep_evalStep_eq` / `exactNova_{init,step,proveSteps}_complete` with unchanged
  signatures) and verify the updated top-level Lurk completeness theorems
  (`lurk{MultiStep,Step}_nova_proveSteps_complete`, `lurk{MultiStep,Step}_verifyClaim_complete`,
  `lurk{MultiStep,Step}_verifyErrorClaim_complete`) no longer take abstract `PedersenHomomorphic`
  hypotheses.
- **Docs closure (`docs/{TODO,README,decisions,log}.md`)**: Verify `C8` is removed from `TODO.md`
  and `D78` / `README.md` / `log.md` reflect the completed refactor.

## [RG-146] Confirm implementation choices I28–I36 as settled decisions D70–D78 (2026-11-24)

- **Promoted decisions & cleared unreviewed choices** (`docs/decisions.md` `D70`–`D78`,
  `docs/open-questions.md`): Verify `I28`–`I36` are accurately promoted to `D70`–`D78` (covering
  SHA-256 tree-hashed `ppDigest`, `PublicParams` encapsulation, per-block VM slot pooling,
  `rc > 1` stutter batching, `*Fast` Nova gadgets, branchless `Limbs4`/non-exposed `inv`, flat
  `Jacobian`/`FlatXYZZ` MSM, 4-hop lookup, and `ExactHonestStep` completeness) and cleared from
  `docs/open-questions.md`.
- **Cross-references & log** (`docs/TODO.md`, `docs/README.md`, `docs/log.md`): Verify `I28`–`I36`
  references are updated to `D70`–`D78` and `docs/log.md` records the confirmation.

## [RG-145] Close 2026-11-23 and 2026-11-24 audits and sync docs (AUD-37) (2026-11-24)

Documentation only (no code or proof changes).

- **Confirmed design decisions (`docs/decisions.md`, `D60` rev., `D62`, `D67`–`D69`)**: Verify the
  revised `D60` (finite-query `HasLane1Collision`, `RG-143`), updated `D62` (`AUD-18` implemented
  in `RG-125`), and newly recorded confirmed decisions `D67` (`AUD-26` Option 1 lazy value checks,
  `RG-134`), `D68` (`AUD-29`/`AUD-33` claim-bound verifiers, fail-closed fuel exhaustion, public
  `LurkProof` split & verified `reifyVal`, `RG-139`–`RG-141`), and `D69` (`AUD-36` Option 1
  Neptune-compatible `ioPatternTag` + `IOPattern.valid` + `TranscriptState.remaining`, `RG-129`).
- **Audit closure & residual scope boundaries (`docs/audit-2026-11-23.md`, `docs/audit-2026-11-24.md`)**:
  Verify both audits are marked **Closed** with exact `RG` cross-references (`RG-106`,
  `RG-118`–`RG-145`) and accurately state the remaining scope boundaries (Pasta prime-order
  hypotheses `#E(𝔽_p) = q`/`#E(𝔽_q) = p`, abstract `NIFSExtractor pp`, `StepOpensOpaqueCompound`
  residual, differential-tested `ptrStep`, `hide` ZK deferred to `E8`, and optional `C8` refactor).
- **Updated design specs & status (`docs/README.md`, `docs/TODO.md`, `docs/open-questions.md`, `docs/lurk-design.md`, `docs/log.md`)**:
  Verify `I32` (`scalarMulBitsOnCurveSpec`) and `I34` (`c = 12` for `2048 ≤ n < 32768`), updated
  `docs/README.md` metrics (`6,228c` Lurk step, `25,133c` Primary, `16,312c` Secondary,
  `1,618/1,618` `lake test` checks, `4,377` proof jobs), `docs/lurk-design.md` §5.3 / §7.3 /
  §8.1–§8.2 sync, and cleaned `docs/TODO.md` (preserving `C8`, `E8`, `E9`, and optional `F5`).

## [RG-144] Complete end-to-end Lurk-in-Nova IVC composition proofs (AUD-31) (2026-11-24)

- **Honest-step completeness contract (`proofs/LurkProofs/VM/NovaComposition.lean`, `ExactHonestStep`, `exactHonestStep_lurkStep`, `exactHonestStep_lurkMultiStep`; [I36](open-questions.md))**:
  Verify that constraining only the honest witness trace at a concrete `(adv, z, zNext)` is the
  right completeness contract for the Lurk step circuits in place of `StepDeterministic`, and that
  the two Lurk instances assume only a well-formed short-symbol state, a real `CEK.step?` /
  `CEK.Steps co rc` transition, `StepStoreReady` advice, and
  `¬ HasLane1Collision (eqStepQueries st)` / `(cekEqTraceQueries co rc st)`.
- **Claim soundness statements (`lurk{MultiStep,Step}_verifyClaim{,Checked}_sound`, `lurk{MultiStep,Step}_verifyErrorClaim{,Checked}_sound`, `NovaIVCHashCollision`, `Lurk{MultiStep,Step}WitnessCollision`)**:
  Read the conclusion disjunction: a concrete Nova IVC hash collision, a finite-query lane-1
  Poseidon collision at a reachable CEK state, a collision between the actual and the claimed
  value, `BigStep co' [] expr (.val v)` for some well-formed extension `co'` of the caller's
  oracle, or `StepOpensOpaqueCompound co' stK`. Confirm each non-`BigStep` branch is a non-vacuous
  failure event (`AUD-27`) and that the last branch (an `open` / `secret` of a commitment whose
  payload is not an encoded value) is the `AUD-26` gap stated explicitly. Assumptions are
  `CompiledPublicParams`, an `NIFSExtractor pp`, and `CommOracle.WellFormed co`.
- **Completeness statements (`exactNova_{init,step,proveSteps}_complete`, `lurk{MultiStep,Step}_nova_proveSteps_complete`, `lurk{MultiStep,Step}_verifyClaim_complete`, `lurk{MultiStep,Step}_verifyErrorClaim_complete`)**:
  Verify the hypotheses: `PedersenHomomorphic` for both commitment keys is still assumed (can be
  discharged via `mkPedersenHomomorphic` from `RG-141`), the caller supplies the `rc`-batched CEK
  trajectory `st`, per-cycle `StepStoreReady` advice and collision-freedom, and
  `(extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q`. The conclusions give
  `proveSteps = .ok`, acceptance by `verify` and `verifyChecked`, and acceptance by
  `verifyClaim{,Checked}` / `verifyErrorClaim{,Checked}`.
- **Lawfulness and setup bridges (`lurkStepCircuit_lawful`, `lurkMultiStepCircuit_lawful`, `lurkStep_setup_compiled`, `lurkMultiStep_setupWithRC_compiled`)**:
  Confirm `LawfulStepCircuit` holds against `lurkStepBodySpec id co` /
  `lurkMultiStepBodySpec id co rc` assuming only `CommOracle.WellFormed co`, and that a successful
  `Lurk.VM.setup` / `Lurk.VM.setupWithRC rc` gives `CompiledPublicParams` (and `0 < rc`) with no
  further assumption.
- **Root proofs export (`proofs/LurkProofs.lean`)**: `LurkProofs.VM.NovaComposition` is exported
  cleanly alongside `PedersenBridge` and `ReifySoundness`; zero `sorry`, zero warnings, and
  standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).
- **Known duplication (follow-up)**: Section 4 re-proves about 1,000 lines of
  `proofs/LurkProofs/Nova/IVC.lean` (`init_complete`, `step_complete`, private helpers) with
  `ExactHonestStep` in place of `StepDeterministic`; tracked as a follow-up in `TODO.md`.

## [RG-143] Replace provable PoseidonCollision with finite-query collision extraction (AUD-27) (2026-11-24)

- **Finite-query collision predicate (`proofs/LurkProofs/VM/Collision.lean`, `HasLane1Collision`)**:
  Verify `HasLane1Collision (qs : List (Vector VestaFp 5))` (restricted to the 3 active capacity
  tags: pair, comm, sym) replaces the provable closed proposition `PoseidonCollision`; inspect
  regression theorems `oldPoseidonCollision_provable`, `not_hasLane1Collision_nil`, and
  `not_hasLane1Collision_singleton`.
- **Non-vacuous step soundness & exact completeness (`proofs/LurkProofs/VM/StepSoundness.lean`, `StepOps.lean`, `StepRules.lean`)**:
  Verify `lurkStepBody_sound_queries`, `lurkMultiStepBody_sound_queries`, `lurkStep_compile_sound`,
  `lurkMultiStep_compile_sound`, and `lurkMultiStep_bigStep_{val,err}` extract collisions
  exclusively over explicit finite witness-query lists, verify `lurkMultiStepBodySpec.advice` no
  longer carries the false `rc ≤ 1 ∨ ¬ PoseidonCollision` guard (enabled by upgrading
  `stepValCont_complete_active` to direct honest-output completeness), and inspect non-vacuity
  regression theorems `lurkStepBodyRel_errorState_unique` and `not_lurkStepBodyRel_error_to_nil`.
- **Big-step finite collision extraction (`proofs/LurkProofs/Lang/BigStep.lean`)**: Verify
  `CommitHashInjective` is replaced across `evalFuel_{terminal,error}_sound`,
  `evalFuel_{val,err}_complete`, and `recordStepComm_extends` by an explicit finite collision
  disjunct over actual recorded commitment queries in `CommMap`.

## [RG-142] Apply AUD-37 runtime docstring and unused-constant hygiene (2026-11-24)

- **Docstrings & equality caveats (`Lurk/Gadgets/NovaFold.lean`, `Lurk/Nova/AugmentedGadgets.lean`, `Lurk/Curve/Pasta.lean`)**:
  Spot-check updated docstrings naming `toBitsCanonicalFast` and `limbsMulAddModFast`, and the
  clarification on `Lurk.{Pallas,Vesta}.Jacobian` distinguishing derived structural coordinate
  equality (`DecidableEq`/`BEq`) from projective curve-point equality (`Jacobian.eq`).
- **Unused exponent constants (`Lurk/Field/Pasta.lean`)**: Spot-check removal of unreferenced
  `Pasta.{p,q}Minus2Limbs` (and `_toNat`), while retaining `Pasta.{p,q}TMinus1Div2Limbs`
  (documented as specification constants used by `proofs/LurkProofs/Field/Sqrt.lean`).

## [RG-141] Add Pedersen-to-Nova bridge and unconditional reify soundness proofs (AUD-31) (2026-11-24)

- **Pedersen homomorphism bridge (`proofs/LurkProofs/Nova/PedersenBridge.lean`, `Lurk.Nova.{Pallas,Vesta}.mkPedersenHomomorphic`, `Lurk.Nova.RecursiveSNARK.proveSteps_complete_of_generators`)**:
  Verify the explicit assumptions (`isValidPackedBases`, on-curve generators,
  `gens.size * 64 < USize.size`, Pasta affine prime-order identities) discharging
  `PedersenHomomorphic` directly from `LurkProofs.Curve.MSM` and `LurkProofs.Nova.NIFS` and
  instantiating `RecursiveSNARK.{init,step,proveSteps}_complete_of_generators` directly from
  `CompiledPublicParams`.
- **Unconditional `reifyVal` soundness (`proofs/LurkProofs/VM/ReifySoundness.lean`, `Lurk.VM.Store.{reifyVal,reifyExpr,reifyEnv}_sound`)**:
  Confirm `reifyVal_sound`, `reifyExpr_sound`, and `reifyEnv_sound` carry zero hash-collision or
  store-trust hypotheses (because `Lurk/VM/Store.lean` re-hashes every lookup) and use standard
  Lean axioms only (`[propext, Classical.choice, Quot.sound]`).
- **Root proofs export (`proofs/LurkProofs.lean`)**: Verify `LurkProofs.Nova.PedersenBridge` and
  `LurkProofs.VM.ReifySoundness` are exported cleanly with zero warnings.

## [RG-140] Add claim-bound verifiers and reject fuel-exhausted proofs (AUD-29) (2026-11-24)

- **Fail-closed fuel exhaustion & claim-bound verifiers (`Lurk/VM/StepCircuit.lean`, `ptrRunCheckpoints`, `prepareTrace`, `proveTrace`, `encodeTerminalState`, `verifyClaim`, `verifyClaimChecked`, `verifyErrorClaim`, `verifyErrorClaimChecked`)**:
  Verify fuel exhaustion fails closed with `INCOMPLETE (fuel exhausted)`, claim verifiers enforce
  `isWellFormed`/`hasShortSyms` and recompute `z0 = encodeState (State.init expr)` and
  terminal/error `zOut`, `*Checked` variants route through `RecursiveSNARK.verifyChecked`
  (`pp.isValid`), and low-level `Lurk.VM.verify` / `LurkProof.verify` document that they check only
  transition validity.
- **CLI & REPL enforcement (`Lurk/CLI.lean`, `proveAndVerifyExpr`, `formatProveReport`, `runRoot`, `runEval`, `runProve`, REPL `!(prove ...)`)**:
  Verify fuel exhaustion reports `INCOMPLETE (fuel exhausted)` with a non-zero exit code, never
  prints `VERIFIED` for an intermediate state or unreifiable pointer, and verifies completed outputs
  via verified `reifyVal` + `verifyClaim` / `verifyErrorClaim`.
- **Regression tests (`Tests/LurkNovaIVC.lean` section 9, `Tests/LurkCLI.lean` section 6, `Tests/LurkBench.lean`)**:
  Verify coverage of all AUD-29 reproductions (`--limit 4` / `--limit 6`, `fuel := 2`, and a
  verifying non-terminal 2-cycle SNARK rejected by `verifyClaim*` / `verifyErrorClaim*`).

## [RG-139] Split public LurkProof from prover report and verify reifyVal (AUD-33) (2026-11-24)

- **Verified reification (`Lurk/VM/Store.lean`, `lookupVerifiedPair`, `reifyVal`, `reifyExpr`, `reifyEnv`)**:
  Verify every `pairs` / `syms` lookup re-hashes its preimage and enforces canonical `nil` (`hash = 0`),
  `u64` (`hash < 2^64`), non-`"nil"`, and `≤ 93`-byte symbol invariants so any returned `Val`
  satisfies `encodeVal v = p`.
- **Public proof vs. prover report split (`Lurk/VM/StepCircuit.lean`, `LurkProof`, `LurkProveReport`, `proveWithRC`, `prove`)**:
  Verify `LurkProof` carries only public proof fields (`snark`, `z0`, `zOut`, `numCycles` — no
  `store`, `numSteps`, or `rc`), cleanly separated from `LurkProveReport`, and confirm the `E8`
  zero-knowledge caveat for `hide` is accurately stated.
- **Tampered-store tests (`Tests/LurkVM.lean`, section 16)**: Verify tampered
  `syms[hashSym "yes"] := "no"`, tampered `tSymHash`, unnormalized `"nil"`, `>93`-byte sym,
  non-canonical `nil`/`u64`, and tampered `cons`/`closure`/`recClosure`/`env`/`ifExpr`/`binopExpr`
  pair preimages all return `none`.

## [RG-138] Verify native Nova RecursiveSNARK IVC completeness and soundness (AUD-23) (2026-11-24)

- **Multi-step IVC completeness (`proofs/LurkProofs/Nova/IVC.lean`, `CompiledPublicParams`, `IVCVerifyProp`, `IVCInvariant`, `RecursiveSNARK.{proveSteps_complete,verify_eq_ok_iff,verifyChecked_eq_ok_iff}`)**:
  Inspect the completeness assumptions (`CompiledPublicParams`, deterministic `LawfulStepCircuit`,
  `PedersenHomomorphic` on both keys, `AUD-20`/`D39` `numSteps * 2^128 < min(Pasta.p, Pasta.q)`)
  and verify `IVCInvariant` matches `verify`/`verifyChecked` (with private `import all Lurk.Nova.IVC`
  scoped cleanly inside the proof module).
- **Constructive inductive algebraic soundness (`proofs/LurkProofs/Nova/IVC.lean`, `NIFSExtractor`, `SoundnessOutcome`, `RecursiveSNARK.{verify_sound,verifyChecked_sound}`)**:
  Verify the abstract NIFS extraction boundary (`NIFSExtractor pp`, capturing Fiat-Shamir
  3-challenge rewinding on top of `extract_of_three_challenges`) and confirm the constructive
  collision disjunct (`PrimaryHashCollision`/`SecondaryHashCollision` witnessing a concrete
  colliding `(expected, extracted)` `IVCStateHashInput` preimage pair at step `1 ≤ stepIdx ≤ numSteps`)
  avoids vacuous Pigeonhole existentials.
- **Root proofs export (`proofs/LurkProofs.lean`)**: Verify `LurkProofs.Nova.IVC` is exported
  cleanly with zero warnings and standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).

## [RG-137] Verify native Nova NIFS and native-to-circuit equivalence (AUD-23) (2026-11-24)

- **Curve homomorphism instantiation & unconditional native-to-circuit equivalence (`proofs/LurkProofs/Nova/NIFS.lean`, `{Pallas,Vesta}.mkCurveHomomorphic`, `{Pallas,Vesta}.NIFS.toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith`)**:
  Verify the explicit curve-order parameter (`Pasta.q • P = 0` / `Pasta.p • P = 0`) connecting
  `LurkProofs.Curve.Pasta` to `CurveHomomorphic`, and confirm
  `toCycleInstanceWith_fold_eq_cycleNovaNIFSVerifyWith` needs no curve-order assumption (proving
  unconditional bit-for-bit native ↔ in-circuit challenge and fold equivalence under `isOnCurve`,
  matching `numPub`, and `D39` no-wrap).
- **NIFS prover/verifier completeness (`proofs/LurkProofs/Nova/NIFS.lean`, `{Pallas,Vesta}.NIFS.{prove_verify_complete,verify_eq_ok_iff,proveChecked_eq_ok_iff}`)**:
  Inspect preconditions (`isSatRelaxed`, `isSat`, `D39` `u.toNat + 2^128 < min(Pasta.p, Pasta.q)`,
  `PedersenHomomorphic ck`) and postconditions tying native `NIFS.prove`/`NIFS.verify` to
  `cycleNovaNIFSVerifyWith`.
- **Root proofs export (`proofs/LurkProofs.lean`)**: Verify `LurkProofs.Nova.NIFS` is exported
  cleanly with zero warnings and standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).

## [RG-136] Verify signed-bucket Pippenger MSM and Pedersen commitments (AUD-23 / E7) (2026-11-24)

- **Signed-digit recoding & XYZZ algebra (`proofs/LurkProofs/Curve/MSM.lean`, `MSM.signedDigitInt_sum_eq`, `xyzz{Double,AddMixed,Add,ToJac}_spec`, `{Pallas,Vesta}.FlatXYZZ.{Valid,toJacobian_ofFp,toWeierstrass_double,toWeierstrass_addMixed,toWeierstrass_add}`)**:
  Verify the signed-digit telescoping identity holds for all scalars `< 2^255` and `c ∈ [2, 63]`
  with zero final carry, and that `toJacobian_ofFp` establishes the AUD-37 fallback branch in
  `FlatXYZZ.toJacobian` is unreachable under canonical limbs.
- **Pippenger MSM & pre-packed equivalence (`proofs/LurkProofs/Curve/MSM.lean`, `{Pallas,Vesta}.{msm_toWeierstrass,msmWithWindowSplits_toWeierstrass,msmPrepacked_toWeierstrass,msmPrepacked_eq_msm,msm_eq_msmNaive}`)**:
  Verify the minimal `min bases.size scalars.size * 64 < USize.size` precondition (required by the
  `USize` overflow guard in `accumChunk*` / `accumPrepackedChunk*`) and that
  `msmPrepacked (packBases bases) scalars` agrees with `msm` on `toWeierstrass`, `toAffine`, and
  `Jacobian.eq` across all sizes (including `n = 1` and `n ≥ 32768` 3-way sub-window split).
- **Pedersen evaluation & homomorphism (`proofs/LurkProofs/Curve/MSM.lean`, `{Pallas,Vesta}.{GeneratorParams.Valid,commitBlindedAffine_toWeierstrass,commitBlindedAffine_homomorphic,commitBlindedAffine_homomorphic_affine}`)**:
  Verify `GeneratorParams.Valid` (`packedBases.size = gens.size * 64 → packedBases = packBases gens`,
  implied by `isValidPackedBases`), note that linear Pedersen evaluation `commitBlindedAffine_toWeierstrass`
  is unconditional, while modular additive homomorphism `commitBlindedAffine_homomorphic` carries
  explicit generator curve-order hypotheses (`Pasta.q • G_i = 0, Pasta.q • H = 0` on Pallas;
  `Pasta.p • ... = 0` on Vesta) since `#E(𝔽_p) = q` / `#E(𝔽_q) = p` is not yet formalized in
  Mathlib.
- **Root proofs export (`proofs/LurkProofs.lean`)**: Verify `LurkProofs.Curve.MSM` is exported
  cleanly with zero warnings and standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).

## [RG-135] Enforce ShortSyms and Expr.WellFormed at runtime (AUD-32) (2026-11-24)

- **Runtime well-formedness & short-symbol checkers (`Lurk/Lang/AST.lean`, `Lurk/Lang/Parser.lean`, `Lurk/Lang/Elaborate.lean`, `Lurk/VM/StepCircuit.lean`, AUD-32)**:
  Verify `maxSymUtf8Bytes := 93` and mutual `isWellFormed` / `hasShortSyms` checkers in `AST.lean`,
  enforcement in `Parser.lean` and all three `.sym` paths in `Elaborate.lean` (`ElabError.symbolTooLong`),
  and `proveWithRC` / `prove` rejection of ill-formed expressions or `initComms` entries.
- **Formal iff bridges (`proofs/LurkProofs/VM/Collision.lean`)**: Verify
  `{expr,val,env}_isWellFormed_eq_true_iff` and `{expr,val,env}_hasShortSyms_eq_true_iff` match
  `Expr.WellFormed` and `Expr.ShortSyms` exactly (standard Lean axioms only), and verify 93-byte
  boundary and negative tests in `Tests/{LurkParserDSL,LurkVM,LurkNovaIVC}.lean`.

## [RG-134] Enforce in-circuit value well-formedness on advice pointers (AUD-26) (2026-11-24)

- **In-circuit value well-formedness (`Lurk/VM/CircuitGadgets.lean`, `Lurk/VM/StepCircuit.lean`, AUD-26 Option 1)**:
  Verify `condAssertValTag` (`tag ∈ 0..7`), `condAssertNilCanon` (`nil → hash = 0`), and
  `condU64HashGate` cover every advice-derived pointer entering `ctrl` in `stepOp1`
  (`car`/`cdr`/`open`/`secret` payload), `stepVarLookup`, and `lurkStepBody` tail, and confirm the
  pooled 64-bit `toBits` over `outU64Hash + secU64Hash` is genuinely mutually exclusive (`secret`
  outputs `Tag.num`, so `outU64Hash = 0`; step circuit `6132c → 6228c`, `0 blowupWarnings`).
- **Pointer VM parity (`Lurk/VM/PointerStep.lean`)**: Verify `isCanonicalPtr`,
  `isWellFormedValPtr`, `checkWellFormedValPtr`, and `checkCanonicalCtrl` mirror the R1CS checks.
- **Restated soundness without `hcov` (`proofs/LurkProofs/VM/StepSoundness.lean`, `StepOpensOpaqueCompound`, `lurkStep_compile_sound`, `lurkStep_multistep_*`, `lurkMultiStep*`)**:
  Verify `CommOracleCoversStep` (`hcov`) is dropped across all top-level soundness theorems and
  review the residual `StepOpensOpaqueCompound` disjunct (an uncovered opening to a well-formed
  compound/symbol pointer outside the image of `encodeVal`, while non-value tags, non-canonical
  `nil`, and non-canonical `u64` are ruled out unconditionally).
- **Audit regressions (`Tests/LurkVM.lean`, `Tests/LurkNovaIVC.lean`)**: Verify all 6 AUD-26 audit
  reproductions and hardening tests pass at both R1CS and full Nova IVC levels.

## [RG-133] Verify Pasta field sqrt, sqrtCanonical, isSquare, and Tonelli-Shanks (2026-11-24)

- **Tonelli-Shanks soundness, completeness & Euler's criterion (`proofs/LurkProofs/Field/Sqrt.lean`, `{PallasFp,VestaFp}.{powTMinus1Div2_eq_pow,tonelliDlog_spec,sqrt_sound,sqrt_isSome_iff,isSquare_iff,exists_sq_iff_euler}`, AUD-31)**:
  Verify that the top-level soundness/completeness specifications match `Lurk/Field/Pasta.lean`
  with no hidden preconditions (`PallasFp.rootOfUnity` / `VestaFp.rootOfUnity` checked via
  `ω ^ (2^31) = -1` in `ZMod`, and both addition chains matched against `((m - 1) / 2^32 - 1) / 2`).
- **D46 even-canonical uniqueness (`proofs/LurkProofs/Field/Sqrt.lean`, `{PallasFp,VestaFp}.{isEven_iff,sqrtCanonical_eq_some_iff}`)**:
  Verify that `(x.toLimbs4.l0 &&& 1) == 0` is proved equivalent to `x.toNat % 2 = 0`, establishing
  D46 even-canonical square-root uniqueness (`sqrtCanonical a = some r ↔ r * r = a ∧ r.toNat % 2 = 0`).
- **Root proofs export (`proofs/LurkProofs.lean`)**: Verify `LurkProofs.Field.Sqrt` is exported
  cleanly with zero warnings and standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).

## [RG-132] Verify native Relaxed R1CS algebra, fast paths, and folding (AUD-23) (2026-11-24)

- **Column layout & well-formedness (`proofs/LurkProofs/Nova/RelaxedR1CS.lean`, `wireToCol_bijective`, `R1CSShape.isWellFormed_eq_true_iff`, `R1CSShape.ofCompiled_isWellFormed`)**:
  Verify the `(aux, 1, pub)` column bijection with `Compile.lean` and shape well-formedness
  preconditions (including all four `RG-128` `< UInt64.size` conjuncts).
- **Polymorphic folding & 3-challenge extraction (`proofs/LurkProofs/Nova/RelaxedR1CS.lean`, `satRelaxedConstraints_fold`, `extract_of_three_challenges`, `extract_isSat_of_three_challenges`)**:
  Verify the polymorphic `[FieldModel F]` folding completeness and 3-challenge Vandermonde
  extraction theorem statements and hypotheses (3 pairwise distinct challenges recover relaxed
  `(U1, W1)`, standard `(u2, W2)`, and exact `T = computeCrossTerm`).
- **Unboxed & parallel fast-path equivalence (`proofs/LurkProofs/Nova/RelaxedR1CS.lean`, `Pallas.computeCrossTermAndSatFast_spec`, `{Pallas,Vesta}.{computeCrossTermFast_eq,isSatConstraintsFast_eq,isSatRelaxedConstraintsFast_eq}`)**:
  Verify the unboxed 4-limb and parallel-chunk fast paths match the algebraic `Row.eval` /
  `R1CS.isSat` definitions unconditionally.
- **Commitment-homomorphism boundary & committed folding/extraction (`proofs/LurkProofs/Nova/RelaxedR1CS.lean`, `{Pallas,Vesta}.{CurveHomomorphic,PedersenHomomorphic,commitT_eq_spec,isSatRelaxed_eq_true_iff,isSatRelaxed_fold,extract_of_three_challenges}`)**:
  Inspect the abstract `CurveHomomorphic` / `PedersenHomomorphic` trusted boundary (to be
  discharged by `Curve/Pasta.lean` + `Curve/MSM.lean`), the zero-`U1`/`zero-E` fast-path soundness
  proofs, and the committed 3-challenge extraction assumptions (`isOnCurve` on input commitments +
  well-sized vectors).
- **Root proofs export (`proofs/LurkProofs.lean`)**: Verify `LurkProofs.Nova.RelaxedR1CS` is
  exported cleanly with zero warnings and standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).

## [RG-131] Harden GeneratorParams, PublicParams, and IVC checked wiring (AUD-28, AUD-30, AUD-21) (2026-11-24)

- **Encapsulated `GeneratorParams` (`Lurk/Curve/Pedersen.lean`, `Pallas.GeneratorParams`, `Vesta.GeneratorParams`, AUD-28)**:
  Verify both structures use `private mk ::` inside minimal plain `public section` blocks with
  `@[simp]` `ofGens_{gens,h,packedBases}` equational lemmas, while keeping `poseidonT3Params`,
  `hashToCurveWithParams`, `deriveGenerator*`, `BEq`, `Inhabited`,
  `withGens`/`withH`/`normalize`/`isValidPackedBases`, and all `commit*` defs `@[expose]` for
  downstream proofs (zero test backdoors in `Lurk/`).
- **`PublicParams` & `verifyChecked` bounds (`Lurk/Nova/IVC.lean`, `PublicParams.{isValid,fromComponents,fromPrecomputed,setupWithAdvice}`, `RecursiveSNARK.{verify,verifyChecked}`, AUD-28, AUD-30)**:
  Verify `arity < UInt64.size`, `ck*.gens.size < UInt64.size`, and `ck*.isValidPackedBases` are
  enforced across all construction/validation entry points (rejecting forged `packedBases` at
  `fromPrecomputed`), and check `verifyChecked` and the `verify` trusted-`pp` precondition
  docstring.
- **Checked keygen, commitment & folding wiring (`Lurk/Nova/IVC.lean`, `PublicParams.setupWithAdvice`, `RecursiveSNARK.proveStep`, AUD-21)**:
  Verify checked key derivation (`generateChecked`) and checked commitment/folding calls
  (`commitWitnessChecked`, `commitTChecked`, `commitBlindedAffineChecked`,
  `RelaxedR1CSInstance.foldChecked`, `RelaxedR1CSWitness.foldChecked`) propagate `.error` cleanly
  while preserving all existing `Task.spawn` concurrency.
- **Regression tests (`Tests/NovaIVC.lean`, `Tests/CurveMSM.lean`, `Tests/NovaRelaxedR1CS.lean`)**:
  Verify test-only `import all` regression tests confirm `fromPrecomputed`/`fromComponents`/`isValid`/`verifyChecked`
  reject forged all-zero & stale `packedBases`, `setup` rejects `arity = UInt64.size`, and
  `proveStep` rejects undersized keys and mismatched witness lengths.

## [RG-130] Verify Nova primary and secondary augmented step circuits (2026-11-24)

- **Concrete Pasta parameter instantiations (`proofs/LurkProofs/Nova/Augmented.lean`, AUD-31)**:
  Verify `vesta_cycleNovaNIFSVerifyCheckedCompact_verified`,
  `pallas_cycleNovaNIFSVerifyCheckedCompact_verified`, `vesta_ivcStateHashCompact_verified`,
  `pallas_ivcStateHashCompact_verified`, and `pallas_assertNativeMatchesLimbs_verified` match the
  concrete Pasta parameters `(64, 66, 4, 255, 128, 250)` and moduli `pLimbsVesta` / `qLimbsPallas`
  in `Lurk/Nova/Augmented.lean` exactly.
- **Secondary augmented circuit (`proofs/LurkProofs/Nova/Augmented.lean`, `secondaryAugmentedProp`, `secondaryAugmentedAdvice`, `compileSecondaryAugmented_{sound,sound_raw,complete}`)**:
  Verify the soundness boundary — base case (`i = 0`), recursive D62 salt binding (`ri` / `rNext`),
  unconditional `onCurve` / canonical `u1.x < Pasta.q` prover checks, `assertNativeMatchesLimbs 64 250`
  on `pubIO[0]`, and NIFS fold + `CycleRunningValid` preservation conditional on
  `CycleRunningValid Pallas.b 64 U1` (unconditional in base case, inductively discharged in
  `IVC.lean`).
- **Primary augmented circuit (`proofs/LurkProofs/Nova/Augmented.lean`, `primaryAugmentedProp`, `primaryAugmentedAdvice`, `compilePrimaryAugmented_{sound,sound_raw,complete}`)**:
  Verify composition over `LawfulStepCircuit step stepSpec` (`StepContract.lean`), base-case reset
  (`U2Next = default`, `zi = z0`, `pubIO[1] = 0`), recursive D62 salt binding (`ri` / `rNext`),
  injective cross-field forwarding `pubIO[1].toNat = limbsToNat 64 u2.x[1]` via `Pasta.p < Pasta.q`,
  and the universal completeness condition `∀ zNext, stepSpec.post h.zi zNext → pubIO[0] = ...` in
  `primaryAugmentedAdvice`.
- **Root proofs export (`proofs/LurkProofs.lean`)**: Verify `LurkProofs.Nova.Augmented` is exported
  cleanly with zero warnings and standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).

## [RG-129] Enforce SAFE IOPattern count bounds and transcript pattern tracking (AUD-36) (2026-11-24)

- **SAFE IOPattern validation (`Lurk/Gadgets/DomainTag.lean`, `SpongeOp.valid`, `IOPattern.normalize`, `IOPattern.valid`, `ioPatternTag?`)**:
  Verify that `ioPatternTag` stays Neptune-compatible (`u128` wrapping) while `IOPattern.valid`
  rejects empty patterns, zero-count ops, and raw or coalesced counts `≥ 2^31`, and check
  `SpongeOp.encode_lt_u32` / `SpongeOp.encode_inj`.
- **Static remaining-pattern tracking (`Lurk/Gadgets/Transcript.lean`, `TranscriptState.remaining`, `initPatternGadget`, `absorbFieldGadgetWith`, `squeezeFieldGadgetWith`, `finishGadget`)**:
  Verify compile-time `guard` enforcement of `IOPattern.valid` on init, per-op pattern matching on
  absorb/squeeze, and full consumption on `finishGadget` (noting `initPatternLin` remains pure for
  low-level/existing callers while still seeding `remaining`).
- **Updated transcript & Nova proofs (`proofs/LurkProofs/Gadgets/Transcript.lean`, `proofs/LurkProofs/Causality/Transcript.lean`, `proofs/LurkProofs/Gadgets/{NovaFold,NovaAugmented}.lean`)**:
  Inspect `initPatternGadget_{sound,complete}`, `finishSpec` / `finishGadget_{implements,verified}`,
  and the completeness-only `advice` fields on `absorb*Spec` / `squeeze*Spec` (soundness stays
  unconditional; `NovaAugmented` threads the `RG-125` `inp.r` absorb step cleanly).
- **Tests (`Tests/GadgetsPoseidon.lean`, section 8b)**: Confirm negative compile-guard coverage for
  `2^31`, coalesced `2^31`, zero/empty patterns, mismatched absorb/squeeze sequences, and
  unfinished `finishGadget`.

## [RG-128] Harden Pedersen GeneratorParams cache, R1CSShape size bounds, and sqrt/hashToCurve (AUD-28, AUD-30, AUD-31) (2026-11-24)

- **Pedersen `GeneratorParams` cache helpers (`Lurk/Curve/Pedersen.lean`, `Pallas.GeneratorParams`, `Vesta.GeneratorParams`, AUD-28 Option A)**:
  Verify `ofGens`, `withGens`, `withH`, `normalize`, `isValidPackedBases`, cache-excluding `BEq`,
  and valid `Inhabited` default; confirm `mk` remains public until follow-up wiring updates
  `Lurk/Nova/IVC.lean` (`PublicParams.{isValid,fromComponents,fromPrecomputed}`) and
  `Tests/NovaIVC.lean:280,285`.
- **R1CS dimension `< 2^64` bounds (`Lurk/Nova/RelaxedR1CS.lean`, `R1CSShape.isWellFormed`; `Lurk/Nova/Digest.lean`, AUD-30)**:
  Verify all four dimension bounds (`numVars`/`numPub`/`numAux`/`numCons < UInt64.size`) reject
  `≥ 2^64` values and prevent `.toUInt64` aliasing/truncation in `Digest.lean`, with unit tests in
  `Tests/NovaRelaxedR1CS.lean`.
- **Cheap runtime hardening (`Lurk/Field/Pasta.lean`, `PallasFp.sqrt`/`VestaFp.sqrt`; `Lurk/Curve/Pedersen.lean`, `hashToCurveWithParams`, AUD-31)**:
  Verify `sqr x == a` is checked on the `b == one` fast path of `sqrt` and `p.isOnCurve` is checked
  before returning `some p` in `hashToCurveWithParams`.

## [RG-127] Add oracle and forged-witness tests for production MSM paths, mulHi, and Fast gadgets (AUD-34) (2026-11-24)

- **`Limbs4.mulHi` oracle (`Tests/FieldPasta.lean`)**: Verify the direct `Limbs4.mulHi` oracle
  check against pure `Nat` `(a.toNat * b.toNat) >>> 64` and the 128-bit split identity across edge
  limb patterns and 4,096 random pairs.
- **Production MSM paths (`Tests/CurveMSM.lean`)**: Verify the MSM tests exercise `c ∈ {10, 12, 13}`,
  the parallel packer (`n = 2100 ≥ 2048`), and the 3-split path (`n = 32768`) on both Pallas and
  Vesta against an independent known-dlog scalar-sum oracle (plus `msmNaive` + Poseidon `commit` at
  `n = 600`).
- **Fast-gadget positive & forged-witness coverage (`Tests/GadgetsBits.lean`, `Tests/GadgetsNonNative.lean`, `Tests/GadgetsNova.lean`)**:
  Verify positive and forged-witness regression coverage for all Fast gadgets (`lessThanConstFast`,
  `toBitsCanonicalFast`, `assertLimbsCanonicalFast`, `limbsMulAddModFast` including AUD-2
  `(q-1, rem+m)` & `qHi = 2` forgeries, `pointDoubleCanonGadget`, `scalarMulBitsFast`).

## [RG-126] Enforce parameter guards in limbsMulAddModGrouped and document scalarMulBitsFast precondition (AUD-35) (2026-11-24)

- **Build-time parameter guards (`Lurk/Gadgets/NonNative.lean`, `limbsMulAddModGrouped`)**: Verify
  the build-time `guard` now directly enforces `1 ≤ k`, `1 ≤ w`, `k * 2^w ≤ 2^cw`, and
  `2^(2*w + cw + 3) ≤ PrimeField.modulus F` alongside modulus limb bounds (D16/AUD-4 pattern), with
  7 negative compile-guard tests in `Tests/GadgetsNonNative.lean`.
- **Unconditional soundness (`proofs/LurkProofs/Gadgets/NonNative.lean`, `limbsMulAddModGrouped_sound`)**:
  Verify soundness now holds unconditionally with zero external numeric or limb hypotheses, and
  `limbsMulAddModGrouped_complete` / `limbsMulAddModFast_implements` discharge cleanly with standard
  axioms only.
- **Precondition documentation (`Lurk/Gadgets/Curve.lean`, `scalarMulBitsFastWith`, `scalarMulBitsFast`)**:
  Verify the docstrings prominently document the `onCurve b inp.point` + canonical infinity
  precondition (`scalarMulBitsOnCurveSpec b`) required to avoid off-curve / non-canonical-infinity
  divergence from `scalarMulBitsGadget`.

## [RG-125] Add per-step blinding salt r_i / r_next to IVC state hashes (AUD-18 / D62) (2026-11-24)

- **State hash salt absorption (`Lurk/Nova/AugmentedGadgets.lean`, `IVCStateHashInput.r`, `ivcStateHashAbsorbCount`, `ivcStateHashFullWith`, `ivcStateHashFullGadgetWith`)**:
  Verify `r` placement in the SAFE `"IVCS"` sponge and updated IOPattern absorb count
  (`10 + 2*stateArity + ioArity*k`, fitting in the existing rate-2 spare lane with 0 extra
  Poseidon permutations/constraints).
- **Augmented circuit & IVC salt threading (`Lurk/Nova/Augmented.lean`, `Lurk/Nova/IVC.lean`)**:
  Verify base-case vs. recursive-step `r_i`/`r_next` threading in `PrimaryAdvice`,
  `SecondaryAdvice`, `primaryAugmentedBody`, `secondaryAugmentedBody`, `BlindingSchedule`
  (`rNext1`/`rNext2`, `BlindingSchedule.zero`), and `RecursiveSNARK.{proveStep,verify}` (`rNext`
  blinded into `hOut` at `i = 0` and `i ≥ 1`; `ri` verified in `hIn` on `i ≥ 1` and checked in
  `RecursiveSNARK.verify` against `l_u2.x[0]`/`l_u2.x[1]`), plus the 2-step `rU2.x[0]/rU2.u`
  non-leakage and tamper-rejection tests in `Tests/NovaIVC.lean`.
- **Updated formal proofs (`proofs/LurkProofs/Gadgets/NovaAugmented.lean`, `proofs/LurkProofs/Causality/NovaAugmented.lean`)**:
  Verify updated `Spec`/`GadgetCausal`/`Verified` statements for `IVCStateHashInput.r` with
  standard Lean axioms only.

## [RG-124] Enforce StepCircuit no-raw-pubInput contract and define LawfulStepCircuit (AUD-22) (2026-11-24)

- **Dual-synthesis contract & build-time `.pub`-free validation (`Lurk/Nova/Augmented.lean`, `Lurk/Nova/IVC.lean`)**:
  Verify the documented dual-synthesis / relocatability / causality / no-raw-`pubInput` contract on
  `StepCircuit` and `StepCircuitWithAdvice`, and `StepCircuitWithAdvice.validateNoPub` enforced in
  both `compilePrimaryAugmented` and `PublicParams.setupWithAdvice` (rejecting any `.var (.pub _)`
  in emitted ops or output `Lin`s when synthesized on fresh `.aux` wires), plus the 4 negative tests
  in `Tests/NovaIVC.lean`.
- **Formal `LawfulStepCircuit` specification (`proofs/LurkProofs/Nova/StepContract.lean`, `proofs/LurkProofs.lean`)**:
  Verify `OpsNoPub`, `OpsAuxOnlyCausal`, `LawfulStepCircuit`, `validateNoPub_ok`,
  `verified_standalone`, `verified_primary`, `compileStep_{sound,complete}_isSat`, and verified
  instances `cubicStepCircuit_lawful` / `sqrtHintStepCircuit_lawful` capture index-relocatability
  and causality cleanly with standard Lean axioms only.

## [RG-123] Enforce D39 cycle no-wrap step-count bound in RecursiveSNARK (AUD-20) (2026-11-24)

- **Cycle no-wrap step-count guard (`Lurk/Nova/IVC.lean`, `RecursiveSNARK.verify`, `RecursiveSNARK.proveStep`)**:
  Verify the D39 no-wrap bound `numSteps * (2 ^ Lurk.Nova.nifsChallBits) ≥ min Pasta.p Pasta.q` is
  enforced on both verification and stepping (base + recursive), matching `cycleNovaFoldNoWrap`.
- **Boundary tests (`Tests/NovaIVC.lean`)**: Verify the exact `2^126` vs. `2^126 + 1` boundary
  assertions against `min Pasta.p Pasta.q`.

## [RG-122] Prove formal equivalence of native Pallas and Vesta curve operations (AUD-23/E7) (2026-11-24)

- **Top-level curve equivalence specifications (`proofs/LurkProofs/Curve/Pasta.lean`)**: Verify
  the top-level specification statements for `Pallas` and `Vesta` — specifically
  `Affine.isOnCurve_iff_isOnCurve_toCurvePoint` (confirming canonical infinity
  `p.isInf = true → p = Affine.inf` matches D38),
  `Affine.{ofWeierstrass_toWeierstrass,toWeierstrass_ofWeierstrass}` bijection with Mathlib's
  `(shortWeierstrass b).toAffine.Point`, the Jacobian group-law homomorphisms
  `Jacobian.toWeierstrass_{neg,double,addMixed,add,sub,scalarMulLimbs4,scalarMul,scalarMulNat}`,
  `Affine.toWeierstrass_scalarMul{Limbs4,,Nat}`, `Jacobian.eq_iff_toWeierstrass`, and
  `batchToAffine_eq_map` / `batchToAffine_toWeierstrass`.
- **Scalar multiplication modulus note (`proofs/LurkProofs/Curve/Pasta.lean`)**: Verify that
  `scalarMulNat n` proves `(n % Pasta.q) • P` on Pallas and `(n % Pasta.p) • P` on Vesta
  (matching `VestaFp.ofNat n` / `PallasFp.ofNat n` without needing an unproven group-order axiom
  `#E(𝔽_p) = q`).
- **Root proofs export (`proofs/LurkProofs.lean`)**: Verify `LurkProofs.Curve.Pasta` is exported
  cleanly in the root proofs module with zero warnings (`cd proofs && lake build --wfail`) and
  standard axioms only (`[propext, Classical.choice, Quot.sound]`).

## [RG-121] Add security audit of circuits, specifications, and cryptographic code (AUD-26–AUD-37) (2026-11-24)

Documentation only: no code or proofs changed. Everything here is a claim to check or a decision to
make.

- **`AUD-26` (High) and its three options (`docs/audit-2026-11-24.md`)**: Confirm that `open`
  returning a non-value payload (`Lurk/VM/StepCircuit.lean:153`) is a defect and not an intended
  `lurk-beta`-style pointer semantics, then choose between constraining advice-derived pointers at
  use (recommended), defining the semantics over pointer data, or restricting which digests may be
  opened. The choice changes the statement of every top-level `VM/StepSoundness.lean` theorem
  (removing `hcov`).
- **`AUD-27` (Medium), revising `D60`**: Check the 15-line proof of `PoseidonCollision` reproduced in
  the audit, and decide the restatement (recommended: an explicit list of hashed inputs with "no
  collision among them", plus an honest-output lemma for `rc > 1` completeness). Until then the
  soundness claims in `docs/README.md` rest on the proof terms, not the statements.
- **`AUD-28` (Medium)**: Verify that `GeneratorParams.packedBases` (`Lurk/Curve/Pedersen.lean:60-67`)
  must be bound to `gens` and pick the mechanism (normalise in `fromComponents` and check in
  `isValid` is the smallest change).
- **`AUD-29` (Medium)**: Decide what a Lurk "claim" is at the API level (recommended:
  `verifyClaim pp snark numCycles expr v` recomputing `z0` and requiring a terminal `zOut`), and
  whether `prove` should fail or return a tagged partial result when fuel runs out.
- **Severity calls and scope**: `AUD-28` is rated Medium only because nothing loads a commitment key
  from outside `setup` today; `AUD-33` records that `hide` gives no privacy against a holder of a
  `RecursiveSNARK` until `E8`. Check both ratings match how the library is meant to be used.
- **`docs/README.md` "Known defects (open)" and `docs/TODO.md` C7**: Check the new wording is the
  status you want shown at the top of the notes. `D62` and the stale constraint/test counts listed
  under `AUD-37` were *not* edited in this commit.

## [RG-120] Add checked commitment, MSM, witness-folding, and NIFS.prove entrypoints (AUD-21) (2026-11-24)

- **Checked `Except String` entrypoints across Pallas and Vesta (preserving pure fast-path signatures with precondition docstrings)**:
  - `Lurk/Curve/MSM.lean`: Verify `msmChecked`, `msmWithWindowChecked`, `msmSeqWithWindowChecked`,
    and `msmPrepackedChecked` reject `scalars.size > bases.size` and unaligned `baseBytes`.
  - `Lurk/Curve/Pedersen.lean`: Verify `commitChecked`, `commitBlindedChecked`,
    `commitAffineChecked`, and `commitBlindedAffineChecked` reject `vals.size > params.gens.size`.
  - `Lurk/Nova/RelaxedR1CS.lean`: Verify `vecAddScaledChecked`, `RelaxedR1CSWitness.foldChecked`,
    `RelaxedR1CSInstance.foldChecked`, `commitWitnessChecked`, `commitRelaxedWitnessChecked`, and
    `commitTChecked` enforce `shape.isWellFormed`, `shape.numCons ≤ ck.gens.size` before the
    zero-`U1` fast path, and exact `W`/`E`/`T`/`x` lengths.
  - `Lurk/Nova/NIFS.lean`: Verify `NIFS.proveChecked` enforces `shape.isWellFormed`,
    `shape.minGenerators ≤ ck.gens.size`, and all `W`/`E`/`x` lengths.
- **Unit tests (`Tests/CurveMSM.lean`, `Tests/NovaRelaxedR1CS.lean`, `Tests/NovaNIFS.lean`)**:
  Verify positive parity and negative rejection tests for every checked API on both Pallas and
  Vesta.

## [RG-119] Harden mulHi macro, extractWindow bounds, hashToCurve fallback, and R1CSShape.isWellFormed (AUD-25) (2026-11-24)

- **Inline C macro hygiene (`Lurk/Field/Limbs4.lean`, `mulHi`)**: Verify `@[extern c inline]`
  parenthesizes `(#1)`, `(#2)`, and the outer cast.
- **Window extraction bounds (`Lurk/Curve/MSM.lean`, `extractWindowPre`/`extractWindow4`/`extractWindow`)**:
  Verify docstrings are tightened and `extractWindow4`/`extractWindow` guard `1 ≤ c ≤ 63`
  (returning `0` outside, avoiding `UInt64` mod-64 shift wrap at `c = 64`).
- **Hash-to-curve error handling (`Lurk/Curve/Pedersen.lean`, Pallas & Vesta)**: Verify
  `hashToCurveWithParams` now returns `Option Affine` (eliminating the silent `Affine.generator`
  known-DLOG fallback), `deriveGenerator?`/`deriveBlindingGenerator?` and
  `GeneratorParams.generateChecked : Nat → Except String GeneratorParams` expose explicit error
  handling with zero `panic!`, and `GeneratorParams.generate` falls back to empty
  `⟨#[], Affine.inf, ByteArray.empty⟩` (never `Affine.generator`).
- **R1CS matrix column bounds (`Lurk/Nova/RelaxedR1CS.lean`, `R1CSShape.rowsInBounds`, `R1CSShape.isWellFormed`)**:
  Verify every sparse entry `(col, _)` across `A`, `B`, `C` is checked against `col < s.numVars`.
- **Tests (`Tests/CurveMSM.lean`, `Tests/NovaRelaxedR1CS.lean`)**: Verify unit tests for
  `extractWindow` boundaries/OOB, 0-round non-residue `hashToCurveWithParams` returning `none`,
  `generateChecked` parity, and OOB column rejection in `A`, `B`, `C`.

## [RG-118] Export DomainTag registry lists and wire distinctness test (AUD-24) (2026-11-24)

- **Registry lists & kernel-checked distinctness (`Lurk/Gadgets/DomainTag.lean`)**: Verify
  `protocolDomainSeps`, `customTags`, `registryEntries`, `registryTags`, and kernel-checked `Nodup`
  theorems (`protocolDomainSeps_distinct`, `customTags_distinct`, `registryTags_distinct`) cover
  all live Neptune and SAFE Poseidon capacity tags, and that `novaPPDigestDomainSep` /
  `novaPPDigestIOPattern` are explicitly documented as reserved after `D63` moved `computePPDigest`
  to SHA-256 (zero Poseidon combiner remains in `Lurk/Nova/Digest.lean`).
- **Distinctness test wiring (`Tests/GadgetsPoseidon.lean`)**: Verify the distinctness test
  consumes `DomainTag.registryTags` / `protocolDomainSeps` / `customTags` directly across `Nat`,
  `PallasScalar`, and `VestaScalar`.

## [RG-117] Record post-optimization benchmark results (E6, C4, F1–F6) in docs/benchmarks.md (2026-11-23)

- **Quiet end-to-end benchmark tables (`docs/benchmarks.md`)**: Verify the before (`RG-103`) vs.
  after (`RG-116`) vs. Rust (`lurk-beta` / `pasta_curves`) comparison tables from `lake exe bench all`
  (setup `24.64 s → 522.1 ms` [47.2×], `MSM 2^16` par `69.0 → 26.7 ms` [1.01× Rust], Lurk step
  `16,452c → 6,132c`, Nova folding `59,009c → 35,217c`, Lurk proving `242.1 s → 40.2 s` at `rc = 1`
  and **`8.92 s`** at `rc = 10` [27.15×]).

## [RG-116] Upgrade CEK, pointer VM, and step circuit to 4-hop variable lookup (F5a: 668 → 535 steps) (2026-11-23)

- **4-hop variable lookup semantics & pointer VM (`Lurk/Lang/CEK.lean`, `Lurk/VM/PointerStep.lean`)**:
  Verify rules 3/4 resolve `idx ∈ {0, 1, 2, 3}` in 1 step without allocating `Cont.lookup`, and
  advance 4 `envCons` cells per step for `idx ≥ 4`, preserving `D55`–`D58` and leaving the
  inductive `BigStep` relation unchanged (benchmark steps `668 → 535`, `-19.9%`).
- **4-hop `stepVarLookup` circuit (`Lurk/VM/StepCircuit.lean`)**: Verify 4 progressively gated
  `condUnconsHash` slots + 1 shared `condUnconsOrHash` slot with zero-`toBits` index dispatch
  (`isZero` + `isEqual` against `1, 2, 3`; `lurkStepCircuit` `5,234c → 6,132c`, still `1.79×`
  smaller than `lurk-beta`'s `10,973c`, `0 blowupWarnings`), reducing `rc = 1` proving `49.8 s →
  40.3 s` and `rc = 10` proving `10.02 s → 8.89 s` (**27.2× faster** than baseline).
- **Updated formal proofs (`proofs/LurkProofs/Lang/BigStep.lean`, `proofs/LurkProofs/VM/{StepRules,StepSoundness}.lean`, `docs/open-questions.md` `I35`)**:
  Verify `BigStep` `.var`/`.lookup` adequacy via `Nat.strongRecOn`, `fourHop_resolve` /
  `VarLookupStoreReady` (`∀ k < 4, st.env.drop k = v :: vs → storeHasPair ...`), and unchanged
  top-level `lurkStep_compile_sound`/`complete`/`lurkMultiStep_compile_sound`/`complete`/`BigStep`
  theorem signatures (4,355 jobs, zero `sorry`, zero warnings, standard Lean axioms only).

## [RG-115] Pre-pack Pedersen generator bases for zero-repack MSM commitments (F3/E6) (2026-11-23)

- **Pre-packed base MSM (`Lurk/Curve/MSM.lean`, `Lurk/Curve/Pedersen.lean`)**: Verify `packBases`,
  `accumPrepackedChunk{Pallas,Vesta}` (`USize` bounds proofs on `(baseStart + i) * 64`), and
  `msmPrepacked` match `packChunk` + `msm` bit-for-bit, and verify `packedBases : ByteArray :=
  ByteArray.empty` in `GeneratorParams` is populated in parallel during `GeneratorParams.generate`
  with a size-guarded fallback in `commit`/`commitBlinded` (keeping `gens`/`h` intact for
  `Digest.lean`). Combined post-E6+F1–F4+F6 results: Lurk `rc = 1` setup **`545.7 ms`** (beating
  Rust `lurk-beta`'s `710.9 ms` by 23%), `rc = 1` proving **`49.84 s`** (`74.6 ms/cycle`), `rc = 10`
  proving **`10.02 s`** (`15.0 ms/step`, **24.2× faster** than baseline), and `verify` **`35.2 ms`**
  (`rc = 1`) / **`58 ms`** (`rc = 10`).

## [RG-114] Optimize Pasta fields, flat 12-UInt64 Jacobian curves, and zero-alloc XYZZ Pippenger MSM (E6) (2026-11-23)

- **Branchless 4-limb field arithmetic, dedicated `montSqr`, & addition chains** (`Lurk/Field/Limbs4.lean`,
  `Lurk/Field/Pasta.lean`, `proofs/LurkProofs/PastaField.lean`, `I33`): Verify branchless mask
  proofs (`condSub_toNat`, `subMod_toNat`, `negMod_toNat`), symmetric squaring (`sqrWide_spec`,
  `montReduceWideStep_spec`, `montSqr_toNat_lt`, `montSqr_eq`), non-exposed `inv` + `inv_zero`/
  `inv_of_ne_zero` equational API (`inv` `6.73 µs → 4.91 µs` vs. Rust `4.82 µs`), divide-and-conquer
  `tonelliDlog` (`sqrt` `10.8 µs → 7.4 µs`, preserving `D46` `sqrtCanonical` even-root convention),
  and `instFieldModel` / `primeField_from_fieldModel_eq_runtime := rfl` (zero new `@[extern]`, zero
  Mathlib in runtime).
- **Flat 12-`UInt64` Jacobian curves** (`Lurk/Curve/Pasta.lean`, `I34`): Verify scalar-only
  104-byte `Pallas.Jacobian`/`Vesta.Jacobian` preserves all public APIs (`x`, `y`, `z`, `mkFp`,
  `isOnCurve`, `double`, `addMixed`, `add`, `batchToAffine`) while closing the curve gap to
  `1.10×–1.14×` vs. Rust `pasta_curves` and beating Rust by 26% on `scalarMul` (`61.4 µs` vs. `83.4 µs`).
- **Zero-alloc `ByteArray` + `FlatXYZZ` parallel Pippenger MSM** (`Lurk/Curve/MSM.lean`, `I34`):
  Verify `ugetU64LE` bounds proofs, `FlatXYZZ` formulas (`madd-2008-s`, `add-2008-s`, `dbl-2008-s-1`,
  `toJacobian`), `(0, 0)` infinity sentinel encoding (`y² = x³ + 5`), and `msmWithWindowSplits`
  chunk partitioning. Beats Rust `pasta_curves` sequentially at all sizes (`2^16`: `283.4 ms` vs.
  `303.0 ms`) and reaches parity/faster in parallel (`2^16`: `23.24 ms` quiet / `28.20 ms` loaded
  vs. Rust `rayon` `26.33 ms`, **2.57× faster** than baseline).

## [RG-113] Specialize gadget circuit builders and single-eval Basic.square (F3 part 4) (2026-11-23)

- **Single-eval `Basic.square` (`Lurk/Gadgets/Basic.lean`)**: Verify `square` evaluates `x.eval env`
  once (`let v := x.eval env; v * v`), definitionally equal to `mul x x` (all `proofs/` theorems
  unchanged).
- **Compiler-only `@[specialize]` annotations (`Lurk/Gadgets/{Bool,Mux,Bits,Cons,Poseidon,Transcript,Curve,NonNative,NovaFold}.lean`, `Lurk/Nova/AugmentedGadgets.lean`)**:
  151 `[PrimeField F]` circuit-builder `def`s annotated with `@[specialize]` (zero semantic or
  kernel-level changes; cuts Lurk `rc = 1` proving `83.17 s → 80.07 s` [`119.86 ms/cycle`] and
  `rc = 10` `16.71 s → 16.47 s` [`24.65 ms/step`]).

## [RG-112] Optimize Nova folding gadgets: run-collapsed Bits, super-column NonNative, and windowed Curve scalarMul (F1 / C4 / AUD-17: -23,792c) (2026-11-23)

- **Run-collapsed constant comparison (`Lurk/Gadgets/Bits.lean`, `proofs/LurkProofs/{Gadgets,Causality}/Bits.lean`)**:
  Verify `lessThanConstFast`, `assertLessThanConstFast`, and `toBitsCanonicalFast` (collapsing runs
  of `r ≥ 3` equal constant bits with guard `r + 1 < modulus F` into one `isZero`, cutting Pasta
  255-bit canonical decomposition from `511c → ~336c`) preserve exact `lessThanConstSpec` and
  `toBitsStrictModulusSpec` specs.
- **Single-pass `assertLimbsCanonicalFast` & super-column `limbsMulAddModFast` (`Lurk/Gadgets/NonNative.lean`, `proofs/LurkProofs/{Gadgets,Causality}/NonNative.lean`)**:
  Verify `assertLimbsCanonicalFast` (`~786c → ~341c`) and `limbsMulAddModFast` (`~4,600c → ~845c`,
  verifying `x₁ + r*x₂ = (qLo + qHi*B^k)*m + rem` across `k` base-`2^(2w)` super-columns with
  `qHi ∈ {0, 1}` and no-wrap guard `2^(2w + cw + 3) ≤ modulus F`) preserve exact
  `assertLimbsCanonicalSpec` and `limbsMulAddModSpec` specs.
- **Canonical doubling & 3-bit signed odd-digit windowed `scalarMulBitsFast` (`Lurk/Gadgets/Curve.lean`, `proofs/LurkProofs/Gadgets/{Curve,CurveGroup}.lean`, `proofs/LurkProofs/Causality/Curve.lean`)**:
  Verify `pointDoubleCanonGadget` (`8c`) and `scalarMulBitsFast` (`{±P, ±3P, ±5P, ±7P}`, `3,968c →
  2,400c` for `k = 128`) against `scalarMulBitsOnCurveSpec b` under `3 < modulus F ∧ b ≠ 0` via
  `CurveGroup.lean`'s `toWeierstrassPoint` homomorphism.
- **Nova wiring & D12-additive `*Fast` choice (`Lurk/Gadgets/NovaFold.lean`, `Lurk/Nova/AugmentedGadgets.lean`, `proofs/LurkProofs/{Gadgets,Causality}/Nova{Fold,Augmented}.lean`, `docs/open-questions.md` `I32`)**:
  Verify `cycleNovaNIFSVerifyCheckedCompact` shrinks **`22,652c → 11,104c` (-51.0%)**, total Nova
  folding overhead shrinks **`59,009c → 35,217c` (-23,792c, -40.3%)** (`0 blowupWarnings`), and
  every top-level `Verified` / `Implements` signature is unchanged (zero `sorry`, standard axioms).

## [RG-111] Add verified multi-frame batching (F4: rc > 1, rc = 10) and zNext? checkpoint wiring (2026-11-23)

- **Multi-frame step circuit & checkpoint runner** (`Lurk/VM/StepCircuit.lean`, `I31`): Verify
  `lurkMultiStepBody` (`guard (0 < rc)` chaining `rc` sequential `lurkStepBody` frames with zero
  extra in-circuit padding muxes via `D56` `terminal`/`error` stuttering), `ptrRunCheckpoints`
  (mid-cycle fuel-exhaustion error vs. stutter padding), `proveWithRC` (`zNext?` wiring into
  `RecursiveSNARK.{init,step}`), and `LurkProof.verify` checking `proof.numCycles`.
- **Formal soundness, completeness, & `BigStep` proofs for `rc > 1`**
  (`proofs/LurkProofs/VM/StepSoundness.lean`): Verify `lurkMultiStepBodySpec` (unconditional
  soundness up to `PoseidonCollision`; completeness requires `rc ≤ 1 ∨ ¬ PoseidonCollision`),
  `lurkMultiStepBody_verified`, `lurkMultiStep_compile_sound`, `lurkMultiStep_compile_complete`,
  and `lurkMultiStep_bigStep_val`/`err` over stutter-padded `C * rc` traces (4,355 jobs, zero
  `sorry`, zero warnings, standard Lean axioms only).
- **Tests & benchmarks** (`Tests/LurkNovaIVC.lean`, `Tests/LurkBench.lean`): Verify `rc = 4`
  stutter-padded IVC tests and `rc = 1` + `rc = 10` benchmark reporting (at `rc = 10`: `52,340c`
  step [2.08× smaller than `lurk-beta`'s `109,127c`], 668 steps in 68 cycles in **18.83 s** =
  **28.18 ms/step**, **12.8× faster** than baseline; `rc = 1` setup **757 ms**).

## [RG-110] Pool Poseidon and U64 bit-decomposition slots in lurkStepCircuit (F2: 16,452c → 5,234c) (2026-11-23)

- **Shared conditional Poseidon & `U64` arithmetic pool gadgets** (`Lurk/VM/CircuitGadgets.lean`,
  `proofs/LurkProofs/VM/CircuitGadgets.lean`): Verify `condUnconsHash`, `condUnconsOrHash`,
  `condOp1Poseidon`, `condOp2Poseidon`, and `u64ArithPool` and their `*Spec` preconditions/
  postconditions (domain-tag muxing between `DomainTag.merkleArity4` and `DomainTag.lurkCommTag`,
  `u64ArithPool`'s 3×64-bit + `topBit` range bounds and mutual-exclusion preconditions).
- **Modular per-block slot pooling in `lurkStepCircuit`** (`Lurk/VM/StepCircuit.lean`, `I30`):
  Verify slot sharing across `stepCompoundExpr` (`6,064c → 1,453c`), `stepValCont`
  (`9,351c → 3,030c`, incl. `stepOp1` `1,449c → 875c` and `stepOp2` `1,152c → 609c`), and
  `stepVarLookup` (`890c → 604c`) reduces `lurkStepCircuit` from **`16,452c → 5,234c`**
  (**3.14× smaller, -11,218c**, more than 2× below `lurk-beta`'s `10,973c`) with `0 blowupWarnings`.
- **Unchanged top-level soundness, completeness, & `BigStep` bridge**
  (`proofs/LurkProofs/VM/{StepOps,StepRules,StepSoundness}.lean`): Verify `lurkStepBody_verified`,
  `lurkStep_compile_sound`, `lurkStep_compile_complete`, and the `BigStep` bridge theorem signatures
  are completely unchanged (zero `sorry`, zero warnings, standard Lean axioms only).

## [RG-109] Parallelize isSatRelaxed commitments and PublicParams circuit compilation (F3 part 3) (2026-11-23)

- **Concurrent `isSatRelaxed` / `isSat` verification & zero-`E` fast-path** (`Lurk/Nova/RelaxedR1CS.lean`):
  Verify `Pallas.isSatRelaxed`/`Vesta.isSatRelaxed` upfront shape/length guards, concurrent
  `isSatRelaxedConstraintsFast` / `commW` / `commE` `Task.spawn` execution, and all-zero `E`
  fast-path `(ck.h.scalarMul wit.rE).toAffine` (cuts Lurk `verify` from `~207 ms → ~111 ms` and
  Nova `cubicStep` `verify` from `173 ms → 104 ms`).
- **Specialized parallel circuit compilation** (`Lurk/Circuit/Compile.lean`, `Lurk/Nova/IVC.lean`):
  Verify `@[specialize]` on `Lin.collect`/`mergeRowAux`/`Lin.toRow`/`compileStep`/`compileOpsLoop`/
  `compileOps`/`Circuit.compile` and parallel 3-way `Task.spawn` compilation in
  `PublicParams.setupWithAdvice` preserve identical `Except` error handling and `fromComponents`
  digest binding.

## [RG-108] Parallelize RecursiveSNARK.proveStep DAG, Twin-MSM, and verify (F3 part 2) (2026-11-23)

- **Fused Primary cross-term + satisfaction check** (`Lurk/Nova/RelaxedR1CS.lean`): Verify
  `Pallas.computeCrossTermAndSatFast` checks `(A z2) ∘ (B z2) = C z2` inside the single-pass
  cross-term loop, preserving exact soundness of Primary witness satisfaction.
- **Intra-step DAG parallelism, Twin-MSM, and `verify`** (`Lurk/Nova/IVC.lean`): Verify
  `proveStep`'s parallel `Task.spawn` dependency graph (optional untrusted `zNext?` hint
  constrained in-circuit by `hOut == pub1[0]`, `pp.evalStep` overlapped with Secondary NIFS,
  Primary `u1.commW` MSM overlapped with `computeCrossTermAndSatFast` + `commT1` Twin-MSM, async
  `rW2'`/`rW1'` folding during witgen, and Secondary `isSatConstraintsFast` overlapped with
  `commitWitness`), plus 3-way parallel `isSat*` checks in `RecursiveSNARK.verify` preserving
  error ordering. Cuts Nova `cubicStep` recursive proving from `222.9 ms → 126.9 ms` (zero-blinded
  `207.1 ms → 101.9 ms`, **2.03×**) and Lurk end-to-end proving from `~362 ms → ~180–199 ms/step`
  (**~1.9×**).

## [RG-107] Accelerate Nova SpMV, NIFS cross-term, witness fold, and witgen (F3 part 1) (2026-11-23)

- **Zero-RC register-unboxed 4-limb SpMV & parallel NIFS kernels** (`Lurk/Nova/RelaxedR1CS.lean`,
  `Lurk/Nova/NIFS.lean`): Verify algebraic equivalence of `evalRow{Vesta,Pallas}Loop` /
  `evalRowDual{Vesta,Pallas}Loop` (`±1` and zero-entry fast-paths, `Limbs4.lt` canonical bounds in
  `toVestaFp`/`toPallasFp`), fused single-pass `computeCrossTermFast` / `isSatConstraintsFast` /
  `isSatRelaxedConstraintsFast`, all-zero `U1` fast-path in `Pallas.commitT`/`Vesta.commitT`, and
  parallel `vecAddScaled` / overlapped `W`/`E` and `U'`/`W'` folding (**SpMV `198.89 ms → 21.14 ms`,
  9.4× faster**).
- **Witness-generation specialization** (`Lurk/Circuit/Compile.lean`, `Lurk/Circuit/Lin.lean`,
  `Lurk/Circuit/Basic.lean`, `Lurk/Gadgets/Basic.lean`): Verify `@[specialize]` annotations and
  `Compiled.witgen` `pubFn` hoisting preserve definitional equality (`Witness.lean`
  `Compiled.witgen_eq_foldl` still closes by `rfl`).

## [RG-106] Switch computePPDigest to parallel SHA-256 tree hash and encapsulate PublicParams (D63 / F6 / AUD-19 / AUD-24) (2026-11-23)

- **Pure-Lean FIPS 180-4 SHA-256 & domain-separated `computePPDigest`** (`Lurk/Nova/Digest.lean`):
  Verify `Sha256` (`compress`, `finalize`, zero deps per `D4`, zero new `@[extern]` per `D2`/`D40`),
  injective serialization of `arity`, `shapePrimary`, `shapeSecondary`, and full `ckPrimary`/`ckSecondary`
  generator coordinates (`G_i`, `H`, `isInf` via canonical `toLimbs4`), deterministic `4096`-row
  parallel matrix chunking, and 250-bit truncation (`bytesToTrunc250 < 2^250 < min(Pasta.p, Pasta.q)`),
  dropping Lurk setup `ppDigest` from `23,525 ms` to `87.43 ms` (**269× faster**, total setup
  `24.64 s → 1.19 s`).
- **`PublicParams` encapsulation boundary** (`Lurk/Nova/IVC.lean`): Verify `private mk` in plain
  `public section`, `PublicParams.fromComponents`, `PublicParams.fromPrecomputed`, and
  `PublicParams.isValid` prevent callers from substituting mismatched `(shape, ck, digest)` records.
- **Tests & unreviewed implementation choices** (`Tests/NovaRelaxedR1CS.lean`, `Tests/NovaIVC.lean`,
  `docs/open-questions.md` `I28`–`I29`): Verify NIST FIPS 180-4 SHA-256 KATs, `arity`/shape/CK
  sensitivity tests, `PublicParams` tampering rejection tests, and `I28`–`I29`.

## [RG-105] Confirm I22–I27 and AUD-18/AUD-19/F6 as settled decisions D61–D66 (2026-11-23)

- **Promoted decisions & cleared unreviewed choices** (`docs/decisions.md` `D61`–`D66`,
  `docs/open-questions.md`): Verify `I22`, `I23` (+ `AUD-18` `r_i`/`r_next` salt), `I24`
  (superseded by `D63` fast pure-Lean byte-hashed `ppDigest` binding `arity` + full commitment keys
  for `AUD-19`/`AUD-24`/`F6`), `I25`, `I26`, and `I27` are recorded accurately as `D61`–`D66` and
  cleared from `docs/open-questions.md`.
- **Audit, TODO, status & log updates** (`docs/TODO.md`, `docs/README.md`, `docs/log.md`): Verify
  `C6` (`AUD-18`/`AUD-19`) and `F6` reflect `D62`/`D63`, cross-references in `docs/README.md` are
  updated, and `docs/log.md` records the session.

## [RG-104] Record fleet-ready Lurk/Nova optimization levers (`F1`–`F6`) in `docs/TODO.md` (2026-11-23)

- **Optimization backlog (`docs/TODO.md` Section F, `F1`–`F6`)**: Review the 6 parallelizable
  optimization tracks derived from the `RG-103` high-water mark (`F1` Nova folding circuit size,
  `F2` Lurk step circuit size, `F3` prover witgen/SpMV/NIFS parallelism pairing with `E6`, `F4`
  multi-frame `rc > 1` batching, `F5` VM step-count reduction, and `F6` setup `ppDigest` speedup),
  their file-ownership boundaries, and coordination notes.

## [RG-103] Add Lurk VM + Nova IVC benchmark suite and Rust `lurk-beta` comparison baselines (2026-11-23)

- **Lean Lurk benchmark suite** (`Tests/LurkBench.lean`, `Tests/BenchMain.lean`): Review the 5
  selected workloads (`fib-3`, `go-base-10-1`, `func-comm`, `minroot-vdf-1`, `sha256-mix-1`), the
  circuit-size breakdown (`Lurk step` / `Primary Nova overhead` / `Primary total` / `Secondary
  total` / `Combined per cycle` + per-scope breakdown of `lurkStepCircuit`), the `0 blowupWarnings`
  check, and the new CLI filter arguments on `lake exe bench [all|field|curve|nova|lurk|lurk-eval]`.
- **Reproducible Rust `lurk-beta` harness** (`bench/lurk_beta_compare.rs`): Standalone Rust example
  measuring the exact same 5 programs + upstream `sha256_ivc` coprocessor on Pallas/Vesta Nova at
  `rc = 1` and `rc = 10` (does not affect `lake build` or `lake test`).
- **Recorded high-water-mark baselines** (`docs/benchmarks.md`, `docs/README.md`): Verify the
  side-by-side circuit size, setup time, proving/cycle time, and verification tables and the
  5-part root-cause decomposition guiding future optimization passes.

## [RG-102] Update design docs for completed Lurk language, VM, proofs, and CLI (E5) (2026-11-23)

- **New unreviewed implementation choices** (`docs/open-questions.md` `I26`, `I27`): Review `I26`
  (`ShortSyms` `≤ 93`-byte single-block symbol boundary in `hashSym` collision extraction vs.
  adding a length-binding finalizer) and `I27` (`leanprover/lean4-cli` `v4.36.0` dependency and
  `lurk-beta`-inspired CLI/REPL surface in `Lurk/CLI.lean` + `Main.lean`).
- **Project status, backlog, and log** (`docs/TODO.md`, `docs/README.md`, `docs/log.md`): Verify
  `E5` removal from `docs/TODO.md`, updated `1,419/1,419` passing test count, `16,452c` step /
  `47,253c` Primary / `28,208c` Secondary constraint counts, and session log entry (`RG-93`–`RG-102`).

## [RG-101] Add Lurk CLI and interactive REPL via lean4-cli (2026-11-23)

- **Dependency & executable entry point** (`lakefile.toml`, `lake-manifest.json`,
  `proofs/lake-manifest.json`, `Main.lean`): Verify `leanprover/lean4-cli` (`v4.36.0`) dependency
  and `[[lean_exe]] name = "lurk" root = "Main"` (kept separate from `Lurk/CLI.lean` so
  `Tests/LurkCLI.lean` can import `Lurk.CLI` without clashing on top-level `main`).
- **CLI & REPL surface** (`Lurk/CLI.lean`, `Tests/LurkCLI.lean`): Verify the `lurk-beta`-inspired
  core CLI (`lurk [FILE]` / `eval` / `repl` / `prove` / `parse`, `-l/--limit`, `--prove`,
  `--trace`/`--steps`) and REPL meta-commands (`!(def ...)`, `!(defrec ...)`, `!(load ...)`,
  `!(assert ...)`, `!(assert-eq ...)`, `!(assert-error ...)`, `!(commit ...)`, `!(hide ...)`,
  `!(open ...)`, `!(prove ...)` with cached `PublicParams`, `!(limit ...)`, `!(clear)`, `!(help)`,
  `!(quit)` / `:q`), plus `formatVal` and multi-line paren balancing (recorded as `I27` in
  `docs/open-questions.md`).

## [RG-100] Prove end-to-end lurkStepCircuit R1CS soundness, completeness, and BigStep bridge (E5f part 3) (2026-11-23)

- **Sub-gadget formal verification** (`proofs/LurkProofs/VM/StepOps.lean`,
  `proofs/LurkProofs/VM/StepRules.lean`): Verify `Spec.Implements`, `GadgetCausal`, and
  `Spec.Verified` for pointer/mux helpers, `stepOp1`, `stepOp2`, `stepVarLookup`, and
  `stepCompoundExpr` (zero `sorry`s, standard Lean axioms only).
- **Top-level step circuit soundness, completeness, & `BigStep` corollary**
  (`proofs/LurkProofs/VM/StepSoundness.lean`): Verify:
  - `Store.Consistent`, `Store.toCommOracle`, `CommOracle.WellFormed`, and `CommOracleCoversStep`
    (preconditions governing commitment opening soundness).
  - `lurkStepBody_verified` (`Spec.Verified` bundle for `lurkStepBody`).
  - `lurkStep_compile_sound` (compiled `R1CS.isSat` soundness with deterministic `PoseidonCollision`
    extraction, D60) and `lurkStep_compile_complete` (compiled `R1CS.isSat` completeness via
    `Compiled.witgen`, R10).
  - `lurkStep_multistep_bigStep_val` and `lurkStep_multistep_bigStep_err` (chaining `N` satisfied
    compiled R1CS steps from `State.init e` to terminal/error state yields `PoseidonCollision` or
    `BigStep co [] e (.val v)` / `.err`, standard Lean axioms `[propext, Classical.choice, Quot.sound]`
    only).

## [RG-99] Prove PoseidonCollision tree-encoding injectivity (E5f part 2) (2026-11-23)

- **Unified collision extraction & tree-encoding injectivity** (`proofs/LurkProofs/VM/Collision.lean`):
  Verify `PoseidonCollision` (lane-1 collision on `Lang.poseidonT5Params`), primitive collision
  extraction (`hashPair`, `poseidonCommHash`, `hashSymStep`), tag disjointness/inversion lemmas,
  and mutual tree-encoding injectivity (`encodeVal`, `encodeExpr`, `encodeEnv`, `encodeControl`,
  `encodeCont`, `encodeState`, `commitHash`) with zero `sorry`s and standard Lean axioms only (D60).
- **Symbol-length boundary (`ShortSyms`)**: Note that `Lang.hashSym` folds blocks without a final
  length-binding permutation, so `hashSym_eq_imp_eq_or_collision` assumes `utf8ByteSize ≤ 93`
  (single-block symbols, `*.ShortSyms`) or equal block count (`hashSym_eq_imp_eq_or_collision_of_same_blocks`),
  recorded as an `I` entry in `docs/open-questions.md`.

## [RG-98] Add Lurk R1CS step circuit and Pallas/Vesta Nova IVC integration (E5e) (2026-11-23)

- **Lurk R1CS step circuit & Nova IVC wrapper** (`Lurk/VM/StepCircuit.lean`): Verify the modular
  muxed CEK step circuit (`stepOp1`, `stepOp2`, `stepValCont`, `stepVarLookup`, `stepCompoundExpr`,
  `lurkStepBody`, `lurkStepCircuit : Nova.StepCircuitWithAdvice 6 Store`) satisfies Nova
  relocatability (`AUD-22`), uses `assertOneHotStrict` 12-way dispatch, zero-gates inactive `U64`
  and field-division branches, compiles with `16,452` constraints and `0 blowupWarnings`, and wraps
  `Nova.PublicParams.setupWithAdvice` / `RecursiveSNARK.{proveStep,verify}` (`Lurk.VM.setup`,
  `prove`, `verify`).
- **R1CS & end-to-end Nova IVC tests** (`Tests/LurkVM.lean`, `Tests/LurkNovaIVC.lean`): Verify
  step-by-step R1CS satisfaction against `ptrStep`/`CEK.step?` across all transitions, negative
  forged-witness rejection tests, and multi-step Pallas/Vesta `RecursiveSNARK` proofs (closure
  arithmetic, 31-step `letrec` recursion, functional commitments, division-by-zero error, and
  tampered-instance rejection).

## [RG-97] Add conditional VM circuit gadgets and formal Verified proofs (E5e/E5f part 1) (2026-11-23)

- **Relocatable conditional & zero-gated VM gadgets** (`Lurk/VM/CircuitGadgets.lean`): Verify
  `poseidonHashPtrsCompact`, `poseidonCommHashCompact`, `condUnconsPair`, `condOpenComm` (using
  `proj : H → UserH` and `Lin.eval env` per Nova relocatability `AUD-22`), and zero-gated `u64Add`,
  `u64SubLt`, `u64Mul`, `u64DivRem`, and `u64Truncate` (zero-gating inputs before sub-modulus
  `toBits` so 255-bit wires on inactive mux branches never break completeness; D59).
- **Formal `Spec`, `GadgetCausal`, and `Verified` proofs** (`proofs/LurkProofs/VM/CircuitGadgets.lean`,
  `proofs/LurkProofs/Causality/VMGadgets.lean`): Verify the `Spec` preconditions/postconditions
  (including field-modulus bounds `2^65`, `2^128`, `2^129`, and `active ∈ {0, 1}` handling) and
  `Verified` bundles for all 9 gadgets with zero `sorry`s.

## [RG-96] Add content-addressed pointer VM Store, PointerStep, and differential tests (E5d) (2026-11-23)

- **Content-addressed `Store` & pointer machine** (`Lurk/VM/Store.lean`, `Lurk/VM/PointerStep.lean`):
  Verify `Store` (`pairs`, `comms`, `syms`) implements `HasConsPreimage` and `HasCommPreimage`,
  `internState` matches `encodeState` bit-for-bit, `reifyVal` decodes values/closures back to `Val`,
  and `ptrStep` mirrors `CEK.step?` across all Section 6.2 tag encodings (returning `.error` only on
  missing preimages and `PtrState.errorState` on dynamic runtime errors; D58).
- **Differential test coverage** (`Tests/LurkVM.lean`): Verify step-by-step differential checks
  between `CEK.step?` and `ptrStep` across every `Expr`, `Cont`, `Op1`, `Op2`, lookup depth,
  `letrec`, commitment, functional commitment, missing preimage, and error transition.

## [RG-95] Formalize BigStep semantics and BigStep ≃ CEK* adequacy (E5c) (2026-11-23)

- **Big-step relational semantics & adequacy** (`proofs/LurkProofs/Lang/BigStep.lean`): Verify the
  fuel-free inductive `BigStep` relation (including all error-propagation rules and omission of
  `.missingPreimage`), the adequacy biconditionals `bigStep_val_iff_cek` and `bigStep_err_iff_cek`
  (`BigStep ≃ CEK*`, D57), oracle monotonicity (`CEK.Steps.mono`, `BigStep.mono`), and `evalFuel`
  soundness/completeness (`evalFuel_terminal_sound`, `evalFuel_error_sound`,
  `evalFuel_val_complete`, `evalFuel_err_complete` under explicit `CommitHashInjective` with zero
  `sorry`s and standard Lean axioms only).

## [RG-94] Add Lurk domain tags, pointer VM tags, CEK machine, and eval tests (E5b) (2026-11-23)

- **Poseidon domain tags & pointer tags** (`Lurk/Gadgets/DomainTag.lean`,
  `Tests/GadgetsPoseidon.lean`, `Lurk/VM/Tag.lean`): Verify `lurkCommTag` (`customTag 6`) and
  `lurkSymTag` (`customTag 7`) are registered and distinct from all other domain tags, and verify
  `Lurk.VM.Tag` disjoint numeric ranges (`0..7`, `16..19`, `24`, `32..39`, `48..58`, `Tag.cons =
  consTag`) and `HasCommPreimage`.
- **Tree-level CEK semantics & Poseidon encoders** (`Lurk/Lang/CEK.lean`, `Tests/LurkEval.lean`):
  Verify `poseidonT5Params` (`PoseidonParams.mkNeptuneParams (F := VestaFp) 5 4 56`), `hashPair`,
  `poseidonCommHash`, chained `hashSym`, `encodeVal`/`encodeExpr`/`encodeEnv`/`encodeCont`/
  `encodeState`, `CommOracle.Valid`, non-recursive `CEK.step?` (stuttering on `terminal`/`error`,
  clearing `env` on `outermost → terminal` and `errorState`, missing `open`/`secret` preimages stuck
  as `none`), and `CommMap`-threaded `evalFuel` (D56, D57, D58).

## [RG-93] Add Lurk surface syntax, core AST, elaborator, ParseIt parser, and DSL (E5a) (2026-11-23)

- **Dependency & field instances** (`lakefile.toml`, `lake-manifest.json`, `proofs/lake-manifest.json`,
  `Lurk/Field/Pasta.lean`): Verify `ParseIt` is pinned to `v1.0.0` (`b85d32afc...`) with zero Mathlib
  imports (D4, D53), and check the new `Repr` and `Hashable` instances on `PallasFp`/`VestaFp`
  (hashing canonical Montgomery limbs `l0..l3`).
- **Surface `SExpr` & core `Expr`/`Val` AST** (`Lurk/Lang/SExpr.lean`, `Lurk/Lang/AST.lean`): Verify
  `SExpr.WellFormed` (`"nil"` normalization), `Op1` (`0..8`) / `Op2` (`0..12`) opcode tables,
  curried de Bruijn `Expr`/`Val` (`Val.recClosure`, manual `DecidableEq`), `Expr.WellFormed`
  (`idx < Pasta.q`), and `Expr.ClosedAt`.
- **Shared elaborator, `ParseIt` parser, and `[lurk| ...]` DSL** (`Lurk/Lang/Elaborate.lean`,
  `Lurk/Lang/Parser.lean`, `Lurk/Lang/DSL.lean`): Verify `SurfaceSExpr Hole` + `elaborateSurface`
  drives both `parseAndElaborate` and `[lurk| ...]` (with `public meta import` for Lean 4.36 module
  phase separation and pure-`Nat` Montgomery range checks at macro-expansion time), reserved keyword
  and syntactic-lambda `letrec` checks, negative-`u64` / out-of-range literal rejection, and
  `ToLurkSExpr`/`ToLurkExpr` antiquotation instances (`Tests/LurkParserDSL.lean`).

## [RG-92] Add Lurk language and VM design (E5) (2026-11-23)

- **Authoritative `E5` design blueprint** (`docs/lurk-design.md`): Verify the end-to-end Lurk
  language, VM, circuit, and proof specification before agents begin implementation:
  - *Frontend & core AST* (Sections 3–4): `SExpr`, `ParseIt` (`v1.0.0`) lexical/grammar rules,
    `[lurk_sexp| ...]` / `[lurk| ...]` `$(x)` antiquotations, curried de Bruijn `Expr` / `Val`,
    built-in `Op1` (`0..8`) & `Op2` (`0..12`, `U64`-only `%`/`<`/`<=`/`>`/`>=` and explicit numeric
    casts), and syntactic-lambda `letrec` (`Val.recClosure`).
  - *Operational semantics & commitment boundary* (Section 5): non-recursive `CEK.step?` with
    deterministic `State.errorState` on dynamic errors, `Terminal`/`Error` stuttering (clearing
    `env`), and `CommOracle` monotonicity (missing `Comm`/`Num` preimages on `open`/`secret` are
    stuck `none` rather than `Cont.error` so a malicious prover cannot withhold preimages to force an
    error branch).
  - *Pointer VM, domain tags, & muxed circuit invariants* (Sections 6–7): disjoint `Tag` ranges
    (`0..58`), reuse of `neptuneVestaT5` across pairs (`15`), commitments (`customTag 6`), and
    chained symbol hashes (`customTag 7`), `condUnconsPair` / `condOpenComm`, and mandatory
    zero-gating before sub-modulus `toBits` in `U64` branches.
  - *Top-level collision-extraction theorem* (Section 8): single `PoseidonCollision` proposition on
    lane 1 of `poseidonPerm neptuneVestaT5` covering pairs, commitments, and symbols (`D60`).
- **Requirements, decisions, and backlog updates** (`docs/requirements.md` `R5`–`R11`,
  `docs/decisions.md` `D13` & `D53`–`D60`, `docs/open-questions.md` `Q5`, `docs/TODO.md` `E5a`–`E5f`
  & `E9`, `docs/prior-art.md`, `docs/README.md`, `docs/log.md`): Confirm settled statuses and the new
  `E9` probability-monad backlog item.

## [RG-91] Add Nova protocol and security audit (2026-11-23)

- **Protocol & security audit report** (`docs/audit-2026-11-23.md`): Review the 3-way parity matrix
  (Nova paper vs. `microsoft/Nova` vs. `lurk2`) and findings `AUD-18`–`AUD-25`, especially the two
  items requiring design decisions before implementation:
  - `AUD-18` (`NEW-1`): whether to add random per-step state-hash blinding scalars `r_i` / `r_next`
    to `IVCStateHashInput`, `Augmented.lean`, `BlindingSchedule`, and `RecursiveSNARK` now (preventing
    `rU2.x[0] * (rU2.u)⁻¹ mod p` from leaking `z_1` in a 2-step `CompressedSNARK` per `D50`) or
    explicitly defer the circuit change to `E8`.
  - `AUD-19` (`NEW-2`): whether `computePPDigest` should absorb full affine coordinates of all
    `ckPrimary` / `ckSecondary` generators + `arity` (matching `microsoft/Nova` and `D49` for
    arbitrary/ceremony/IPA keys) or compact `D44` generator descriptors, plus `PublicParams`
    encapsulation.
- **Planned follow-ups & `I`-entry notes** (`docs/TODO.md` `C6` & `E8`, `docs/open-questions.md`
  `I23`–`I25`, `docs/README.md`, `docs/log.md`): Verify that actionable audit items (`AUD-18`–`AUD-25`)
  are tracked cleanly in `TODO.md` and cross-referenced on the unreviewed E4 choices `I23`–`I25`.

## [RG-90] Update design docs and benchmarks for Nova `RecursiveSNARK` (E4) (2026-11-22)

- **Unreviewed implementation choices** (`docs/open-questions.md` `I22`–`I25`): Review the four
  new E4 choices awaiting human confirmation (`I22` `PubShape`/`PubCircuit` tracked public inputs,
  `I23` 250-bit `"IVCS"` state hash & `assertNativeMatchesLimbs`, `I24` dual-field parallel `t = 5`
  `"PPDG"` `ppDigest`, and `I25` Pallas/Vesta cycle role assignment / standalone `evalStep` /
  `BlindingSchedule`).
- **Benchmarks & results** (`docs/benchmarks.md`, `docs/poc-results.md`): Verify the recorded Nova
  `RecursiveSNARK` (`cubicStep`, arity 1) constraint counts (`28,428c` / `28,208c`), setup
  breakdown (`10,295.93 ms`), blinded recursive prove (`222.90 ms/step`), and verify (`173.05 ms` /
  `169.20 ms`) numbers.
- **Project status & log** (`docs/README.md`, `docs/TODO.md`, `docs/log.md`): Verify `E4` removal
  from `docs/TODO.md`, updated module/proof/test layout, `1,142/1,142` passing test count, and E4
  session log entry (`RG-81`–`RG-90`).

## [RG-89] Add Nova `RecursiveSNARK` (IVC) end-to-end benchmark (2026-11-22)

- **Nova IVC benchmark** (`Tests/NovaBench.lean`, `Tests/BenchMain.lean`): Verify the end-to-end
  Nova `RecursiveSNARK` benchmark (`cubicStep`, arity 1) reports Primary/Secondary R1CS metrics and
  setup/prove/verify latencies, asserts zero `blowupWarnings`, asserts `RecursiveSNARK.verify`
  succeeds and matches `cubicIter` on 5-step, 6-step, and zero-blinded 2-step proofs, folds
  anti-DCE checksums, and stays `module`-structured with zero Mathlib (D4, D31).

## [RG-88] Add Nova `RecursiveSNARK` (IVC) prover and verifier on the Pallas/Vesta cycle (2026-11-22)

- **Public parameters & standalone step evaluation** (`Lurk/Nova/IVC.lean` — `PublicParams`,
  `PublicParams.setupWithAdvice`, `PublicParams.setup`, `PublicParams.evalStep`): Verify tracked
  `compileWithPubShape (In := Vec 2)` compilation (D51), standalone compiled user step evaluation
  (`evalStep`) eliminating native/circuit evaluator drift, parallel `Task.spawn` Pedersen key
  derivation (`minGenerators`), `computePPDigest`, zero Mathlib (D4), and `module` structure (D31).
- **IVC prover** (`Lurk/Nova/IVC.lean` — `BlindingSchedule`, `RecursiveSNARK`,
  `RecursiveSNARK.{proveStep, init, step}`): Verify Pallas/Vesta cycle pairing in both base
  (`i = 0 → 1`) and recursive (`i ≥ 1 → i + 1`) steps — Primary (`VestaFp`) folds Secondary
  (`Vesta`) with `pp.digest.primary` and emits `pub1 = #[h1Out, secFwd]`; Secondary (`PallasFp`)
  folds Primary (`Pallas`) with `pp.digest.secondary` and emits
  `pub2 = #[PallasFp.ofNat h1Out.toNat, h2Out]` — plus D50 blinding scalar propagation and
  `isSatConstraints` checks before committing.
- **IVC verifier** (`Lurk/Nova/IVC.lean` — `RecursiveSNARK.verify`): Verify all soundness checks —
  `0 < numSteps < min(Pasta.p, Pasta.q)`, `snark.i == numSteps`, `snark.z0 == z0`, public-input
  arities `== 2` for `l_u2`/`rU1`/`rU2`, `rU1.u.toNat < Pasta.p` no-wrap guard, `Affine.isOnCurve`
  (including canonical infinity) on all 5 commitments, both `pp.digest`-bound IVC state hashes
  (`expectedH1`, `expectedH2`), and `Pallas.isSatRelaxed` / `Vesta.isSatRelaxed` / `Vesta.isSat`
  (D49, D50, D52).
- **End-to-end tests** (`Tests/NovaIVC.lean`): Verify positive coverage (cubic `arity = 1`
  1/2/5-step zero-blinded & blinded, Fibonacci `arity = 2` 1/2/5-step blinded, advice-carrying
  `StepCircuitWithAdvice` 2-step) and negative rejection coverage (bad `numSteps`, `z0`, `zi`, all
  5 commitments shifted & off-curve, all witness vectors/blindings `rW1`/`rW2`/`l_w2`,
  `l_u2.x[0..1]`, modified `pp.digest` + cross-circuit `PublicParams`, tampered `commT` fold, and
  invalid prover advice).

## [RG-87] Add Nova Primary and Secondary augmented step circuits (2026-11-22)

- **Primary augmented circuit** (`Lurk/Nova/Augmented.lean` — `primaryAugmentedBody`,
  `PrimaryAdvice`, `StepCircuit`, `StepCircuitWithAdvice`): Verify Pallas/Vesta pairing (`VestaFp`
  circuit folding Secondary `Vesta` instances mod `pLimbsVesta = Pasta.p` via
  `cycleNovaNIFSVerifyCheckedCompact`), base-case vs. recursive constraints (`zi = z0`,
  `u2.x[0] = hIn.hLimbs` when `i ≠ 0`, `U2Next = select isBase default U2Folded`),
  `pubIO[0] = hOut.hNative`, and `pubIO[1] = select isBase 0 (limbsToField 64 u2.x[1])` (injective
  since `u2.x[1] < Pasta.p < Pasta.q = modulus VestaFp`).
- **Secondary augmented circuit** (`Lurk/Nova/Augmented.lean` — `secondaryAugmentedBody`,
  `SecondaryAdvice`): Verify `PallasFp` circuit folding Primary `Pallas` instances mod
  `qLimbsPallas = Pasta.q`, base-case constraints (`U1 = default`, `u1.x[1] = 0`), recursive check
  (`u1.x[1] = hIn.hLimbs` when `i ≠ 0`), `pubIO[0]` forwarded via
  `assertNativeMatchesLimbs 64 250` (eliminating `q > p` wraparound), and `pubIO[1] = hOut.hNative`.
- **Tracked compilation & native hash helpers** (`Lurk/Nova/Augmented.lean` — `ivcHashPrimary`,
  `ivcHashSecondary`, `compilePrimaryAugmented*`, `compileSecondaryAugmented`): Verify bit-for-bit
  agreement with in-circuit `ivcStateHashCompact`, tracked `compileWithPubShape (In := Vec 2)`
  allocation with zero raw `pubInput` / `numPub` (D51), zero Mathlib (D4), and `module` structure
  (D31, D49, D52).
- **Tests** (`Tests/NovaAugmented.lean`): Verify full 2-step mutually recursive IVC cycle (`i = 0`
  Primary → `i = 0` Secondary → `i = 1` Primary → `i = 1` Secondary), advice-carrying
  `StepCircuitWithAdvice`, `Compiled.isSatPub (In := Vec 2)`, and negative rejection tests
  (`zi ≠ z0`, `U1 ≠ default`, `u1.x[1] ≠ 0`, `hIn` mismatches, `2^250` overflow, off-curve
  commitments, non-canonical `u2.x[1] = Pasta.p`, wrong `pubIO`).

## [RG-86] Verify Nova augmented-circuit helper gadgets (2026-11-22)

- **Structural equality & selector specs** (`proofs/LurkProofs/Gadgets/NovaAugmented.lean` —
  `condAssert*Spec`, `assert*Spec`, `select*Spec`): Verify conditional assertion `AssertSpec`
  (`prop := c = 0 ∨ a = b` with `eq_of_cond_one` for `c = 1`), unconditional equality
  `AssertSpec`s, and `select*Spec` (`pre := IsBool cond`,
  `post := out = if cond = 1 then a else b`, RG-55).
- **IVC state hash correctness** (`proofs/LurkProofs/Gadgets/NovaAugmented.lean` —
  `ivcStateHashFullSpec`, `ivcStateHashSpec`, `ivcStateHashGadgetWith_sound`/`_implements`,
  `ivcStateHashCompact_sound`/`_implements`): Verify `ivcStateHashSpec` guarantees both `hNative`
  and `hLimbs` match the truncated low `hashBits` of SAFE Poseidon (`out = ivcStateHashWith ...`),
  `limbsBounded w out.hLimbs`, and `limbsToNat w out.hLimbs = toNat out.hNative < 2 ^ hashBits`,
  with unconditional `Sound` via D16 `guard` (requiring only `modulus F ≤ 2 ^ 255` for
  `ivcStateHashCompact_sound`).
- **Native-to-limbs bridge correctness** (`proofs/LurkProofs/Gadgets/NovaAugmented.lean` —
  `assertNativeMatchesLimbsSpec`, `assertNativeMatchesLimbsWith_sound`/`_implements`,
  `assertNativeMatchesLimbs_sound`/`_implements`): Verify non-vacuous `AssertSpec` enforcing
  `toNat x < 2 ^ hashBits ∧ limbsBounded w l ∧ limbsToNat w l = toNat x` with zero parameter
  hypotheses in `Sound` (D16 `guard`).
- **Causality & verified bundles** (`proofs/LurkProofs/Causality/NovaAugmented.lean`): Verify
  `AllWires` instances (`IVCStateHashInput`, `IVCHashOut`),
  `defaultCycleRelaxedInstanceLin_auxBelow`, and all 17 `GadgetCausal` + `Verified` /
  `AssertSpec.Verified` bundles (zero `sorry`, standard Lean axioms only, D31, D52).

## [RG-85] Add Nova public-parameter digest (`ppDigest`) over Pallas/Vesta shapes (2026-11-22)

- **Dual-shape SAFE Poseidon digest** (`Lurk/Nova/Digest.lean` — `PPDigest`, `poseidonT5Vesta`/
  `poseidonT5Pallas`, `shapeAbsorbCount`, `hashR1CSShapeFull`, `hashR1CSShape`, `computePPDigest`):
  Verify injective R1CS serialization (`numPub`, `numAux`, `a.size`, `b.size`, `c.size`, `nnzA`,
  `nnzB`, `nnzC`, then per-row `row.size` + `(col, coeff)` pairs), SAFE pattern binding
  (`novaPPDigestIOPattern`, `novaPPDigestDomainSep`, D18), Neptune `t = 5` (`R_F = 8, R_P = 56`,
  D21), 250-bit cross-field truncation (`< min(Pasta.p, Pasta.q)`), parallel `Task.spawn`
  execution, dual-field `t = 3` combination (`primary : VestaFp`, `secondary : PallasFp`), zero
  Mathlib (D4), and `module` structure (D31, D49).
- **Tests** (`Tests/NovaRelaxedR1CS.lean` — `runDigestTests`): Verify bit-for-bit agreement
  between the streaming rate-4 sponge and `Transcript.initPattern`/`absorbFields`/`squeezeField`,
  determinism, sensitivity to any dimension or matrix-entry change in either shape, and parallel
  250-constraint runtime.

## [RG-84] Add Nova IVC domain tags and augmented-circuit helper gadgets (2026-11-22)

- **Nova SAFE domain tags** (`Lurk/Gadgets/DomainTag.lean`, `Tests/GadgetsPoseidon.lean`): Verify
  `novaIVCStateDomainSep` (`"IVCS"`), `novaPPDigestDomainSep` (`"PPDG"`), `novaIVCStateIOPattern`,
  `novaPPDigestIOPattern`, and domain-tag distinctness across `Nat`, `PallasScalar`, and
  `VestaScalar` (D18).
- **Unified 250-bit IVC state hash** (`Lurk/Nova/AugmentedGadgets.lean` — `IVCStateHashInput`,
  `IVCHashOut`, `ivcStateHashAbsorbCount`, `ivcStateHashFullWith`/`ivcStateHashWith`,
  `ivcStateHashGadgetWith`/`ivcStateHashCompact`): Verify transcript absorption order (`ppDigest`,
  `i`, `z0`, `zi`, `U.commW`, `U.commE`, `U.u`, `limbsVecFlat U.x`;
  `9 + 2 * stateArity + ioArity * k` elements), `novaHashBits = 250` truncation, and compile-time
  `guard`s (`hashBits ≤ k * w && 2 ^ hashBits ≤ modulus F && 2 ^ w ≤ modulus F`, D16).
- **Augmented-circuit helper gadgets** (`Lurk/Nova/AugmentedGadgets.lean` —
  `assertNativeMatchesLimbsWith`/`assertNativeMatchesLimbs`, `condAssert*`, `assert*`, `select*`,
  `defaultCycleRelaxedInstance*`): Verify `assertNativeMatchesLimbs` enforces `< 2 ^ hashBits` and
  limb bounds (preventing cross-field wraparound or unreduced limbs), `select*` follows
  `cond = 1 → a, cond = 0 → b`, zero Mathlib (D4), and `module` structure (D31, D49, D52).

## [RG-83] Add native Nova NIFS prover and verifier on the Pallas/Vesta cycle (2026-11-22)

- **Cycle-aware NIFS & transcript pairing** (`Lurk/Nova/NIFS.lean` — `nifsArity`/`nifsLimbs`/
  `nifsChallBits`, `qLimbsInPallasFp`/`pLimbsInVestaFp`, `Lurk.Nova.Pallas.NIFS`,
  `Lurk.Nova.Vesta.NIFS`): Verify Pallas/Vesta pairing (Pallas folds `VestaFp` circuits using a
  SAFE Neptune Poseidon transcript over `PallasFp` with 128-bit challenge truncated into `VestaFp`;
  Vesta is the exact dual), delegation to `cycleNovaNIFSChallengeWith` guaranteeing bit-for-bit
  agreement with `cycleNovaNIFSVerifyCheckedCompact` (D17, D18, D37, D39), deterministic `rT := 0`
  default and blinded folding (D50), zero Mathlib (D4), and `module` structure (D31).
- **Verifier input checks** (`Lurk/Nova/NIFS.lean` — `Pallas.NIFS.verify`, `Vesta.NIFS.verify`):
  Verify curve membership and canonical infinity (`Affine.isOnCurve`) on all four commitments
  (`U1.commW`, `U1.commE`, `u2.commW`, `proof.commT`), matching public-input arity
  (`U1.x.size == u2.x.size`), and the cycle `u` no-wrap invariant
  (`U1.u.toNat + 2^128 < min(Pasta.p, Pasta.q)`).
- **Tests** (`Tests/NovaNIFS.lean`): Verify 4-step blinded folding chains on real compiled
  `arity = 2` circuits across both curves, `Pasta.p < x < Pasta.q` cross-modulus case, manual
  30-element SAFE transcript check, bit-for-bit agreement with `cycleNovaNIFSVerify` and in-circuit
  `cycleNovaNIFSVerifyCheckedCompact`, and negative rejection tests.

## [RG-82] Add native Relaxed R1CS for Nova on the Pallas/Vesta cycle (2026-11-22)

- **Field-generic Relaxed R1CS & blinding** (`Lurk/Nova/RelaxedR1CS.lean` — `R1CSShape`,
  `computeCrossTerm`, `computeCrossTermGeneral`, `R1CSWitness`, `RelaxedR1CSWitness.fold`): Verify
  variable layout `z = (W, u, X)` matches `R1CS.assemble`, cross-term formula
  `(A z₁) ∘ (B z₂) + (A z₂) ∘ (B z₁) - u₁ · (C z₂) - (C z₁)`, and blinding scalar fold laws
  `rW' = rW₁ + r · rW₂`, `rE' = rE₁ + r · rT` (D49, D50).
- **Pasta cycle pairing & commitment bounds** (`Lurk/Nova/RelaxedR1CS.lean` — `Lurk.Nova.Pallas`,
  `Lurk.Nova.Vesta`): Verify curve-cycle pairing (Pallas: `VestaFp` scalars, `PallasFp` base /
  in-circuit verifier; Vesta: `PallasFp` scalars, `VestaFp` base / in-circuit verifier),
  generator-count bounds (`numAux ≤ ck.gens.size`, `minGenerators ≤ ck.gens.size`) preventing
  silent MSM truncation in `isSat`/`isSatRelaxed`, lossless `toCycleInstance` (`natToLimbs 4 64`,
  no-wrap `u` lift), zero Mathlib (D4), and `module` structure (D31).
- **Tests** (`Tests/NovaRelaxedR1CS.lean`): Verify positive coverage (default instances, compiled
  circuits with `rW = 0` and `rW ≠ 0`, single/multi-fold chains, bit-for-bit `cycleNovaFold`
  agreement) and negative rejection checks across both curves.

## [RG-81] Add tracked public-input allocation (PubShape and PubCircuit) (2026-11-22)

- **Tracked public-input API** (`Lurk/Circuit/PubInput.lean`): Verify the `PubShape` interface
  (`pubWidth`, `pubWires`, `encodePub`, `decodePub`), `PubCircuit` sequential allocation
  (`allocPub`, `allocPubVec`, `allocPubShape`, `exposePub`), single-pass `PubCircuit.compile`, and
  `compileWithPubShape` (`numPub := PubShape.pubWidth (T := In)`) per D36 and D51.
- **Gadget shape instances** (`Lurk/Gadgets/PubInput.lean`): Verify field serialization order for
  `Ptr`, `CurvePoint`, `Limbs`, `R1CSInstance`, `RelaxedR1CSInstance`, `CycleR1CSInstance`, and
  `CycleRelaxedR1CSInstance`, and verify `Lurk/Circuit/PubInput.lean` stays free of `Lurk/Gadgets/`
  and Mathlib imports (D4, D31).
- **Formal soundness & completeness** (`proofs/LurkProofs/PublicInput.lean`): Verify the
  `LawfulPubShape` contract and top-level end-to-end theorem signatures
  `Verified.compilePub_{sound,complete}_isSat`,
  `AssertSpec.Verified.compilePub_{sound,complete}_isSat`, and
  `PubCircuit.compile_{sound,complete}_isSat` (zero `sorry`, standard Lean axioms only).
- **Encapsulation boundary** (`Lurk/Circuit/Basic.lean`): Verify `Circuit.build` preserves D22
  non-exposed encapsulation and existing low-level `pubInput`/`Circuit.compile` helpers remain
  intact.

## [RG-80] Record design decisions D49–D52 for Nova RecursiveSNARK (E4) (2026-11-22)

- **Nova design decisions** (`docs/decisions.md` D49–D52): Verify D49 (`E4` scoped to Pallas/Vesta
  cycle `RecursiveSNARK` IVC with Spartan/IPA `CompressedSNARK` deferred to `E8`), D50 (blinded
  Pedersen commitments via `commitBlinded` from the start), D51 (resolve `D36` tracked public-input
  allocation at the start of `E4`), and D52 (verify new augmented-circuit helper gadgets while
  end-to-end testing native `RecursiveSNARK`).
- **Roadmap & log updates** (`docs/TODO.md`, `docs/log.md`): Verify `E4`/`E5` reflect D49–D52,
  `E8` tracks deferred Spartan/IPA compression, and `docs/log.md` records the session.

## [RG-79] Confirm implementation choices I19–I21 as decisions D46–D48 (2026-11-22)

- **Promoted decisions & cleared unreviewed choices** (`docs/decisions.md` D46–D48,
  `docs/open-questions.md`): Verify `I19` (`sqrtCanonical` even root), `I20` (prefix-stable
  `customTag 2..5` Pedersen generator derivation), and `I21` (on-the-fly `carryIntoWindow` +
  `optimalWindowBits` heuristic) are promoted to `D46`–`D48` and cleared from `open-questions.md`,
  with cross-references updated in `docs/README.md` and `docs/log.md`.

## [RG-78] Record Lean vs. Rust pasta_curves benchmark baselines and E6 targets (2026-11-22)

- **Benchmark baselines** ([docs/benchmarks.md](benchmarks.md)): Verify the Lean (`lake exe bench`)
  vs. Rust `pasta_curves` v0.5.2 (used by `lurk-beta` / `arecibo`) baseline numbers and root-cause
  breakdown (0.73×–1.13× core field ops, 1.38× `inv`, 2.45× `sqrt`, ~1.3× curve ops, 1.85× seq /
  2.62× par `2^16` Pippenger MSM).
- **Optimization backlog** ([docs/TODO.md](TODO.md) `E6`, [docs/README.md](README.md)): Verify the
  concrete gap-closing items added under `E6` (dedicated `sqr`, `inv`/`sqrt` addition chains, flat
  unboxed point/bucket buffers, and `Task.spawn` allocator-contention reduction) and the link in
  `docs/README.md`.

## [RG-77] Add curve/MSM benchmarks and close out E2–E3 design docs (2026-11-22)

- **Native curve & MSM benchmarks** (`Tests/CurveBench.lean`, `Tests/BenchMain.lean`,
  `docs/poc-results.md`): Verify benchmark methodology (anti-DCE checksum, 10× batch averaging for
  `batchToAffine`, sequential vs. `Task.spawn` parallel MSM equivalence assertion at `2^10`, `2^14`,
  `2^16`) and recorded baseline numbers (168 ns `double`, 255 ns `addMixed`, 337 ns `add`, 71 µs
  `scalarMul`, 144 ns/pt `batchToAffine`, 70.35 ms parallel `2^16` MSM at 8.19× speedup).
- **Unreviewed implementation choices** (`docs/open-questions.md` `I19`–`I21`): Review `I19`
  (even-representative `sqrtCanonical`), `I20` (prefix-stable `customTag 2..5` Pedersen generator
  tags and `#v[tag, idx, attempt]` Poseidon layout), and `I21` (O(1)-amortized `carryIntoWindow`,
  `optimalWindowBits`, and `n < 64` sequential threshold).
- **Roadmap & status closeout** (`docs/TODO.md`, `docs/README.md`, `docs/log.md`): Verify `E2` and
  `E3` are removed from `docs/TODO.md` (`E6`/`E7` retained per D42/D45), `docs/README.md` reflects
  `781/781` passing checks and `Lurk/Curve/`, and `docs/log.md` summarizes `RG-73`–`RG-77`.

## [RG-76] Add Pedersen commitments and Poseidon generator derivation (E3, D44) (2026-11-22)

- **Domain tags** (`Lurk/Gadgets/DomainTag.lean`, `Tests/GadgetsPoseidon.lean`): Verify the four new
  dedicated custom domain tags (`pedersenGenPallasTag = customTag 2`,
  `pedersenGenPallasBlindingTag = customTag 3`, `pedersenGenVestaTag = customTag 4`,
  `pedersenGenVestaBlindingTag = customTag 5`) and their inclusion in the central distinctness test.
- **Poseidon try-and-increment & Pedersen API** (`Lurk/Curve/Pedersen.lean`, wired into `Lurk.lean`):
  Verify `hashToCurveWithParams` (Neptune Poseidon `t = 3`, `(tag, idx, attempt) ↦ x`, canonical
  even `y` via `sqrtCanonical`), prefix-stable `GeneratorParams.generate` (parallelized via
  `Task.spawn` for `n ≥ 64`), and `commit` / `commitBlinded` / `commitAffine` /
  `commitBlindedAffine` for both `Pallas` and `Vesta`.
- **Tests** (`Tests/CurveMSM.lean`): Verify generator validity (`isOnCurve`, `!isInf`, `y.isEven`,
  pairwise distinctness, `G_i ≠ H`, parallel vs. sequential prefix stability) and Pedersen additive
  homomorphism / zero / blinding identities on both curves.

## [RG-75] Add parallel signed-bucket Pippenger MSM for Pallas and Vesta (E3, D43, D45) (2026-11-22)

- **Signed-bucket Pippenger MSM** (`Lurk/Curve/MSM.lean`, wired into `Lurk.lean`): Verify:
  - Signed-digit window recoding (`extractWindow`, `carryIntoWindow`, `signedWindowDigit`,
    `numWindows c = (255 + c) / c`) covering any 255-bit scalar with guaranteed zero top-window
    carry and half bucket count `2^(c - 1)`.
  - `Pallas.{msm, msmWithWindow, msmSeqWithWindow, msmNaive}` and
    `Vesta.{msm, msmWithWindow, msmSeqWithWindow, msmNaive}` using mixed Jacobian+Affine bucket
    accumulation (`addMixed`), triangular bucket reduction, `Task.spawn` window parallelism (for
    `n ≥ 64`), and `MSM.optimalWindowBits` heuristic.
- **Differential tests** (`Tests/CurveMSM.lean`, wired into `Tests/Main.lean`): Verify signed-digit
  recoding identity across `c ∈ {2, 3, 4, 5, 7, 8, 12, 15, 16}` and 72 scalars, parallel &
  sequential MSM agreement with `msmNaive` across sizes `{0, 1, 2, 3, 17, 64, 129, 256}` and all 9
  window widths, plus edge cases (`∞` bases, `0/1/max` scalars, duplicate & opposite bases).

## [RG-74] Add native Pallas and Vesta Jacobian curve arithmetic (E2, D42, D45) (2026-11-22)

- **Native Pasta curves** (`Lurk/Curve/Pasta.lean`, wired into `Lurk.lean`): Verify `Pallas.{Affine,Jacobian}`
  (base `PallasFp`, scalar `VestaFp`) and `Vesta.{Affine,Jacobian}` (base `VestaFp`, scalar `PallasFp`)
  on `y² = x³ + 5` (`a = 0, b = 5`):
  - `dbl-2009-l` doubling (2M + 5S), `madd-2007-bl` mixed Jacobian+Affine addition (7M + 4S), and
    `add-2007-bl` Jacobian+Jacobian addition (11M + 5S), with explicit edge-case handling (`Z = 0`,
    `Y = 0`, `P = Q`, `P = -Q`).
  - Montgomery batch inversion (`batchToAffine`, 1 field inversion + `3n` multiplications, handling
    infinity entries) and zero-GMP `scalarMulLimbs4` / `scalarMul`.
  - Lossless `toCurvePoint` / `ofCurvePoint` and `toCurvePointFp` / `ofCurvePointFp` conversions to
    in-circuit `CurvePoint`.
- **Differential & group-law tests** (`Tests/CurvePasta.lean`, wired into `Tests/Main.lean`): Verify
  generator validity, prime group orders (`[q - 1]·G + G = ∞` for Pallas, `[p - 1]·G + G = ∞` for
  Vesta), edge cases (`∞`, `P = Q`, `P = -Q`, `Z ≠ 1`), 32 random pairs against verified `CurvePoint`
  (`pointDouble`, `pointAdd`, `pointNeg`, `scalarMulBits`), group axioms, and `batchToAffine`.

## [RG-73] Add Tonelli-Shanks sqrt and limb helpers to PallasFp and VestaFp (2026-11-22)

- **Tonelli-Shanks square root & constants** (`Lurk/Field/Pasta.lean`): Verify the precomputed
  2-adicity `S = 32` constants (`pTMinus1Div2Limbs`, `pRootOfUnityMont`, `qTMinus1Div2Limbs`,
  `qRootOfUnityMont` and their `by decide` theorems), `sqrt` (zero-GMP `montPowLimbs4` + final
  `sqr y == a` check), `sqrtCanonical` (even canonical representative `isEven`), `isSquare`, and
  `toLimbs4`/`isEven`/`isOdd`/`sqr`/`double`/`powLimbs4` on `PallasFp` and `VestaFp`.
- **Tests** (`Tests/FieldPasta.lean`): Verify coverage of `0`, `1`, `2`, `-1`, non-residue `5`,
  32 powers of `rootOfUnity` (multi-step Tonelli-Shanks loop), and 64 random elements per field.

## [RG-72] Record design decisions D42–D45 for native Pasta curves & MSM (E2–E3) (2026-11-22)

- **Native curve & MSM design decisions** (`docs/decisions.md` D42–D45): Verify D42 (Jacobian $a = 0$
  fast PoC + deferred optimization), D43 (signed-bucket Pippenger + `Task.spawn` window parallelism),
  D44 (pure-Lean Neptune Poseidon try-and-increment Pedersen generators), and D45 (differential testing
  first, formal proofs deferred until after Nova E4) match Matej's decisions.
- **Roadmap & log updates** (`docs/TODO.md`, `docs/log.md`): Verify `E2`/`E3` reflect D42–D45,
  deferred optimization (`E6`) and verification (`E7`) follow-up items are tracked in `docs/TODO.md`,
  and `docs/log.md` records the session.

## [RG-71] Close out fast Pasta field and concrete proof discharge docs (D1–D4, C5, E1) (2026-11-22)

- **Benchmark & decision closeout** (`docs/decisions.md` D5, `docs/poc-results.md`): Verify the
  final native benchmark table (`PallasFp` vs. `CompPoly8` vs. `Fp Pasta.p`), the D5 verdict
  adopting 4-limb `PallasFp`/`VestaFp` with `CompPoly8` retained as a differential oracle, and PoC
  gap 3 marked closed.
- **Roadmap & status updates** (`docs/TODO.md`, `docs/README.md`, `docs/log.md`): Verify `D1`–`D4`,
  `C5`, and `E1` are removed from `docs/TODO.md`, `docs/README.md` reflects `756/756` passing checks
  and the updated module layout, and `docs/log.md` summarizes `RG-66`–`RG-71`.

## [RG-70] Optimize Limbs4 C codegen (branchless carries, single-alloc condSub, zero-GMP montPowLimbs4) (2026-11-22)

- **Branchless carries & single-allocation `condSub`** (`Lurk/Field/Limbs4.lean`): Verify `adc`/
  `sbb` using `(decide (...)).toUInt64` and inlined `condSub` keep the exact same single `@[extern]`
  `mulHi` boundary and preserve all `*_spec`/`*_toNat_lt` lemmas, cutting `add` to 2.7 ns/op, `sub`
  to 1.9 ns/op, `mul` to 17.1 ns/op, and `sqr` to 16.0 ns/op.
- **Zero-GMP `montPowLimbs4` inversion** (`Lurk/Field/Limbs4.lean`, `Lurk/Field/Pasta.lean`,
  `proofs/LurkProofs/PastaField.lean`): Verify `montPowWord`/`montPowLimbs4`, `pMinus2Limbs`/
  `qMinus2Limbs` (`by decide`), and `montPowWord_toZMod`/`montPowLimbs4_toZMod` preserve
  `FieldModel` (standard Lean axioms only, `rfl` runtime `PrimeField` agreement) while cutting `inv`
  from 22.9 µs/op to 6.65 µs/op (4.06× faster than CompPoly8, 9.02× faster than `Nat` `Fp`).

## [RG-69] Add FieldModel instances and Poseidon bijectivity for fast PallasFp/VestaFp (D4, D41) (2026-11-22)

- **Montgomery-to-`ZMod` bridge & `FieldModel` instances** (`proofs/LurkProofs/PastaField.lean`,
  wired into `proofs/LurkProofs.lean`): Verify `montMul_toZMod`, `montReduce_toZMod`,
  `montPow_toZMod`, `PallasFp.instFieldModel`, and `VestaFp.instFieldModel` (standard Lean axioms
  `[propext, Classical.choice, Quot.sound]` only, zero `sorry`), and verify
  `{PallasFp,VestaFp}.primeField_from_fieldModel_eq_runtime : ... := rfl` guarantees zero typeclass
  diamond with runtime `PrimeField` (`D16`, `D32`).
- **Fast-field Neptune Poseidon validity & bijectivity** (`proofs/LurkProofs/PastaField.lean`,
  `neptune{PallasFp,VestaFp}{T3,T5}_{valid,bijective}`): Verify all four Neptune Pasta parameter sets
  are proved `Valid` and `Function.Bijective` directly on the fast 4-limb fields.

## [RG-68] Add CompPoly 8-limb differential oracle and native field benchmarks (D3, D5) (2026-11-22)

- **CompPoly 8-limb oracle & benchmark harness** (`Tests/FieldBench.lean`, `Tests/BenchMain.lean`,
  `lakefile.toml`, `Tests/Main.lean`): Verify the faithful zero-import port of
  `Verified-zkEVM/CompPoly`'s 8-limb (32-in-64) Montgomery Pasta field (`CompPoly8.{PallasFp,VestaFp}`),
  the 3-way differential oracle wired into `lake test` (`PallasFp`/`VestaFp` == `CompPoly8` == `Fp`
  on edge cases, 128 random 256-bit pairs, and Neptune Poseidon `t=3`/`t=5`), and the `lake exe bench`
  executable benchmarking 4-limb vs. CompPoly8 vs. native `Nat` `Fp Pasta.p`.

## [RG-67] Prove Pasta primality and discharge PoseidonParams.Valid for Neptune Pasta sets (C5, D4) (2026-11-22)

- **Kernel-checked Pasta primality** (`proofs/LurkProofs/PastaPrime.lean`, `Pasta.p_prime`,
  `Pasta.q_prime`, `Pasta.{p,q}_prime_fact`, `Pasta.two_lt_{p,q}_fact`): Verify the self-contained
  Lucas/Pratt certificate checker (`lucas_cert`, built on Mathlib's `lucas_primality` +
  `reduce_mod_char` + `norm_num`, standard axioms `[propext, Classical.choice, Quot.sound]`, no
  `native_decide`) and that `FieldModel Pasta.PallasScalar` / `FieldModel Pasta.VestaScalar`
  synthesize and match runtime `PrimeField` definitionally (`rfl`).
- **Concrete `PoseidonParams.Valid` & bijectivity** (`proofs/LurkProofs/Gadgets/PoseidonPasta.lean`,
  wired into `proofs/LurkProofs.lean`): Verify the generic Cauchy MDS bijectivity theorems
  `mdsMul_mkNeptuneMDS_bijective_three` (`7 < modulus F`) and `mdsMul_mkNeptuneMDS_bijective_five`
  (`13 < modulus F`) via explicit integer inverses, `mkNeptuneParams_valid_t3`/`_t5`, and the four
  concrete `neptune{Pallas,Vesta}{T3,T5}_{valid,bijective}` theorems.

## [RG-66] Add fast 4-limb UInt64 Montgomery Pasta fields (D1, D40) (2026-11-22)

- **Single `@[extern]` primitive boundary** (`Lurk/Field/Limbs4.lean`, `Lurk.Limbs4.mulHi`): Verify
  the sole `@[extern]` C inline `"(uint64_t)(((__uint128_t)#1 * (__uint128_t)#2) >> 64)"` matches
  its pure-Lean reference body `UInt64.ofNat ((a.toNat * b.toNat) >>> 64)` (D2, D40), and that
  `adc`/`sbb`/`mac`, 4-limb CIOS `montMul`, `montReduce`, and `montPow` are pure Lean with proved
  `< m.toNat` bounds.
- **Concrete Pasta field carriers & `PrimeField` instances** (`Lurk/Field/Pasta.lean`, `PallasFp`,
  `VestaFp`): Verify the Montgomery constants (`pLimbs`, `pRMod`, `pR2Mod`, `pNegInv` and `q*`
  counterparts, kernel-checked by `decide`), the erased `< Pasta.p`/`< Pasta.q` invariants, Fermat
  inversion (`0⁻¹ = 0`), and `PrimeField` instances wired into `Lurk.lean`.
- **Differential & Poseidon KAT tests** (`Tests/FieldPasta.lean`, `Tests/Main.lean`): Verify
  differential agreement against `Fp Pasta.p`/`Fp Pasta.q` (edge cases + 256 random 256-bit pairs +
  inverses) and all 8 Neptune Pasta Poseidon KATs (`t = 3`, `t = 5`) running directly over
  `PallasFp` and `VestaFp`.

## [RG-65] Record D40 (Limbs4 + mulHi, close D2) and D41 (direct ZMod p proofs, resolve Q4) (2026-11-22)

- **Field representation & `@[extern]` boundary** (`docs/decisions.md` D40, `docs/prior-art.md`):
  Verify the `fgdorais/lean4-scalar-arrays` evaluation (40B `Limbs4` struct vs. 56B `UInt64Array`
  per element, zero-dependency runtime rule D4/D13) and the single-primitive `@[extern]` `mulHi`
  surface with exact Lean reference body.
- **Proof strategy & primality** (`docs/decisions.md` D41, `docs/open-questions.md`,
  `docs/prior-art.md`): Verify `Q4` is resolved in favor of direct `ZMod p` proofs and
  self-contained kernel-checked primality certificates (referencing `b-mehta/PrimeCert` in prior
  art), and `docs/TODO.md` / `docs/log.md` are updated accordingly.

## [RG-64] Confirm implementation choices I1–I18 as decisions D22–D39 (close TODO B1) (2026-11-22)

- **Promoted decisions & cleared unreviewed choices** (`docs/decisions.md`, `docs/open-questions.md`):
  Verify `I1`–`I18` are accurately promoted to `D22`–`D39` (including `D31` superseding `I10` for
  Lean's `module` system and `D36` preserving the `E5` requirement to replace raw `pubInput`
  indices before the Lurk VM step circuit) and that `docs/open-questions.md` now lists no pending
  unreviewed choices.
- **TODO, status, and log updates** (`docs/TODO.md`, `docs/README.md`, `docs/log.md`): Verify `B1`
  is removed from `docs/TODO.md`, `E5` / `docs/README.md` reference `D36`, and `docs/log.md`
  records the review completion.

## [RG-63] Close out audit documentation, README, PoC results, TODO, log, and gadget guide (2026-11-22)

- **Audit & roadmap closeout** (`docs/audit-2026-11-22.md`, `docs/TODO.md`, `docs/log.md`): Verify
  `AUD-1` through `AUD-16` are marked **Done** with exact `RG-38`–`RG-62` commit citations,
  `AUD-17` remains deferred to the R4 optimization workflow (`TODO.md` C4), `E1` reflects Neptune
  Grain-LFSR Pasta Poseidon parameters/KATs/bijectivity done with concrete `Valid` proof tracked
  under `C5`, and `docs/log.md` summarizes the audit remediation session (`RG-38`–`RG-63`).
- **Status, PoC gaps & developer guide** (`docs/README.md`, `docs/poc-results.md`,
  `docs/gadget-guide.md`): Verify `docs/README.md` matches the `738/738` `lake test` count, exact
  constraint counts (`10,383c`/`10,397c` single-field NIFS; `21,450c`/`22,652c` cycle NIFS), and
  current module layout; verify `docs/poc-results.md` updates Gap 1 to reflect full `GadgetCausal`
  + `Verified` coverage across all verified gadgets and end-to-end `Fp p` `R1CS.isSat` NIFS
  theorems; and verify `docs/gadget-guide.md` documents `PrimeField.modulus`/`guard`/`Op.fail`,
  `AssertSpec`, `Verified`, `DomainTag`/SAFE `Transcript`, safe default naming (`uncons`, `*Checked`,
  `*Unchecked`, `*Toy`), and the collection-combinator usability patterns (`size_for*_of_zero`,
  `foldVec` zipping + prefix bridge + `P := fun _ _ => True`, `opsCausal_forVec`).

## [RG-62] Add NovaFold causality, Verified bundles, and end-to-end Fp p NIFS theorems (AUD-8 Wave 4C) (2026-11-22)

- **NovaFold causality & `Verified` bundles** (`proofs/LurkProofs/Causality/NovaFold.lean`, wired
  into `proofs/LurkProofs/Causality.lean` and `proofs/LurkProofs.lean`): Verify `GadgetCausal`
  (`_causal`) and `Verified` (`_verified`) parity across all 16 verified NovaFold gadgets:
  single-field (`novaFoldWith`, `novaFoldGadget`, `novaFoldStrictWith`, `novaFoldStrictGadget`,
  `novaNIFSChallengeGadgetWith`, `novaNIFSVerifyGadgetWith`, `novaNIFSVerifyCompact`,
  `novaNIFSVerifyCheckedWith`, `novaNIFSVerifyCheckedCompact`) and cycle-aware (`cycleFoldXWith`,
  `cycleNovaFoldWith`, `cycleNovaNIFSChallengeGadgetWith`, `cycleNovaNIFSVerifyGadgetWith`,
  `cycleNovaNIFSVerifyCompact`, `cycleNovaNIFSVerifyCheckedWith`,
  `cycleNovaNIFSVerifyCheckedCompact`), using private `mapList_causal_limbs` /
  `limbsVecFlat_auxBelow` helpers and `opsCausal_forVec`.
- **End-to-end `Fp p` `R1CS.isSat` NIFS theorems** (`proofs/LurkProofs/Causality/NovaFold.lean`,
  `novaNIFSVerifyCheckedCompact_fp_endToEnd_sound` / `_complete`,
  `cycleNovaNIFSVerifyCheckedCompact_fp_endToEnd_sound` / `_complete`): Verify assumptions,
  postconditions, and that completeness uses `AllWires.all (Lin.auxBelow 0) inp` (so `pre` and
  `advice` are stated on `Env.ofArrays pub #[]` without referencing `c.witgen`) and lifts cleanly
  via `Verified.compile_sound_isSat` / `Verified.compile_complete_isSat` (`#print axioms` =
  `[propext, Classical.choice, Quot.sound]`).

## [RG-61] Add NonNative causality and Verified bundles (AUD-8 Wave 4B) (2026-11-22)

- **Non-native causality & `Verified` bundles** (`proofs/LurkProofs/Causality/NonNative.lean`,
  wired into `proofs/LurkProofs/Causality.lean` and `proofs/LurkProofs.lean`): Verify
  `GadgetCausal` (`_causal`) and `Verified` / `AssertSpec.Verified` (`_verified`) parity across
  all 20 non-native gadgets (15 families: `assertRangeBits`, `assertLimbsRange`, `assertLimbsEq`,
  `assertLimbsLessThanConst`, `assertLimbsCanonical`, `limbsOfBits`, `limbsToFieldGadget`,
  `fieldToLimbs`, `limbsAdd`, `limbsMul` + `schoolbookColGadget_causal`, `limbsReduceWith` /
  `limbsReduce`, `limbsAddModWith` / `limbsAddMod`, `limbsMulModLazyWith` / `limbsMulModLazy`,
  `limbsMulModWith` / `limbsMulMod`, `limbsMulAddModWith` / `limbsMulAddMod`).
- **Witness-generator causality & `[PrimeField F]` compaction** (`evalShape_limbs_eq_of_agreeBelow`,
  `genCausal_of_limbs`, `genCausal_of_limbs₂`, private `[PrimeField F]` `lin_auxBelow_compact`):
  Verify `toNat` witness generators (`limbsAddAux`, `limbsMulCarryAux`, `limbsReduceWith`,
  `limbsAddModWith`, `limbsMulModLazyWith`, `limbsMulModWith`) only read input or previously
  allocated wires `< cur`, and `lin_auxBelow_compact` keeps `limbsOfBits_causal` /
  `fieldToLimbs_causal` generic over `[PrimeField F]`.

## [RG-60] Add Merkle causality and Verified bundles, and specialize Transcript wrappers (AUD-8 Wave 4B) (2026-11-22)

- **Merkle causality & `Verified` bundles** (`proofs/LurkProofs/Causality/Merkle.lean`, wired into
  `proofs/LurkProofs/Causality.lean` and `proofs/LurkProofs.lean`): Verify `GadgetCausal` (via
  `opsCausal_foldVec`) and `Verified` / `AssertSpec.Verified` coverage for `merkleStepWith`
  (`_causal`), `merkleRootWith`, `assertMerkleVerifyWith`, `assertMerkleVerifyCheckedWith`
  (preserving unconditional `pre := True` soundness), and all 6 materialized and `Lin.compact`
  Poseidon Merkle specializations.
- **Poseidon-backed Transcript wrapper specialization** (`proofs/LurkProofs/Causality/Transcript.lean`):
  Verify the 7 Poseidon-backed Transcript `*_causal` and 7 `*_verified` wrappers now import
  `LurkProofs.Causality.Poseidon` and instantiate `poseidonPermGadget_causal` directly (removing
  their temporary `hperm` parameter).

## [RG-59] Add Poseidon causality and Verified bundles (AUD-8 Wave 4B) (2026-11-22)

- **Poseidon causality & `Verified` bundles** (`proofs/LurkProofs/Causality/Poseidon.lean`, wired
  into `proofs/LurkProofs/Causality.lean` and `proofs/LurkProofs.lean`, removing the superseded
  `PoseidonCausality` duplicate section from `Causality.lean`): Verify `GadgetCausal` (over
  `[PrimeField F]`, using a private `[PrimeField F]` proof of `compact_auxBelow` for
  `compactState`) and `Verified` coverage across all materialized and `Lin.compact` Poseidon
  gadgets (`sboxGadget`, `materializeTailAux` / `materializeTail`, `fullRoundGadget`,
  `partialRoundGadget` / `partialRoundCompactGadget`, `poseidonPerm*`, `poseidonHash2*`,
  `poseidonHash4*`, `poseidonSpongeAbsorb` / `poseidonSponge`, `poseidonHashPtrs*`,
  `consPoseidon*`, `unconsPoseidon*` / `*Unchecked`); verify new `materializeTailAuxSpec`,
  `poseidonSpongeAbsorbSpec`, and `poseidonSpongeSpec` definitions and `Implements` wrappers, and
  that `EndToEndFp` in `Causality.lean` builds via `LurkProofs.Causality.Poseidon`.

## [RG-58] Add Transcript causality and Verified proofs (AUD-8 Wave 4B) (2026-11-22)

- **Transcript causality & `Verified` bundles** (`proofs/LurkProofs/Causality/Transcript.lean`,
  wired into `proofs/LurkProofs/Causality.lean` and `proofs/LurkProofs.lean`): Verify
  `GadgetCausal` and `Verified` coverage for `initPatternGadget` (plus `@[simp]
  initPatternLin_auxBelow` and `addLaneLin_auxBelow`), all 7 `*With` sponge gadgets
  (`absorbFieldGadgetWith`, `absorbFieldsGadgetWith`, `absorbPointGadgetWith`,
  `absorbPtrGadgetWith`, `absorbLimbsGadgetWith`, `squeezeFieldGadgetWith`,
  `squeezeFieldsGadgetWith`), and the 7 Poseidon-backed wrappers (`absorbFieldGadget`,
  `absorbFieldsGadget`, `absorbPointGadget`, `absorbPtrGadget`, `absorbLimbsGadget`,
  `squeezeFieldGadget`, `squeezeFieldsGadget`), which temporarily take
  `(hperm : GadgetCausal ... (fun s => poseidonPermGadget params s materializePeriod))` until
  `Causality/Poseidon.lean` lands.

## [RG-57] Add Curve causality and Verified proofs (AUD-8 Wave 4B) (2026-11-22)

- **Curve causality & `Verified` bundles** (`proofs/LurkProofs/Causality/Curve.lean`, wired into
  `proofs/LurkProofs/Causality.lean` and `proofs/LurkProofs.lean`): Verify `GadgetCausal` and
  `Verified` / `AssertSpec.Verified` coverage across all curve gadgets (`assertOnCurve`,
  `selectPoint` / `selectPointIn`, `pointDoubleWith` / `pointDoubleGadget`, `pointAddWith` /
  `pointAddGadget`, and `scalarMulBitsWith` / `scalarMulBitsGadget`), matching every `Implements`
  theorem in `proofs/LurkProofs/Gadgets/Curve.lean` (plus `curvePoint_auxBelow_mono`).

## [RG-56] Add `Verified` bundles, all `AllWires` instances, and split core causality modules (AUD-8 Wave 4A) (2026-11-22)

- **Bundled `Verified` / `AssertSpec.Verified` specifications & R1CS lifting**
  (`proofs/LurkProofs/Witness.lean`, `Verified`, `Spec.Verified`, `AssertSpec.Verified`,
  `AssertSpec.Verified.toSpec`; `proofs/LurkProofs/Compiler.lean`, `Verified.compile_sound_isSat`,
  `Verified.compile_complete_isSat`, `AssertSpec.Verified.compile_sound_isSat`,
  `AssertSpec.Verified.compile_complete_isSat`):
  Verify `Verified` bundles `Implements main S` and `GadgetCausal main` (and `AssertSpec.Verified`
  bundles `A.Implements main` and `GadgetCausal (Out := UnitShape) main`), and verify
  `Verified.compile_complete_isSat` / `AssertSpec.Verified.compile_complete_isSat` replace the raw
  `OpsCausal 0 ((main x).ops 0)` hypothesis with `AllWires.all (Lin.auxBelow 0) x` (ensuring
  initial top-level inputs contain no forward auxiliary references).
- **`AllWires` shape instances & causality helpers** (`proofs/LurkProofs/Causality/Helpers.lean`):
  Verify `AllWires` instances and `@[simp]` lemmas match every custom `Shape` in `Lurk/Gadgets/`
  (`Ptr`, `CurvePoint`, `ScalarMulInput`, `TranscriptState`, `Limbs`, `LimbsAddOut`,
  `LimbsMulModOut`, `MerkleInput`, `MerkleVerifyInput`, `RelaxedR1CSInstance`, `R1CSInstance`,
  `NovaFoldInput`, `NovaNIFSInput`, `CycleRelaxedR1CSInstance`, `CycleR1CSInstance`,
  `CycleNovaFoldInput`, `CycleNovaNIFSInput`), and verify `opsCausal_bind_guard` /
  `output_bind_guard` / `size_bind_guard` and `causal_*` combinators moved cleanly from
  `Causality.lean`.
- **Core causality split & missing core gadgets** (`proofs/LurkProofs/Gadgets/Basic.lean`,
  `materializeIfLarge_implements`; `proofs/LurkProofs/Causality/{Basic,Bool,Bits,Mux,Cons}.lean`;
  `proofs/LurkProofs/Causality.lean`; `proofs/LurkProofs.lean`):
  Verify `GadgetCausal` and `Verified` / `AssertSpec.Verified` coverage across all core gadgets in
  `Basic` (adding `materializeIfLarge` and `isEqual_verified`), `Bool` (adding `assertNotEqual`,
  `divUnchecked`, `divChecked`), `Bits` (including canonical/modulus variants), `Mux` (new module
  covering `select2`, `mux2`, `mux2Const`, `assertSumOne`, `assertListBool`, `assertOneHotStrict`,
  `caseSelect`, `caseSelectVec`, `caseSelectOneHot`, `caseSelectOneHotVec`), and `Cons`; verify
  `Causality.lean` temporarily retains `PoseidonCausality` and `EndToEndFp` until Wave 4B.

## [RG-55] Rename misleading gadgets and standardize spec conventions (AUD-15) (2026-11-22)

- **Misleading gadget renames & checked `lessThanChecked`** (`Lurk/Gadgets/Bool.lean`,
  `divUnchecked`; `Lurk/Gadgets/Bits.lean`, `lessThanUnchecked` / `lessThanChecked`;
  `Lurk/Gadgets/Mux.lean`, `assertSumOne`):
  Verify `divUnchecked` (formerly `safeDiv`) retains `divChecked` as the zero-checking wrapper;
  verify `assertSumOne` (formerly `assertOneHot`) only checks `conds.sum = 1` while
  `assertOneHotStrict` remains the full one-hot check; verify `lessThanChecked k x y` enforces
  `toNat x < 2 ^ k` and `toNat y < 2 ^ k` via `toBits k x` and `toBits k y` before delegating to
  `lessThanUnchecked k x y` (`3 * k + 4` constraints, `3 * k + 1` allocations).
- **`lessThanCheckedSpec` & causality** (`proofs/LurkProofs/Gadgets/Bits.lean`,
  `lessThanUncheckedSpec`, `lessThanCheckedSpec`, `lessThanChecked_sound`,
  `lessThanChecked_implements`; `proofs/LurkProofs/Causality.lean`, `lessThanUnchecked_causal`,
  `lessThanChecked_causal`):
  Verify `lessThanChecked_sound` holds unconditionally for all `k` with no caller range
  precondition (`pre _ := True`, putting `toNat x < 2 ^ k ∧ toNat y < 2 ^ k` into `advice` for
  completeness and proving both bounds in `post`).
- **Selector convention & `IsBool` standardization across specs**
  (`proofs/LurkProofs/Gadgets/Cons.lean`, `selectPtrSpec`; `proofs/LurkProofs/Gadgets/Curve.lean`,
  `selectPointSpec`, `pointDoubleSpec`, `pointAddSpec`, `scalarMulBitsSpec`;
  `proofs/LurkProofs/Gadgets/NonNative.lean`, `limbsAddSpec`;
  `proofs/LurkProofs/Gadgets/NovaFold.lean`, `novaFoldPointsValid`, `novaFoldChallengeValid`,
  `novaNIFSPointsValid`, `cycleNovaFoldPointsValid`, `cycleNovaFoldChallengeValid`,
  `cycleNovaNIFSPointsValid`; `Tests/CircuitPolish.lean`, `selectSpecEx`):
  Verify all selector specifications now consistently use `if c = 1 then a else b` (matching
  `selectSpec` in `proofs/LurkProofs/Gadgets/Basic.lean`) and all spec booleanity assumptions
  use `IsBool` instead of raw `_ = 0 ∨ _ = 1`.
- **Tests** (`Tests/GadgetsBits.lean`):
  Check out-of-range witness rejection tests on `lessThanChecked 8` (`(10, 256)`, `(257, 1)`,
  `(256, 300)`) and updated shape/unit tests for `divUnchecked`, `lessThanUnchecked`, and
  `assertSumOne`.

## [RG-54] Deduplicate helpers/specs, port loops to collection combinators, and finish Wave 1 cleanup (AUD-13, AUD-5, AUD-9, AUD-3) (2026-11-22)

- **Canonical bit/boolean/materialization primitives** (`Lurk/Gadgets/Bits.lean`, `fromBitsLin`,
  `bitsPrefixNat`/`bitsToNat`, `assertVecBool`; `Lurk/Gadgets/Mux.lean`, `assertListBool`;
  `Lurk/Gadgets/NonNative.lean`, `assertRangeBits`; `Lurk/Circuit/Basic.lean`, `materialize`):
  Verify `fromBitsLin` and `bitsToNat` replace `rangeBitsSumAux`, `bitsRecompose*`, and `bitsValue*`
  across `NonNative.lean` and `NovaFold.lean`; verify `assertVecBool` (wrapped in
  `scope "assertVecBool"`) and `assertListBool` (wrapped in `scope "assertListBool"`) replace
  `assertBitsBoolPrefix`, `rangeBitsBoolAux`, and `assertBitsBool*` (`Tests/Main.lean` now expects
  `"circuit/toBits#0 (bits recompose)"` after the `assertVecBool` subscope); verify
  `assertRangeBits` delegates to `toBits w x` (preserving its `2 ^ w ≤ modulus` guard and witness
  shape); and verify `materialize` replaces `materializeWire` everywhere in `Poseidon.lean`.
- **Unified specs & collection-combinator ports** (`proofs/LurkProofs/Gadgets/Basic.lean`,
  `materializeSpec`, `materialize_implements`; `proofs/LurkProofs/Gadgets/Bits.lean`,
  `assertVecBoolSpec`, `assertVecBool_implements`; `proofs/LurkProofs/Gadgets/Mux.lean`,
  `assertListBoolSpec`, `assertListBool_implements`; `proofs/LurkProofs/Gadgets/Poseidon.lean`,
  `permSpec`, `poseidonPermSpec`, `hash2Spec`, `poseidonHash2Spec`;
  `proofs/LurkProofs/Gadgets/Transcript.lean`, `Transcript.permSpec`;
  `proofs/LurkProofs/Gadgets/Merkle.lean`, `merkleRootWith_implements`;
  `proofs/LurkProofs/Gadgets/NonNative.lean`, `assertRangeBits_*`, `assertLimbsRange_*`,
  `assertLimbsEq_*`; `proofs/LurkProofs/Causality.lean`, `assertVecBool_causal`,
  `materialize_causal`): Verify `permSpec` and `hash2Spec` each have a single `Spec` definition
  reused via `abbrev`s, and verify five loops (`assertVecBool`, `assertListBool`,
  `assertLimbsRange`, `assertLimbsEq` via `Circuit.forVec`/`forList`, and `merkleRootWith` via
  `Circuit.foldVec`) compose through `Lurk.Circuit.Semantics` (`constraintsHold_forVec_*`,
  `constraintsHold_forList_*`, `foldVec_sound`/`foldVec_complete`, `size_forList_of_zero`/
  `size_forVec_of_zero`) without manual recursive `*Aux` helpers.
- **AUD-5 / AUD-9 / AUD-3 naming & alias removal** (`Lurk/Gadgets/Poseidon.lean`,
  `Lurk/Gadgets/Cons.lean`, `Lurk/Gadgets/Transcript.lean`, `proofs/LurkProofs/Gadgets/Poseidon.lean`,
  `proofs/LurkProofs/Gadgets/Cons.lean`, `Tests/`): Verify `unconsPoseidon` and
  `unconsPoseidonCompact` are now the tag-checked (`p.tag = consTag`, D19) defaults while
  `unconsPoseidonUnchecked` / `unconsPoseidonCompactUnchecked` carry `Unchecked`; verify no
  `Lurk/Gadgets/` definition lacking `Toy` or `Unchecked` skips the tag check or uses `toyHash`;
  and verify removal of Wave 1 aliases (`unconsWith`, `unconsCheckedWith`,
  `unconsWith_implements`, `unconsCheckedWith_*`, `mkBenchParams`, raw unpatterned `Transcript.init`/
  `initLin`/`eval_initLin`), with `Tests/GadgetsPoseidon.lean` test 8 ported to `initPattern`.

## [RG-53] Add cycle-aware Nova folding verifier with non-native public inputs mod m (AUD-1 / D17) (2026-11-22)

- **Cycle shapes, native semantics, and runtime gadgets** (`Lurk/Gadgets/NovaFold.lean`,
  `CycleRelaxedR1CSInstance`, `CycleR1CSInstance`, `CycleNovaFoldInput`, `CycleNovaNIFSInput`,
  `cycleNovaFold`, `cycleNovaFoldNoWrap`, `cycleNovaNIFSChallengeWith`/`GadgetWith`,
  `cycleFoldXWith`, `cycleNovaFoldWith`, `cycleNovaNIFSVerifyGadgetWith`/
  `cycleNovaNIFSVerifyCheckedWith`/`cycleNovaNIFSVerifyCompact`/`cycleNovaNIFSVerifyCheckedCompact`;
  `D17`, `I18`): Verify that single-field `novaFold`/`novaNIFSVerify*` are explicitly documented
  as the abstract Nova §4 single-field verifier while `cycleNova*` fold `arity` non-native
  `Limbs k` public inputs modulo `mLimbs` (`x'[j] = (x₁[j] + r · x₂[j]) % m` over `Nat`),
  absorb `14 + 2 * arity * k` elements via SAFE `DomainTag.novaCycleNIFSIOPattern` +
  `DomainTag.novaCycleNIFSDomainSep` (`ppDigest` first, then `running`, `fresh`, `commT`), and
  enforce compile-time guards `challBits ≤ k * w`, `2 ^ challBits ≤ limbsToNat w mLimbs`,
  `2 ^ w ≤ PrimeField.modulus F`, and `limbsBoundedBool w mLimbs`.
- **Prover-input checking & `assertLimbsCanonical`** (`Lurk/Gadgets/NonNative.lean`,
  `assertLimbsCanonical`, `limbsOfBitsLin`; `proofs/LurkProofs/Gadgets/NonNative.lean`,
  `assertLimbsCanonicalSpec`, `assertLimbsCanonical_implements`;
  `proofs/LurkProofs/Gadgets/Transcript.lean`, `absorbFieldsGadgetWith_soundSpec`/
  `completeSpec`): Verify `assertLimbsCanonical`
  chains `assertLimbsRange w` and `assertLimbsLessThanConst w mLimbs` (also used in
  `cycleNovaNIFSVerifyCheckedWith` on every `fresh.x[j]` alongside `assertOnCurve` on `fresh.commW`
  and `commT`), and that `limbsOfBitsLin` applies zero-constraint `Lin.compact` to eliminate
  zero-padding `Lin` tree blow-up inside `limbsMul` (verified via `Lin.eval_compact`).
- **Top-level cycle specs and no-wrap boundary** (`proofs/LurkProofs/Gadgets/NovaFold.lean`,
  `cycleFoldXSpec`, `cycleNovaFoldSpec`, `cycleNovaNIFSChallengeSpec`, `cycleNovaNIFSVerifySpec`,
  `cycleNovaNIFSVerifyCheckedSpec`, and their `*_implements` + `cycleNovaNIFSVerifyWith_u_noWrap`):
  Verify `cycleNovaNIFSVerifyCheckedSpec.Sound` assumes `pre` ONLY for `running` (`onCurve b` on
  `running.commW`/`running.commE` and `limbsBounded w` on `running.x[j]`), assumes NOTHING about
  prover-supplied `fresh.commW`, `commT`, or `fresh.x`, proves canonical output bounds
  (`limbsBounded w out.x[j] ∧ limbsToNat w out.x[j] < m`), and states the explicit caller-owned
  no-wrap condition (`toNat running.u + 2 ^ challBits < min(modulus F, m)`) for `u' = u₁ + r`
  (no in-circuit `u'` range check, `I18`). All cycle theorems depend only on `[propext,
  Classical.choice, Quot.sound]`.
- **Tests & metrics** (`Tests/GadgetsNova.lean`): Verify `runCycleNovaTests` (`arity = 2, k = 4,
  w = 64, cw = 66, 255/128`) over both `Pasta.PallasScalar` (`m = Pasta.p`, `neptunePallasT3`) and
  `Pasta.VestaScalar` (`m = Pasta.q`, `neptuneVestaT3`): `cycleNovaNIFSVerifyCompact` = 21,450c /
  21,321a (`blowupWarnings = 0`) and `cycleNovaNIFSVerifyCheckedCompact` = 22,652c / 22,499a
  (`blowupWarnings = 0`); rejects off-curve/non-canonical points, unreduced/out-of-range
  `fresh.x`, forged outputs, and invalid compile-time parameters (724/724 `lake test` checks pass).

## [RG-52] Bind the NIFS transcript to `ppDigest`, add a checked NIFS verifier and `Transcript.absorbLimbs` (AUD-3, AUD-6, AUD-10, AUD-12) (2026-11-22)

- **NIFS challenge binding** (`Lurk/Gadgets/NovaFold.lean`, `NovaNIFSInput.ppDigest`,
  `novaNIFSChallengeWith`/`novaNIFSChallengeGadgetWith`, `Lurk/Gadgets/DomainTag.lean`,
  `novaNIFSIOPattern`): Verify the transcript is now a SAFE `Transcript.initPattern` over
  `DomainTag.novaNIFSIOPattern = [.absorb 16, .squeeze 1]` with `DomainTag.novaNIFSDomainSep`,
  that the 16 absorbed elements are `ppDigest` (first), `running` (`commW`, `commE`, `u`, `x`),
  `fresh` (`commW`, `x`) and `commT` (the old pattern said 12 although 15 elements were absorbed),
  and that the free `domainTag : F` parameter is gone from every `novaNIFS*` gadget, native function
  and theorem. `ppDigest` is just a field element supplied by the caller (see `I16`): nothing
  constrains it to be a digest of the R1CS shape.
- **Checked verifier and caller obligations** (`novaNIFSVerifyCheckedWith`,
  `novaNIFSVerifyCheckedCompact`; `proofs/LurkProofs/Gadgets/NovaFold.lean`,
  `novaNIFSVerifyCheckedSpec`, `novaNIFSVerifyCheckedWith_implements`,
  `novaNIFSVerifyCheckedCompact_implements`): Verify `Sound` assumes `onCurve b` ONLY for
  `running.commW`/`running.commE` (`pre`), nothing about `fresh.commW`/`commT`; those two are in
  completeness-only `advice` and in `post` (together with `out = novaNIFSVerifyWith …` and
  `onCurve b out.commW ∧ onCurve b out.commE`). Verify the docstrings of `novaNIFSVerifyGadgetWith`,
  `novaNIFSVerifyCompact` and `novaNIFSVerifyCheckedWith` list exactly which `assertOnCurve b`
  obligations the caller owes. `assertOnCurve'` is a parameter (D12), not a hard-wired call.
- **`Transcript.absorbLimbs`** (`Lurk/Gadgets/Transcript.lean`, `absorbLimbsWith`/
  `absorbLimbsGadgetWith`/`absorbLimbs`/`absorbLimbsGadget`; `absorbLimbsSpec`,
  `absorbLimbsGadgetWith_implements`): absorbs the `k` limbs of a `Limbs k` in order
  (`x.limbs.toList`); `Lurk.Gadgets.Transcript` now imports `Lurk.Gadgets.NonNative` (finishes
  AUD-10).
- **`assertBitsBoolSpec`** (`proofs/LurkProofs/Gadgets/NovaFold.lean`, `assertBitsBool_implements`):
  `AssertSpec` with no `pre` and `prop bits := ∀ i < k, bits[i] = 0 ∨ bits[i] = 1` (AUD-12, NovaFold
  part; `assertTag`/`assertPtrEq` in `Cons` remain).
- **Tests** (`Tests/GadgetsNova.lean`): NIFS tests now use the Neptune Pasta parameters
  (`neptuneVestaT3`/`neptunePallasT3`, `RP = 55`) instead of `mkBenchParams`; verify
  `ppDigest`-sensitivity, that `novaNIFSVerifyCheckedCompact` costs exactly 14 more constraints, and
  that it rejects off-curve and non-canonical-infinity (`(1, 0, 1)`, `(0, 5, 1)`) `fresh.commW` and
  `commT` which the unchecked verifier accepts. The compact-vs-materialized Poseidon saving is
  `8 * 2 * 55 = 880` constraints (the previous `896` was for the old 15-element transcript).

## [RG-51] Add missing non-native arithmetic gadgets and proofs (AUD-10) (2026-11-22)

- **New specs** (`proofs/LurkProofs/Gadgets/NonNative.lean`, `limbsOfBitsSpec`, `limbsToFieldSpec`,
  `fieldToLimbsSpec`, `limbsReduceSpec`, `limbsAddModSpec`, `limbsMulAddModSpec`, and their
  `*_implements` theorems): Verify the functional postconditions over `Nat`
  (`limbsReduce` = `% m`; `limbsAddMod` = `(a + b) % m`; `limbsMulAddMod` = `(x₁ + r · x₂) % m`).
  In `limbsAddModSpec` and `limbsMulAddModSpec` the size conditions
  (`val a + val b < 2 * val m`, and the analogous `(val r * val x₂) / m < (2^w)^k ∧
  val x₁ + (val r * val x₂) % m < 2 * m`) are completeness-only `advice` and are **not** assumed by
  `Sound`: the canonical `r < m` check and the boolean carry bit make the constraints unsatisfiable
  for out-of-range inputs rather than permitting a wrong result (helpers
  `limbsAddModSpec_advice_of_lt`, `limbsMulAddMod_advice_of_lt`). `fieldToLimbs` requires
  `fullBits ≤ k * w`, `2 ^ w ≤ modulus` and `modulus ≤ 2 ^ fullBits`.
- **New gadgets & guards** (`Lurk/Gadgets/NonNative.lean`, `limbsOfBits`, `limbsToField`,
  `fieldToLimbs`, `limbsReduceWith`/`limbsReduce`, `limbsAddModWith`/`limbsAddMod`,
  `limbsMulAddModWith`/`limbsMulAddMod`): Verify `limbsOfBits` / `limbsToField` are
  0-constraint, `fieldToLimbs` uses `toBitsCanonical fullBits` zero-padded into `limbsOfBits`, and
  runtime `guard`s match the proof hypotheses.
- **Tests** (`Tests/GadgetsNonNative.lean`): Verify `limbsMulAddMod` (`k = 4`, `w = 64`,
  `cw = 66`: 4701c/4641a, 0 blowup warnings, linear `linNodes`) is checked against `Nat` reference
  arithmetic over both `Pasta.PallasScalar` (`m = Pasta.p`) and `Pasta.VestaScalar`
  (`m = Pasta.q`), including the carry-out and end-to-end `fieldToLimbs → limbsReduce →
  limbsMulAddMod` cases. This is the arithmetic core the cycle-aware Nova fold (`D17`, AUD-1) needs;
  `Transcript.absorbLimbs` and the fold itself are not yet built.

## [RG-50] Enforce canonical remainder check in limbsMulMod (AUD-2) (2026-11-22)

- **Canonical-remainder spec** (`proofs/LurkProofs/Gadgets/NonNative.lean`,
  `assertLimbsLessThanConstSpec`, `assertLimbsLessThanConst_implements`, `limbsMulModSpec`,
  `limbsMulMod_implements`, `limbsMulModLazySpec`, `limbsMulModLazy_implements`): Verify
  `limbsMulModSpec`'s postcondition is now functional
  (`limbsBounded w out.quot ∧ limbsBounded w out.rem ∧ limbsToNat w out.rem = (a * b) % m ∧
  limbsToNat w out.quot = (a * b) / m`), the quotient-fits condition is completeness-only advice,
  `assertLimbsLessThanConstSpec` has `pre := limbsBounded w x` and
  `prop x := limbsToNat w x < limbsToNat w mLimbs` (non-vacuous `Sound`), and the previous
  Euclidean-only relation is preserved under the explicit name `limbsMulModLazy*`.
- **Gadgets & guards** (`Lurk/Gadgets/NonNative.lean`, `limbsBoundedBool`,
  `assertLimbsLessThanConst`, `limbsMulModWith`, `limbsMulMod`, `limbsMulModLazyWith`,
  `limbsMulModLazy`): Verify the MSB-to-LSB comparison (via `toBits`, `lessThanConst`, `isEqual`)
  and that its runtime guards (`limbsBoundedBool w mLimbs`, `2 ^ w ≤ PrimeField.modulus F`) reject a
  zero or out-of-range modulus at compile time. `Lurk.Gadgets.NonNative` now imports
  `Lurk.Gadgets.Bits` (new internal dependency edge, not a layering concern).
- **Cost** : canonical `limbsMulMod` (`k = 4`, `w = 64`, `cw = 66`) grows from 3227c/3192a to
  3561c/3522a (+334c) for the new `< m` check; `Tests/GadgetsNova.lean` still passes unchanged
  (`linNodes = 28089 < 3 * 14167`, 0 blowup warnings).
- **Tests** (`Tests/GadgetsNonNative.lean`, wired into `Tests/Main.lean` so `lake test` runs it;
  `run : IO Nat` returns the failed-check count like the other `Tests.*.run`, with `Tests/Main`
  printing the single final summary):
  Verify the AUD-2 forged-witness regression (`w = 4`, `cw = 6`, `k = 2`, `m = 7`, `a = 5`, `b = 6`
  over `Pasta.PallasScalar`: forged `(q, r) = (3, 9)` satisfies `limbsMulModLazy` and is rejected by
  `limbsMulMod`).

## [RG-49] Prove PoseidonParams.Valid and poseidonPerm bijectivity (AUD-9) (2026-11-22)

- **Parameter validity predicates** (`proofs/LurkProofs/Gadgets/Poseidon.lean`,
  `PoseidonParams.Valid`, `PoseidonParams.SecureRounds`; `D21`): Verify `Valid` is exactly
  `0 < halfFullRounds ∧ Nat.Coprime sboxExp.exponent (FieldModel.modulus F - 1) ∧
  Function.Bijective (mdsMul mds)` and that `SecureRounds` (`4 ≤ halfFullRounds ∧
  55 ≤ partialRounds`) is a separate predicate that `Valid` does **not** require, so `Valid` rules
  out degenerate parameters but does not itself certify 128-bit security.
- **Bijectivity theorems** (`sbox_bijective`, `poseidonPerm_bijective (h : params.Valid)`): Verify
  the statements (`x ↦ x^α` bijective when `α` is coprime to `modulus F - 1`; the full permutation
  is `Function.Bijective`) and that `#print axioms` shows only `[propext, Classical.choice,
  Quot.sound]`. These are statements about the abstract `poseidonPerm` over any `FieldModel F`;
  they do not by themselves show that `neptunePallasT3`/`T5`/`neptuneVestaT3`/`T5` are `Valid`
  (the MDS bijectivity for the concrete Cauchy matrix is not yet discharged; tracked as
  `docs/TODO.md` C5).

## [RG-48] Add Neptune Grain-LFSR Pasta Poseidon parameters and BLS12-381/Pasta KATs (AUD-9) (2026-11-22)

- **Neptune Grain LFSR & Cauchy MDS** (`Lurk/Gadgets/Poseidon.lean`, `grainGenerateConstants`,
  `mkNeptuneMDS`, `mkNeptuneParams`, `neptunePallasT3`/`T5`, `neptuneVestaT3`/`T5`; `D21`): Verify
  `grainGenerateConstants` (non-exposed `public section` to avoid `whnf` blow-ups; 80-bit seed with
  `FIELD = 1`, `SBOX = 1`, `fieldSize`, `t`, `r_f`, `r_p`; 160 discarded bits; self-shrinking
  pairs; `fieldSize % 8` MSB-first packing; rejection of candidates `≥ PrimeField.modulus F`),
  `mkNeptuneMDS` (`M[i][j] = (i + j + t)⁻¹`), and the named Pasta parameter sets (`t = 3`: `RF = 8`,
  `RP = 55`; `t = 5`: `RF = 8`, `RP = 56`; `pow5`).
- **Layering choice** (`Lurk/Gadgets/Poseidon.lean` imports `Lurk.Field.Reference`): the named
  Pasta parameter sets live in the runtime Poseidon module, so it now pulls the concrete `Pasta`
  field types into its import closure. Worth a human glance: confirm this layering is acceptable
  or move the named instances into a separate module.
- **Known-answer vectors — what is and is not independently validated**
  (`Tests/GadgetsPoseidon.lean`): The BLS12-381 `Fr` vectors (arity-2, arity-4, `ConstantLength(4)`
  arity-4, native + compiled circuits) match upstream `lurk-lab/neptune` bit-for-bit, so Grain
  constants, MDS, round counts and output lane are validated against independent data. The Pasta
  vectors (`neptunePallasT3`/`T5`, `neptuneVestaT3`/`T5`, native + compiled, 0 blowup warnings) are
  **self-generated regression vectors**: Neptune publishes no Pasta vectors, so they pin current
  behavior but are not independent cross-validation.
- **Rename & temporary alias** (`mkBenchParams` → `mkTestBenchParams`): Verify the temporary
  `mkBenchParams` alias is kept only for `NovaFold.lean` and `Tests/GadgetsNova.lean`
  and is removed in a later wave.

## [RG-47] Add DomainTag registry, SAFE Transcript, non-empty sponge, and partial-round phase fix (AUD-3, AUD-16) (2026-11-22)

- **Central domain-tag registry** (`Lurk/Gadgets/DomainTag.lean`, wired into `Lurk.lean`; `D18`):
  Verify Neptune `HashType` tags (`merkleTag`, `merkleArity2 := 3`, `merkleArity4 := 15`,
  `constLenTag`, `customTag`, `encryptionTag`), the SAFE `SpongeOp`/`IOPattern`/
  `HASHER_BASE := 2^128 - 159`/`ioPatternTag` (coalescing, `Absorb n ↦ n + 2^31`, polynomial hash
  mod `2^128`, finalized with `domainSep`) against `neptune/src/sponge/api.rs`, and the named
  `UInt32` protocol separators (`novaNIFSDomainSep`, `novaCycleNIFSDomainSep`,
  `lurkConsDomainSep`, `lurkStepDomainSep`, `poseidonSpongeDomainSep`).
- **Hash / sponge / transcript domain separation** (`Lurk/Gadgets/Poseidon.lean`,
  `Lurk/Gadgets/Transcript.lean`, `proofs/LurkProofs/Gadgets/{Poseidon,Transcript}.lean`,
  `proofs/LurkProofs/Causality.lean` `PoseidonCausality`): Verify `poseidonHash2`/`poseidonHash4`
  use `DomainTag.merkleArity2`/`merkleArity4`, `poseidonSponge` (native, gadget, proof) always
  permutes at least once even on `blocks = []`, and SAFE `Transcript.initPattern`/`initPatternLin`/
  `initPatternGadget` have `Implements` proofs (`initPatternSpec`, `absorbFieldsSpec`). Old
  `Transcript.init`/`initLin` remain temporarily for `NovaFold.lean` (to be removed in a later wave).
- **Partial-round phase fix (AUD-16)** (`Lurk/Gadgets/Poseidon.lean`, `partialRoundsLoopGadget`):
  Verify `materializePeriod` now indexes the relative partial-round step
  `offset - halfFullRounds` (`0 .. rp - 1`) rather than the absolute `offset`, in the gadget and in
  its Sound/Complete/causal proofs.
- **Tests** (`Tests/GadgetsPoseidon.lean`): Verify phase independence (`rf=3` vs `rf=4`, `mat=4`),
  Neptune `sponge/api.rs` tag vectors, registry distinctness (`Nat`/`PallasScalar`/`VestaScalar`),
  SAFE `[42]` vs `[42, 0]` and `[]`/`[0]`/`[0, 0]` non-collision, and non-zero, non-colliding
  empty `poseidonSponge`.

## [RG-46] Prove CurvePoint homomorphism to Mathlib WeierstrassCurve.Affine.Point (AUD-7) (2026-11-22)

- **Curve embedding & nonsingularity** (`proofs/LurkProofs/Gadgets/CurveGroup.lean`,
  `shortWeierstrass`, `shortWeierstrass_nonsingular`, `toWeierstrassPoint`, `ofWeierstrassPoint`;
  `proofs/LurkProofs.lean`; `D20`): Verify `shortWeierstrass b = ⟨0, 0, 0, 0, b⟩`, every `(x, y)`
  satisfying `y * y = x * x * x + b` is nonsingular under `h3 : 3 < FieldModel.modulus F` and
  `hb : b ≠ 0`, `toWeierstrassPoint` / `ofWeierstrassPoint` form round-trip inverses on canonical
  `onCurve b` points (`ofWeierstrassPoint_toWeierstrassPoint`,
  `toWeierstrassPoint_ofWeierstrassPoint`), and `LurkProofs.Gadgets.CurveGroup` is exported from
  `proofs/LurkProofs.lean`.
- **Group homomorphism & scalar multiplication** (`proofs/LurkProofs/Gadgets/CurveGroup.lean`,
  `toWeierstrassPoint_inf`, `toWeierstrassPoint_neg`, `toWeierstrassPoint_double`,
  `toWeierstrassPoint_add`, `pointAdd_assoc`, `toWeierstrassPoint_scalarMulBits`): Verify
  `pointAdd ↦ +`, `pointAdd_assoc` follows from Mathlib's `AddCommGroup`, and
  `toWeierstrassPoint (scalarMulBits p bits) = bitsToNat bits • toWeierstrassPoint p` holds when
  every entry in `bits` is boolean (`0 ∨ 1`).

## [RG-45] Enforce canonical infinity and AssertSpec for assertOnCurve (AUD-6, AUD-12) (2026-11-22)

- **Canonical infinity & runtime check** (`Lurk/Gadgets/Curve.lean`, `onCurve`, `isOnCurve`,
  `assertOnCurve`): Verify `assertOnCurve` adds `enforce p.isInf p.x 0 "inf x = 0"` and
  `enforce p.isInf p.y 0 "inf y = 0"` (7 constraints, 3 allocations), and `onCurve` / `isOnCurve`
  enforce `(p.isInf = 1 → p.x = 0 ∧ p.y = 0)` alongside boolean `isInf` and the curve equation.
- **`AssertSpec` & algebraic closure** (`proofs/LurkProofs/Gadgets/Curve.lean`, `assertOnCurveSpec`,
  `assertOnCurve_implements`, `isOnCurve_eq_true_iff`, `onCurve_pointNeg`, `onCurve_pointDouble`,
  `onCurve_pointAdd`, `onCurve_scalarMulBits`, `pointAdd_comm`): Verify `assertOnCurveSpec` wraps
  `onCurve b` in `AssertSpec` (non-vacuous `Sound` without `advice`) and `pointAdd_comm` drops its
  redundant canonicality side-hypotheses `hc1, hc2`.
- **Tests** (`Tests/GadgetsNova.lean`, `runCurveFieldTests`): Verify Pallas and Vesta check
  `assertOnCurve` shape `(7c, 3a)`, accept `(0, 0, 1)`, and reject non-canonical infinity
  `(1, 0, 1)` and `(0, 5, 1)` in both `isOnCurve` and `assertOnCurve`.

## [RG-44] Make unqualified uncons safe and hash-parameterized; mark toy/unchecked variants (AUD-5) (2026-11-22)

- **Safe `Cons` defaults & naming** (`Lurk/Gadgets/Cons.lean`, `uncons`, `unconsUnchecked`,
  `carChecked`, `carUnchecked`, `unconsUncheckedToy`, `unconsCheckedToy`, `carUncheckedToy`,
  `cdrUncheckedToy`, `unconsWith`, `unconsCheckedWith`; `D19`): Verify unqualified `uncons`
  requires a `hashPair` gadget and enforces `p.tag = consTag`, unchecked/toy variants carry
  `Unchecked`/`Toy`, docstrings warn that standalone `car`/`cdr` open the cell twice and recommend
  single-opening `uncons`, and temporary Wave 1 aliases (`unconsWith`, `unconsCheckedWith`)
  preserve `Lurk/Gadgets/Poseidon.lean` until Wave 3.
- **Proofs, causality & tests** (`proofs/LurkProofs/Gadgets/Cons.lean`, `uncons_implements`,
  `unconsUnchecked_implements`, `carChecked_implements`, `carUnchecked_implements`,
  `unconsWith_implements`, `unconsCheckedWith_implements`, `unconsCheckedWith_sound_uncond`,
  `*Toy_implements`; `proofs/LurkProofs/Causality.lean`, `ConsCausality`; `Tests/Main.lean`):
  Verify specs/proofs and causality match the renamed gadgets, and verify `Tests/Main.lean` tests
  `demo` via `unconsCheckedToy` plus a wrong-tag rejection test for unqualified `uncons` even when
  the hash preimage matches in the store.

## [RG-43] Add Cons AssertSpecs and make unconsCheckedSpec non-vacuous (AUD-11, AUD-12) (2026-11-22)

- **Non-vacuous `Cons` specifications** (`proofs/LurkProofs/Gadgets/Cons.lean`, `unconsCheckedSpec`,
  `carCheckedSpec`, `unconsCheckedWith_sound_uncond`): Verify `p.tag = consTag` moved from `pre`
  to completeness-only `advice` (so `Implements.sound` enforces the cons tag without an input
  precondition), `unconsCheckedWith_sound_uncond` remains temporarily as a 1-line corollary for
  Wave 1 `Poseidon.lean` compatibility, and unused `carCheckedWith_sound_uncond` /
  `unconsChecked_sound_uncond` were removed.
- **Assertion specs** (`proofs/LurkProofs/Gadgets/Cons.lean`, `assertTagSpec`,
  `assertTag_implements`, `assertPtrEqSpec`, `assertPtrEq_implements`): Verify `assertTagSpec`
  (`AssertSpec F H Ptr`, `prop p := p.tag = expectedTag`) and `assertPtrEqSpec`
  (`AssertSpec F H (Both Ptr Ptr)`, `prop pq := pq.1 = pq.2`) have non-vacuous `Sound` and
  matching `Complete` proofs.

## [RG-42] Emphasize lean-beam-first workflow and module encapsulation (2026-11-22)

- **Agent build/iteration guidance** (`AGENTS.md`, "Build and test"): Verify `lean-beam` (`lean_update`,
  `lean_goals`, `lean_run_at`, `lean_hover`, `lean_sync`, `lean_save`, `lean_refresh`, plus CLI
  fallback) is documented as the mandatory default inner-loop workflow (including multi-module
  `lean_save` → `lean_refresh` + `lean_sync`), forbidding repeated batch `lake build`s and cold
  `lake env lean --stdin` probes during iteration and reserving `lake build --wfail` / `lake test` /
  `cd proofs && lake build --wfail` for pre-commit verification after `lean_drop_workspace`.
- **Module encapsulation guidance & gadget guide** (`AGENTS.md`, `docs/gadget-guide.md` §1 and §6):
  Verify §1 records Lean `module` encapsulation (`public section` without `@[expose]` + minimal
  `public theorem` equational API) to prevent downstream `whnf` blow-ups, and §6 aligns fast-iteration
  and `cd proofs && lake build --wfail` pre-commit checks with `AGENTS.md`.

## [RG-41] Harden R1CS.isSat variable length check and scope-name validation (AUD-16) (2026-11-22)

- **Compiler & R1CS checks** (`Lurk/Circuit/Compile.lean`, `R1CS.isSat`, `compileStep`,
  `compileOps`): Verify `R1CS.isSat` enforces `z.size == s.numVars` before checking constraints
  (so short/long witness vectors cannot silently rely on out-of-bounds `0` reads), and `compileStep`
  rejects `.enter name` when `name` contains `[`, `]`, or `/` (preventing sibling disambiguation
  collisions like `"isZero[1]"` and path delimiter ambiguity).
- **Compiler equivalence proof** (`proofs/LurkProofs/Compiler.lean`, `R1CS.isSat_eq_true_iff`,
  `compileOpsLoop_spec`, `compileOps_isSat_iff_constraintsHold`): Verify `R1CS.isSat_eq_true_iff`
  now includes `z.size = s.numVars` in the `↔` characterization and `compileOps_isSat_iff_constraintsHold`
  derives `(R1CS.assemble aux pub).size = c.shape.numVars` from `R1CS.assemble_size`, `haux`, and
  `hpub`.
- **Regression tests & status tracking** (`Tests/CircuitPolish.lean`, `docs/audit-2026-11-22.md`):
  Verify tests cover short/long `z` vectors, mismatched `pub` lengths, short `z` on zero-wire
  constraints, and scope names containing `[`, `]`, and `/`.

## [RG-40] Make Circuit builder O(N) via well-formed Array accumulator (AUD-14) (2026-11-22)

- **Well-formed `Array` builder & module encapsulation** (`Lurk/Circuit/Basic.lean`, `Circuit`,
  `Circuit.wf`, `Circuit.bind`, `Circuit.scope`, `Circuit.mapVec`; `docs/open-questions.md`, `I1`):
  Verify `Circuit.wf` ensures `output`, `ops`, and `size` match a fresh `#[]` run (`r.1 = r0.1 ∧
  r.2.1 = acc ++ r0.2.1 ∧ r.2.2 = n + allocCount r0.2.1.toList`), and verify `Circuit`, `output`,
  `ops`, `pure`, `bind`, `Monad`, `mapVec`, `alloc`, `allocN`, `enforce`, `fail`, and `scope`
  reside in non-exposed `public section`s so downstream proof modules rewrite via the `@[simp]`
  equational API rather than reducing `run` / `Array.push` in `whnf`.
- **Equational API & `LawfulMonad` shift** (`Lurk/Circuit/Basic.lean`, `Lurk/Circuit/Semantics.lean`,
  `Lurk/Circuit/Spec.lean`, `proofs/LurkProofs/{Tactics,Witness,Causality}.lean`,
  `proofs/LurkProofs/Tactics/Causality.lean`, `proofs/LurkProofs/Gadgets/{Bits,Curve,NonNative,NovaFold}.lean`):
  Inspect `Circuit.ext`, `LawfulMonad (Circuit F H)`, and the `public theorem` equational lemmas
  moved from `Semantics.lean` to `Basic.lean`; downstream changes replace bare `rfl`/`trivial` on
  unexposed `Circuit.ops`/`output`/`size` with the equational `@[simp]` lemmas.
- **Regression test & compiled benchmark** (`Tests/CircuitPolish.lean`, `docs/audit-2026-11-22.md`):
  Verify the 4000-step left-nested `assertBitsBoolPrefix` regression test and compiled scaling
  benchmark (`1000/2000/4000/8000` wires: `69/137/279/600` µs pure build, `406/826/1598/3309` µs
  compile).

## [RG-39] Add PrimeField.modulus, Op.fail, and runtime soundness guards (AUD-4) (2026-11-22)

- **Field & DSL failure boundary** (`Lurk/Field/Basic.lean`, `PrimeField.modulus`;
  `Lurk/Field/Reference.lean`, `Fp.inv` / `PrimeField (Fp p)` odd-prime warning;
  `Lurk/Circuit/Basic.lean`, `Op.fail`, `fail`, `guard`; `Lurk/Circuit/Compile.lean`;
  `Lurk/Circuit/Semantics.lean`; `proofs/LurkProofs/Field.lean`, `FieldModel.primeField_modulus`;
  `proofs/LurkProofs/ReferenceField.lean`, `Fp.primeField_eq`; D16, AUD-4, AUD-16): Verify
  `FieldModel.primeField_modulus : PrimeField.modulus F = FieldModel.modulus F := rfl` and
  `Fp.primeField_from_fieldModel_eq_runtime : ... := rfl` (zero typeclass diamond), plus
  `ConstraintsHold (.fail _ :: _) = False` vs `Honest (.fail _ :: ops) = Honest ops`.
- **Compiler `NoFail` & witness causality** (`proofs/LurkProofs/Compiler.lean`, `NoFail`,
  `compileOpsLoop_spec`, `constraintsHold_iff_extractConstraints`,
  `compileOps_isSat_iff_constraintsHold`; `proofs/LurkProofs/Witness.lean`, `OpsCausal`,
  `extractWitness`; `proofs/LurkProofs/Tactics.lean`; `proofs/LurkProofs/Tactics/Causality.lean`):
  Verify `compileOps_isSat_iff_constraintsHold` remains an exact `↔` by proving `NoFail ops` from
  `compileOps numPub ops = .ok c`.
- **Runtime guards, canonical decomposition & specs** (`Lurk/Gadgets/Bits.lean`, `toBitsUnchecked`
  vs `toBits`, `toBitsStrict`, `toBitsCanonical`, `lessThan`; `Lurk/Gadgets/Mux.lean`,
  `assertOneHotStrict`; `Lurk/Gadgets/NonNative.lean`, `assertRangeBits`, `limbsAdd`, `limbsMul`,
  `limbsMulModWith`; `Lurk/Gadgets/NovaFold.lean`, `novaNIFSVerifyCompact`;
  `proofs/LurkProofs/Gadgets/{Bits,Mux,NonNative,NovaFold}.lean`; `proofs/LurkProofs/Causality.lean`;
  `Tests/GadgetsBits.lean`; `Tests/GadgetsNova.lean`): Verify `toBitsUnchecked` has no modulus guard
  (used inside `toBitsStrict 255 Pasta.p` where `2^255 > p`), `novaNIFSVerifyCompact` drops the free
  `bound` parameter and uses `toBitsCanonical`, `assertOneHotStrict_sound_oneHot` needs no `hlen`
  hypothesis, and all `Fp 13` / `Fp 5` / `Fp 101` / `VestaScalar` invalid-parameter circuits fail
  compilation in `Tests/`.

## [RG-38] Record confirmed audit decisions D16–D21 and I15 (2026-11-22)

- **Confirmed audit decisions (`D16`–`D21`)** (`docs/decisions.md`, `docs/open-questions.md`,
  `docs/audit-2026-11-22.md`): Verify the settled design boundaries and rejected alternatives for
  `D16` (AUD-4: `PrimeField.modulus`, `Op.fail`, canonical parameterless gadgets; revises `I5`/`I11`),
  `D17` (AUD-1: cycle-aware Nova fold over `arity` non-native `Limbs k` inputs modulo explicit
  second modulus `m` + no-wrap on `u`), `D18` (AUD-3: SAFE `Transcript.initPattern`,
  `Lurk/Gadgets/DomainTag.lean`, non-empty `poseidonSponge`, `ppDigest`), `D19` (AUD-5: `*Toy` /
  `*Unchecked` naming invariant and unqualified hash-parameterized `uncons`), `D20` (AUD-7:
  proofs-only homomorphism to Mathlib `WeierstrassCurve.Affine.Point`), and `D21` (AUD-9:
  `lurk-lab/neptune` Pasta Poseidon parameters, BLS12-381 & Pasta KATs, `PoseidonParams.Valid`, and
  `Function.Bijective`).
- **Unreviewed choice & roadmap tracking** (`docs/open-questions.md`, `I15`; `docs/TODO.md`, `C4`,
  `E5`; `docs/README.md`; `docs/log.md`): Verify `I15` tracking raw `pubInput i` / `numPub`
  ownership ahead of E5, and `C4` tracking `AUD-1`–`AUD-16` in progress with `AUD-17` deferred.

## [RG-37] Update docs/README.md and docs/TODO.md to reflect current state (2026-11-22)

- **Top-level status & roadmap sync** (`docs/README.md`, "Where things stand"; `docs/TODO.md`,
  "Suggested order"): Summarizes the landed DSL, gadget library, proof automation, and end-to-end
  verification state (`RG-3`–`RG-36`), clearly separating what is built & verified from remaining
  proving-stack work (B1 review of I1–I14, fast field D1–D4, audited Poseidon constants, native
  curves/MSM/Nova prover, Lurk VM).

## [RG-36] Migrate proofs package to Lean module system and enable CI --wfail (2026-11-22)

- **Proofs Lean `module` migration & `public meta` boundaries** (`proofs/LurkProofs.lean`,
  `proofs/LurkProofs/**/*.lean`; `docs/open-questions.md`, I10; TODO B3): Verify `public meta section`
  boundaries in `Field.lean` (`register_simp_attr lurk_circuit`), `Tactics.lean`, and
  `Tactics/Causality.lean`, `fieldModelToPrimeField` public visibility in `ReferenceField.lean`,
  and zero warnings under `cd proofs && lake build --wfail` (4133 jobs, zero spec or proof-logic
  changes).
- **CI strict warning gate & doc updates** (`.github/workflows/ci.yml`, `docs/open-questions.md`,
  `docs/TODO.md`, `docs/log.md`): Enables `build-args: "--wfail"` on the `proofs` CI job, marks
  I10 superseded, updates B1 range to I1–I14, and closes TODO B3.

## [RG-35] Migrate runtime package (Lurk/ and Tests/) to Lean module system (2026-11-22)

- **Runtime Lean `module` migration** (`Lurk.lean`, `Lurk/**/*.lean`, `Tests/*.lean`; B3, D4):
  Verify that `@[expose] public section` exposes runtime circuit/gadget definitions to downstream
  proofs while keeping `Lurk/Circuit/Check.lean` formatting helpers and
  `PoseidonParams.{splitmix64,nextNat256}` private, with zero circuit/spec logic changes and zero
  Mathlib imports in `Lurk/` (D4).

## [RG-34] Add and verify end-to-end Nova NIFS verifier gadget (2026-11-22)

- **End-to-end Fiat-Shamir NIFS transcript & truncation spec** (`Lurk/Gadgets/NovaFold.lean`,
  `novaNIFSChallengeWith`, `novaNIFSVerifyWith`, `novaNIFSVerifyGadgetWith`,
  `novaNIFSVerifyCompact`): Verify Fiat-Shamir transcript absorption order
  (`running.{commW,commE,u,x}`, `fresh.{commW,x}`, `commT`), full-width canonical `toBitsStrict`
  before truncating to low `challBits` (128 bits), `materialize (fromBitsLin rBits)` (1c, preventing
  128-term `Lin` duplication), and `novaNIFSPointsValid` precondition (boolean `isInf` on the 4
  input commitments; challenge bit booleanity and recomposition are enforced in-circuit rather than
  assumed in `pre`).
- **D12/R4 compositional verification & full Pasta scale** (`proofs/LurkProofs/Gadgets/NovaFold.lean`,
  `onCurve_novaNIFSVerifyWith`, `novaNIFSVerifyGadgetWith_implements`,
  `novaNIFSVerifyCompact_implements`; `Tests/GadgetsNova.lean`): Verify D12/R4 compositional proof
  without unfolding child gadgets (`perm'`, `toBitsStrict'`, `scalarMul'`, `add'`), the
  `FieldModel.modulus F ≤ 2 ^ fullBits` guard on `novaNIFSVerifyCompact_implements`, and the full
  Pasta benchmark (`t=3, RF=8, RP=56, α=5, 255/128`: 10,407c / 10,405a / 206,586 `linNodes` =
  2.28× `nnz`, 0 `blowupWarnings`, saving 896c vs materialized Poseidon; 15 new Pallas & Vesta
  tests).

## [RG-33] Prove GadgetCausal for core gadgets and end-to-end Fp p R1CS theorems (2026-11-22)

- **Compositional causality & zero-gap end-to-end runtime `Fp p` R1CS theorems**
  (`proofs/LurkProofs/Causality.lean`, `proofs/LurkProofs.lean`): Verify compositional `GadgetCausal`
  proofs across 34 landed gadgets (`Basic`/`Bool`/`Bits`/`Cons`/`Poseidon`) and the 6 end-to-end
  compiled `R1CS.isSat` theorems on runtime `Fp p` (`isEqual`, `toBitsStrict` for `p ≤ 2^k`, and
  `poseidonHash2Gadget` — malicious-prover `R1CS.isSat` soundness + executable `Compiled.witgen`
  completeness with zero gaps). Wires `LurkProofs.Causality` into `LurkProofs`.

## [RG-32] Add FieldModel instance for runtime reference field Fp p (2026-11-22)

- **Concrete runtime `FieldModel (Fp p)` & `p = 2` edge case**
  (`proofs/LurkProofs/ReferenceField.lean`, `powMod_eq`, `Fp.instFieldModel`,
  `Fp.primeField_from_fieldModel_eq_runtime`; `docs/poc-results.md`, gap 3): Verify that
  `Fp.instFieldModel` requires `[Fact (Nat.Prime p)] [Fact (2 < p)]` — formal verification caught
  that `Fp.inv (0 : Fp 2) = powMod 2 0 0 % 2 = 1 ≠ 0` in `Lurk/Field/Reference.lean:45` (harmless
  for odd primes including Pasta `p`/`q`, worth noting) — and confirm `powMod_eq` and
  `Fp.primeField_from_fieldModel_eq_runtime : ... := rfl` (zero typeclass diamond between runtime
  `PrimeField (Fp p)` and proof-side `FieldModel (Fp p)`).
- **Wiring & gap 3 update** (`proofs/LurkProofs.lean`, `docs/poc-results.md`): Wires
  `LurkProofs.ReferenceField` into `LurkProofs` and updates PoC gap 3 status (Pasta primality
  proofs / fast field remain per Q4).

## [RG-31] Add witness-causality automation (circuit_causal, circuit_gen_causal, circuit_aux_below) (2026-11-22)

- **Witness-causality lemmas & meta tactics** (`proofs/LurkProofs/Tactics/Causality.lean`,
  `proofs/LurkProofs/Tactics.lean`, `opsCausal_{forList,forVec,forIn,mapList,mapVec,foldList,foldVec}`,
  `GadgetCausal.{scope,comp}`, `circuit_aux_below`, `circuit_gen_causal`, `circuit_causal`): Verify
  index-monotonicity (`n ≤ m`) across collection combinators, `GadgetCausal.{scope,comp}`, and
  re-export of `Loops` & `Causality` from `LurkProofs.Tactics` with zero regressions across all
  proof modules.

## [RG-30] Add loop, fold, ForIn, and Lin-sum lemmas in Tactics/Loops.lean (2026-11-22)

- **Loop, fold, `ForIn`, and `Lin`-sum automation lemmas** (`proofs/LurkProofs/Tactics/Loops.lean`,
  `Lin.eval_foldl_range_add`, `Circuit.ops_forIn_{list,array,vector}_yield`,
  `Circuit.foldlM_{sound,complete}`): Verify `Lin.eval` fold/sum bridges (`Finset.range`),
  `ForIn` equivalence to `Circuit.forList`/`forVec`, and `List.foldlM` loop-invariant soundness and
  completeness.

## [RG-29] Add compositional circuit_use/circuit_step/circuit_split/circuit_implements tactics (2026-11-22)

- **Offset-free `bind`/`seqRight` stepping lemmas** (`proofs/LurkProofs/Tactics.lean`,
  `Implements.ofHonest`, `bind_{sound,complete}_step`, `seqRight_{sound,complete}_step`,
  `bind_assert_{sound,complete}_step`, `seqRight_assert_{sound,complete}_step`, `bind_alloc_*`,
  `seqRight_enforce_*`): Verify soundness boundaries — `*sound_step` lemmas never assume
  `Spec.advice` or `AssertSpec.prop`, and `*complete_step` lemmas soundly generalize child output
  wire and next allocation offset `m := n + size`.
- **Meta tactics & `@[lurk_circuit]` simp set** (`proofs/LurkProofs/Tactics.lean`,
  `@[lurk_circuit]` additions, `evalShape_vecOf` low priority, `circuit_complete` `AssertSpec`
  auto-detection, `circuit_implements`/`!`, `circuit_split`, `circuit_use`, `circuit_step`):
  Kernel-checked meta tactics automating `Spec`/`AssertSpec` proofs and composite `do`-blocks with
  zero regressions across all proof modules and resolving the 2 prior `unusedSimpArgs` warnings.

## [RG-28] Add and verify compositional Merkle inclusion gadgets (generic + Poseidon) (2026-11-22)

- **Compositional Merkle inclusion & direction-bit soundness** (`Lurk/Gadgets/Merkle.lean`,
  `proofs/LurkProofs/Gadgets/Merkle.lean`, `merkleRootSpec`, `assertMerkleVerifySpec`,
  `assertMerkleVerifyCheckedSpec`; D12): Verify `merkleRootWith`/`assertMerkleVerifyWith` require
  `∀ i : Fin d, IsBool isRight[i]` in `pre` (for `condSwap`), while
  `assertMerkleVerifyCheckedWith` enforces booleanity of every direction bit + root equality
  unconditionally (`pre := True`, blocking non-boolean `isRight = 2` witness forgery).
- **Concrete D12/R4 Poseidon corollaries & wiring** (`Lurk/Gadgets/Merkle.lean`,
  `proofs/LurkProofs/Gadgets/Merkle.lean`, `Tests/GadgetsBits.lean`, `Lurk.lean`,
  `proofs/LurkProofs.lean`): 1-line instantiations over `poseidonHash2Gadget` and
  zero-extra-constraint `poseidonHash2CompactGadget` (depth-3 checked tree: 1063c materialized vs
  727c compact, -31.6%, 0 blow-up warnings; 15 new tests), wired into `Lurk.lean` and
  `proofs/LurkProofs.lean`.

## [RG-27] Migrate Basic/Bool assertions to AssertSpec and add assertNotEqual, safeDiv, divChecked (2026-11-22)

- **`AssertSpec` migration** (`proofs/LurkProofs/Gadgets/Basic.lean`,
  `proofs/LurkProofs/Gadgets/Bool.lean`, `assertEqSpec`, `assertBoolSpec`, `assertNotZeroSpec`,
  `assertNotEqualSpec`): Removes the temporary `UnitOut`/`BasicUnit` shim and migrates all basic and
  boolean assertions to core `AssertSpec`, keeping soundness strictly non-vacuous against a
  malicious prover.
- **Division & inequality gadgets** (`Lurk/Gadgets/Bool.lean`, `proofs/LurkProofs/Gadgets/Bool.lean`,
  `Tests/GadgetsBits.lean`, `assertNotEqual`, `safeDiv`, `divChecked`): Verify `safeDivSpec`
  requires `y ≠ 0` in `pre` (1c/1a, total `x * y⁻¹` witness closure), whereas `divCheckedSpec`
  keeps `y ≠ 0` in completeness-only `advice` and proves `y ≠ 0 ∧ q = x / y` unconditionally via
  `assertNotZero` + `safeDiv` (2c/2a).

## [RG-26] Add and verify non-native multi-limb arithmetic and modular multiplication (2026-11-22)

- **Native-modulus no-wrap soundness boundaries** (`Lurk/Gadgets/NonNative.lean`,
  `proofs/LurkProofs/Gadgets/NonNative.lean`, `assertRangeBitsSpec`, `assertLimbsRangeSpec`,
  `limbsAddSpec`, `limbsMulSpec`): Verify the exact native-modulus no-wrap preconditions
  (`2^w ≤ p` for range checks, `2^(w+1) ≤ p` for limb-addition carry equations, and
  `1 ≤ w ∧ k * 2^w ≤ 2^cw ∧ 2^(w+cw) ≤ p` for schoolbook column products + carries in `limbsMul`).
- **D12-compositional modular multiplication boundary** (`Lurk/Gadgets/NonNative.lean`,
  `proofs/LurkProofs/Gadgets/NonNative.lean`, `limbsMulModWith`, `limbsMulModSpec`,
  `limbsMulMod_mod_eq`): Verify `Sound` depends only on limb range bounds and carry-width/modulus
  guards (`m > 0` and quotient-fit `(a * b) / m < (2^w)^k` live strictly in completeness-only
  `advice`), witness closures are total (`mNat = 0 → 0`), and `post` proves modular congruence
  `r ≡ a * b (mod m)` with `r < (2^w)^k` (limb-range reduced, not canonical `< m`).
- **256-bit Pasta cross-field tests & wiring** (`Tests/GadgetsNova.lean`, `Lurk.lean`,
  `proofs/LurkProofs.lean`): Wires `Lurk.Gadgets.NonNative` and `LurkProofs.Gadgets.NonNative`,
  and adds 20 tests including real 256-bit Pasta cross-field `limbsMulMod(k=4, w=64, cw=66)`
  (3227c, 3192a, 25583 `linNodes` = 2.00× `nnz`, 0 blow-up warnings).

## [RG-25] Add and verify zero-extra-constraint Lin.compact Poseidon refinement (2026-11-22)

- **R4/D12 refinement via zero-constraint `Lin.compact`** (`Lurk/Gadgets/Poseidon.lean`,
  `compactState`, `partialRoundCompactGadget`, `poseidonPermCompactGadget`, `consPoseidonCompact`,
  `unconsPoseidonCompact`, `unconsCheckedPoseidonCompact`; `proofs/LurkProofs/Gadgets/Poseidon.lean`,
  `eval_compactState`, `poseidonPermCompactGadget_implements`, `consPoseidonCompact_implements`,
  `unconsCheckedPoseidonCompact_sound_uncond`; B8, D12, R4): Verify `poseidonPermCompactGadget`
  implements the exact same `poseidonPermSpec` using `Lin.eval_compact` with zero extra constraints
  and zero re-proof of `consWith`/`unconsWith`/`unconsCheckedWith`.
- **B7/B8 constraint vs `nnz` trade-off & TODO B7 closure** (`Tests/GadgetsPoseidon.lean`,
  `docs/TODO.md`): Confirms `Lin.compact` hits optimal R1CS constraint counts (240 perm c vs 352c
  for `t=3 α=5`, 288c vs 512c for `t=5 α=5`, 0 blow-up warnings), while `mat=1` yields ~3× fewer
  `nnz` (2109 vs 6561 for `t=3`); both satisfy `poseidonPermSpec`. Closes TODO B7.

## [RG-24] Add practical developer guide to writing and verifying gadgets (2026-11-22)

- **Developer gadget writing & verification guide** (`docs/gadget-guide.md`, `docs/README.md`,
  `docs/TODO.md`; B2, D4, D6, D10, D12, B8): Verify the soundness-boundary rules (never placing
  checked predicates or advice in `Spec.pre`; `AssertSpec` for `Unit` assertions; completeness-only
  `advice` for checked value-returning gadgets) and alignment with landed `Lurk/Circuit/*` and
  `proofs/LurkProofs/{Field,Tactics,Witness,Compiler}.lean`. Links `docs/gadget-guide.md` from
  `docs/README.md` and closes TODO B2.

## [RG-23] Polish Circuit DSL docstrings, Compiled accessors, and Spec/AssertSpec lemmas (2026-11-22)

- **API polish, `Compiled` accessors & `AssertSpec.weaken`** (`Lurk/Circuit/Spec.lean`,
  `AssertSpec.{Sound,Complete}.apply`, `AssertSpec.{Sound,Complete,Implements}.weaken`,
  `Spec.ofFun_*`, `AssertSpec.ofProp_*`, `AssertSpec.toSpec_*`; `Lurk/Circuit/Compile.lean`,
  `Compiled.{numConstraints,numAux,numPub,nnz}`; `Lurk/Field/Basic.lean`, `Lurk/Circuit/*.lean`;
  B2): Verify `AssertSpec.Sound.weaken` preserves non-vacuous soundness (covariant in `prop`,
  contravariant in `pre`, never assuming `prop`) and `AssertSpec.Complete.weaken` is contravariant
  in `pre`/`prop`/`advice`.

## [RG-22] Add and verify multi-way mux and one-hot dispatch gadgets (2026-11-22)

- **One-hot wrap-around soundness boundary** (`proofs/LurkProofs/Gadgets/Mux.lean`, `IsOneHot`,
  `isOneHot_iff_bool_sum_one`, `assertOneHotSpec`, `assertOneHotStrictSpec`,
  `assertOneHotStrict_sound_oneHot`): Verify the explicit `l.length ≤ FieldModel.modulus F` guard
  preventing `p + 1` ones from wrapping to `1 mod p`, non-vacuous `AssertSpec` soundness for
  `assertOneHot`/`assertOneHotStrict`, and `Tests/GadgetsBits.lean` rejecting non-boolean
  `[2, -1, 0, 0]`.
- **Multi-way mux & one-hot dispatch refinement** (`Lurk/Gadgets/Mux.lean`,
  `select2`/`mux2`/`mux2Const`/`caseSelect`/`caseSelectOneHot`;
  `proofs/LurkProofs/Gadgets/Mux.lean`, `mux2Spec`, `mux2ConstSpec`, `caseSelectSpec`,
  `caseSelectOneHotSpec`, `weightedSum_of_oneHot`): Verify `IsBool` preconditions on `mux2` (3c)
  and `mux2Const` (1c), `Σ cᵢ = 1` precondition on `caseSelectOneHot` (refining `weightedSum` with
  `k-1` constraints), and fresh single-variable final output in `caseSelectAux` (16-way dispatch:
  1.27–1.40× `linNodes/nnz`, 0 blow-up warnings).
- **Wiring** (`Lurk.lean`, `proofs/LurkProofs.lean`): Wires `Lurk.Gadgets.Mux` and
  `LurkProofs.Gadgets.Mux`.

## [RG-21] Verify Lin.compact, Lin.toRow, and compileOps end-to-end (2026-11-22)

- **Zero-constraint `Lin.compact` soundness** (`proofs/LurkProofs/Compiler.lean`,
  `Lin.eval_compact`, `Lin.eval_compactIfLarge`, `Lin.auxBelow_compact`; B8): Proves `Lin.compact`
  preserves `Lin.eval` unconditionally over any `[FieldModel F]` and preserves `Lin.auxBelow k`
  (causality).
- **Compiler verification & end-to-end `R1CS.isSat` theorems** (`proofs/LurkProofs/Compiler.lean`,
  `Row.eval_toRow`, `compileOps_spec`, `compileOps_witgen_honest`,
  `compileOps_isSat_iff_constraintsHold`, `Circuit.compile_{sound,complete}_isSat`,
  `AssertSpec.compile_{sound,complete}_isSat`; `docs/poc-results.md`, gap 2; TODO B4, B5): Verify
  that `Row.eval_toRow` requires `l.inRange pub.size aux.size = true` (so `aux` indices do not
  collide with `oneCol`/`pub`), `compileOps_isSat_iff_constraintsHold` enforces
  `aux.size = c.shape.numAux` and `pub.size = numPub`, and `compile_sound_isSat` keeps
  `Spec.advice` strictly out of soundness.
- **Wiring & TODO B5 / gap 2 closure** (`proofs/LurkProofs.lean`, `docs/TODO.md`,
  `docs/poc-results.md`, `docs/log.md`): Wires `LurkProofs.Compiler` into `LurkProofs` and closes
  TODO B5 / PoC gap 2.

## [RG-20] Verify executable witness generation under causal ordering (2026-11-22)

- **Causal witness generation bridge** (`proofs/LurkProofs/Witness.lean`, `Env.AgreeBelow`,
  `Lin.auxBelow`, `GenCausal`, `OpsCausal`, `AllWires`, `GadgetCausal`, `extractWitness`,
  `Compiled.witgen_size`, `Compiled.witgen_stepsHonest`, `Compiled.witgen_honest_of_extract`;
  `docs/open-questions.md`, I14; `docs/poc-results.md`, gap 1; D7, I4): Verify that `OpsCausal`
  captures generators reading only `pub` and earlier `aux < k` (without needing `FieldModel`),
  `Compiled.witgen_honest_of_extract` connects executable `witgen` to `Honest`, and confirm
  unreviewed implementation choice I14 (proving causality compositionally per gadget via
  `GadgetCausal` rather than restricting generators to an interpreted witness IR).
- **Wiring & TODO B4 / gap 1 closure** (`proofs/LurkProofs.lean`, `docs/TODO.md`,
  `docs/poc-results.md`, `docs/log.md`): Wires `LurkProofs.Witness` into `LurkProofs` and closes
  TODO B4 / PoC gap 1.

## [RG-19] Add and verify Poseidon-sponge Fiat-Shamir Transcript gadgets for Nova (2026-11-22)

- **Duplex Poseidon Fiat-Shamir Transcript** (`Lurk/Gadgets/Transcript.lean`, `TranscriptState`,
  `absorbFieldWith`/`absorbFieldsWith`/`absorbPointWith`/`absorbPtrWith`/`squeezeFieldWith`/
  `squeezeFieldsWith`, `*GadgetWith`; `proofs/LurkProofs/Gadgets/Transcript.lean`, `permSpec`,
  `*_implements`; D7, D12): Verify cursor `pos` and phase `squeezing` are strictly compile-time
  static (witness-independent R1CS shape per D7), capacity lane `0` is never overwritten/squeezed
  (`hr : 0 < rate`), `absorbPoint` absorbs `(x, y, isInf)` matching `CurvePoint`, and every
  `*GadgetWith` proof abstracts over `permSpec` (allowing zero-proof swap to `Lin.compact`
  Poseidon).
- **Runtime tests & wiring** (`Tests/GadgetsPoseidon.lean`, `Lurk.lean`, `proofs/LurkProofs.lean`):
  Wires `Lurk.Gadgets.Transcript` and `LurkProofs.Gadgets.Transcript`, and adds 15 checks
  exercising `assertTag`, `isPtrEqual`, and Nova-style duplex Transcript (affine + infinity
  `CurvePoint`, `Ptr`, multi-squeeze across rate boundary, duplex absorb-after-squeeze, forged
  challenge rejection).

## [RG-18] Add and verify assertTag and compositional isPtrEqual pointer gadgets (2026-11-22)

- **Pointer tag assertion & boolean equality** (`Lurk/Gadgets/Cons.lean`, `assertTag`,
  `isPtrEqualWith`, `isPtrEqual`; `proofs/LurkProofs/Gadgets/Cons.lean`, `assertTag_sound`/
  `complete`, `isPtrEqualSpec`, `isPtrEqualWith_implements`; D12): Verify `assertTag_sound` is
  unconditional (1c/0a) and `isPtrEqualWith` composes `isEqualSpec` + `boolAnd` (5c/5a) without
  unfolding `isEq`.

## [RG-17] Recommend lean-beam for interactive Lean iteration in AGENTS.md (2026-11-22)

- **Build & iteration workflow** (`AGENTS.md`, "Build and test"): Recommends using the `lean-beam`
  skill and MCP tools for inner-loop speculative Lean/proof checking, calling `lean_drop_workspace`
  before batch `lake build`, and keeping `lake build` / `lake test` / `cd proofs && lake build` as
  the final pre-commit verification gate.

## [RG-16] Implement and verify bit decomposition, constant comparison, toBitsStrict, and lessThan gadgets (2026-11-22)

- **Bit-width & modulus soundness boundaries** (`proofs/LurkProofs/Gadgets/Bits.lean`,
  `fromBitsSpec`, `toBitsSpec`, `toBitsCanonicalSpec`, `toBitsStrictSpec`,
  `toBitsStrictModulusSpec`, `lessThanSpec`; `docs/poc-results.md`, gap 4; TODO B6): Verify that
  `toBits_implements_canonical` requires `2^k ≤ modulus`, `toBitsStrict_implements` requires
  `bound ≤ modulus` with unconditional `Sound` (`advice`-only bounds),
  `toBitsStrict_implements_modulus` achieves total completeness (`advice := True`) when
  `modulus ≤ 2^k`, and `lessThan_implements` guards `2^(k+1) ≤ modulus` and
  `toNat x, toNat y < 2^k` in `pre`.
- **Constant comparison, strict full-width decomposition & forged overflow test**
  (`Lurk/Gadgets/Bits.lean`, `lessThanConst`, `assertLessThanConst`, `toBitsStrict`, `lessThan`;
  `Tests/GadgetsBits.lean`): Verify `assertLessThanConstSpec` uses non-vacuous `AssertSpec`,
  `lessThanConst` skips trailing zero bits (≤ `k-1` constraints, linear `linNodes` via
  `boolAnd`/`boolOr`), and `Tests/GadgetsBits.lean` confirms forged non-canonical `1 + Pasta.q` is
  accepted by `toBits 255` and rejected by `toBitsStrict 255 Pasta.q` (511c/509a, 0 blow-up
  warnings).
- **Wiring & TODO B6 / gap 4 closure** (`proofs/LurkProofs.lean`, `docs/TODO.md`,
  `docs/poc-results.md`): Wires `LurkProofs.Gadgets.Bits` into `LurkProofs` and closes TODO B6 /
  PoC gap 4.

## [RG-15] Add and verify Nova Relaxed R1CS folding verifier gadget (2026-11-22)

- **Nova NIFS folding equations & shapes** (`Lurk/Gadgets/NovaFold.lean`, `RelaxedR1CSInstance`,
  `R1CSInstance`, `NovaFoldInput`, `novaFold`, `novaFoldWith`, `novaFoldStrictWith`; E4, D12):
  Verify the four folding equations (`commW' = commW₁ + [rBits]·commW₂`,
  `commE' = commE₁ + [rBits]·commT`, `u' = u₁ + r`, `x' = x₁ + r·x₂`), D12 parameterization over
  arbitrary `scalarMul'` and `add'` gadgets, and `novaFold_relaxed_r1cs_row` algebraic row-folding
  invariant.
- **Challenge binding & non-vacuous strict spec** (`proofs/LurkProofs/Gadgets/NovaFold.lean`,
  `novaFoldSpec`, `novaFoldStrictSpec`, `novaFoldStrictWith_sound`/`complete`, `onCurve_novaFold`):
  Verify `novaFoldStrictSpec` puts `novaFoldChallengeValid` (`rBits` boolean and
  `r = bitsValue rBits`) in completeness-only `advice` (never `pre`), so `Sound` prevents a
  malicious prover from forging mismatched `r` vs `rBits` or non-boolean bits. Note
  `bitsValue rBits = r` holds mod `p`; for Nova's 128-bit challenges `2^128 < min(p, q)` gives
  unique integer agreement across the Pasta cycle.
- **128-bit Nova folding scaling, tests & wiring** (`Tests/GadgetsNova.lean`, `Lurk.lean`,
  `proofs/LurkProofs.lean`): 22 new tests across Pallas & Vesta (including forged mismatched
  `(r, rBits)` and non-boolean `rBits` rejection) and `novaFoldStrict(128)` metrics (8104c, 7975a,
  54796 `linNodes`, 1.50× `nnz`).

## [RG-14] Use mergeSort in toRow, expose CompileState, add blow-up warnings and polish tests (2026-11-22)

- **O(n log n) `Lin.toRow`, public `CompileState`, and B8 blow-up warnings**
  (`Lurk/Circuit/Compile.lean`, `mergeRowAux`, `Lin.toRow`, `Frame`, `CompileState`, `compileStep`,
  `compileOpsLoop`; `Lurk/Circuit/Check.lean`, `BlowupWarning`, `Compiled.blowupWarnings`,
  `Compiled.reportWith`; `docs/open-questions.md`, I13; TODO B5, B8): Verify that `Lin.toRow`
  (`List.mergeSort` + `mergeRowAux`) yields strictly ascending non-zero columns and eliminates
  `Array.qsort` duplicate-column slowdown, `compileOpsLoop` preserves `compileOps` semantics while
  exposing loop invariants for B4/B5 proofs, and `BlowupWarning` checks per-scope `own` stats
  (`ratio := 4`, `minNodes := 64`). Confirm unreviewed implementation choice I13.
- **Polish test suite & wiring** (`Tests/CircuitPolish.lean`, `Tests/Main.lean`): Wires
  `Tests.CircuitPolish.run` (34 checks covering `Lin.compact`, `materialize`, `forVec`/`foldVec`,
  `BlowupWarning`, and 56-round partial-mix benchmarks) into `Tests/Main.lean`.

## [RG-13] Expand Shape instances, add spec-first dot notation, and add AssertSpec (2026-11-22)

- **Non-vacuous `AssertSpec`, spec-first dot notation & `Shape` library** (`Lurk/Circuit/Spec.lean`,
  `AssertSpec`, `AssertSpec.Sound`/`Complete`/`Implements`/`toSpec`, `Spec.Sound`/`Complete`/
  `Implements`, `Spec.ofFun`, `Sound`/`Complete`/`Implements.comp`, `Const`/`UnitShape`/`Pair`/
  `Triple`/`Quad`/`VecOf`/`Vec`/`ListOf`/`ArrayOf`; `docs/open-questions.md`, I7, I8, I12; TODO
  C3): Verify that `AssertSpec.Sound` concludes `prop` under `pre` alone (excluding `advice` and
  `prop`), `AssertSpec.Complete` assumes `pre ∧ prop ∧ advice`, `AssertSpec.toSpec` embeds cleanly
  without vacuity, and spec-first dot notation resolves `Shape` inference for curried multi-argument
  gadgets. Confirm unreviewed implementation choice I12.

## [RG-12] Add materialize, collection combinators, LawfulMonad, and lifting lemmas (2026-11-22)

- **Materialization, collection combinators & lifting lemmas** (`Lurk/Circuit/Basic.lean`,
  `materialize`, `materializeIfLarge`, `forList`/`forVec`/`forFin`/`mapList`/`mapVec`/`foldList`/
  `foldVec`/`foldFin`; `Lurk/Circuit/Semantics.lean`, `LawfulMonad`, `constraintsHold_bind`,
  `honest_bind`, `allocCount_ops`, `eval_allocN_get_of_honest`, `foldList_sound`/`complete`):
  Verify that `materialize` enforces `x * 1 = v` (1c/1a), `allocCount_ops` resolves
  `allocCount (c.ops n) = c.size n`, and `foldList_complete` threads step invariants via
  `hstep_sound` without index arithmetic.

## [RG-11] Add Lin combinators, NatCast, and zero-constraint Lin.compact (2026-11-22)

- **Zero-constraint `Lin.compact` & combinators** (`Lurk/Circuit/Lin.lean`, `Var.lt`, `termKeyLe`,
  `flattenTerms`, `mergeSortedAux`, `compact`, `compactIfLarge`, `NatCast`, `sum`/`dot`/`comb`/
  `sumVec`/`dotVec`; D9, B8): Verify that `termKeyLe` is a total preorder putting `none` (constant)
  before `some v`, `mergeSortedAux` merges duplicates and drops cancelled zero entries (including
  cancellation followed by another entry for the same key), and `NatCast (Lin F)` introduces no
  Mathlib diamond. Note `Lin.eval_compact` awaits formal proof in `proofs/LurkProofs/Compiler.lean`.

## [RG-10] Verify Poseidon permutation, hash, sponge, and Poseidon-backed Cons gadgets (2026-11-22)

- **Poseidon permutation, hash & sponge verification** (`proofs/LurkProofs/Gadgets/Poseidon.lean`,
  `sboxSpec`, `sbox_eq_pow`, `sboxGadget_sound_pow`, `fullRoundSpec`, `partialRoundSpec`,
  `poseidonPermSpec`, `poseidonHash2Spec`, `poseidonHash4Spec`, `poseidonSpongeGadget_sound`/
  `complete`; E1): Verify exact agreement with native Poseidon for ALL `PoseidonParams F t`, both
  `pow5`/`pow7` (linked algebraically to `x^5`/`x^7`), and all `materializePeriod : Nat` via O(1)
  round-loop induction.
- **D12 compositional Poseidon-backed cons proofs** (`proofs/LurkProofs/Gadgets/Poseidon.lean`,
  `poseidonHashPtrsGadget_implements`, `consPoseidon_implements`, `unconsPoseidon_implements`,
  `unconsCheckedPoseidon_sound_uncond`, `unconsCheckedPoseidon_implements`; D6, D12): Verify zero
  unfolding of `consWith`/`unconsWith`/`unconsCheckedWith` internals, exclusion of `Spec.advice`
  from all `Sound` proofs, and unconditional tag+hash soundness (`p.tag = consTag`) in
  `unconsCheckedPoseidon_sound_uncond`.
- **Root proof wiring** (`proofs/LurkProofs.lean`): Wires `LurkProofs.Gadgets.Poseidon` into
  `LurkProofs`.

## [RG-9] Add and verify in-circuit Pasta elliptic curve gadgets (2026-11-22)

- **Pasta curve representation & complete native ops** (`Lurk/Gadgets/Curve.lean`, `CurvePoint`,
  `onCurve`, `pointDouble`, `pointAdd`, `scalarMulBits`; E4): Verify `onCurve b p` requires boolean
  `isInf` and `y² = x³ + b` when `isInf = 0`, and check all 4 branches of complete addition
  (infinity, negation/2-torsion, doubling via `3x₁²/(y₁+y₂)`, distinct `x`). Confirm `den` in
  `pointDoubleWith` (`2y + twoYZero`) and `pointAddWith` (`denRaw + addIsInf`) is unconditionally
  non-zero in every branch, including non-canonical infinity inputs.
- **Curve gadget specs, preconditions & algebraic laws** (`proofs/LurkProofs/Gadgets/Curve.lean`,
  `assertOnCurve_sound`/`complete`, `selectPointSpec`, `pointDoubleSpec`, `pointAddSpec`,
  `scalarMulBitsSpec`, `onCurve_pointDouble`/`pointAdd`/`scalarMulBits`, `pointAdd_comm`): Verify
  `assertOnCurve_sound` is unconditional (no `pre`), `selectPoint`/`pointDouble`/`pointAdd`/
  `scalarMulBits` guard booleanity of `cond`/`isInf`/`bits` in `pre`, and `onCurve` preservation
  holds over any `[FieldModel F]` without characteristic assumptions.
- **D12 composition, linear scaling & wiring** (`Lurk/Gadgets/Curve.lean`, `Tests/GadgetsNova.lean`,
  `Lurk.lean`, `proofs/LurkProofs.lean`, `Tests/Main.lean`): Verify `pointDoubleWith` (9c),
  `pointAddWith` (19c), and `scalarMulBitsWith` (31k c) compose solely through child specs
  (`isZeroSpec`, `isEqualSpec`, `selectPointSpec`, `pointDoubleSpec`, `pointAddSpec`), and
  `scalarMulBits(255)` scales linearly (7905c, `linNodes/nnz = 1.49`, 86 tests across Pallas &
  Vesta).

## [RG-8] Add Poseidon hash gadgets and B7/B8 benchmarks (2026-11-22)

- **Poseidon specification & Pasta S-box bijections** (`Lurk/Gadgets/Poseidon.lean`, `SboxExp`,
  `PoseidonParams`, `poseidonPerm`, `poseidonHash2`, `poseidonHash4`, `poseidonSponge`,
  `poseidonHashPtrs`; E1): Verify domain-separation layout (capacity lane 0 = `2`/`4`/custom
  `domainTag`, output squeezed from lane 1), support for `α = 5` (3c) and `α = 7` (4c) — both
  confirmed bijections on `Pasta.p`/`Pasta.q` (`gcd = 1`, whereas `gcd(3, p-1) = 3`) — and note
  Poseidon gadgets are tested only here (proofs follow in Batch 3).
- **Partial-round materialization & benchmark parameters** (`Lurk/Gadgets/Poseidon.lean`,
  `partialRoundGadget`, `materializePeriod`, `mkCauchyMDS`, `mkBenchParams`; D9, B7, B8): Verify
  `materializePeriod` default (`1`, materializing lanes `1..t-1` to avoid `Ω((t-1)^R_P)` `Lin`
  blow-up before `Lin.compact` lands) and confirm `mkBenchParams` SplitMix64 constants are strictly
  for testing/benchmarking, not audited Grain-LFSR production constants.
- **B7/B8 benchmark results & test wiring** (`Tests/GadgetsPoseidon.lean`, `Lurk.lean`,
  `Tests/Main.lean`): Wires `Lurk.Gadgets.Poseidon` and `Lurk.Tests.Poseidon.runTests` (35 checks
  across Pallas & Vesta, `t = 3, 5`, `R_F = 8, R_P = 56`, `α = 5, 7`), confirming ~7.5 ms compile /
  ~1.0 ms witgen with `mat=1` (352 perm constraints) and documenting `Ω(2^R_P)` `Lin` blow-up +
  `Array.qsort` slowdown when `mat=0`.

## [RG-7] Add and verify boolean, non-zero, and condSwap gadgets (2026-11-22)

- **Boolean, non-zero & conditional-swap gadgets** (`Lurk/Gadgets/Bool.lean`,
  `proofs/LurkProofs/Gadgets/Bool.lean`, `boolNot`/`boolAnd`/`boolOr`/`boolXor`/`assertNotZero`/
  `isNonZeroWith`/`condSwap`): Verify `IsBool` preconditions on boolean ops and `condSwap`,
  unconditional soundness of `assertNotZero` (total `0⁻¹ = 0` hint), characteristic-independence
  of `boolXor` (`2 * a * b = a + b - r` holds even in char 2), fresh output allocations preventing
  `Lin` blow-up in `boolOr`/`boolXor`, and D12 composition in `boolAnd` (over `mul`) and
  `isNonZeroWith` (over any `isZeroSpec`).
- **Runtime tests, wiring & circuit metrics** (`lakefile.toml`, `Tests/GadgetsBits.lean`,
  `Lurk.lean`, `proofs/LurkProofs.lean`, `Tests/Main.lean`): Adds `[[lean_lib]] name = "Tests"` in
  `lakefile.toml` so modular `Tests.*` suites build under `lake test` without changing default build
  targets, and wires `Lurk.Gadgets.Bool`, `LurkProofs.Gadgets.Bool`, and `Tests.GadgetsBits.run`
  (36 checks covering truth tables, forged witnesses, and `boolSuite` at 7 constraints, 7 allocs,
  36 `linNodes`).

## [RG-6] Verify basic gadgets (assertEq, assertBool, mul, square, select) (2026-11-22)

- **Basic gadget specs & non-vacuous assertions** (`proofs/LurkProofs/Gadgets/Basic.lean`, `IsBool`,
  `assertEqSpec`, `assertBoolSpec`, `mulSpec`, `squareSpec`, `selectSpec`; B6/gap 4): Verify that
  `assertEqSpec` and `assertBoolSpec` place the asserted condition in `Spec.advice`
  (completeness-only, keeping `Sound` unconditional against a malicious prover) using scoped
  `BasicUnit.Shape UnitOut` until `AssertSpec`/`UnitShape` lands, `selectSpec` guards booleanity
  `IsBool cond` in `pre`, and `square` composes over `mul`.

## [RG-5] Add circuit proof automation and grind helpers in Tactics.lean (2026-11-22)

- **Circuit simp set and opening/closing tactics** (`proofs/LurkProofs/Tactics.lean`,
  `@[lurk_circuit]`, `circuit_simp`, `circuit_sound`/`!`, `circuit_complete`/`!`, `circuit_grind`;
  TODO C1, C2): Verify the dedicated `@[lurk_circuit]` simp set (keeping circuit rewrites out of
  the global simp set), the `@[grind =]` R1CS/field rewrite lemmas (`bool_constraint_iff`,
  `eq_constraint_iff`, `field_mul_eq_zero`, `field_mul_inv_self`, `field_inv_mul_self`,
  `field_sub_eq_zero`), and the `Sound.apply`/`Complete.apply` composition helpers.
- **Root proof wiring and TODO cleanup** (`proofs/LurkProofs.lean`, `docs/TODO.md`): Wires
  `LurkProofs.Tactics` into `LurkProofs` and removes completed items C1 and C2 from `docs/TODO.md`.

## [RG-4] Extend FieldModel with modulus/toNat laws and ZMod instance (2026-11-22)

- **Prime-field `FieldModel` laws** (`proofs/LurkProofs/Field.lean`, `FieldModel`, `modulus`,
  `toNat_lt`, `cast_toNat`, `toNat_natCast`; `docs/open-questions.md`, I6, I11): Verify that the
  three `toNat` axioms suffice to derive `CharP F modulus`, `Nat.Prime modulus`, `toNat_injective`,
  and modular arithmetic laws without assuming `p > 3` globally (`two_ne_zero`/`three_ne_zero` take
  explicit bounds). Confirm the unreviewed implementation choice I11 placing these laws directly on
  `FieldModel` rather than a separate subclass.
- **Reference `ZMod p` instance** (`proofs/LurkProofs/Field.lean`, `instance : FieldModel (ZMod p)`):
  Confirms consistency of the `FieldModel` axioms for any prime `p` (partial progress toward gap 3;
  concrete Pasta instances still await primality proofs per Q4).
- **Simp attribute registration** (`proofs/LurkProofs/Field.lean`, `lurk_circuit`): Declares the
  dedicated `@[lurk_circuit]` simp attribute populated by `LurkProofs.Tactics`.

## [RG-3] Verify Cons gadgets and add tag-checked Ptr/cons combinators (2026-11-22)

- **Compositional pointer & cons specs** (`proofs/LurkProofs/Gadgets/Cons.lean`, `ptrHashSpec`,
  `consSpec`, `unconsSpec`, `unconsCheckedSpec`, `carSpec`, `carCheckedSpec`, `cdrSpec`; D6, D12):
  Verify that `consWith`/`unconsWith`/`unconsCheckedWith`/`carWith`/`carCheckedWith` abstract over
  any `hashPair` implementing `ptrHashSpec nativeHash`, that `Spec.advice` is excluded from every
  `Sound` theorem, and that `unconsCheckedWith_sound_uncond` / `carCheckedWith_sound_uncond` /
  `unconsChecked_sound_uncond` enforce `p.tag = consTag` unconditionally without assuming it in
  `pre`.
- **Pointer selection & equality** (`Lurk/Gadgets/Cons.lean`, `assertPtrEq`, `selectPtr`;
  `proofs/LurkProofs/Gadgets/Cons.lean`, `assertPtrEq_sound`, `selectPtrSpec`): Verify
  `selectPtrSpec` requires booleanity `cond = 0 ∨ cond = 1` in `pre` (2 constraints, 2 allocs) and
  `assertPtrEq` has unconditional soundness (2 constraints, 0 allocs).
- **Cons gadget API & backward compatibility** (`Lurk/Gadgets/Cons.lean`, `unconsWith`,
  `unconsCheckedWith`, `consWith`, `toyHashGadget`): Confirm `uncons`/`car` preserve exact PoC
  constraints/scopes/labels and total `none => #v[0, 0, 0, 0]` fallback, while `unconsCheckedWith`
  adds 1 constraint for `p.tag = consTag` and prepares for Poseidon substitution.

## [RG-2] Backfill review guide for historical commits (2026-11-20)

- **Historical backfill convention** (`docs/review-guide.md`, "Conventions"): Verify the
  `[<short-sha>]` tagging convention for pre-D15 commits backfilled below `RG-1` (keeping sequential
  `RG-<n>` tags and `Review-Guide: RG-<n>` trailers for commits from D15 onward).
- **High-leverage spec and soundness entries** (`docs/review-guide.md`, `a11d825`, `7528e04`,
  `119706b`, `8b52860`, `22275c8`, `2346e5a`, `bce7573`, `ee210ef`, `53b0eab`): Skim the backfilled
  entries for the runtime field/DSL core, compiler, gadgets, and `proofs/` package — these capture
  the top-level `Spec`/`Sound`/`Complete` boundary, unverified assumptions (`toBits` width, `select`
  booleanity, unguarded `uncons` tags, `toyHash`), unreviewed choices (I1–I10), and PoC gaps
  (gaps 1–4) that warrant human eyes.
- **Baseline docs and CI trust boundaries** (`docs/review-guide.md`, `92bc699`, `7a9db19`,
  `c1fcbec`): Skim the initial project-doc entry (requirements R1–R4, decisions D1–D13, choices
  I1–I10) and CI axiom-audit entries to confirm the overall trust boundary and backlog alignment.

## [RG-1] Add per-commit review guide requirement and documentation (2026-11-20)

- **Review-guide process and conventions** (`AGENTS.md`, "Review guide" section; `docs/review-guide.md`):
  Verify that the tagging scheme (`RG-<n>` headings paired with `Review-Guide: RG-<n>` commit
  trailers), newest-first ordering, priority categories, and response-blurb instructions match how
  you want to review agent commits.
- **Decision record** (`docs/decisions.md`, D15): Verify that D15 accurately captures the scope,
  rationale, and rejected alternatives for the review guide practice.

## [c1fcbec] Use lean-action built-in axiom-audit instead of inline Lean script (2026-11-20)

- **Built-in axiom audit on both packages** (`.github/workflows/ci.yml`, `runtime` and `proofs`
  jobs): Replaces the inline `sorryAx` script from `7a9db19` with `leanprover/lean-action@v1`'s
  `axiom-audit: "true"` on both jobs. Verify that `axiom-audit`'s default ruleset (rejecting
  `sorryAx` and non-standard axioms across `Lurk` and `LurkProofs`) matches your trust boundary and
  confirm whether future `@[extern]` primitives (D2) will need configuration.

## [7a910a2] Add project README (2026-11-19)

- **Top-level overview and status** (`README.md`): Quick sanity check that the project summary, PoC
  status claims, repository layout, and build/test commands match how you want the repository
  presented externally.

## [7a9db19] Add GitHub Actions CI workflow using lean-action (2026-11-19)

- **CI triggers and build gates** (`.github/workflows/ci.yml`, `runtime` and `proofs` jobs): Verify
  the workflow triggers (`push` to `main`, `pull_request`, `workflow_dispatch`), the use of
  `leanprover/lean-action@v1` (with Mathlib cache fetching), and the asymmetry in warning enforcement
  — `runtime` builds with `--wfail`, while `proofs` omits `--wfail` until it migrates to Lean's
  module system (I10; `docs/TODO.md`, B3).
- **Inline `sorryAx` check (superseded)** (`.github/workflows/ci.yml`, `Fail on sorry` step):
  Embedded a Lean script rejecting `sorryAx` across `Lurk` and `LurkProofs` (later replaced by
  `lean-action`'s built-in `axiom-audit` in `c1fcbec`).

## [7b8950b] Update design-note references in Lean module docstrings (2026-11-19)

- **Mechanical docstring citation update** (`Lurk/**/*.lean`, `proofs/LurkProofs/**/*.lean`):
  Updates `DESIGNS.md` and pre-confirmation P/Q references in 12 module docstrings to the split
  `docs/` files and settled IDs (D4, D6, D7, D9, D11, D12, R2, R4; `docs/poc-results.md`); no code
  or specification changes.

## [c50a132] Split DESIGNS.md into docs/ and move TODO.md (2026-11-19)

- **Documentation structure and routing rules** (`docs/README.md`, `AGENTS.md`): Verify that
  splitting `DESIGNS.md` by topic (`requirements.md`, `decisions.md`, `open-questions.md`,
  `poc-results.md`, `prior-art.md`, `log.md`, `TODO.md`) and the updated `AGENTS.md`
  entry-placement rules match how you want design context maintained.
- **Dropped TODO item** (`docs/TODO.md`): Confirm that dropping item A3 (a `CLAUDE.md` shim to
  auto-load `AGENTS.md`) alongside removing completed A2 was intentional.

## [33ba386] Document git commit guidelines and update design notes and TODO (2026-11-19)

- **Git commit policy** (`AGENTS.md`, "Git commits"; `DESIGNS.md`, D14 — moved to
  `docs/decisions.md` in `c50a132`): Verify that D14 and the commit rules (one logical change per
  commit, building and passing tests at every commit, imperative subject lines) reflect your
  intended workflow.

## [53b0eab] Add gadget refinement example for zero-test implementations (2026-11-19)

- **Spec-based refinement theorems** (`proofs/LurkProofs/Examples/Refinement.lean`,
  `isEqual_implements`, `isEqualNaive_implements`; D12, `docs/poc-results.md`): Verify that
  swapping `isZero` (2 constraints) for `isZeroNaive` (3 constraints) reuses `isEqualWith_implements`
  with no new parent proof (demonstrating refinement form 1 of D12), and note that `isEqual` is
  verified via `isEqualWith isZero` rather than its curried wrapper due to `Shape` unification
  limits (`docs/poc-results.md`).
- **Alternative implementation and proof scope** (`proofs/LurkProofs/Examples/Refinement.lean`,
  `isZeroNaive`, `isZeroNaive_implements`; `docs/poc-results.md`, gaps 1, 3): Confirm that
  `isZeroNaive` is a proof-only example (parameterized by `[FieldModel F]` rather than runtime
  `[PrimeField F]`) adding a redundant `assertBool b` constraint, and shares the project-wide
  verification gaps (no concrete Pasta `FieldModel` instance, gap 3; `Complete` not yet linked to
  the executable witness program, gap 1).

## [ee210ef] Verify isZero and compositional isEqualWith gadgets (2026-11-19)

- **Top-level gadget specs** (`proofs/LurkProofs/Gadgets/IsZero.lean`, `isZeroSpec`;
  `proofs/LurkProofs/Gadgets/IsEqual.lean`, `isEqualSpec`; `docs/open-questions.md`, I6, I7):
  Verify that both specs state the intended output relations (`b = if x = 0 then 1 else 0` and
  `b = if xy.1 = xy.2 then 1 else 0`) with trivial `pre` and `advice` assumptions (I7), polymorphic
  over arbitrary advice `H` and `[FieldModel F]` (I6).
- **Compositional proof interface** (`proofs/LurkProofs/Gadgets/IsEqual.lean`, `isEqualWith_sound`,
  `isEqualWith_complete`, `isEqualWith_implements`; D12; `docs/open-questions.md`, I8): Verify that
  the theorems abstract over any `isZero' : Lin F → Circuit F H (Lin F)` satisfying `isZeroSpec`
  without unfolding it (D12), using the uncurried `Both Single Single` input shape (I8).
- **Verification boundaries and gaps** (`proofs/LurkProofs/Gadgets/IsZero.lean`,
  `isZero_implements`; `docs/poc-results.md`, gaps 1–4): Note that these are the only verified
  gadgets so far (gap 4), that `Complete` reasons about `Honest` assignments over the op list
  rather than the compiled R1CS/witness program (gaps 1–2), and that no concrete field instantiates
  `FieldModel` yet (gap 3).

## [bce7573] Initialize proofs Lake package and FieldModel bridge (2026-11-19)

- **Proofs package isolation and configuration** (`proofs/lakefile.toml`, `proofs/lean-toolchain`,
  `proofs/LurkProofs.lean`; D4, D13; `docs/open-questions.md`, I10): Verify the separate
  `lurkProofs` package layout depending on `lurk` (`path = ".."`) and Mathlib `v4.36.0` (D4, D13)
  with `autoImplicit = false`, and note that Lean's module system is not yet enabled (I10).
- **`FieldModel` bridge and missing `toNat` laws** (`proofs/LurkProofs/Field.lean`, `FieldModel`,
  `PrimeField` instance; `docs/open-questions.md`, I5, I6): Verify how `FieldModel` bridges
  Mathlib's `Field` to the lawless runtime `PrimeField` (I5). In particular, check that `toNat`
  currently has no laws connecting it to field arithmetic or a modulus (fine for `isZero`/`isEqual`,
  but insufficient once `toBits` or range checks are verified) and that Mathlib's `0⁻¹ = 0` matches
  `PrimeField`'s convention.
- **No concrete `FieldModel` instance** (`proofs/LurkProofs/Field.lean`; `docs/poc-results.md`,
  gap 3; `docs/open-questions.md`, Q4): Confirm that theorems over `FieldModel` are not yet
  connected to the reference field or future Pasta fields; doing so requires proving the field laws
  and primality of the Pasta moduli (directly or via CompPoly, Q4).

## [e2fd49d] Add test suite for reference field, compiler, checker, and gadgets (2026-11-19)

- **Test driver setup** (`lakefile.toml`, `Tests/Main.lean`): Confirm wiring `Tests.Main` as the
  `lake test` driver (`testDriver = "tests"`), running 30 assertions over `Pasta.PallasScalar`.
- **Coverage of unverified components** (`Tests/Main.lean`, `demo`, `Store`, `brokenDouble`;
  `docs/poc-results.md`, gaps 2, 4; `docs/open-questions.md`, I9): Tests cover field identities,
  `Lin.toRow` cancellation, gadget happy/failure paths (including a forged `isZero` witness,
  `toBits` overflow, and `uncons` with `Store` advice and missing-advice failure), sibling scope
  renaming (I9), out-of-range variable rejection, and `brokenDouble` checker localization. Because
  the compiler (gap 2) and most gadgets (`mul`, `select`, `toBits`, `uncons`; gap 4) are not yet
  proved, verify whether any critical untested cases (e.g., `Pasta.VestaScalar`, `allocN` directly,
  or wrong `pub.size`) warrant coverage.

## [2346e5a] Add tagged pointer and cons-cell advice gadgets (2026-11-19)

- **Pointer shape and advice capability** (`Lurk/Gadgets/Cons.lean`, `Ptr`, `Shape Ptr`,
  `HasConsPreimage`, `consTag`; D6, D13; `docs/open-questions.md`, I3, I8): Verify the `Ptr`
  structure (`tag`, `hash`; D13, I8) and the `HasConsPreimage H F` advice capability class (D6),
  including the total-closure fallback where missing advice (`none`) yields four zeros via
  `allocN 4` (I3, D13) so the hash constraint fails cleanly in the checker.
- **Stand-in hash and unguarded tag assumption** (`Lurk/Gadgets/Cons.lean`, `toyHash`,
  `toyHashGadget`, `uncons`, `car`; `docs/open-questions.md`, Q5): Confirm that
  `toyHash`/`toyHashGadget` (a 3-constraint degree-5 polynomial) is strictly a non-collision-resistant
  stand-in for Poseidon (see Q5 for modelling collision resistance), and verify the contract that
  `uncons` and `car` do *not* constrain `p.tag = consTag` — callers must enforce the tag check.
- **Unverified gadgets** (`Lurk/Gadgets/Cons.lean`, `toyHashGadget`, `uncons`, `car`;
  `docs/poc-results.md`, gap 4): None of these gadgets have `Spec`s or soundness/completeness proofs
  yet; `toyHashGadget` and `uncons` are exercised by tests only, and `car` is neither verified nor
  directly tested.

## [22275c8] Add core arithmetic, comparison, and bit-decomposition gadgets (2026-11-19)

- **Core gadget constraints and unguarded preconditions** (`Lurk/Gadgets/Basic.lean`, `assertEq`,
  `assertBool`, `mul`, `square`, `isZero`, `select`; D10): Check the R1CS constraints and witness
  hints (D10), especially that `select` assumes `cond` is already boolean (`0` or `1`) and is
  unsound otherwise, and that `isZero`'s witness generator calls `(x.eval env)⁻¹` unconditionally,
  relying on `PrimeField`'s total `Inv` convention (`0⁻¹ = 0`) so it does not fail on zero.
- **Compositional `isEqualWith` API** (`Lurk/Gadgets/Basic.lean`, `isEqualWith`, `isEqual`;
  `docs/open-questions.md`, I8; `docs/poc-results.md`): Verify the higher-order `isEqualWith`
  signature taking an explicit pair `Lin F × Lin F` (rather than curried arguments) to keep `Shape`
  inference working in proofs (I8; `docs/poc-results.md`).
- **`toBits` bit-width soundness boundary** (`Lurk/Gadgets/Bits.lean`, `toBits`, `pow2`;
  `docs/poc-results.md`, gap 4): Verify the `k + 1` constraints (booleanity plus `∑ bᵢ 2ⁱ = x`) and
  the unguarded soundness assumption that `2^k` must not exceed the field modulus — nothing enforces
  that `k` is below the field bit length or checks `< p` for full-width decompositions, and the hint
  relies on `PrimeField.toNat` returning the canonical representative (gap 4).
- **Unverified gadgets** (`Lurk/Gadgets/Basic.lean`, `Lurk/Gadgets/Bits.lean`;
  `docs/poc-results.md`, gap 4): Only `isZero` and `isEqualWith` are verified in `proofs/`;
  `assertEq`, `assertBool`, `mul`, `square`, `select`, and `toBits` are currently tested only.

## [7e14b75] Add constraint checker and scope size report (2026-11-19)

- **Constraint checker and failure format** (`Lurk/Circuit/Check.lean`, `Failure`,
  `Compiled.failures`, `Compiled.check`; D11): Verify that `check` reporting every unsatisfied
  constraint (rather than stopping at the first) with global index, scope path/local index/label,
  and `PrimeField.toNat`-formatted `a`, `b`, `c` values matches your debugging expectations.
- **Per-scope size report** (`Lurk/Circuit/Check.lean`, `ScopeNode.render`, `Compiled.report`; D9,
  D11): Renders an indented table of inclusive (`total`) per-scope `constraints`, `allocs`,
  `nnz A/B/C`, and `lin nodes`, plus variable counts. Confirm whether inclusive totals alone
  (without `own`-only columns) give enough signal to spot `Lin` tree blow-up and constraint
  hotspots.

## [8b52860] Add R1CS compiler and witness generator (2026-11-19)

- **Nova R1CS layout and unverified normalization** (`Lurk/Circuit/Compile.lean`, `R1CS`, `Var.col`,
  `oneCol`, `R1CS.assemble`, `Lin.toRow`, `Row.eval`; D13; `docs/poc-results.md`, gap 2): Encodes
  `z = (aux, 1, pub)` (`aux i ↦ i`, constant `1 ↦ numAux`, `pub i ↦ numAux + 1 + i`) and normalizes
  `Lin` trees into sorted, merged, zero-filtered sparse rows. Confirm the `z` layout matches Nova,
  and note that equivalence of `Row.eval` to `Lin.eval` is tested only, not proved (gap 2).
- **Compilation checks, scope tree, and sibling renaming** (`Lurk/Circuit/Compile.lean`,
  `compileOps`, `Circuit.compile`, `Lin.inRange`, `ConstraintInfo`, `Stats`, `ScopeNode`; D11;
  `docs/open-questions.md`, I2, I9): Rebuilds the scope tree from flat `enter`/`exit` markers (I2),
  rejects unbalanced scopes or out-of-range variables via `Except String`, and silently renames
  duplicate sibling scopes (`name`, `name[1]`, …; I9). Confirm you want automatic sibling renaming
  instead of an error, and note `Lin.inRange` validates indices against final `numAux` rather than
  allocation order.
- **Witness execution and array-backed `Env`** (`Lurk/Circuit/Compile.lean`, `WitStep`,
  `Env.ofArrays`, `Compiled.witgen`, `Compiled.assignment`; `docs/open-questions.md`, I4;
  `docs/poc-results.md`, gap 1): Runs generators in allocation order over `Env.ofArrays pub aux`,
  where out-of-bounds indices silently read as `0` (so a generator reading a not-yet-allocated
  variable reads `0` instead of failing). Note that linking `witgen` to `Honest` is unproved
  (gap 1).

## [119706b] Add circuit semantics and gadget specification interface (2026-11-19)

- **Operational semantics predicates** (`Lurk/Circuit/Semantics.lean`, `ConstraintsHold`, `Honest`;
  `docs/open-questions.md`, I2; `docs/poc-results.md`, gap 1): `ConstraintsHold` conjoins
  `a.eval env * b.eval env = c.eval env` over `enforce` ops while ignoring scope markers (I2).
  `Honest h env n ops` equates each allocated `env.aux` slot with its generator evaluated on `env`
  itself — check carefully that `Honest` does not enforce causal ordering (generators reading only
  earlier variables), leaving the link to executable `witgen` as gap 1.
- **Top-level gadget specification and correctness boundary** (`Lurk/Circuit/Spec.lean`, `Spec`,
  `Sound`, `Complete`, `Implements`; D12; `docs/open-questions.md`, I7): Verify the core ZK
  verification contract: `Spec` separates `pre`, `advice` (assumed only in `Complete`, never in
  `Sound`, since a malicious prover is unbound by advice; I7), and `post`; `Sound` quantifies over
  arbitrary starting index `n`, assignment `env`, and input wires `x`; and `Complete` concludes
  `ConstraintsHold` (yielding `post` via `Sound`).
- **Wire-container `Shape` class** (`Lurk/Circuit/Spec.lean`, `Shape`, `Single`, `Both`,
  `evalShape`; D13; `docs/open-questions.md`, I8): Introduces `Shape` to map `Lin.eval` uniformly
  over wire containers in `Sound`/`Complete`. Confirm this departure from D13 (which deferred a
  generic class) and note the ergonomics constraint in `docs/poc-results.md` (verified gadgets must
  take one argument of an explicit shape type for unification).

## [7528e04] Add linear combinations and circuit builder monad (2026-11-19)

- **Variables, assignments, and `Lin` expression trees** (`Lurk/Circuit/Lin.lean`, `Var`, `Env`,
  `Lin`, `Lin.eval`, `Lin.size`; D8, D9, D13; `docs/open-questions.md`, I4): `Env F` represents
  assignments as total functions `pub`/`aux : Nat → F` (I4, keeping array bounds out of proofs),
  and `Lin F` is an unnormalized expression tree with structurally recursive `eval` (D9) and `size`
  for blow-up reporting. Confirm this wire and assignment model.
- **Flat operation IR and allocation primitives** (`Lurk/Circuit/Basic.lean`, `Op`, `alloc`,
  `allocN`, `enforce`, `scope`; D6, D7, D13; `docs/open-questions.md`, I2, I3): `Op F H` uses flat
  `enter`/`exit` scope markers instead of a nested tree (I2) and provides both single `alloc` and
  batched `allocN` (I3) with total witness closures `H → Env F → …` (D6, D13). Confirm these
  primitives and their signatures.
- **Builder monad representation** (`Lurk/Circuit/Basic.lean`, `Circuit`, `Circuit.bind`,
  `allocCount`; D7; `docs/open-questions.md`, I1): `Circuit F H α := Nat → α × List (Op F H)`
  computes the next free auxiliary index from `allocCount` rather than threading a separate counter
  (I1). Confirm the O(size × nesting depth) one-time build cost is an acceptable trade-off for
  eliminating counter-disagreement invariants.

## [a11d825] Initialize runtime Lake package and field layer (2026-11-19)

- **Runtime Lake package and toolchain** (`lakefile.toml`, `lean-toolchain`, `lake-manifest.json`,
  `Lurk.lean`; D4; `docs/open-questions.md`, I10): Dependency-free `lurk` package pinned to
  `leanprover/lean4:v4.36.0` with `autoImplicit = false`. Confirm the package boundary (no Mathlib,
  D4) and note I10 (Lean's module system is not yet enabled).
- **Lawless operational `PrimeField` boundary** (`Lurk/Field/Basic.lean`, `PrimeField`,
  `PrimeField.toNat`, `PrimeField.decEq`; D4; `docs/open-questions.md`, I5, I6): Defines the
  runtime field interface (`0`, `1`, `+`, `-`, `neg`, `*`, `inv`, `NatCast`, canonical `toNat`, and
  `[instance_reducible, instance]` `decEq`) with no algebraic laws (laws live in `FieldModel` in
  `proofs/`, I6). Verify the documented `0⁻¹ = 0` convention for witness generators and whether the
  operation set covers everything fast fields and gadgets will need.
- **Reference Pasta fields and moduli** (`Lurk/Field/Reference.lean`, `Fp`, `Fp.inv`, `Pasta.p`,
  `Pasta.q`, `Pasta.PallasScalar`, `Pasta.VestaScalar`; `docs/poc-results.md`, gap 3): Double-check
  the hardcoded hex moduli `Pasta.p` and `Pasta.q` and the scalar-field pairing
  (`PallasScalar := Fp q`, `VestaScalar := Fp p`). Note that `Fp.inv` uses Fermat's little theorem
  (`a ^ (p - 2)`) assuming primality without a proof, and no `FieldModel` instance exists yet
  (gap 3).

## [92bc699] Add project documentation, design notes, and gitignore (2026-11-19)

- **Project specification and fixed constraints** (`PROJECT.md`): Verify the prose goals and
  cryptographic constraints (minimal Lisp/lambda-calculus Lurk VM, Nova over the Pallas/Vesta curve
  cycle, fast `UInt64`-limb Montgomery field arithmetic, parallel Pippenger MSM, and formally
  verifiable R1CS circuit DSL).
- **Requirements and settled architectural decisions** (`DESIGNS.md`, R1–R4, D1–D13 — split into
  `docs/requirements.md` and `docs/decisions.md` in `c50a132`): Validate that the settled
  requirements (R1–R4) and design decisions — especially rolling a custom R1CS DSL (D1, D7–D9), the
  `@[extern]` trust boundary (D2), the Mathlib-free runtime split (D4), typed advice capabilities
  (D6), and the `Spec`/`Sound`/`Complete` verification and refinement model (D12) — accurately
  record what was agreed.
- **Unreviewed implementation choices** (`DESIGNS.md`, I1–I10 — moved to `docs/open-questions.md`
  in `c50a132`): These ten PoC choices (builder state I1, flat scope markers I2, multi-alloc I3,
  functional `Env` I4, lawless `PrimeField` I5, `FieldModel` bridge I6, three-part `Spec` I7,
  `Shape` class I8, sibling-scope renaming I9, no Lean module system I10) are marked **Implemented,
  not reviewed** and need confirmation or revision (`docs/TODO.md`, B1).
- **PoC verification gaps, open questions, and roadmap** (`DESIGNS.md`, "Proof of concept: results"
  / "Gaps between what is proved and what runs", Q4, Q5, Q7; `TODO.md` — moved to
  `docs/poc-results.md`, `docs/open-questions.md`, and `docs/TODO.md` in `c50a132`): Review the
  four documented gaps between proved theorems and execution, the open questions (Q4 field proof
  model, Q5 hash collision resistance, Q7 build order), and the proposed roadmap ordering in
  `TODO.md`.
- **Baseline agent instructions** (`AGENTS.md`, `.gitignore`): Check the initial design-led
  workflow rules, entry-status discipline, and no-Mathlib runtime rule (later updated in `33ba386`
  and `c50a132`).
