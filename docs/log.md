# Design log

Chronological log of sessions that changed the design.

- 2026-11-19. Surveyed existing Lean circuit DSLs and decided to write our own (D1). Matej set
  requirements R1 to R4, the extern policy (D2) and the documentation practice (D3). Proposals P1 to P6
  and questions Q1 to Q6 were written in response.
- 2026-11-19. Matej confirmed the Mathlib-free runtime (P6 became D4) and the field plan (Q6 became
  D5), then chose the typed advice parameter with capability classes (Q2 became D6).
- 2026-11-19. Matej confirmed P1 to P5, the proof-of-concept scope (P7), the working defaults (P8)
  and the expression tree for linear combinations (Q1). These became D7 to D13.
- 2026-11-19. The proof of concept was written and passes its tests and proofs. Implementation
  choices I1 to I10, the results and four gaps are recorded above. Q7 (what to build next) is open.
- 2026-11-19. Matej listed next steps: evaluate `lean4-scalar-arrays`, explore `grind` and `SymM`
  for proof automation, polish the proof of concept after his review, start committing, and split
  `DESIGNS.md` into `docs/`. They are in `TODO.md` with further items. None is started.
- 2026-11-19. Matej set the git history practice (small commits with clear separation of concerns,
  D14) and asked to add it to `AGENTS.md`. Committed the existing documentation, runtime package,
  tests, and proofs package as a series of incremental commits.
- 2026-11-19. Split `DESIGNS.md` into topic files under `docs/`, moved `TODO.md` to `docs/TODO.md`,
  and updated `AGENTS.md` and Lean module docstrings to match.
- 2026-11-20. Matej introduced the per-commit review guide practice (D15): created
  `docs/review-guide.md` with sequential `RG` tags per commit, updated `AGENTS.md` with review-guide
  and response-blurb instructions, and linked it from `docs/README.md` and `README.md`.
- 2026-11-22. Extended `FieldModel` directly with prime-field `modulus`/`toNat` laws and a `ZMod p`
  reference instance (I11).
- 2026-11-22. Added spec-first `Spec.Sound`/`Complete`/`Implements`, expanded `Shape` combinators,
  and introduced non-vacuous `AssertSpec` for assertion gadgets (I12; completed C3).
- 2026-11-22. Implemented dual-tool `Lin` blow-up mitigation (`Lin.compact`, `materialize`,
  `Compiled.blowupWarnings`) and switched `Lin.toRow` to `List.mergeSort` (I13; completed B8).
- 2026-11-22. Formalized causal witness generation (`OpsCausal`/`GadgetCausal`) and proved
  `Compiled.witgen` produces `Honest` assignments (I14; closed TODO B4 / PoC gap 1).
- 2026-11-22. Verified `Lin.compact`, `Lin.toRow`, `compileOps`, and end-to-end `R1CS.isSat`
  soundness/completeness (closed TODO B5 / PoC gap 2).
- 2026-11-22. Migrated both `lurk` and `lurkProofs` (all 48 `.lean` files) to Lean's `module`
  system and enabled `--wfail` on `proofs/` in CI (superseded I10; closed TODO B3).
- 2026-11-22. Confirmed circuit audit decisions D16–D21 (covering AUD-4, AUD-1, AUD-3, AUD-5, AUD-7,
  and AUD-9; revising I5 and I11), recorded I15 (raw `pubInput i` / separate `numPub` from AUD-16
  for E5), and deferred AUD-17 to the R4 optimization workflow.
- 2026-11-22. Bound the single-field NIFS transcript to a caller-supplied `ppDigest` (SAFE pattern
  `[.absorb 16, .squeeze 1]`, `I16`), added the checked NIFS verifier that asserts only the
  prover-supplied points (`I17`, AUD-6) and `Transcript.absorbLimbs` (finishes AUD-10).
- 2026-11-22. Implemented and verified the cycle-aware Nova folding verifier (`cycleNova*`, D17,
  AUD-1, `I18`) folding `arity` non-native `Limbs k` public inputs modulo `m` with `assertLimbsCanonical`,
  SAFE `novaCycleNIFSIOPattern`, and an explicit no-wrap condition for `u' = u₁ + r`.
- 2026-11-22. Completed full circuit audit remediation (`AUD-1`–`AUD-16`, `RG-38`–`RG-63`): added
  `PrimeField.modulus` + `Op.fail`/`guard` (`D16`), `O(N)` `Array`-accumulator `Circuit` (`I1`),
  `R1CS.isSat` size checks & scope-name validation (`AUD-16`), `DomainTag` + SAFE `Transcript` +
  non-empty sponge + `ppDigest` binding (`D18`, `I16`), safe tag-checked `uncons` (`D19`), canonical
  infinity & Mathlib `WeierstrassCurve.Affine.Point` homomorphism (`D20`), Neptune Grain-LFSR /
  Cauchy-MDS Pasta Poseidon parameters + KATs + `PoseidonParams.Valid` bijectivity (`D21`), canonical
  `limbsMulMod` + missing non-native arithmetic (`AUD-2`, `AUD-10`), cycle-aware Nova verifier
  (`D17`, `I18`), deduplicated combinators & unambiguous gadget names (`AUD-13`, `AUD-15`), `Verified`
  bundles + split `Causality/*` coverage with end-to-end `Fp p` `R1CS.isSat` theorems (`AUD-8`),
  and updated design documentation (`RG-63`, `AUD-17` deferred to R4).
- 2026-11-22. Matej completed review of implementation choices I1 to I18 (closed TODO B1);
  confirmed as decisions D22 to D39.
- 2026-11-22. Evaluated `fgdorais/lean4-scalar-arrays` (closed TODO D2) and confirmed D40 (4-limb
  `Limbs4` struct + single `@[extern]` `mulHi`, rejecting `lean4-scalar-arrays` for single field
  elements) and D41 (resolving Q4: direct `ZMod p` field proofs and self-contained primality
  certificates; surveyed `b-mehta/PrimeCert`).
- 2026-11-22. Completed fast Pasta fields & concrete proof discharge (`RG-66`–`RG-71`, closing TODO
  D1–D4, C5, E1, and PoC gap 3): implemented 4-limb `UInt64` Montgomery `PallasFp`/`VestaFp` with
  single `@[extern]` `mulHi`, benchmarked 1.9–4.1× faster than CompPoly8 and 6.6–77× faster than
  `Nat` `Fp` (adopting 4-limb per D5 and keeping CompPoly8 as a 3-way oracle in `lake test`), proved
  `Nat.Prime Pasta.p`/`Pasta.q` via kernel-checked Lucas/Pratt certificates, constructed `FieldModel`
  for `PallasFp`/`VestaFp` (`rfl` runtime `PrimeField` agreement), and discharged `PoseidonParams.Valid`
  and `Function.Bijective` for all four concrete Neptune Pasta sets on both `Fp` and `PallasFp`/`VestaFp`.
- 2026-11-22. Settled design decisions for native Pasta curves & MSM (`E2`–`E3`): D42 (fast Jacobian
  $a = 0$ PoC with deeper curve/MSM optimization deferred to TODO E6), D43 (signed-bucket Pippenger
  with `Task.spawn` window parallelism), D44 (pure-Lean Neptune Poseidon try-and-increment Pedersen
  generators), and D45 (differential-test `E2`/`E3` first; defer formal proofs to TODO E7 after E4).
- 2026-11-22. Matej confirmed implementation choices I19–I21 from E2–E3 as decisions D46–D48.
- 2026-11-22. Settled design decisions for Nova (`E4`): D49 (scope `E4` to Pallas/Vesta cycle
  `RecursiveSNARK` IVC; defer Spartan/IPA `CompressedSNARK` to TODO `E8`), D50 (blinded Pedersen
  commitments via `commitBlinded` from the start), D51 (resolve tracked public-input allocation
  `D36` at the start of `E4`), and D52 (reuse verified `cycleNovaNIFSVerifyCheckedCompact` + verify
  new augmented-circuit helpers; end-to-end test native `RecursiveSNARK`).
- 2026-11-22. Implemented native Pasta curves, parallel signed-bucket Pippenger MSM, and Pedersen
  commitments (`RG-73`–`RG-77`, closing TODO E2–E3): added Tonelli-Shanks `sqrt`/`sqrtCanonical`
  (I19) to `PallasFp`/`VestaFp`, native Jacobian `a = 0` curves (`Lurk/Curve/Pasta.lean`),
  `Task.spawn` parallel signed-bucket Pippenger MSM (`Lurk/Curve/MSM.lean`, I21; 70.35 ms for `2^16`
  points, 8.19× parallel speedup), and Neptune Poseidon try-and-increment Pedersen generators/commits
  (`Lurk/Curve/Pedersen.lean`, domain tags in `DomainTag.lean`, I20), with differential tests
  (`781/781` checks) and baseline benchmarks recorded in `docs/poc-results.md`.
- 2026-11-22. Completed Nova `RecursiveSNARK` (IVC) on the Pallas/Vesta cycle (`RG-81`–`RG-90`,
  closing TODO E4 and resolving D36 per D49–D52): added tracked public-input allocation (`PubShape`/
  `PubCircuit` in `Lurk/Circuit/PubInput.lean`, `Lurk/Gadgets/PubInput.lean`, and verified in
  `proofs/LurkProofs/PublicInput.lean`, I22), native Relaxed R1CS with blinded Pedersen witnesses
  (`Lurk/Nova/RelaxedR1CS.lean`, D50), cycle-aware native NIFS matching
  `cycleNovaNIFSVerifyCheckedCompact` bit-for-bit (`Lurk/Nova/NIFS.lean`), dual-field parallel
  `t = 5` SAFE Poseidon `ppDigest` (`Lurk/Nova/Digest.lean`, I24), domain tags (`"IVCS"`, `"PPDG"`)
  and verified augmented-circuit helper gadgets (`Lurk/Nova/AugmentedGadgets.lean`,
  `proofs/LurkProofs/{Gadgets,Causality}/NovaAugmented.lean`, I23), Primary (`VestaFp`/Pallas,
  28,428c) and Secondary (`PallasFp`/Vesta, 28,208c) augmented step circuits
  (`Lurk/Nova/Augmented.lean`), end-to-end `PublicParams` and `RecursiveSNARK.{proveStep,verify}`
  (`Lurk/Nova/IVC.lean`, I25), and `Tests/NovaBench.lean` (~223 ms/step blinded recursive prove,
  ~170 ms verify, `1,142/1,142` passing `lake test` checks, zero `sorry` / zero warnings).
- 2026-11-23. Completed full Nova protocol and security audit against the Nova paper and
  `microsoft/Nova` (`docs/audit-2026-11-23.md`, `AUD-18`–`AUD-25`, `RG-91`): verified core
  `RecursiveSNARK` IVC soundness and recorded follow-up items in `docs/TODO.md` (`C6`) and audit
  notes on `I23`–`I25` in `docs/open-questions.md` (`AUD-18` state-hash ZK blinding salt `r_i` for
  `E8` and `AUD-19` commitment-key/`arity` binding in `computePPDigest` awaiting Matej's decision).
- 2026-11-23. Settled full design for the Lurk language, frontend, backend CEK/pointer VM, R1CS step
  circuit, and verification suite (`E5`, `RG-92`): recorded requirements `R5`–`R11` and decisions
  `D53`–`D60` (revising `D13` for `fgdorais/lean4-parseit` `v1.0.0`, closing `Q5` via deterministic
  `neptuneVestaT5` collision extraction, and adding `E9` in `TODO.md` for future probability-monad
  cryptographic modelling) and wrote the standalone blueprint `docs/lurk-design.md`.
- 2026-11-23. Completed milestone `E5` (`E5a`–`E5f`) plus the `lean4-cli` Lurk CLI (`RG-93`–`RG-102`,
  closing TODO `E5`): implemented `ParseIt` (`v1.0.0`) parser, `[lurk_sexp| ...]` / `[lurk| ...]`
  DSL, shared `SurfaceSExpr` elaborator, tree CEK machine & `evalFuel`, `BigStep ≃ CEK*` adequacy,
  6-wire pointer VM (`Tag`, `Store`, `PointerStep`), verified conditional & zero-gated `U64` VM
  gadgets, 16,452-constraint relocatable `lurkStepCircuit` (`0 blowupWarnings`) with end-to-end
  Pallas/Vesta Nova `RecursiveSNARK` proofs (`Tests/LurkNovaIVC.lean`), full `PoseidonCollision`
  extraction and compiled `R1CS.isSat` step soundness/completeness/`BigStep` bridge proofs
  (`proofs/LurkProofs/VM/{Collision,CircuitGadgets,StepOps,StepRules,StepSoundness}.lean`, zero
  `sorry`, standard Lean axioms only), and the `lurk` CLI & REPL (`Lurk/CLI.lean`, `Main.lean`,
  `Tests/LurkCLI.lean`), recording `I26` (`ShortSyms` `≤ 93`-byte symbol boundary) and `I27`
  (`lean4-cli` `v4.36.0` CLI) with `1,419/1,419` passing `lake test` checks.
- 2026-11-23. Matej confirmed/resolved `I22`–`I27` and audit decisions `AUD-18`/`AUD-19`/`F6` as
  settled decisions `D61`–`D66`: confirmed `PubShape`/`PubCircuit` (`D61`), 250-bit IVC state hash
  + per-step blinding salt `r_i` for `C6` (`D62`, `AUD-18`), fast pure-Lean byte-hashed `ppDigest`
  binding `arity` and full commitment keys (`D63`, superseding `I24` and resolving `AUD-19`/`AUD-24`/`F6`),
  cycle role/`evalStep`/`BlindingSchedule` (`D64`), `ShortSyms` `≤ 93`-byte boundary (`D65`), and
  `lean4-cli` CLI/REPL (`D66`).
- 2026-11-23. Landed `F6` / `D63` (`AUD-19`/`AUD-24`, `RG-106`): replaced streaming `t = 5`
  Poseidon `computePPDigest` with pure-Lean parallel SHA-256 tree hashing (`Lurk/Nova/Digest.lean`,
  `I28`) binding `arity`, shapes, and full `ckPrimary`/`ckSecondary` generators (`23,525 ms → 87.4 ms`,
  269× faster; Lurk setup `24.64 s → 1.19 s`), and encapsulated `PublicParams` (`private mk`,
  `fromComponents`, `fromPrecomputed`, `isValid` in `Lurk/Nova/IVC.lean`, `I29`).
- 2026-11-23. Landed `F3` (`RG-107`–`RG-109`): accelerated Nova prover with zero-RC register-unboxed
  4-limb parallel SpMV, fused dual-vector `computeCrossTermAndSatFast`, `@[specialize]` `witgen`/
  `Lin.eval`/compile, Twin-MSM (`commW`+`commT` overlap), async witness folds, overlapped `evalStep`,
  parallel `setupWithAdvice`, and 3-way parallel `verify` + concurrent `isSatRelaxed` `commW`/`commE`
  (SpMV `198.9 ms → 21.1 ms` [9.4×], Nova `cubicStep` `222.9 ms → 126.9 ms`, Lurk `~362 ms →
  ~171–199 ms/step`, Lurk `verify` `~207 ms → ~111 ms`). Evaluated streaming `PointerStep`/`Store`
  ahead of Nova and rejected it (NO-GO: `ptrRun` is `0.02%` of proving time; shared read-only `Store`
  is faster).
- 2026-11-23. Landed `F2` (`RG-110`, `I30`): modular per-block Poseidon & `U64` bit-decomposition
  slot pooling in `lurkStepCircuit` (`Lurk/VM/{CircuitGadgets,StepCircuit}.lean`), shrinking the
  Lurk step circuit from `16,452c → 5,234c` (`3.14×` smaller, >2× below `lurk-beta`'s `10,973c`,
  `0 blowupWarnings`) while preserving full compiled `R1CS.isSat` soundness, completeness, causality,
  and `BigStep` bridge proofs.
- 2026-11-23. Landed `F4` (`RG-111`, `I31`): verified `rc > 1` multi-frame batching
  (`lurkMultiStepBody`, `ptrRunCheckpoints` `zNext?` wiring, `lurkMultiStepBody_verified` /
  `lurkMultiStep_compile_sound` / `complete` / `BigStep` proofs in `StepSoundness.lean`). At
  `rc = 10`, `lurkStepCircuit` is `52,340c` (`2.08×` smaller than `lurk-beta`'s `109,127c`) and
  total 668-step proving drops from `242.1 s` to `18.83 s` (`28.18 ms/step`, `12.8×` faster).
- 2026-11-23. Landed `F1` / `C4` (`AUD-17`, `RG-112`, `I32`): verified run-collapsed `Bits`
  (`lessThanConstFast`/`toBitsCanonicalFast`), single-pass `assertLimbsCanonicalFast` & super-column
  `limbsMulAddModFast` (`NonNative`), and canonical doubling + 3-bit signed odd-digit windowed
  `scalarMulBitsFast` (`Curve`), shrinking `cycleNovaNIFSVerifyCheckedCompact` `22,652c → 11,104c`
  (`-51.0%`) and total Nova folding overhead `59,009c → 35,217c` (`-23,792c`, `-40.3%`) with all
  `Spec`/`AssertSpec`/`GadgetCausal`/`Verified` proofs preserved (zero `sorry`, standard axioms).
- 2026-11-23. Landed `E6` (`RG-114`–`RG-115`, `I33`–`I34`): branchless `Limbs4` reduction, dedicated
  `montSqr`, 4-bit sliding-window `inv`/`sqrt` addition chains (`inv` `6.73 → 4.91 µs`, `sqrt`
  `10.8 → 7.4 µs`), flat 12-`UInt64` `Jacobian` (`1.10×–1.14×` Rust), and zero-alloc `ByteArray` +
  `FlatXYZZ` parallel Pippenger MSM + pre-packed `GeneratorParams.packedBases` (beating Rust
  `pasta_curves` sequentially at all sizes and reaching `23.24 ms` quiet vs. Rust `rayon` `26.33 ms`
  at `2^16`, **2.57× faster**), preserving all `PastaField.lean` proofs.
- 2026-11-23. Landed `F5a` (`RG-116`, `I35`): verified 4-hop variable lookup in `CEK.step?`,
  `ptrStep`, and `stepVarLookup` (`Lurk/Lang/CEK.lean`, `Lurk/VM/{PointerStep,StepCircuit}.lean`,
  `proofs/LurkProofs/{Lang/BigStep,VM/StepRules,VM/StepSoundness}.lean`), cutting total benchmark
  steps `668 → 535` (`-19.9%`) and `rc = 10` proving to `8.89 s` (`27.2×` faster than the `242.1 s`
  baseline) while preserving `D55`–`D58` and the `BigStep` relation.
- 2026-11-24. Security audit of all circuits, specifications and cryptographic implementations at
  `ddcebe4` ([audit-2026-11-24.md](audit-2026-11-24.md), `AUD-26`–`AUD-37`, `TODO.md` C7). Arithmetic
  (fields, curves, MSM, SHA-256, linear algebra, Fast gadgets, CEK vs. pointer VM) tested correct
  against independent references. One High finding (`AUD-26`: `open` accepts non-value commitment
  payloads, so false statements verify) and three Medium (`AUD-27`: `PoseidonCollision` is provable
  and `CommitHashInjective` refutable, revisiting `D60`; `AUD-28`: `packedBases` not bound by
  `ppDigest`; `AUD-29`: no claim-level verifier, partial runs print `VERIFIED`). `AUD-18`, `AUD-20`–
  `AUD-23` remain open. No code was changed.
- 2026-11-24. Completed the `AUD-31` step-circuit ↔ Nova composition proofs (`RG-144`, `I36`):
  `proofs/LurkProofs/VM/NovaComposition.lean` proves `LawfulStepCircuit` for `lurkStepCircuit` and
  `lurkMultiStepCircuit rc` and connects `verifyClaim*` / `verifyErrorClaim*` to `BigStep` in both
  directions. Completeness uses the new honest-trace contract `ExactHonestStep` instead of
  `StepDeterministic`. `PedersenHomomorphic` is still a hypothesis of the completeness theorems.
- 2026-11-24. Closed both security audits ([audit-2026-11-23.md](audit-2026-11-23.md) `AUD-18`–
  `AUD-25` and [audit-2026-11-24.md](audit-2026-11-24.md) `AUD-26`–`AUD-37`) and completed `E7`
  across `RG-118`–`RG-145`: implemented `D62` per-step IVC state-hash salt (`RG-125`), `D39` step-
  count guard (`RG-123`), `LawfulStepCircuit` + `validateNoPub` (`RG-124`), checked MSM/Pedersen/
  R1CS/NIFS/IVC entrypoints + `private mk` `GeneratorParams` + `< 2^64` bounds (`RG-119`–`RG-120`,
  `RG-128`, `RG-131`), `DomainTag` registry proofs + `D69` SAFE `IOPattern` tracking (`RG-118`,
  `RG-129`), `limbsMulAddModGrouped` guards + Fast/MSM/`mulHi` oracle tests (`RG-126`–`RG-127`),
  `D67` lazy value well-formedness checks (`6,228c`, `RG-134`), `AUD-32` runtime `ShortSyms`/
  `WellFormed` enforcement (`RG-135`), `D68` public `LurkProof` split + verified `reifyVal` +
  claim-bound verifiers + fail-closed fuel exhaustion (`RG-139`–`RG-140`), `D60` revised
  finite-query `HasLane1Collision` (`RG-143`), full formal verification of Pasta `sqrt`, curves,
  MSM/Pedersen, Nova `Augmented`/`RelaxedR1CS`/`NIFS`/`IVC`/`PedersenBridge`, `reifyVal`, and
  Lurk-in-Nova composition (`RG-122`, `RG-130`, `RG-132`–`RG-133`, `RG-136`–`RG-138`, `RG-141`,
  `RG-144`), and final `AUD-37` runtime/doc sync (`RG-142`, `RG-145`; 1,618/1,618 `lake test`
  checks, 4,377 proof jobs, zero `sorry`, standard Lean axioms only).
- 2026-11-24. Matej confirmed all 9 pending implementation choices `I28`–`I36` as settled decisions
  `D70`–`D78` (`RG-146`), clearing `docs/open-questions.md`.
- 2026-11-24. Completed proof-maintenance cleanup `C8` (`RG-147`, follow-up to `D78` / `RG-144`):
  lifted `ExactHonestStep` into `Nova/{StepContract,Augmented,IVC}.lean`, refactored
  `RecursiveSNARK.{init,step,proveSteps}_complete` and `NovaComposition.lean` Section 4 as short
  corollaries of `RecursiveSNARK.*_complete_exact` (deleting ~1,130 duplicated lines), and wired
  `PedersenBridge.lean`'s `proveSteps_complete_exact_of_generators` so the top-level Lurk-in-Nova
  completeness theorems no longer take abstract `PedersenHomomorphic` hypotheses.
- 2026-11-25. Settled full design for Nova `CompressedSNARK` via zero-knowledge Spartan + IPA (`E8`,
  `RG-148`): recorded decisions `D79`–`D83` (random-instance `RelaxedNIFS` folding + per-cycle IVC
  blinding + MSB-first split-`Z` Spartan + shared-point batched blinded Schnorr ZK-IPA, power-of-two
  `ipaKeySize` + `DomainTag` `U_ipa` derivation, off-circuit SHA-256 `ByteTranscript`, algebraic
  `proofs/` scope vs. `E9` probabilistic rewinding, and 33-byte point-compressed serialization +
  `LurkCompressedProof` + CLI `--compress` + `lurk-beta` benchmarks) and wrote the standalone
  implementation blueprint `docs/compressed-snark-design.md`.
- 2026-11-25. Implemented, benchmarked, and formally verified the full Nova `CompressedSNARK`
  milestone `E8` (`E8a`–`E8e`, commits `61d03fc`, `7bb268e`, `7d4d7b8`, `764eaaa`, `bc309d6`;
  `RG-149`–`RG-153`): SHA-256 `ByteTranscript`, MSB-first `EqPoly`/`MLE`, and compressed degree-2/3
  `Sumcheck` (`61d03fc`); `ipaKeySize` setup keys, `U_ipa` domain tags, and blinded Schnorr ZK-IPA
  (`7bb268e`); random-instance ZK `RelaxedNIFS`, split-`Z` Relaxed-R1CS `Spartan`, and cycle-of-curves
  `CompressedSNARK` with `"LRK2CS01"` 33-byte point-compressed wire codec + `I37` `"curve_branch"`
  transcript fork (`7d4d7b8`); `LurkCompressedProof` (`"LRK2LC01"`), OS-sampled per-cycle
  `BlindingSchedule`s, CLI `--compress` / REPL `!(prove-compressed ...)`, and `lurk-beta`
  benchmarks (`764eaaa`: `10,192 B` `cubicStep`, `10,352 B` / `947.81 ms` compress / `116.00 ms`
  verify at `rc = 1`, `10,932 B` / `2,653.19 ms` / `370.54 ms` at `rc = 10` vs. Rust `lurk-beta`
  `10,512 B` / `11,136 B`); and full `proofs/` verification (`MLE`, `Sumcheck`, `RelaxedNIFS`
  3-challenge extraction + `PedersenCollision` + OTP bijection, `IPA`, `CompressedSNARK`, and
  `CompressedComposition` with zero `PedersenHomomorphic` hypotheses on completeness, `bc309d6`;
  `1,786/1,786` `lake test` checks, `4,403` proof jobs, zero `sorry`, standard Lean axioms
  `[propext, Classical.choice, Quot.sound]`). Pending human review: `I37` in `docs/open-questions.md`.
- 2026-11-26. Completed cryptographic and `microsoft/Nova` parity audit of Milestone `E8`
  (`docs/audit-2026-11-26.md`, `AUD-38`–`AUD-42`, `RG-155`): verified end-to-end
  `CompressedSNARK.verify` soundness, wire non-malleability, TCB cleanliness, and `I37` transcript
  fork soundness, and recorded follow-up remediation item `C9` in `docs/TODO.md` covering standalone
  `Spartan`/`RelaxedNIFS`/`IPA` transcript binding (`AUD-38`), `nifsU2.commT` ZK blinding
  (`AUD-39`), padded `ipaKeySize` `RelaxedR1CSSNARKExtractor` refinement (`AUD-40`), unblinded-input
  guards on `proveIO`/`compressProofIO` (`AUD-41`), and header integer-width bounds (`AUD-42`).
- 2026-11-26. Completed `C9` (`AUD-38`–`AUD-42`) and confirmed `I37` as settled decision `D84`,
  closing [audit-2026-11-26.md](audit-2026-11-26.md) across `RG-156`–`RG-159`: bound public instances
  in standalone `IPA` (`"ipa_r"`), `RelaxedNIFS` (`"rnifs_U1_*"`), and `Spartan`
  (`SpartanCore.absorbStatement` shape dims + `"spartan_U_*"`) with 6 forgery regression tests
  (`fcd050e`, `RG-156`); blinded `nifsU2.commT` via `CompressRandomness.rTnifsU2` (`AUD-39`),
  guarded `CompressedSNARK.proveIO` and `Lurk.VM.compressProofIO` against unblinded IVC inputs
  (`AUD-41`), and enforced `VestaFp.ofNat numSteps` absorption plus `arity < UInt32.size` and
  `numCycles < UInt64.size` header bounds (`AUD-42`, `ca8b6c4`, `RG-157`); refined
  `RelaxedR1CSSNARKExtractor pp` and compressed IVC unwinding (`CompressedNIFSExtractor pp`,
  `unwindIVCPadded_sound`) to padded `ipaKeySize` satisfaction (`isSatRelaxedPadded` /
  `isSatPadded`) with padded 3-challenge `RelaxedNIFS` Vandermonde extraction and machine-checked
  `U_slack` non-vacuity (`6ee1b1b`, `RG-158`); and synced `docs/compressed-snark-design.md`,
  `docs/decisions.md` (`D84`), `docs/open-questions.md`, `docs/audit-2026-11-26.md`, `docs/TODO.md`,
  and `docs/README.md` (`RG-159`; `1,796/1,796` `lake test` checks, `4,403` `proofs/` jobs, zero
  `sorry`, standard Lean axioms `[propext, Classical.choice, Quot.sound]`).
- 2026-11-26. Audited the 66-file, 94,372-line `proofs/` suite for proof length, elaboration speed,
  and code-change resilience, and settled the proof-suite modernization architecture (`G1`–`G3` in
  `docs/TODO.md`, `D85`–`D88` in `docs/decisions.md`, and standalone blueprint
  `docs/proof-modernization-design.md`, `RG-160`): single-pass 4-mode `Std.WP.WPMonad (Circuit F H)`
  + `SymM` `vcgen` + `register_sym_simp` + `LawfulShape` retiring `Causality/*` and `RelocMode`
  (`D85`); project-wide `@[grind]` (`@[grind hom]`, `@[grind hom_pred]`) + kernel-only `bv_normalize`
  (rejecting `bv_decide` to preserve `D41` standard axioms), `FieldModel.charP` instance, and
  diamond-free `[PrimeField F]` parameter on `TranscriptField` (`D86`); proof-only `FlatCurveModel`
  and `(wLen, eLen)`-parameterized `LawfulCommitmentCurve` keeping concrete runtime scalar/point
  layouts untouched for zero runtime slowdown (`D87`); and `vcgen`/`mvcgen` verification of
  `Except`/`Id` code and `PointerStep.ptrStep` (`ExactHonestStep`), `PoseidonPort` coprocessor specs
  (`R4`), `BigStep` omni-WP (`F5`), and 32→4 `ClaimTarget` / `rc = 1` composition unification (`D88`).
- 2026-11-27. Completed Milestone `G` (`G1`–`G3`, `D85`–`D88`, [proof-modernization-design.md](proof-modernization-design.md)):
  migrated all circuit gadgets, `Nova/Augmented`, and `VM/*` to single-pass 4-mode `Std.WP` + `vcgen`
  (`RelocVerified`), introduced `FlatCurveModel` (`Curve/Model.lean`), `(wLen, eLen)`
  `LawfulCommitmentCurve` (`Nova/CommitmentModel.lean`), `Util/Parallel.lean`, `Nova/ArrayLemmas.lean`,
  `Shape.lean`, `CircuitWP.lean`, `Tactics/Sym.lean`, and verified `VM/PointerStep.lean`
  (`ExactHonestStep`), retired `Causality/*` (all 15 files) and `RelocMode` (`1,834L`), unified all
  32 IVC + `CompressedSNARK` claim theorems into 4 master theorems (`ClaimTarget`, `LurkStepMode`,
  `ValidNovaGenerators`), eliminated every `maxHeartbeats`/`maxRecDepth` override repo-wide, and
  closed `G` in `docs/TODO.md` & `docs/README.md` (`4,391` `proofs/` jobs under `--wfail`, zero
  `sorry`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only).
- 2026-11-27. Codified modern Lean `v4.36.0` proof-authoring guidelines (`D41`, `D85`–`D88`) in
  `AGENTS.md` (`RG-168`) and completed the post-`G` proof compression wave across `Gadgets/*`
  (`RG-169`, `17,812 → 8,920L`), `Curve/*` + `Nova/*` (`RG-170`, `30,307 → 18,483L`), and
  `Lang/BigStep` + `VM/*` (`RG-171`, `26,924 → 14,676L`), cutting `proofs/` from `94,541` lines
  (`94,372` pre-`G`) down to `61,577` lines (`-32,964L` / `-34.9%` vs. post-`G3`, `-32,795L` /
  `-34.8%` vs. pre-`G`) with `4,391` `--wfail` jobs, zero `sorry`/`maxHeartbeats`/`maxRecDepth`/
  `bv_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only (`RG-172`).
- 2026-11-27. Eliminated the last 4 runtime `set_option maxRecDepth` overrides in
  `Lurk/Curve/{MSM,Pasta}.lean` (`RG-173`, splitting `Jacobian.add`'s `h ≠ 0` tail into `@[noinline]`
  unboxed `addFinish` preserving `ResetReuse` on `p` and simplifying `Curve/Pasta.lean` by `-6L`),
  replaced `HashToCurveMeta`'s `Expr.letE`/`zeta := false` workaround in `Nova/RelaxedR1CS.lean`
  with a direct `forIn` early-return lemma (`RG-174`, `-24L`), and retired obsolete pre-modernization
  circuit tactics (`Tactics/{Causality,Loops}.lean` deleted, `Tactics.lean` pruned of dead 3-pass
  tactics and all 7 `set_option hygiene false` overrides, `RG-175`, `-1,734L`), bringing `proofs/`
  to `57` files / `59,813` lines (`-36.7%` vs. post-`G3` `94,541L`), `4,387` `--wfail` jobs, and
  zero active `maxHeartbeats`/`maxRecDepth`/`zeta := false`/`hygiene false`/`sorry`/`admit`/
  `native_decide`/`bv_decide`/custom `axiom`s repo-wide (`RG-176`).
