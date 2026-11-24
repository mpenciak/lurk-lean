# Design notes

The running record of design decisions, goals and discussion points for (mini) Lurk 2.0.
[`PROJECT.md`](../PROJECT.md) states what we are building; this directory records how we have
decided to build it and why. [`AGENTS.md`](../AGENTS.md) explains how to keep these notes up to
date.

Every entry carries a status:

- **Decided**: agreed with Matej. Do not reopen without a new reason.
- **Proposed**: a recommendation that has not been confirmed. Do not build on it as if it were settled.
- **Implemented, not reviewed**: a choice made while writing code that Matej has not yet seen. It is in
  the code, but it is still a proposal.
- **Open**: a question nobody has answered yet.

## Where things stand

The circuit DSL (with tracked public-input allocation), fast 4-limb Pasta fields, native Pasta
curves, parallel Pippenger MSM, Pedersen commitments, full cycle-of-curves Nova `RecursiveSNARK`
(IVC), the Lurk language frontend/DSL/CEK machine/pointer VM/R1CS step circuit/CLI, proof
automation, end-to-end compiler/witness verification, and the full formal verification suite
(`BigStep ≃ CEK*`, `PoseidonCollision` extraction, and `lurkStepCircuit` `R1CS.isSat` soundness &
completeness) are implemented and passing `lake build --wfail`, `lake build --wfail lurk`,
`lake test` (1,419/1,419 checks), `lake exe bench`, and `cd proofs && lake build --wfail` (zero
`sorry`, standard Lean axioms only, Lean `module` system enabled across both packages):

- **Fast Pasta fields (`Lurk/Field/`)**: `PrimeField` (`Basic.lean`), slow `Nat` reference oracle
  `Fp p` (`Reference.lean`), and verified 4-limb `UInt64` CIOS Montgomery arithmetic (`Limbs4.lean`,
  `Pasta.lean`: `PallasFp` for `Pasta.p` and `VestaFp` for `Pasta.q`) with a single `@[extern]`
  `mulHi` primitive (D2, D40), zero runtime dependencies (D4), Tonelli-Shanks `sqrt` /
  `sqrtCanonical` (D46), 3-way differential testing against CompPoly's 8-limb implementation and
  `Fp` (`Tests/FieldPasta.lean`, `Tests/FieldBench.lean`), and 1.9–4.1× speedups over CompPoly8 /
  6.6–77× over `Nat` `Fp` (D5; [poc-results.md](poc-results.md)).
- **Native Pasta curves, parallel Pippenger MSM & Pedersen commitments (`Lurk/Curve/`)**:
  `Pasta.lean` (native Pallas & Vesta affine and Jacobian `a = 0` arithmetic: `dbl-2009-l`,
  `madd-2007-bl`, `add-2007-bl`, Montgomery `batchToAffine`, zero-GMP `scalarMul`, and lossless
  `CurvePoint` conversions; D42, D45), `MSM.lean` (signed-bucket Pippenger MSM with O(1)-amortized
  `carryIntoWindow` and `Task.spawn` window parallelism: 70.35 ms for `2^16` points, 8.19×
  parallel speedup; D43, D48), and `Pedersen.lean` (pure-Lean Neptune Poseidon try-and-increment
  generator derivation with domain tags in `DomainTag.lean` and `GeneratorParams` / `commit` /
  `commitBlinded`; D44, D47), differential-tested in `Tests/CurvePasta.lean` and `Tests/CurveMSM.lean`
  and benchmarked in `Tests/CurveBench.lean`.

- **Circuit DSL (`Lurk/Circuit/`)**: O(N) well-formed `Array`-accumulator builder monad (`Op.fail`
  / `guard` for build-time parameter checks; D22, D16), tracked public-input allocation (`PubShape`
  and `PubCircuit` in `PubInput.lean`, with gadget-type `PubShape` instances in
  `Lurk/Gadgets/PubInput.lean`; D36, D51, D61), `Lin` combinators and zero-constraint
  `Lin.compact`, `materialize`, collection combinators (`forList`/`forVec`/`forFin`,
  `mapList`/`mapVec`, `foldList`/`foldVec`/`foldFin`), `Shape` library, `Spec` / `AssertSpec`,
  O(n log n) `List.mergeSort` R1CS compiler (with `R1CS.isSat` size checks and scope-name
  validation), checker, and per-scope `BlowupWarning` reports (B2, B3, B8, C3;
  [gadget-guide.md](gadget-guide.md)).
- **Nova `RecursiveSNARK` IVC (`Lurk/Nova/`)**: complete cycle-of-curves Nova prover and verifier
  over Pallas/Vesta (D49–D52): native Relaxed R1CS (`RelaxedR1CS.lean`, blinded Pedersen witnesses
  and cross-term computation per D50), cycle-aware native NIFS (`NIFS.lean`, bit-for-bit aligned
  with `cycleNovaNIFSVerifyCheckedCompact`), dual-field parallel `t = 5` SAFE Poseidon `ppDigest`
  (`Digest.lean`, pending D63 byte-hash upgrade), reusable verified augmented-circuit helpers (`AugmentedGadgets.lean`:
  conditional/unconditional structural assertions, base-case muxes, 250-bit cross-field
  `ivcStateHashCompact`, and `assertNativeMatchesLimbs`; D62), Primary (`VestaFp`/Pallas, 28,428c
  for `cubicStep`) and Secondary (`PallasFp`/Vesta, 28,208c) augmented step circuits
  (`Augmented.lean`, using `compileWithPubShape`), and end-to-end `PublicParams` /
  `RecursiveSNARK.{proveStep,verify}` (`IVC.lean`, standalone `evalStep` witness execution and
  `BlindingSchedule`; D64), tested across `Tests/Nova*.lean` and benchmarked in
  `Tests/NovaBench.lean` ([benchmarks.md](benchmarks.md), [poc-results.md](poc-results.md)).
- **Gadget library (`Lurk/Gadgets/`)**: `Basic`, `Bool` (boolean ops, `assertNotZero`, `condSwap`,
  `divUnchecked`, `divChecked`), `Bits` (`fromBits`, `toBits`, `lessThanConst`, `toBitsStrict`,
  `toBitsCanonical`, `lessThanUnchecked`, `lessThanChecked`), `Mux` (`mux2`, `mux2Const`,
  `assertSumOne`, `assertOneHotStrict`, `caseSelect*`), `Cons` (tagged pointers, `assertTag`,
  `isPtrEqual`, safe tag-checked `uncons`/`carChecked`, `*Unchecked`/`*Toy`), `DomainTag` (central
  domain-tag registry and SAFE `IOPattern` hasher), `Poseidon` (materialized and
  zero-extra-constraint `Lin.compact` permutations, Neptune Grain-LFSR / Cauchy-MDS Pasta
  parameters `neptunePallasT3`/`T5` & `neptuneVestaT3`/`T5` with BLS12-381 `Fr` & Pasta KATs,
  hashes, non-empty sponge, `unconsPoseidon*`), `Merkle` (generic + Poseidon), `Transcript` (SAFE
  pattern-bound duplex Poseidon Fiat-Shamir with `absorbLimbs`), `Curve` (in-circuit Pasta curves
  with canonical `(0, 0, 1)` infinity), `NonNative` (multi-limb modular arithmetic including
  canonical `limbsMulMod`, `limbsAddMod`, `limbsMulAddMod`, `limbsReduce`, `limbsOfBits`,
  `limbsToField`, `fieldToLimbs`), and `NovaFold` (single-field `ppDigest`-bound NIFS at 10,383c /
  checked 10,397c, and cycle-aware non-native NIFS at 21,450c / checked 22,652c on full Pasta
  parameters).
- **Verification & automation (`proofs/LurkProofs/`)**: `FieldModel` with prime-field `toNat` laws,
  kernel-checked Lucas/Pratt primality for `Pasta.p`/`Pasta.q` (`PastaPrime.lean`), and concrete
  runtime `FieldModel` instances for `Fp p` (`ReferenceField.lean`), `Pasta.PallasScalar`/
  `VestaScalar`, and fast `PallasFp`/`VestaFp` (`PastaField.lean`, `rfl` runtime `PrimeField`
  agreement), `Tactics` (`@[lurk_circuit]`, `circuit_sound!`/`complete!`/`implements!`/`use`/`step`/
  `split`/`causal`, `Loops`, `Causality`), verified witness generation (`Witness.lean`, B4) and R1CS
  compiler (`Compiler.lean`, B5), Mathlib `WeierstrassCurve.Affine.Point` elliptic-curve group
  homomorphism (`Gadgets/CurveGroup.lean`, D20), `PoseidonParams.Valid` & bijectivity
  (`Gadgets/Poseidon.lean`, D21) discharged for all four concrete Neptune Pasta sets on both `Fp`
  and `PallasFp`/`VestaFp` (`Gadgets/PoseidonPasta.lean`, `PastaField.lean`), tracked public-input
  soundness/completeness (`PublicInput.lean`, D51), verified Nova augmented-circuit helper gadgets
  (`Gadgets/NovaAugmented.lean`, `Causality/NovaAugmented.lean`, D52), and `Verified` /
  `AssertSpec.Verified` bundles + complete causality coverage (`Causality/*.lean`) with end-to-end
  runtime `Fp p` `R1CS.isSat` soundness and completeness theorems for core gadgets and both
  single-field and cycle-aware `NovaFold` (`Causality/NovaFold.lean`, AUD-8).
- **Lurk language, pointer VM, step circuit, & CLI (`Lurk/Lang/`, `Lurk/VM/`, `Lurk/CLI.lean`, `Main.lean`)**:
  `ParseIt` (`v1.0.0`) `.lurk` parser, `[lurk_sexp| ...]` / `[lurk| ...]` Lean DSL with `$(x)`
  antiquotations, shared `SurfaceSExpr` → curried de Bruijn `Expr` elaborator, total 1-step
  `CEK.step?` + `CommMap`-threaded `evalFuel`, 6-wire content-addressed pointer VM (`Tag`, `Store`,
  `PointerStep`), relocatable conditional & zero-gated `U64` VM gadgets (`CircuitGadgets`),
  16,452-constraint `lurkStepCircuit : Nova.StepCircuitWithAdvice 6 Store` (`0 blowupWarnings`,
  Primary 47,253c, Secondary 28,208c, end-to-end Pallas/Vesta Nova `RecursiveSNARK` proofs in
  `Tests/LurkNovaIVC.lean`), `Tests/LurkBench.lean` + `bench/lurk_beta_compare.rs` end-to-end
  Lurk-vs-`lurk-beta` benchmarks (`lake exe bench lurk`, [benchmarks.md](benchmarks.md)), and
  `lean4-cli` (`v4.36.0`) `lurk` CLI & interactive REPL (`D53`–`D60`, `D65`–`D66`).
- **Known defects (open)**: the 2026-11-24 security audit ([audit-2026-11-24.md](audit-2026-11-24.md),
  `AUD-26`–`AUD-37` / C7 in [TODO.md](TODO.md)) found that the step circuit accepts commitment
  payloads that are not values (`AUD-26`, High: false statements verify), that the
  `PoseidonCollision ∨ …` soundness statements are trivially true as stated (`AUD-27`), that
  `GeneratorParams.packedBases` is not bound by `ppDigest` (`AUD-28`), and that no verifier binds a
  proof to "`expr` evaluates to `v`" (`AUD-29`). The soundness and completeness claims above should
  be read with those in mind until they are fixed.
- **Not yet built**: Nova protocol audit follow-ups ([audit-2026-11-23.md](audit-2026-11-23.md),
  `AUD-18`–`AUD-25` / C6 in [TODO.md](TODO.md)), deferred native curve/MSM optimization and
  verification (`E6`–`E7` per `D42`/`D45`), Nova `CompressedSNARK` via Spartan + IPA (`E8` per
  `D49`), and optional probabilistic cryptographic soundness modelling via probability monads (`E9`
  per `D60`).

Code layout:

- The repository root is the runtime Lake package `lurk`, with no dependencies (D4).
  `Lurk/Field` is the field interface, slow reference field, and fast 4-limb Montgomery Pasta fields
  (`Basic`, `Reference`, `Limbs4`, `Pasta`). `Lurk/Curve` is native Pasta curves, parallel
  signed-bucket Pippenger MSM, and Pedersen commitments (`Pasta`, `MSM`, `Pedersen`).
  `Lurk/Circuit` is the DSL (`Basic`, `Lin`, `Semantics`, `Spec`, `Compile`, `Check`, `PubInput`).
  `Lurk/Gadgets` is the gadget library (`Basic`, `Bool`, `Bits`, `Mux`, `Cons`, `DomainTag`,
  `Poseidon`, `Merkle`, `Transcript`, `Curve`, `NonNative`, `NovaFold`, `PubInput`). `Lurk/Nova` is
  the cycle-of-curves Nova `RecursiveSNARK` prover and verifier (`RelaxedR1CS`, `NIFS`, `Digest`,
  `AugmentedGadgets`, `Augmented`, `IVC`). `Tests/` is the modular test and benchmark library
  (`CircuitPolish`, `PubInput`, `GadgetsBits`, `GadgetsNonNative`, `GadgetsNova`,
  `GadgetsPoseidon`, `FieldPasta`, `FieldBench`, `CurvePasta`, `CurveMSM`, `CurveBench`,
  `NovaRelaxedR1CS`, `NovaNIFS`, `NovaAugmentedGadgets`, `NovaAugmented`, `NovaIVC`, `NovaBench`,
  `LurkBench`) with `Tests/Main.lean` as the test executable and `Tests/BenchMain.lean` as the
  `bench` executable (`lake exe bench [all|field|curve|nova|lurk|lurk-eval]`), plus
  `bench/lurk_beta_compare.rs` for reproducing the upstream Rust `lurk-beta` baselines.
- `proofs/` is a second Lake package, `lurkProofs`, that depends on the runtime and on Mathlib:
  `PastaPrime.lean` and `PastaField.lean` prove Pasta primality and fast-field `FieldModel`s;
  `PublicInput.lean` proves `LawfulPubShape` and end-to-end `compileWithPubShape`/`PubCircuit`
  soundness and completeness; `Gadgets/` holds `Spec`/`AssertSpec` correctness proofs plus
  `CurveGroup.lean`, `PoseidonPasta.lean`, and `NovaAugmented.lean`; `Causality/` holds per-gadget
  `GadgetCausal` and `Verified` proofs (`Helpers`, `Basic`, `Bool`, `Bits`, `Mux`, `Cons`, `Curve`,
  `Transcript`, `Poseidon`, `Merkle`, `NonNative`, `NovaFold`, `NovaAugmented`) re-exported by
  `Causality.lean`.

## Files in this directory

| File | Contents |
| --- | --- |
| [requirements.md](requirements.md) | Decided requirements (`R` entries). |
| [decisions.md](decisions.md) | Confirmed design decisions (`D` entries). |
| [open-questions.md](open-questions.md) | Proposals (`P`), unreviewed implementation choices (`I`), open questions (`Q`), and answered questions. |
| [poc-results.md](poc-results.md) | Circuit DSL proof-of-concept results, lessons learned, and remaining gaps. |
| [benchmarks.md](benchmarks.md) | Native Lean vs. Rust (`pasta_curves`) field, curve, and MSM benchmark baselines, plus Nova `RecursiveSNARK` benchmarks. |
| [prior-art.md](prior-art.md) | Surveyed external projects. |
| [review-guide.md](review-guide.md) | Per-commit human review guides (`RG` entries). |
| [gadget-guide.md](gadget-guide.md) | Practical developer guide to writing and verifying gadgets. |
| [lurk-design.md](lurk-design.md) | Complete specification and implementation blueprint for the Lurk language, VM, step circuit, and proofs (`E5`). |
| [audit-2026-11-22.md](audit-2026-11-22.md) | Audit of the circuit definitions and specifications: `D16`–`D21` confirmed; `AUD-1`–`AUD-16` done (`RG-38`–`RG-63`), `AUD-17` deferred to R4. |
| [audit-2026-11-23.md](audit-2026-11-23.md) | Full Nova protocol and security audit against the Nova paper and `microsoft/Nova` (`AUD-18`–`AUD-25`; open in `TODO.md` C6). |
| [audit-2026-11-24.md](audit-2026-11-24.md) | Security audit of all circuits, specifications and cryptographic code at `ddcebe4` (`AUD-26`–`AUD-37`; open in `TODO.md` C7). |
| [log.md](log.md) | Chronological log of sessions that changed the design. |
| [TODO.md](TODO.md) | Planned work and items under consideration. |
