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
(IVC) and zero-knowledge `CompressedSNARK` (Spartan + blinded Schnorr ZK-IPA + 33-byte
point-compressed serialization), the Lurk language frontend/DSL/CEK machine/pointer VM/R1CS step
circuit/CLI (`--compress`), proof automation, end-to-end compiler/witness verification, and the
full formal verification suite (Pasta fields & Tonelli-Shanks `sqrt`, native Pasta curves &
signed-bucket Pippenger MSM / Pedersen commitments, Nova augmented circuits / Relaxed R1CS /
NIFS / `RecursiveSNARK` IVC / `MLE` / `Sumcheck` / `RelaxedNIFS` / `IPA` / `CompressedSNARK`,
`BigStep ≃ CEK*`, finite-query `HasLane1Collision` extraction, `lurkStepCircuit` /
`lurkMultiStepCircuit` `R1CS.isSat` soundness & completeness, `PointerStep` / `prepareTrace`
`ExactHonestStep` verification, `reifyVal` soundness, and end-to-end Lurk-in-Nova `verifyClaim*`
and `verifyCompressedClaim*` ↔ `BigStep` composition) are implemented and passing
`lake build --wfail`, `lake build --wfail lurk`, `lake build --wfail bench`, `lake test`
(**1,796/1,796** checks), `lake exe bench`, and `cd proofs && lake build --wfail` (**4,387** jobs,
**57** files / **59,813** lines after Milestone `G`, the proof compression wave, and the follow-up
hygiene cleanup, zero `sorry`, zero `maxHeartbeats`/`maxRecDepth`/`zeta := false`/`hygiene false`
overrides repo-wide, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only, Lean
`module` system enabled across both packages). All security audits
([audit-2026-11-23.md](audit-2026-11-23.md) `AUD-18`–`AUD-25`,
[audit-2026-11-24.md](audit-2026-11-24.md) `AUD-26`–`AUD-37`, and
[audit-2026-11-26.md](audit-2026-11-26.md) `AUD-38`–`AUD-42`) and the proof-suite modernization
milestone (`G1`–`G3`, `D85`–`D88`, [proof-modernization-design.md](proof-modernization-design.md))
plus the post-`G` proof compression & hygiene cleanup (`94,541 → 59,813` LOC, `-36.7%`; modern
proof-authoring guidelines codified in [`AGENTS.md`](../AGENTS.md)) are **closed**.

- **Fast Pasta fields (`Lurk/Field/`)**: `PrimeField` (`Basic.lean`), slow `Nat` reference oracle
  `Fp p` (`Reference.lean`), and verified 4-limb `UInt64` CIOS Montgomery arithmetic (`Limbs4.lean`,
  `Pasta.lean`: `PallasFp` for `Pasta.p` and `VestaFp` for `Pasta.q`) with a single `@[extern]`
  `mulHi` primitive (D2, D40, audited in `RG-119`/`RG-127`), zero runtime dependencies (D4),
  verified Tonelli-Shanks `sqrt` / `sqrtCanonical` / `isSquare` (D46, `RG-128`, `RG-133`),
  branchless masked reduction + 4-bit sliding-window `inv` (`D75`), and differential testing
  (`Tests/FieldPasta.lean`, `Tests/FieldBench.lean`, [benchmarks.md](benchmarks.md)).
- **Native Pasta curves, parallel Pippenger MSM & Pedersen commitments (`Lurk/Curve/`)**:
  `Pasta.lean` (native Pallas & Vesta affine and flat 12-`UInt64` Jacobian `a = 0` arithmetic:
  `dbl-2009-l`, `madd-2007-bl`, `add-2007-bl`, Montgomery `batchToAffine`, zero-GMP `scalarMul`,
  and lossless `CurvePoint` conversions; D42, D76), `MSM.lean` (signed-bucket Pippenger MSM with
  O(1)-amortized `carryIntoWindow`, `FlatXYZZ` buckets, `Task.spawn` window parallelism, pre-packed
  bases, and `*Checked` entrypoints: ~26.7 ms for `2^16` points [1.01× Rust]; D43, D48, D76,
  `RG-115`, `RG-120`), and `Pedersen.lean` (pure-Lean Neptune Poseidon try-and-increment generator
  derivation with `Option`/`Except` error handling, encapsulated `private mk` `GeneratorParams`
  binding `packedBases` to `gens`, and `*Checked` commitment entrypoints; D44, D47, `RG-119`–`RG-120`,
  `RG-128`, `RG-131`), formally verified against Mathlib's `WeierstrassCurve.Affine.Point` in
  `proofs/LurkProofs/Curve/{Pasta,MSM}.lean` (`RG-122`, `RG-136`).
- **Circuit DSL (`Lurk/Circuit/`)**: O(N) well-formed `Array`-accumulator builder monad (`Op.fail`
  / `guard` for build-time parameter checks; D22, D16), tracked public-input allocation (`PubShape`
  and `PubCircuit` in `PubInput.lean`, with gadget-type `PubShape` instances in
  `Lurk/Gadgets/PubInput.lean`; D36, D51, D61), `Lin` combinators and zero-constraint
  `Lin.compact`, `materialize`, collection combinators (`forList`/`forVec`/`forFin`,
  `mapList`/`mapVec`, `foldList`/`foldVec`/`foldFin`), `Shape` library, `Spec` / `AssertSpec`,
  O(n log n) `List.mergeSort` R1CS compiler (with `R1CS.isSat` size checks and scope-name
  validation), checker, and per-scope `BlowupWarning` reports (B2, B3, B8, C3;
  [gadget-guide.md](gadget-guide.md)).
- **Nova `RecursiveSNARK` IVC & `CompressedSNARK` (`Lurk/Nova/`)**: complete cycle-of-curves Nova
  prover, verifier, and zero-knowledge SNARK compressor over Pallas/Vesta (`D49`–`D52`,
  `D79`–`D84`): native Relaxed R1CS (`RelaxedR1CS.lean`, blinded Pedersen witnesses,
  unboxed 4-limb/parallel SpMV + cross-term computation, `< 2^64` + column-bounds `isWellFormed`,
  power-of-two `ipaKeySize` sizing, and `*Checked` folding/commit APIs; `D50`, `RG-119`–`RG-120`,
  `RG-128`, `RG-149`), cycle-aware native NIFS (`NIFS.lean`, bit-for-bit aligned with
  `cycleNovaNIFSVerifyCheckedCompact` + `proveChecked`), parallel pure-Lean SHA-256 tree-hashed
  `ppDigest` binding `arity`, shapes, and full commitment keys (`Digest.lean`, `D63`, `D70`,
  `RG-106`), reusable verified augmented-circuit helpers (`AugmentedGadgets.lean`:
  conditional/unconditional structural assertions, base-case muxes, 250-bit cross-field
  `ivcStateHashCompact` with `D62` per-step blinding salt `r_i`/`r_next`, and
  `assertNativeMatchesLimbs`; `D62`, `RG-125`), Primary (`VestaFp`/Pallas, 16,532c for `cubicStep`)
  and Secondary (`PallasFp`/Vesta, 16,312c) augmented step circuits (`Augmented.lean`, enforcing
  `validateNoPub` per `AUD-22` / `RG-124`), encapsulated `PublicParams` (`ipaKeySize` keygen) /
  `RecursiveSNARK.{proveStep,verify,verifyChecked}` (`IVC.lean`, enforcing `D39` `numSteps * 2^128 <
  min(p, q)`, `isValidPackedBases`, `arity < 2^64`, `isValidForCompression` with `arity < 2^32`,
  and checked keygen/commit/fold wiring; `D64`, `D71`, `D80`, `RG-123`, `RG-125`, `RG-131`,
  `RG-150`, `RG-157`), plus the `E8` compression stack
  ([compressed-snark-design.md](compressed-snark-design.md)): domain-separated
  SHA-256 `ByteTranscript` & `SeededRNG.fromOS` (`Transcript.lean`, `D81`, `RG-149`), MSB-first
  `EqPoly`/`MLE` (`MLE.lean`, `RG-149`), compressed degree-2/3 `Sumcheck` (`Sumcheck.lean`,
  `RG-149`), `DomainTag` `U_ipa` derivation + blinded Schnorr ZK-IPA with single-MSM verification
  (`IPA.lean`, `D80`, `RG-150`, `RG-156`), random-instance ZK `RelaxedNIFS` (`RelaxedNIFS.lean`,
  `RG-151`, `RG-156`), split-`Z` Relaxed-R1CS `Spartan` SNARK (`Spartan.lean`, `D79`, `RG-151`,
  `RG-156`), and cycle-of-curves `CompressedSNARK` with `"LRK2CS01"` 33-byte point-compressed
  serialization (`CompressedSNARK.lean`, `D83`, `D84`, `RG-151`, `RG-157`; `10,192 B` `cubicStep`
  proof), tested across `Tests/Nova*.lean` and benchmarked in `Tests/NovaBench.lean`
  ([benchmarks.md](benchmarks.md), [poc-results.md](poc-results.md)).
- **Gadget library (`Lurk/Gadgets/`)**: `Basic`, `Bool` (boolean ops, `assertNotZero`, `condSwap`,
  `divUnchecked`, `divChecked`), `Bits` (`fromBits`, `toBits`, `lessThanConst{,Fast}`,
  `toBitsStrict{,Fast}`, `toBitsCanonical{,Fast}`, `lessThanUnchecked`, `lessThanChecked`), `Mux`
  (`mux2`, `mux2Const`, `assertSumOne`, `assertOneHotStrict`, `caseSelect*`), `Cons` (tagged
  pointers, `assertTag`, `isPtrEqual`, safe tag-checked `uncons`/`carChecked`, `*Unchecked`/`*Toy`),
  `DomainTag` (exported central domain-tag registry with kernel-checked `Nodup` proofs and SAFE
  `IOPattern` validation with `< 2^31` count bounds; D69, `RG-118`, `RG-129`), `Poseidon`
  (materialized and zero-extra-constraint `Lin.compact` permutations, Neptune Grain-LFSR /
  Cauchy-MDS Pasta parameters `neptunePallasT3`/`T5` & `neptuneVestaT3`/`T5` with BLS12-381 `Fr` &
  Pasta KATs, hashes, non-empty sponge, `unconsPoseidon*`), `Merkle` (generic + Poseidon),
  `Transcript` (SAFE pattern-bound duplex Poseidon Fiat-Shamir with static `remaining` pattern
  enforcement and `finishGadget`; D69, `RG-129`), `Curve` (in-circuit Pasta curves with canonical
  `(0, 0, 1)` infinity, `pointDoubleCanonGadget`, `scalarMulBitsFast`), `NonNative` (multi-limb
  modular arithmetic including guarded `limbsMulAddModGrouped` / `limbsMulAddModFast`, `D74`,
  `RG-126`), and `NovaFold` (single-field `ppDigest`-bound NIFS and cycle-aware non-native NIFS
  `cycleNovaNIFSVerifyCheckedCompact` at 11,104c, total Nova folding overhead 35,217c; `RG-112`).
- **Verification & automation (`proofs/LurkProofs/`)**: modernized across Milestone `G` (`D85`–`D88`)
  with zero `maxHeartbeats` / `maxRecDepth` overrides, retired `Causality/*` and `RelocMode`, and
  standard Lean axioms only: `FieldModel` with `FieldModel.charP` instance and prime-field `toNat`
  laws, kernel-checked Lucas/Pratt primality (`PastaPrime.lean`), concrete `FieldModel` instances
  for `Fp p` (`ReferenceField.lean`) and fast `PallasFp`/`VestaFp` (`PastaField.lean`,
  `Field/Sqrt.lean`), proof-side `FlatCurveModel` (`Curve/Model.lean`) unifying Pallas/Vesta native
  curves & signed-bucket Pippenger MSM / Pedersen commitments (`Curve/Pasta.lean`, `Curve/MSM.lean`),
  parallel chunk verification (`Util/Parallel.lean`), single-pass 4-mode `Std.WP.WPMonad (Circuit F H)`
  + `vcgen` + `SymM` (`Shape.lean`, `CircuitWP.lean`, `Tactics/Sym.lean`, `Tactics`), verified
  witness generation (`Witness.lean`), R1CS compiler (`Compiler.lean`), tracked public inputs
  (`PublicInput.lean`), single-pass `RelocVerified` gadget proofs (`Gadgets/*`), `(wLen, eLen)`
  `LawfulCommitmentCurve` Nova protocol verification (`Nova/StepContract.lean`, `Nova/ArrayLemmas.lean`,
  `Nova/CommitmentModel.lean`, `Nova/Augmented.lean`, `Nova/RelaxedR1CS.lean`, `Nova/NIFS.lean`,
  `Nova/IVC.lean`, `Nova/PedersenBridge.lean`, `Nova/MLE.lean`, `Nova/Sumcheck.lean`,
  `Nova/RelaxedNIFS.lean`, `Nova/IPA.lean`, `Nova/CompressedSNARK.lean`; `D82`, `D87`), and the
  Lurk VM & end-to-end Lurk-in-Nova IVC + `CompressedSNARK` composition proofs (`Lang/BigStep.lean`
  omni-WP + canonical `cek_steps_terminal_has_val`, `VM/Collision.lean`, `VM/CircuitGadgets.lean`,
  `VM/StepOps.lean`, `VM/StepRules.lean`, `VM/StepSoundness.lean`, `VM/PointerStep.lean` verifying
  `ptrStep`/`prepareTrace` → `ExactHonestStep`, `VM/ReifySoundness.lean`, and the 4 master claim
  theorems + 32 public corollaries in `VM/NovaComposition.lean` & `VM/CompressedComposition.lean`).
- **Lurk language, pointer VM, step circuit, & CLI (`Lurk/Lang/`, `Lurk/VM/`, `Lurk/CLI.lean`, `Main.lean`)**:
  `ParseIt` (`v1.0.0`) `.lurk` parser with 93-byte `ShortSyms` enforcement (`AUD-32`, `RG-135`),
  `[lurk_sexp| ...]` / `[lurk| ...]` Lean DSL with `$(x)` antiquotations, shared `SurfaceSExpr` →
  curried de Bruijn `Expr` elaborator, total 1-step 4-hop `CEK.step?` (`D77`, `RG-116`) +
  `CommMap`-threaded `evalFuel`, 6-wire content-addressed pointer VM (`Tag`, verified re-hashing
  `Store.reifyVal` per `D68`, `PointerStep` with `checkWellFormedValPtr` parity per `D67`),
  relocatable conditional & zero-gated `U64` + lazy value well-formedness VM gadgets
  (`CircuitGadgets`), **6,228-constraint** pooled `lurkStepCircuit : Nova.StepCircuitWithAdvice 6
  Store` (`D72`, `0 blowupWarnings`, Primary **25,133c**, Secondary **16,312c**, plus `rc > 1`
  batched `lurkMultiStepCircuit rc` [`D73`], split public `LurkProof` vs. `LurkProveReport` [`D68`],
  witness-free `LurkCompressedProof` with `"LRK2LC01"` wire codec, independent OS-sampled
  per-cycle `BlindingSchedule`s via `proveTraceCompressedIO`, fail-closed fuel exhaustion, and
  claim-bound `verify{,Compressed}{,Error}Claim{,Checked}` [`D83`, `RG-152`]),
  `Tests/LurkBench.lean` + `bench/lurk_beta_compare.rs` end-to-end IVC & `CompressedSNARK`
  benchmarks (`10,352 B` / `947.81 ms` compress / `116.00 ms` verify at `rc = 1`, `10,932 B` /
  `2,653.19 ms` / `370.54 ms` at `rc = 10` via `lake exe bench lurk`, [benchmarks.md](benchmarks.md)),
  and `lean4-cli` (`v4.36.0`) `lurk` CLI (`--compress` on `eval`/`prove`/root) & interactive REPL
  (`!(prove-compressed ...)`, `D53`–`D60`, `D65`–`D69`, `D83`).
- **Not yet built**: optional probabilistic cryptographic soundness modelling via probability monads
  (`E9` per `D60`), and optional further VM step-count levers (`F5` AST uncurrying / continuation
  fusion; tracked in [TODO.md](TODO.md)).

Code layout:

- The repository root is the runtime Lake package `lurk`, with no Mathlib dependency (D4; pure-Lean
  `lean4-parseit` and `lean4-cli` for the Lurk parser and CLI per `D53`/`D66`). `Lurk/Field` is the
  field interface, slow reference field, and fast 4-limb Montgomery Pasta fields (`Basic`,
  `Reference`, `Limbs4`, `Pasta`). `Lurk/Curve` is native Pasta curves, parallel signed-bucket
  Pippenger MSM, and Pedersen commitments (`Pasta`, `MSM`, `Pedersen`). `Lurk/Circuit` is the DSL
  (`Basic`, `Lin`, `Semantics`, `Spec`, `Compile`, `Check`, `PubInput`). `Lurk/Gadgets` is the
  gadget library (`Basic`, `Bool`, `Bits`, `Mux`, `Cons`, `DomainTag`, `Poseidon`, `Merkle`,
  `Transcript`, `Curve`, `NonNative`, `NovaFold`, `PubInput`). `Lurk/Nova` is the cycle-of-curves
  Nova `RecursiveSNARK` IVC + `CompressedSNARK` prover and verifier (`RelaxedR1CS`, `NIFS`,
  `Digest`, `AugmentedGadgets`, `Augmented`, `IVC`, `Transcript`, `MLE`, `Sumcheck`, `IPA`,
  `RelaxedNIFS`, `Spartan`, `CompressedSNARK`). `Lurk/Lang` and `Lurk/VM` hold the Lurk language
  frontend/DSL/CEK semantics (`SExpr`, `AST`, `Elaborate`, `Parser`, `DSL`, `CEK`) and 6-wire
  pointer VM + R1CS step circuit (`Tag`, `Store`, `PointerStep`, `CircuitGadgets`, `StepCircuit`),
  with `Lurk/CLI.lean` and `Main.lean` providing the `lurk` executable. `Tests/` is the modular
  test and benchmark library with `Tests/Main.lean` (`lake test`, including `Tests/NovaSumcheck`,
  `Tests/NovaIPA`, `Tests/NovaCompressed`, `Tests/LurkCompressed`, `Tests/LurkCLI`) and
  `Tests/BenchMain.lean` (`lake exe bench`), plus `bench/lurk_beta_compare.rs` for Rust
  `lurk-beta` baselines.
- `proofs/` is a second Lake package, `lurkProofs`, that depends on the runtime and on Mathlib:
  `PastaPrime.lean`, `PastaField.lean`, and `Field/Sqrt.lean` prove Pasta primality, fast-field
  `FieldModel`s, and Tonelli-Shanks `sqrt`/`sqrtCanonical`; `Util/Parallel.lean` verifies parallel
  chunked `Task.spawn` execution; `Curve/{Model,Pasta,MSM}.lean` unify and verify native Pasta
  curves, Pippenger MSM, and Pedersen commitments against Mathlib via `FlatCurveModel`;
  `Witness.lean`, `Shape.lean`, `CircuitWP.lean`, `Tactics/Sym.lean`, `PublicInput.lean`, and
  `Compiler.lean` verify the circuit DSL, compiler, and single-pass 4-mode `Std.WP`/`vcgen` engine;
  `Gadgets/` proves single-pass `RelocVerified`/`Verified` bundles for all gadgets (retiring the
  legacy `Causality/` directory); `Nova/` verifies `StepContract`, `ArrayLemmas`, `CommitmentModel`,
  `Augmented`, `RelaxedR1CS`, `NIFS`, `IVC`, `PedersenBridge`, `MLE`, `Sumcheck`, `RelaxedNIFS`,
  `IPA`, and `CompressedSNARK`; `Lang/BigStep.lean` and
  `VM/{Collision,CircuitGadgets,StepOps,StepRules,StepSoundness,PointerStep,ReifySoundness,NovaComposition,CompressedComposition}.lean`
  verify the Lurk language semantics, step circuit, pointer VM (`PointerStep`), verified `reifyVal`,
  and end-to-end Lurk-in-Nova IVC + `CompressedSNARK` claims (unified into 4 master theorems with
  32 public corollaries).

## Files in this directory

| File | Contents |
| --- | --- |
| [requirements.md](requirements.md) | Decided requirements (`R` entries). |
| [decisions.md](decisions.md) | Confirmed design decisions (`D` entries). |
| [open-questions.md](open-questions.md) | Proposals (`P`), unreviewed implementation choices (`I`), open questions (`Q`), and answered questions. |
| [poc-results.md](poc-results.md) | Circuit DSL proof-of-concept results, lessons learned, and remaining gaps. |
| [benchmarks.md](benchmarks.md) | Native Lean vs. Rust (`pasta_curves` / `lurk-beta`) field, curve, MSM, Nova `RecursiveSNARK`, and `CompressedSNARK` benchmarks. |
| [prior-art.md](prior-art.md) | Surveyed external projects. |
| [review-guide.md](review-guide.md) | Per-commit human review guides (`RG` entries). |
| [gadget-guide.md](gadget-guide.md) | Practical developer guide to writing and verifying gadgets. |
| [lurk-design.md](lurk-design.md) | Complete specification and implementation blueprint for the Lurk language, VM, step circuit, and proofs (`E5`). |
| [compressed-snark-design.md](compressed-snark-design.md) | Complete specification and implementation blueprint for Nova `CompressedSNARK` via zero-knowledge Spartan + IPA (`E8`). |
| [proof-modernization-design.md](proof-modernization-design.md) | Authoritative specification and wave-ordered blueprint for proof-suite modernization via `Std.WP`/`vcgen`, `@[grind]`, `SymM`, and proof-side curve/protocol unification (`G`, `D85`–`D88`). |
| [audit-2026-11-22.md](audit-2026-11-22.md) | Audit of the circuit definitions and specifications: `D16`–`D21` confirmed; `AUD-1`–`AUD-16` done (`RG-38`–`RG-63`), `AUD-17` done (`RG-112`). |
| [audit-2026-11-23.md](audit-2026-11-23.md) | Full Nova protocol and security audit against the Nova paper and `microsoft/Nova`: **Closed** (`AUD-18`–`AUD-25` all done across `RG-106`, `RG-118`–`RG-144`). |
| [audit-2026-11-24.md](audit-2026-11-24.md) | Security audit of all circuits, specifications and cryptographic code at `ddcebe4`: **Closed** (`AUD-26`–`AUD-37` all done across `RG-118`–`RG-145`). |
| [audit-2026-11-26.md](audit-2026-11-26.md) | Cryptographic & `microsoft/Nova` parity audit of `E8` (`CompressedSNARK`): **Closed** (`AUD-38`–`AUD-42` all done across `RG-156`–`RG-158`; `I37` confirmed as `D84` in `RG-159`). |
| [log.md](log.md) | Chronological log of sessions that changed the design. |
| [TODO.md](TODO.md) | Planned work and items under consideration. |
