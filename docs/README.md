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

The circuit DSL, fast 4-limb Pasta fields, native Pasta curves, parallel Pippenger MSM, Pedersen
commitments, proof automation, end-to-end compiler/witness verification, and a full verified gadget
library are implemented and passing `lake build --wfail`, `lake test` (781/781 checks),
`lake exe bench`, and `cd proofs && lake build --wfail` (zero `sorry`, standard Lean axioms only,
Lean `module` system enabled across both packages):

- **Fast Pasta fields (`Lurk/Field/`)**: `PrimeField` (`Basic.lean`), slow `Nat` reference oracle
  `Fp p` (`Reference.lean`), and verified 4-limb `UInt64` CIOS Montgomery arithmetic (`Limbs4.lean`,
  `Pasta.lean`: `PallasFp` for `Pasta.p` and `VestaFp` for `Pasta.q`) with a single `@[extern]`
  `mulHi` primitive (D2, D40), zero runtime dependencies (D4), Tonelli-Shanks `sqrt` /
  `sqrtCanonical` (I19), 3-way differential testing against CompPoly's 8-limb implementation and
  `Fp` (`Tests/FieldPasta.lean`, `Tests/FieldBench.lean`), and 1.9–4.1× speedups over CompPoly8 /
  6.6–77× over `Nat` `Fp` (D5; [poc-results.md](poc-results.md)).
- **Native Pasta curves, parallel Pippenger MSM & Pedersen commitments (`Lurk/Curve/`)**:
  `Pasta.lean` (native Pallas & Vesta affine and Jacobian `a = 0` arithmetic: `dbl-2009-l`,
  `madd-2007-bl`, `add-2007-bl`, Montgomery `batchToAffine`, zero-GMP `scalarMul`, and lossless
  `CurvePoint` conversions; D42, D45), `MSM.lean` (signed-bucket Pippenger MSM with O(1)-amortized
  `carryIntoWindow` and `Task.spawn` window parallelism: 70.35 ms for `2^16` points, 8.19×
  parallel speedup; D43, I21), and `Pedersen.lean` (pure-Lean Neptune Poseidon try-and-increment
  generator derivation with domain tags in `DomainTag.lean` and `GeneratorParams` / `commit` /
  `commitBlinded`; D44, I20), differential-tested in `Tests/CurvePasta.lean` and `Tests/CurveMSM.lean`
  and benchmarked in `Tests/CurveBench.lean`.

- **Circuit DSL (`Lurk/Circuit/`)**: O(N) well-formed `Array`-accumulator builder monad (`Op.fail`
  / `guard` for build-time parameter checks; D22, D16), `Lin` combinators and zero-constraint
  `Lin.compact`, `materialize`, collection combinators (`forList`/`forVec`/`forFin`,
  `mapList`/`mapVec`, `foldList`/`foldVec`/`foldFin`), `Shape` library, `Spec` / `AssertSpec`,
  O(n log n) `List.mergeSort` R1CS compiler (with `R1CS.isSat` size checks and scope-name
  validation), checker, and per-scope `BlowupWarning` reports (B2, B3, B8, C3;
  [gadget-guide.md](gadget-guide.md)).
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
  and `PallasFp`/`VestaFp` (`Gadgets/PoseidonPasta.lean`, `PastaField.lean`), and `Verified` /
  `AssertSpec.Verified` bundles + complete causality coverage (`Causality/*.lean`) with end-to-end
  runtime `Fp p` `R1CS.isSat` soundness and completeness theorems for core gadgets and both
  single-field and cycle-aware `NovaFold` (`Causality/NovaFold.lean`, AUD-8).
- **Not yet built**: full Nova prover (E4), the Lurk language/VM step circuit (E5, resolving D36 /
  former `I15`), and deferred native curve/MSM optimization & verification (E6–E7 per D42/D45).

Code layout:

- The repository root is the runtime Lake package `lurk`, with no dependencies (D4).
  `Lurk/Field` is the field interface, slow reference field, and fast 4-limb Montgomery Pasta fields
  (`Basic`, `Reference`, `Limbs4`, `Pasta`). `Lurk/Curve` is native Pasta curves, parallel
  signed-bucket Pippenger MSM, and Pedersen commitments (`Pasta`, `MSM`, `Pedersen`).
  `Lurk/Circuit` is the DSL.
  `Lurk/Gadgets` is the gadget library (`Basic`, `Bool`, `Bits`, `Mux`, `Cons`, `DomainTag`,
  `Poseidon`, `Merkle`, `Transcript`, `Curve`, `NonNative`, `NovaFold`). `Tests/` is the modular
  test library (`CircuitPolish`, `GadgetsBits`, `GadgetsNonNative`, `GadgetsNova`, `GadgetsPoseidon`,
  `FieldPasta`, `FieldBench`, `CurvePasta`, `CurveMSM`, `CurveBench`) with `Tests/Main.lean` as the
  test executable and `Tests/BenchMain.lean` as the `bench` executable.
- `proofs/` is a second Lake package, `lurkProofs`, that depends on the runtime and on Mathlib:
  `PastaPrime.lean` and `PastaField.lean` prove Pasta primality and fast-field `FieldModel`s;
  `Gadgets/` holds `Spec`/`AssertSpec` correctness proofs plus `CurveGroup.lean` and
  `PoseidonPasta.lean`; `Causality/` holds per-gadget `GadgetCausal` and `Verified` proofs
  (`Helpers`, `Basic`, `Bool`, `Bits`, `Mux`, `Cons`, `Curve`, `Transcript`, `Poseidon`, `Merkle`,
  `NonNative`, `NovaFold`) re-exported by `Causality.lean`.

## Files in this directory

| File | Contents |
| --- | --- |
| [requirements.md](requirements.md) | Decided requirements (`R` entries). |
| [decisions.md](decisions.md) | Confirmed design decisions (`D` entries). |
| [open-questions.md](open-questions.md) | Proposals (`P`), unreviewed implementation choices (`I`), open questions (`Q`), and answered questions. |
| [poc-results.md](poc-results.md) | Circuit DSL proof-of-concept results, lessons learned, and remaining gaps. |
| [benchmarks.md](benchmarks.md) | Native Lean vs. Rust (`pasta_curves`) field, curve, and MSM benchmark baselines. |
| [prior-art.md](prior-art.md) | Surveyed external projects. |
| [review-guide.md](review-guide.md) | Per-commit human review guides (`RG` entries). |
| [gadget-guide.md](gadget-guide.md) | Practical developer guide to writing and verifying gadgets. |
| [audit-2026-11-22.md](audit-2026-11-22.md) | Audit of the circuit definitions and specifications: `D16`–`D21` confirmed; `AUD-1`–`AUD-16` done (`RG-38`–`RG-63`), `AUD-17` deferred to R4. |
| [log.md](log.md) | Chronological log of sessions that changed the design. |
| [TODO.md](TODO.md) | Planned work and items under consideration. |
