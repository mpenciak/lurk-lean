# To do

Things to do and things to consider, in no fixed commitment. The design notes in `docs/` record
what has been decided; this file records what has not been done yet. Nothing here is started unless
it says so.

Items marked **(Matej)** were raised by Matej on 2026-11-19. The rest were added while writing this
file, mostly from the gaps the proof of concept left open (see `docs/poc-results.md`).

When an item is finished, delete it here and record any decision it produced in `docs/decisions.md`
(and note it in `docs/log.md`).

## Suggested order

This is a proposal, not an agreement. (Items B1–B8, C1–C3, C5, D1–D4, and E1–E4 are complete.)

1. Continue the proving stack with the Lurk language and VM step circuit (E5), followed by deferred
   native curve/MSM optimization (E6), native curve/MSM verification (E7), and Nova `CompressedSNARK`
   (E8).

## C. Audit follow-ups

- **C4. Circuit audit optimization targets (`AUD-17`).** `docs/audit-2026-11-22.md` findings
  `AUD-1` through `AUD-16` are complete (`RG-38`–`RG-63`). `AUD-17` (constraint-count optimization
  targets for `limbsMulMod`, `scalarMulBits`, and `toBitsStrict`) remains deferred to the R4
  optimization workflow; delete this item once those optimization targets are resolved or folded
  into R4 benchmarks.
- **C6. Nova protocol and security audit follow-ups (`AUD-18`–`AUD-25`).** From
  [audit-2026-11-23.md](audit-2026-11-23.md):
  - **`AUD-18` (needs decision, blocks `E8` ZK)**: add random per-step state-hash blinding salt
    `r_i` / `r_next` to `IVCStateHashInput`, `PrimaryAdvice`, `SecondaryAdvice`, `Augmented.lean`,
    `BlindingSchedule`, and `RecursiveSNARK` (and update `NovaAugmented.lean` proofs) so a 2-step
    `CompressedSNARK` cannot leak `h1Out_1 = H_P(ppDigest, 1, z_0, z_1, default)` via
    `rU2.x[0] * (rU2.u)⁻¹ mod p` (or explicitly defer the circuit change to `E8`).
  - **`AUD-19` (needs decision)**: bind `arity`, `ckPrimary`, and `ckSecondary` into
    `computePPDigest` (`Lurk/Nova/Digest.lean`, resolving the gap against `D49` and `microsoft/Nova`),
    and encapsulate `PublicParams` (or validate `pp` in `verify`) so `pp.digest` cannot diverge from
    `(shapePrimary, shapeSecondary, ckPrimary, ckSecondary)`.
  - **`AUD-20`**: tighten the step-count guard in `RecursiveSNARK.verify` (and `proveStep`) from
    `numSteps < min(Pasta.p, Pasta.q)` to `numSteps * 2^128 < min(Pasta.p, Pasta.q)` (`D39`
    `cycleNovaFoldNoWrap`).
  - **`AUD-21`**: guard against silent vector truncation when `vals.size > params.gens.size` in
    `Pedersen.commit*` / `commitWitness` / `commitT` / `NIFS.prove`, and enforce equal witness
    vector lengths in `RelaxedR1CSWitness.fold`.
  - **`AUD-22`**: document and enforce the `StepCircuit` / `StepCircuitWithAdvice` relocatability
    contract (no raw `.var (.pub _)` wires when given `.aux` inputs; causal index-relocatable witness
    hints) across standalone `evalStep` and `primaryAugmentedBody`, and formalize `LawfulStepCircuit`
    in `proofs/`.
  - **`AUD-23`**: formally verify `Lurk/Nova/Augmented.lean` (`primaryAugmentedBody`,
    `secondaryAugmentedBody`), native-to-`CurvePoint` equivalence (alongside `E7`), and native
    `RelaxedR1CS` / `NIFS` / `RecursiveSNARK` soundness in `proofs/LurkProofs/`.
  - **`AUD-24`–`AUD-25`**: switch `computePPDigest`'s `t = 3` combiner to SAFE `Transcript` /
    `ioPatternTag`, export `DomainTag`'s registry list with a distinctness test, and apply minor
    boundary/macro cleanups in `Pedersen.lean`, `MSM.lean`, `Limbs4.lean`, and `RelaxedR1CS.lean`.

## E. The rest of the proving stack

In rough dependency order. Item E5's design is settled in [lurk-design.md](lurk-design.md); item E8
still needs design discussion before implementation.

- **E5. The Lurk language, backend VM, step circuit, and proofs** (design settled in
  [lurk-design.md](lurk-design.md); requirements `R5`–`R11`, decisions `D53`–`D60`):
  - **`E5a`**: Add `fgdorais/lean4-parseit` (`v1.0.0`) to `lakefile.toml`; implement `SExpr`, core
    de Bruijn `Expr` / `Val`, shared elaborator, `ParseIt` parser, `[lurk_sexp| ...]` / `[lurk| ...]`
    DSL with `$(x)` antiquotations, and `Tests/LurkParserDSL.lean`.
  - **`E5b`**: Add `lurkCommTag` / `lurkSymTag` to `DomainTag.lean`; implement tree-level `CEK.step?`,
    `evalFuel`, symbol/commitment Poseidon helpers, and `Tests/LurkEval.lean`.
  - **`E5c`**: Formalize inductive `BigStep` semantics and prove `BigStep ≃ CEK*` and `evalFuel`
    agreement in `proofs/LurkProofs/Lang/BigStep.lean`.
  - **`E5d`**: Implement the 6-wire pointer VM (`Tag`, `Store`, `PointerStep`) and differential tests
    against `CEK.step?` in `Tests/LurkVM.lean`.
  - **`E5e`**: Implement conditional VM gadgets (`condUnconsPair`, `condOpenComm`, zero-gated `U64`
    ops), `lurkStepCircuit : StepCircuitWithAdvice 6 Store`, and end-to-end `Nova.RecursiveSNARK`
    tests (`Tests/LurkVM.lean`, `Tests/LurkNovaIVC.lean`).
  - **`E5f`**: Prove `PoseidonCollision` tree-encoding injectivity and end-to-end `R1CS.isSat`
    soundness (with collision extraction, `D60`) and completeness for `lurkStepCircuit` in
    `proofs/LurkProofs/VM/`.
- **E6. Close the Lean-vs-Rust (`pasta_curves`) performance gap in fields, curves & MSM (deferred per D42)**:
  once Nova (`E4`) is running, profile and optimize `E1`–`E3` against the Rust `pasta_curves`
  v0.5.2 baselines recorded in [benchmarks.md](benchmarks.md) (currently 1.09×–1.13× on `mul`/`sqr`,
  1.38× on `inv`, 2.45× on `sqrt`, ~1.3× on Jacobian curve ops, and 1.85× seq / 2.62× par on
  `2^16` Pippenger MSM):
  - **Field ops**: dedicated squaring routine (`sqr` exploiting limb symmetry) and hand-tuned
    addition chains for `inv` (`p - 2`, `q - 2`) and Tonelli-Shanks `sqrt`.
  - **Curve ops & memory layout**: eliminate `PallasFp`/`Jacobian` heap boxing (e.g., flat
    unboxed 12-limb Jacobian structs or flat `UInt64` / `ByteArray` point and bucket buffers as
    noted in D40), and benchmark XYZZ / Renes-Costello-Batina coordinates and GLV endomorphism
    scalar multiplication.
  - **Parallel MSM**: reduce cross-thread allocator/RC contention under `Task.spawn` (bucket
    layout, in-place mutation of flat buffers, and window-size autotuning) to narrow the 2.62×
    parallel `2^16` MSM gap toward Rust + `rayon`.
- **E7. Formal verification of native Pasta curves & Pippenger MSM (deferred per D45)**: once Nova
  (`E4`) is running and `E2`/`E3` representations stabilize, prove native Jacobian curve ops against
  Mathlib's `WeierstrassCurve.Affine.Point` and prove signed-bucket Pippenger MSM equals naive
  $\sum s_i \cdot P_i$.
- **E8. Nova `CompressedSNARK` via Spartan + IPA (deferred per D49)**: succinct zero-knowledge
  compression of the final folded `RecursiveSNARK` relaxed R1CS witnesses over Pallas/Vesta
  (sumcheck + IPA polynomial commitment opening; requires resolving `AUD-18` state-hash blinding salt
  `r_i` and `AUD-19` commitment-key binding in `ppDigest`, including power-of-two IPA key sizes).
- **E9. Probabilistic / game-based cryptographic soundness modelling (Matej, D60):** explore
  modelling Poseidon collision resistance, Fiat-Shamir random-oracle reductions, and Pedersen binding/
  hiding games using probability monads in `proofs/` once the deterministic collision-extraction
  proofs (`E5f`) are in place.
