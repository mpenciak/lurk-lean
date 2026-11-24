# To do

Things to do and things to consider, in no fixed commitment. The design notes in `docs/` record
what has been decided; this file records what has not been done yet. Nothing here is started unless
it says so.

Items marked **(Matej)** were raised by Matej on 2026-11-19. The rest were added while writing this
file, mostly from the gaps the proof of concept left open (see `docs/poc-results.md`).

When an item is finished, delete it here and record any decision it produced in `docs/decisions.md`
(and note it in `docs/log.md`).

## Suggested order

This is a proposal, not an agreement. (Items B1–B8, C1–C3, C5, D1–D4, and E1–E5 are complete.)

1. Continue with Nova protocol audit follow-ups (C6), deferred native curve/MSM optimization (E6),
   the Lurk/Nova performance & circuit-size optimization tracks (F1–F6), native curve/MSM
   verification (E7), Nova `CompressedSNARK` (E8), and probabilistic cryptographic soundness
   modelling (E9).

## C. Audit follow-ups

- **C4. ~~Circuit audit optimization targets (`AUD-17`)~~ (DONE, `RG-112`, `I32`, paired with `F1`):**
  implemented and formally verified `lessThanConstFast`/`toBitsCanonicalFast`,
  `assertLimbsCanonicalFast`, super-column `limbsMulAddModFast`, and 3-bit signed odd-digit
  windowed `scalarMulBitsFast`, cutting `cycleNovaNIFSVerifyCheckedCompact` `22,652c → 11,104c`
  (`-51.0%`) and total Nova folding overhead `59,009c → 35,217c` (`-23,792c`, `-40.3%`).
- **C6. Nova protocol and security audit follow-ups (`AUD-18`–`AUD-25`).** From
  [audit-2026-11-23.md](audit-2026-11-23.md):
  - **`AUD-18` (decided: `D62`, blocks `E8` ZK)**: add random per-step state-hash blinding salt
    `r_i` / `r_next` to `IVCStateHashInput`, `PrimaryAdvice`, `SecondaryAdvice`, `Augmented.lean`,
    `BlindingSchedule`, and `RecursiveSNARK` (and update `NovaAugmented.lean` proofs) so a 2-step
    `CompressedSNARK` cannot leak `h1Out_1 = H_P(ppDigest, 1, z_0, z_1, default)` via
    `rU2.x[0] * (rU2.u)⁻¹ mod p`.
  - **`AUD-19` & `F6` (DONE, `RG-106`, `D63`)**: switched off-circuit `computePPDigest` to pure-Lean
    parallel SHA-256 tree hash binding `arity`, shapes, and full `ckPrimary`/`ckSecondary`
    generators (`23.52 s → 87.4 ms`), encapsulated `PublicParams`, and resolved `AUD-24`'s raw
    `t = 3` combiner tag.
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

- **C7. Security audit follow-ups (`AUD-26`–`AUD-37`).** From
  [audit-2026-11-24.md](audit-2026-11-24.md), at commit `ddcebe4`. Nothing is started. `AUD-26`,
  `AUD-27` and `AUD-29` need Matej's decision first; the audit lists the options.
  - **`AUD-26` (High, needs decision)**: `open` / `secret` accept commitment payloads that are not
    encodings of values, so false statements verify and commitments are not binding. Either
    constrain advice-derived pointers where they enter the control register (`open` payload,
    `car` / `cdr` results, lookup results), define the semantics over pointer data, or restrict
    which digests may be opened; then restate the soundness theorems without `hcov`.
  - **`AUD-27` (Medium, needs decision, revises `D60`)**: `PoseidonCollision` is provable and
    `CommitHashInjective` is refutable, so the `… ∨ PoseidonCollision` theorems are trivially true,
    `rc > 1` completeness is vacuous, and the `evalFuel` theorems are vacuous. Restate against an
    explicit list of hashed inputs.
  - **`AUD-28` (Medium)**: bind `GeneratorParams.packedBases` to `gens` (normalise in
    `fromComponents`, check in `isValid`, or make the constructor private).
  - **`AUD-29` (Medium, needs a small API decision)**: add a verifier whose inputs are the claim
    (`expr`, `v`), make `prove` fail or tag partial runs, and stop the CLI printing `VERIFIED` for a
    run that ended on fuel.
  - **`AUD-30`–`AUD-36` (Low)**: `ppDigest` `UInt64` truncation and `isWellFormed` column check;
    proof-coverage gaps (concrete-parameter instantiation, `sqrt` family, native VM; the step
    circuit ↔ Nova composition landed in `RG-144`); run-time enforcement of `ShortSyms` / `Expr.WellFormed`; splitting
    `LurkProof` into public proof and prover report; oracle tests for large MSM paths, Fast gadgets
    and `mulHi`; Fast-gadget guards and the `I32` wording; linear `ioPatternTag`.
  - **`AUD-31` follow-ups (from `RG-144` / `I36`)**: factor
    `RecursiveSNARK.{init,step}_complete` in `proofs/LurkProofs/Nova/IVC.lean` through a shared
    "the primary augmented circuit is satisfiable" hypothesis so that the `StepDeterministic` and
    `ExactHonestStep` variants are both short corollaries, removing the roughly 1,000 duplicated
    lines in Section 4 of `proofs/LurkProofs/VM/NovaComposition.lean`; and discharge the
    `PedersenHomomorphic` hypotheses of the Lurk completeness theorems with
    `mkPedersenHomomorphic` (`RG-141`).
  - **`AUD-37` (Info)**: documentation drift (`D62` wording, constraint and test counts,
    `lurk-design.md` §5.3 / §7.3 / §8.2, `I34`, stale docstrings) and representation footguns.

## E. The rest of the proving stack

In rough dependency order. Item E8 still needs design discussion before implementation.

- **E6. ~~Close the Lean-vs-Rust (`pasta_curves`) performance gap in fields, curves & MSM~~ (DONE, `RG-114`, `I33`–`I34`):**
  branchless `Limbs4` reduction, dedicated `montSqr`, 4-bit sliding-window `inv`/`sqrt` addition
  chains + divide-and-conquer `tonelliDlog` (`inv` `6.73 → 4.91 µs` [1.02× Rust], `sqrt` `10.8 →
  7.4 µs`), flat 12-`UInt64` `Jacobian` (`1.10×–1.14×` Rust), and zero-alloc `ByteArray` +
  `FlatXYZZ` parallel Pippenger MSM (beating Rust sequentially at all sizes and reaching
  `23.24 ms` quiet / `28.20 ms` loaded vs. Rust `rayon` `26.33 ms` at `2^16`, **2.57× faster**),
  with all `PastaField.lean` proofs preserved.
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

## F. Performance & circuit-size optimization levers (high-water mark: [benchmarks.md](benchmarks.md))

Added 2026-11-23 from the Lean (`lurk2`) vs. Rust (`lurk-beta`, Pallas/Vesta Nova) high-water-mark
comparison (`lake exe bench lurk` vs. `bench/lurk_beta_compare.rs`; `RG-103`). Current baselines:
`16,452`c Lurk step, `30,801`c Primary Nova, `28,208`c Secondary Nova (`75,461`c combined vs.
`32,698`c in `lurk-beta` at `rc = 1`), `24.64 s` setup, `362.4 ms/cycle` (`242.1 s` across `668`
steps vs. `9.84 s` at `rc = 1` / `2.72 s` at `rc = 10` in `lurk-beta`), and `~207 ms` verify.

Tracks `F1`, `F2`, `F3` (+ `E6`), and `F6` touch largely disjoint files and can be pursued in
parallel; `F4` and `F5` should be coordinated with `F2`. Measure every change against
`lake exe bench lurk` (and `lake exe bench lurk-eval` for step counts) and preserve all `proofs/`
theorems (`R4`).

- **F1. ~~Shrink Nova folding circuit overhead (`C4` / `AUD-17`)~~ (DONE, `RG-112`, `I32`):**
  shrunk `cycleNovaNIFSVerifyCheckedCompact` `22,652c → 11,104c` (`-51.0%`), Primary Nova overhead
  `30,801c → 18,905c`, and Secondary Nova `28,208c → 16,312c` (total Nova folding overhead
  **`59,009c → 35,217c`**, `-23,792c`, `-40.3%`, `0 blowupWarnings`), preserving every `Spec`,
  `AssertSpec`, `GadgetCausal`, and `Verified` theorem in `proofs/`.
- **F2. ~~Shrink Lurk step circuit~~ (DONE, `RG-110`, `I30`):** pooled 52 dedicated Poseidon
  permutations → 14 and 7 `U64` `toBits` → 3 across mutually exclusive CEK rules, shrinking
  `lurkStepCircuit` from **`16,452c → 5,234c`** (**3.14× smaller, -11,218c**, >2× below
  `lurk-beta`'s `10,973c`, `0 blowupWarnings`) with full `lurkStep_compile_sound`/
  `lurkStep_compile_complete`/`BigStep` proofs preserved.
- **F3. ~~Accelerate Nova prover execution: witness gen, SpMV, and NIFS cross-term~~ (DONE, `RG-107`–`RG-108`):**
  parallelized zero-RC unboxed 4-limb SpMV / fused cross-term / `isSat` / `vecAddScaled` (`198.89 ms
  → 21.14 ms`, **9.4×**), specialized `witgen` / `Lin.eval`, and parallelized `RecursiveSNARK.proveStep`
  DAG (Twin-MSM `commW`+`commT`, async witness folds, overlapped `evalStep`, parallel `verify`),
  cutting Nova `cubicStep` recursive proving `222.9 ms → 126.9 ms` (`207.1 ms → 101.9 ms`
  zero-blinded) and Lurk proving `~362 ms → ~180–199 ms/step` (**~1.9×**). *(Note: streaming
  `PointerStep`/`Store` ahead of Nova was evaluated and rejected as NO-GO because `ptrRun` takes
  only `0.02%` of prove time.)*
- **F4. ~~Multi-frame batching (`rc > 1` Lurk steps per Nova fold cycle)~~ (DONE, `RG-111`, `I31`):**
  implemented `lurkMultiStepBody`/`lurkMultiStepCircuit rc` + `ptrRunCheckpoints` `zNext?` wiring +
  full `lurkMultiStepBody_verified`/`lurkMultiStep_compile_sound`/`complete`/`BigStep` proofs in
  `StepSoundness.lean`. At `rc = 10`, step circuit is `52,340c` (`2.08×` smaller than `lurk-beta`'s
  `109,127c`) and 668 steps prove in 68 cycles in **`18.83 s`** (`28.18 ms/step`, **12.8× faster**
  than the `242.1 s` baseline).
- **F5. Reduce VM step count (`F5a` 4-hop variable lookup DONE, `RG-116`, `I35`: `668 → 535` steps, `-19.9%`; further AST uncurrying / continuation fusion deferred).**
  - *Done (`F5a`)*: upgraded `CEK.step?`, `ptrStep`, and `stepVarLookup` to 4-hop variable lookup
    (`fib-3` `137 → 113`, `go-base-10-1` `124 → 92`, `func-comm` `30 → 30`, `minroot-vdf-1`
    `147 → 123`, `sha256-mix-1` `230 → 177`), cutting `rc = 10` cycles `68 → 56` and total proving
    `10.02 s → 8.89 s` while preserving `D55`–`D58` and `BigStep`.
  - *Remaining optional levers*: multi-arg AST uncurrying (would revisit `D55`) or continuation
    push/pop fusion if further step reduction is needed.
- **F6. ~~Accelerate setup `ppDigest`~~ (DONE, `RG-106`, `D63`):** switched `computePPDigest` to
  pure-Lean parallel SHA-256 tree hash binding `arity`, shapes, and full commitment keys (`23,520 ms
  → 87.43 ms`, **269× faster**; total Lurk setup `24.64 s → 1.19 s`).
