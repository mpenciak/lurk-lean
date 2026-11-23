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

In rough dependency order. Item E8 still needs design discussion before implementation.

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

- **F1. Shrink Nova folding circuit overhead (`2.7×` gap: `59,009`c vs. `21,707`c; extends `C4` / `AUD-17`).**
  - *Scope*: `Lurk/Gadgets/{Bits,Curve,NonNative,NovaFold}.lean`, `Lurk/Nova/Augmented*.lean`, and
    `proofs/LurkProofs/{Gadgets,Causality}/*`.
  - *Baseline*: Primary Nova overhead `30,801`c (vs. `11,358`c), Secondary Nova `28,208`c (vs. `10,349`c).
  - *Levers*: optimize `toBitsStrict` / `lessThanConst`, `scalarMulBits` (e.g., windowed /
    incomplete-addition optimizations), `limbsMulMod` / `limbsReduce` (tighter carry & range checks),
    and `ivcStateHashCompact` (avoid redundant bit decompositions / consider rate-4 `t = 5` sponge).
    Maintain all `Spec` and `Verified` proofs.
- **F2. Shrink Lurk step circuit (`1.50×` gap: `16,452`c vs. `10,973`c; `R11` → `R4`).**
  - *Scope*: `Lurk/VM/{StepCircuit,CircuitGadgets}.lean` and
    `proofs/LurkProofs/VM/{CircuitGadgets,StepOps,StepRules,StepSoundness}.lean`.
  - *Baseline*: `16,452`c total (`stepValCont` `9,351`c / `56.8%` incl. `stepOp1` `1,449`c &
    `stepOp2` `1,152`c; `stepCompoundExpr` `6,064`c / `36.9%`; `stepVarLookup` `890`c / `5.4%`;
    top-level dispatch `147`c).
  - *Levers*: share a small pool of Poseidon hash/uncons slots multiplexed across mutually exclusive
    CEK rules (instead of dedicated per-branch `poseidonHashPtrsCompact` / `condUnconsPair`
    allocations), share `U64` bit decompositions across `stepOp1`/`stepOp2`, and tighten
    `caseSelectOneHot` / `selectPtr` muxes. Preserve compiled `R1CS.isSat` soundness & completeness.
- **F3. Accelerate Nova prover execution: witness gen, SpMV, and NIFS cross-term (pairs with `E6`).**
  - *Scope*: `Lurk/Circuit/Compile.lean`, `Lurk/Nova/{RelaxedR1CS,NIFS,IVC}.lean` (disjoint from
    `E6` in `Lurk/Field/` and `Lurk/Curve/`).
  - *Baseline*: `362.4 ms/cycle` vs. `29.0 ms/cycle` (`12.48×`), of which `~2×` remains beyond the
    `2.31×` circuit-size gap and `~2.5×` parallel MSM gap (`E6`).
  - *Levers*: profile `RecursiveSNARK.step` to split time across `witgen`, `R1CSShape.mulVec`,
    `NIFS.computeCrossTerm`, and `Pedersen.commit*`; parallelize sparse matrix-vector products
    (`Az`, `Bz`, `Cz`), cross-term computation, and witness/error-vector folding via `Task.spawn`;
    reduce allocation/boxing overhead in `Compiled.witgen`.
- **F4. Multi-frame batching (`rc > 1` Lurk steps per Nova fold cycle).**
  - *Scope*: `Lurk/VM/StepCircuit.lean`, `Lurk/Nova/{Augmented,IVC}.lean`, `Tests/LurkBench.lean`,
    and `proofs/LurkProofs/VM/StepSoundness.lean` *(coordinate with `F2`)*.
  - *Baseline*: `lurk2` currently folds `rc = 1` step/cycle (paying `59,009`c Nova overhead on every
    Lurk step); `lurk-beta` gains `3.6×` end-to-end going from `rc = 1` → `rc = 10` (`9.84 s` → `2.72 s`).
  - *Levers*: chain `rc` sequential copies of `lurkStepBody` inside one Primary Nova step circuit
    (with terminal/error stutter padding) so Nova folding overhead is amortized across `rc` steps.
- **F5. Reduce VM step count (`1.97×` gap: `668` Lean steps vs. `339` `lurk-beta` frames).**
  - *Scope*: `Lurk/Lang/{AST,Elaborate,CEK}.lean`, `Lurk/VM/{Tag,Store,PointerStep,StepCircuit}.lean`,
    and `proofs/LurkProofs/{Lang,VM}/*` *(coordinate with `F2`; touches core semantics)*.
  - *Baseline*: `fib-3` `137` vs. `66`, `go-base-10-1` `124` vs. `53`, `func-comm` `30` vs. `24`,
    `minroot-vdf-1` `147` vs. `88`, `sha256-mix-1` `230` vs. `108`.
  - *Levers*: eliminate currying overhead for multi-arg calls / `let` bindings, accelerate de Bruijn
    variable lookups (multi-hop or grouped frames), and fuse continuation push/pop transitions where
    net total prover work (`steps × constraints/step`) decreases.
- **F6. Accelerate setup `ppDigest` (`34.7×` setup gap: `24.64 s` vs. `0.71 s`).**
  - *Scope*: `Lurk/Nova/Digest.lean` *(coordinate with `C6` `AUD-19` / `AUD-24`)*.
  - *Baseline*: `computePPDigest` takes `23.52 s` (`95.5%` of `24.64 s` setup) hashing `1.08M`
    sparse R1CS entries with `t = 5` Poseidon across only 2 parallel tasks.
  - *Levers*: parallelize shape hashing across row chunks (Merkle/tree-hashed chunk digests via
    `Task.spawn`), or switch off-circuit `ppDigest` to a faster pure-Lean byte hash (SHA-256 /
    Blake3, matching `arecibo`'s SHA3-256 since `ppDigest` is never computed in-circuit — requires
    confirming a design change to `I24` / `AUD-19`).
