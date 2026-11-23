# To do

Things to do and things to consider, in no fixed commitment. The design notes in `docs/` record
what has been decided; this file records what has not been done yet. Nothing here is started unless
it says so.

Items marked **(Matej)** were raised by Matej on 2026-11-19. The rest were added while writing this
file, mostly from the gaps the proof of concept left open (see `docs/poc-results.md`).

When an item is finished, delete it here and record any decision it produced in `docs/decisions.md`
(and note it in `docs/log.md`).

## Suggested order

This is a proposal, not an agreement. (Items B1–B8, C1–C3, C5, D1–D4, and E1–E3 are complete.)

1. Continue the proving stack with the full Nova prover (E4) and the Lurk VM (E5), followed by
   deferred native curve/MSM optimization (E6) and verification (E7).

## C. Audit follow-ups

- **C4. Circuit audit optimization targets (`AUD-17`).** `docs/audit-2026-11-22.md` findings
  `AUD-1` through `AUD-16` are complete (`RG-38`–`RG-63`). `AUD-17` (constraint-count optimization
  targets for `limbsMulMod`, `scalarMulBits`, and `toBitsStrict`) remains deferred to the R4
  optimization workflow; delete this item once those optimization targets are resolved or folded
  into R4 benchmarks.

## E. The rest of the proving stack

In rough dependency order. Item E4 is designed (D49–D52); E5 and E8 still need design discussion
before implementation.

- **E4. Nova `RecursiveSNARK` (designed: D49–D52)**:
  - Resolve D36 (tracked public-input allocation/layout in `Lurk/Circuit/` per D51).
  - Native Relaxed R1CS (`Shape`, `Instance`, `Witness`, `RelaxedInstance`, `RelaxedWitness` with
    blinding scalars per D50), sparse matrix-vector products, cross-term `T`, and native NIFS
    prove/verify matching `cycleNovaNIFSVerifyCheckedCompact` (`ppDigest`, SAFE transcript, limbs).
  - Pallas/Vesta cycle IVC (`PublicParams`, primary & secondary augmented step circuits, verified
    augmented-circuit helper gadgets per D52, `RecursiveSNARK.proveStep` / `verify`, and positive +
    negative end-to-end multi-step IVC tests and benchmarks).
- **E5. The Lurk language and its reduction step**: decide the language subset, write the evaluator,
  and write the step circuit (reusing the tracked public-input allocation landed in E4 / D51). This
  is where the top-level correctness statement lives, including how hash collision resistance is
  modelled (Q5 in `docs/open-questions.md`).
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
  (sumcheck + IPA polynomial commitment opening).
