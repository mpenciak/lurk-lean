# To do

Things to do and things to consider, in no fixed commitment. The design notes in `docs/` record
what has been decided; this file records what has not been done yet. Nothing here is started unless
it says so.

Items marked **(Matej)** were raised by Matej on 2026-11-19. The rest were added while writing this
file, mostly from the gaps the proof of concept left open (see `docs/poc-results.md`).

When an item is finished, delete it here and record any decision it produced in `docs/decisions.md`
(and note it in `docs/log.md`).

## Suggested order

This is a proposal, not an agreement. (Items B1–B8, C1–C3, C5, and D1–D4 are complete.)

1. Continue the proving stack with native Pasta curves & parallel Pippenger MSM (E2–E3), full Nova
   prover (E4), and the Lurk VM (E5).

## C. Audit follow-ups

- **C4. Circuit audit optimization targets (`AUD-17`).** `docs/audit-2026-11-22.md` findings
  `AUD-1` through `AUD-16` are complete (`RG-38`–`RG-63`). `AUD-17` (constraint-count optimization
  targets for `limbsMulMod`, `scalarMulBits`, and `toBitsStrict`) remains deferred to the R4
  optimization workflow; delete this item once those optimization targets are resolved or folded
  into R4 benchmarks.

## E. The rest of the proving stack

In rough dependency order. None of this is designed yet; each needs its own discussion first.

- **E2. The Pallas and Vesta curves (designed: D42, D45)**: fast Jacobian PoC over `PallasFp` and
  `VestaFp` ($a = 0, b = 5$: `dbl-2009-l`, `madd-2007-bl`, `add-2007-bl`, Montgomery batch
  inversion, conversion to/from `CurvePoint`), differential-tested against verified `CurvePoint`
  `pointAdd`/`scalarMulBits`.
- **E3. Multi-scalar multiplication & Pedersen commitments (designed: D43, D44, D45)**: signed-bucket
  Pippenger parallelized across windows via `Task.spawn`, pure-Lean Poseidon try-and-increment
  generator derivation (domain-tagged in `DomainTag.lean`), Pedersen commitment API, benchmarks, and
  differential tests against naive $\sum s_i \cdot P_i$.
- **E4. Nova**: relaxed R1CS, the folding scheme, and the verifier circuit. The verifier circuit
  needs in-circuit curve arithmetic and non-native field arithmetic as gadgets.
- **E5. The Lurk language and its reduction step**: decide the language subset, write the evaluator,
  and write the step circuit. Before building the step circuit, resolve D36 (former `I15`: replace
  raw `pubInput i` / separate `numPub` with tracked public-input allocation or layout). This is
  where the top-level correctness statement lives, including how hash collision resistance is
  modelled (Q5 in `docs/open-questions.md`).
- **E6. Native curve & MSM optimization pass (deferred per D42)**: once Nova (`E4`) is running,
  profile and optimize `E2`/`E3` (e.g., XYZZ / RCB projective benchmarks, GLV endomorphism scalar
  multiplication, flat `UInt64` bucket/scalar buffers as noted in D40, and window-size autotuning).
- **E7. Formal verification of native Pasta curves & Pippenger MSM (deferred per D45)**: once Nova
  (`E4`) is running and `E2`/`E3` representations stabilize, prove native Jacobian curve ops against
  Mathlib's `WeierstrassCurve.Affine.Point` and prove signed-bucket Pippenger MSM equals naive
  $\sum s_i \cdot P_i$.
