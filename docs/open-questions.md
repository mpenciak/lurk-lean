# Open questions, proposals, and unreviewed choices

Unsettled items live here: **Proposed** recommendations (`P`), **Implemented, not reviewed** choices
made while writing code (`I`), and **Open** questions (`Q`). When a proposal or implementation
choice is confirmed, move it to [decisions.md](decisions.md) with a new `D` number (noting any old
`P` or `I` number).

## Proposals

None currently awaiting confirmation. Earlier proposals P1 to P8 were confirmed or completed (see
[decisions.md](decisions.md) and [poc-results.md](poc-results.md)).

## Choices made while implementing

- **I28. SHA-256 parallel tree-hash layout and 250-bit LE truncation for `computePPDigest` (Implemented, not reviewed, 2026-11-23; implements D63 / F6 / AUD-19 / AUD-24).**
  `Lurk/Nova/Digest.lean` implements pure-Lean FIPS 180-4 SHA-256 with fixed 24-byte ASCII domain
  tags (`"lurk2/nova/{shape_mat,mat_chunk,r1csShape,ck_pallas,ck__vesta,pp_digest}/v01"`),
  deterministic `4096`-row parallel matrix chunking (`ppDigestMatrixChunkRows = 4096`), canonical
  non-Montgomery `toLimbs4` little-endian encoding of field elements, and little-endian 250-bit
  truncation (`bytesToTrunc250`) embedded identically in both `VestaFp` and `PallasFp`.
- **I29. Compile-time `PublicParams` encapsulation via `private mk` + validated constructors (Implemented, not reviewed, 2026-11-23; implements D63 / AUD-19).**
  `Lurk/Nova/IVC.lean` encapsulates `PublicParams` with `private mk` and exposes validated
  `fromComponents`, `fromPrecomputed`, and `isValid`, preventing mismatched `(shape, ck, digest)`
  substitution without re-hashing ~48 MB inside `RecursiveSNARK.verify`.
- **I30. Modular per-block Poseidon & `U64` slot pooling in `lurkStepCircuit` (Implemented, not reviewed, 2026-11-23; implements F2 / R4).**
  `Lurk/VM/StepCircuit.lean` pools 52 dedicated `neptuneVestaT5` permutations down to 14 (5 in
  `stepCompoundExpr`, 5 in `stepValCont`, 1 in `stepOp1`, 1 in `stepOp2`, 2 in `stepVarLookup`)
  and 7 `U64` `toBits` calls down to 3 (`u64ArithPool`), shrinking `lurkStepCircuit` from
  `16,452c → 5,234c` (`3.14×`) while preserving the modular boundaries of all 5 step sub-gadgets
  and keeping `StepOps`/`StepRules`/`StepSoundness` proofs decoupled.
- **I31. Recursive `lurkMultiStepBody` (`rc > 1`) with `D56` stutter padding and `ptrRunCheckpoints` `zNext?` wiring (Implemented, not reviewed, 2026-11-23; implements F4 / R4).**
  `Lurk/VM/StepCircuit.lean` chains `rc` sequential `scope s!"frame_{k}" (lurkStepBody proj)` calls
  with zero extra in-circuit padding muxes (relying on `D56` `Tag.terminal`/`Tag.error` stuttering),
  wires per-cycle checkpoints `zNext?` from `ptrRunCheckpoints` into `RecursiveSNARK.{init,step}`,
  and adds `rc`/`numCycles` fields (defaulting to `1`/`numSteps`) to `LurkProof` so
  `LurkProof.verify` checks `numCycles`.
- **I32. D12-additive `*Fast` Nova folding gadget variants (`toBitsCanonicalFast`, `assertLimbsCanonicalFast`, `limbsMulAddModFast`, `pointDoubleCanonGadget`, `scalarMulBitsFast`) (Implemented, not reviewed, 2026-11-23; implements F1 / C4 / AUD-17; clarified per AUD-35, RG-126).**
  Optimized gadget implementations are added alongside the baseline gadgets and wired into
  `cycleNovaNIFSVerify{,Checked}Compact` and `ivcStateHashCompact`, shrinking total Nova folding
  overhead from `59,009c → 35,217c` (`-23,792c`, `-40.3%`) while keeping baseline gadgets and
  existing count tests intact. Four variants satisfy the exact baseline `D12` specs, while
  `scalarMulBitsFast` implements `scalarMulBitsOnCurveSpec b` (requiring `onCurve b inp.point`,
  including canonical infinity — discharged at all Nova call sites by `assertOnCurve` /
  `RunningValid`, documented on `scalarMulBitsFast{,With}` in `RG-126`).
- **I33. Branchless 64-bit masked `Limbs4` reduction & non-exposed `PallasFp.inv`/`VestaFp.inv` (Implemented, not reviewed, 2026-11-23; implements E6).**
  `Lurk/Field/Limbs4.lean` uses branchless `0 - borrow` 64-bit masks (`condSub`, `subMod`,
  `negMod`) to eliminate 86% of intermediate heap allocations, and `Lurk/Field/Pasta.lean` places
  the 4-bit sliding-window addition-chain `inv` in a non-exposed `public section` with `inv_zero`/
  `inv_of_ne_zero` equational lemmas so downstream proof kernels never zeta-reduce the 27-step DAG.
- **I34. Flat 12-`UInt64` `Jacobian` + parallel-chunked `ByteArray` / `FlatXYZZ` MSM buckets (Implemented, not reviewed, 2026-11-23; implements E6; clarified per AUD-37).**
  `Lurk/Curve/Pasta.lean` uses a scalar-only 12-`UInt64` `Jacobian` struct, and `Lurk/Curve/MSM.lean`
  packs bases/scalars in parallel into flat `ByteArray`s (read via `USize` `ByteArray.uget` with
  zero atomic RC traffic), mutates 16-`UInt64` `FlatXYZZ` buckets in-place via `Array.modify`, and
  uses L2-resident windows (`c = 12` for `2048 ≤ n < 32768`, `c = 13` with 3 sub-window splits at
  `n ≥ 32768`).
- **I35. 4-hop variable lookup in `CEK.step?` / `ptrStep` / `stepVarLookup` with `VarLookupStoreReady` (Implemented, not reviewed, 2026-11-23; implements F5a).**
  Rules 3/4 resolve `idx ∈ {0..3}` in one step (advancing 4 `envCons` cells per step for `idx ≥ 4`)
  with zero-`toBits` index dispatch, preserving `D55`–`D58` and the `BigStep` relation while
  extending `VarLookupStoreReady` to cover the first 4 `envCons` cells (`668 → 535` steps, `-19.9%`).
- **I36. `ExactHonestStep` honest-trace completeness contract for Lurk-in-Nova, in place of `StepDeterministic` (Implemented, not reviewed, 2026-11-24; implements AUD-31).**
  The generic Nova completeness theorems in `proofs/LurkProofs/Nova/IVC.lean`
  (`RecursiveSNARK.{init,step,proveSteps}_complete`) assume `StepDeterministic stepSpec`: the step
  specification's postcondition admits at most one next state per input state. The agent that
  wrote `proofs/LurkProofs/VM/NovaComposition.lean` judged this unprovable for `lurkStepCircuit` /
  `lurkMultiStepCircuit rc`, because those circuits read hash preimages from advice and Poseidon is
  many-to-one, so the postcondition does not determine the next state. The file instead defines
  `ExactHonestStep step adv z zNext`, which says only that the *honest* witness for advice `adv` on
  input `z` satisfies the step constraints and outputs `zNext`, and re-proves Nova completeness
  from it (`exactNova_{init,step,proveSteps}_complete`). The Lurk instances
  (`exactHonestStep_lurkStep`, `exactHonestStep_lurkMultiStep`) need a real CEK transition, ready
  `Store` advice and no finite-query `eq` collision (`AUD-27`). The original agent recorded no
  rejected alternatives; the obvious one, strengthening the Lurk postcondition until it is
  deterministic, would need a global collision-freedom assumption of the kind `AUD-27` showed to
  be refutable (this reading is the later agent's, not the author's). Cost: Section 4 of `NovaComposition.lean` duplicates about
  1,000 lines of `Nova/IVC.lean`; see `TODO.md` for the refactor that would remove it.

Earlier choices I1 to I18 were confirmed as D22 to D39, I19 to I21
were confirmed as D46 to D48, and I22 to I27 were confirmed/resolved as D61 to D66 (see
[decisions.md](decisions.md)).

## Open questions

- **Q7. What to build next.** The candidate work and a suggested order are in [TODO.md](TODO.md). The
  order has not been agreed.

## Answered questions

Q1 became D9, Q2 became D6, Q4 became D41, Q5 became D60, Q6 became D5. Q3 (variable bookkeeping in
proofs) is answered in part under "What we learned" in [poc-results.md](poc-results.md) and survives
as gap 1.
