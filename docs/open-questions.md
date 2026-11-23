# Open questions, proposals, and unreviewed choices

Unsettled items live here: **Proposed** recommendations (`P`), **Implemented, not reviewed** choices
made while writing code (`I`), and **Open** questions (`Q`). When a proposal or implementation
choice is confirmed, move it to [decisions.md](decisions.md) with a new `D` number (noting any old
`P` or `I` number).

## Proposals

None currently awaiting confirmation. Earlier proposals P1 to P8 were confirmed or completed (see
[decisions.md](decisions.md) and [poc-results.md](poc-results.md)).

## Choices made while implementing

Earlier choices I1 to I18 were confirmed as D22 to D39, and I19 to I21 were confirmed as D46 to D48
on 2026-11-22 (see [decisions.md](decisions.md)). The following choices were made while implementing
Nova `RecursiveSNARK` (E4) and await Matej's review:

### I22. `PubShape` and `PubCircuit` tracked public-input allocation (Implemented, not reviewed, 2026-11-22)

Implemented tracked public-input allocation (resolving D36 per D51) via a `PubShape` typeclass
extending `Shape` (`pubWidth`, `pubWires`, `encodePub`, `decodePub`), a sequential `PubCircuit F H α`
builder monad (`allocPub`, `allocPubVec`, `allocPubShape`, `exposePub`, single-pass
`PubCircuit.compile` backed by `Circuit.build`), and `compileWithPubShape` (automatically setting
`numPub := PubShape.pubWidth (T := In)`). Core `PubShape` instances (`Single`, `UnitShape`, `Both`,
`VecOf`) live in `Lurk/Circuit/PubInput.lean`; gadget-type instances (`Ptr`, `CurvePoint`, `Limbs`,
`R1CSInstance`, `RelaxedR1CSInstance`, `CycleR1CSInstance`, `CycleRelaxedR1CSInstance`) live in
`Lurk/Gadgets/PubInput.lean` so `Lurk/Circuit/` remains free of gadget imports. Low-level `pubInput`
and `Circuit.compile` remain intact so all existing gadget theorems stay unbroken, while
`proofs/LurkProofs/PublicInput.lean` proves `LawfulPubShape` and end-to-end `R1CS.isSat` soundness
and completeness theorems (`Verified.compilePub_{sound,complete}_isSat`,
`AssertSpec.Verified.compilePub_{sound,complete}_isSat`, and `PubCircuit.compile_{sound,complete}_isSat`).

Reason: eliminates raw public-input index and `numPub` mismatches by construction in Nova's
augmented circuits and future Lurk VM circuits without churning existing verified gadgets.
Rejected: removing `pubInput` / `Circuit.compile` outright (unnecessary proof churn with no
soundness gain); placing gadget `PubShape` instances inside `Lurk/Circuit/PubInput.lean` (would
create circular imports between `Circuit/` and `Gadgets/`).

### I23. 250-bit cross-field IVC state hash and `assertNativeMatchesLimbs` bridge (Implemented, not reviewed, 2026-11-22)

Both Primary (`stateArity = arity`) and Secondary (`stateArity = 0`) augmented circuits share a
unified `ivcStateHashCompact` gadget (`Lurk/Nova/AugmentedGadgets.lean`, `Lurk/Nova/Augmented.lean`)
absorbing `(ppDigest, i, z0, zi, U.commW, U.commE, U.u, limbsVecFlat U.x)`
(`9 + 2 * stateArity + ioArity * 4` field elements) into a SAFE pattern-bound Neptune Poseidon
`t = 3` sponge (`DomainTag.novaIVCStateDomainSep = "IVCS"`, `DomainTag.novaIVCStateIOPattern`),
truncating the squeezed field element to its low `novaHashBits = 250` bits
(`< 2^250 < min(Pasta.p, Pasta.q)`), and outputting both `hNative : Lin F` and
`hLimbs : Limbs 4 (Lin F)`. When Secondary (over `PallasFp`, modulus `p < q`) forwards Primary's
output hash `u1.x[0]` (`Limbs 4` representing a `VestaFp` element) onto its own public input
`pubIO[0] : PallasFp`, it enforces `assertNativeMatchesLimbs 64 250 pubIO[0] u1.x[0]` (bit-decomposing
`pubIO[0]` to 250 bits and constraining limb equality), while Primary forwards Secondary's
`u2.x[1]` (`< p < q`) injectively via `limbsToField 64`. Both gadgets are formally verified in
`proofs/LurkProofs/{Gadgets,Causality}/NovaAugmented.lean` (D52).

Reason: 250-bit truncation retains 125-bit collision security while guaranteeing every IVC state hash
embeds injectively into both `PallasFp` and `VestaFp`; `assertNativeMatchesLimbs` closes the
`Pasta.q > Pasta.p` wraparound attack where distinct `VestaFp` limb encodings could alias modulo `p`
in the Secondary circuit. Rejected: full 255-bit hashes (require cross-field range reduction or risk
wraparound aliasing); unchecked `limbsToField` forwarding in Secondary (unsound when `q > p`).
*Audit note (2026-11-23, [audit-2026-11-23.md](audit-2026-11-23.md) `AUD-18`)*: unlike
`microsoft/Nova` (`H(vk, i, z_0, z_i, U, r_i)`), `IVCStateHashInput` currently omits a random
per-step blinding scalar `r_i`, which allows a 2-step `CompressedSNARK` (`E8`) observer to recover
`H_P(ppDigest, 1, z_0, z_1, default) = rU2.x[0] * (rU2.u)⁻¹ mod p` and test low-entropy intermediate
states `z_1` offline; needs Matej's decision on adding `r_i` / `r_next` now vs. in `E8`.

### I24. Dual-field parallel `t = 5` SAFE Poseidon `ppDigest` (Implemented, not reviewed, 2026-11-22)

`computePPDigest` (`Lurk/Nova/Digest.lean`) hashes `shapePrimary : R1CSShape VestaFp` and
`shapeSecondary : R1CSShape PallasFp` in parallel via `Task.spawn` using a streaming rate-4 Neptune
Poseidon `t = 5` (`R_F = 8`, `R_P = 56`, `x^5`) SAFE duplex sponge (`DomainTag.novaPPDigestIOPattern`,
`DomainTag.novaPPDigestDomainSep = "PPDG"`), absorbing an injective length-prefixed serialization
`(numPub, numAux, a.size, b.size, c.size, nnzA, nnzB, nnzC)` followed by each row's length and
`(col, coeff)` pairs. Each squeezed shape digest is truncated to `ppDigestTruncBits = 250` bits
(`h1, h2 < 2^250 < min(Pasta.p, Pasta.q)`), then combined with `DomainTag.novaPPDigestDomainSep`
via Neptune Poseidon `t = 3` in each curve's field to produce
`PPDigest { primary : VestaFp, secondary : PallasFp }`.

Reason: hashing each R1CS shape natively in its own field avoids non-native limb conversion across
tens of thousands of matrix entries; `t = 5` (`rate = 4`) plus streaming absorption and `Task.spawn`
parallelism keeps setup hashing fast (~68 ms for two 250-constraint shapes) while remaining
bit-for-bit identical to `Transcript` with zero external dependencies (D4). Rejected: external
SHA-256/Blake3 FFI (violates D4/D2); serial `t = 3` hashing (slower setup).
*Audit note (2026-11-23, [audit-2026-11-23.md](audit-2026-11-23.md) `AUD-19`, `AUD-24`)*:
`computePPDigest` currently hashes only `shapePrimary` and `shapeSecondary`, omitting `arity`,
`ckPrimary`, and `ckSecondary` (diverging from `D49` and `microsoft/Nova`), and combines `(h1, h2)`
with a raw `UInt32` capacity tag rather than SAFE `ioPatternTag`; needs Matej's decision on
full-generator vs. descriptor key binding.

### I25. Pallas/Vesta cycle role assignment, standalone compiled `evalStep`, and `BlindingSchedule` (Implemented, not reviewed, 2026-11-22)

In `Lurk/Nova/Augmented.lean` and `Lurk/Nova/IVC.lean` (D49, D50), Primary circuits run over
`VestaFp` (committing on Pallas) and execute the user's `StepCircuit` / `StepCircuitWithAdvice`,
while Secondary circuits run over `PallasFp` (committing on Vesta) with `stateArity = 0` (folding
Primary instances and forwarding IVC hashes without secondary user state). `PublicParams.setupWithAdvice`
compiles the user step circuit standalone as `evalStep` alongside the Primary and Secondary augmented
circuits so `RecursiveSNARK.proveStep` computes `z_{i+1}` directly via `evalStep.witgen`. Pedersen
blinding scalars `(rW, rE, rT)` on both curves are supplied via an explicit `BlindingSchedule`
parameter (defaulting to deterministic zero blinding for tests, or caller-supplied blinding scalars
for hiding commitments per D50).

Reason: keeping Secondary minimal (`stateArity = 0`) follows standard Nova IVC when folding a single
VM step; executing the compiled `evalStep` eliminates native-vs-circuit evaluator drift by
construction; and `BlindingSchedule` keeps `proveStep` pure and deterministic in tests while
supporting full Pedersen hiding in production. Rejected: requiring callers to pass a separate native
evaluator alongside `StepCircuit` (drift risk); coupling `proveStep` to `IO` randomness directly.
*Audit note (2026-11-23, [audit-2026-11-23.md](audit-2026-11-23.md) `AUD-20`, `AUD-22`)*: dual
synthesis of `step` at aux offset `0` (`evalStep`, `numPub = arity`) and offset `n₀ > 0`
(`primaryAugmentedBody`, `numPub = 2`) requires `StepCircuit`s not to call raw `pubInput` and to use
index-relocatable witness hints (`AUD-22`), and `RecursiveSNARK.verify`'s step-count guard should
enforce `numSteps * 2^128 < min(Pasta.p, Pasta.q)` (`AUD-20`).

### I26. `ShortSyms` (`≤ 93` UTF-8 bytes) boundary in `hashSym` collision extraction (Implemented, not reviewed, 2026-11-23)

In `Lurk/Lang/CEK.lean`, `hashSym` folds 3-limb (93-byte) blocks through lane-1 `poseidonPerm`
starting from `acc₀ = VestaFp.ofNat s.utf8ByteSize`, without a final length-binding permutation. As
a result, two symbols with *different* non-zero block counts `k₁ ≠ k₂` can produce equal digests if
`acc₀` of the shorter string equals an intermediate `hashSymStep` output of the longer string (a
preimage rather than a two-input `poseidonPerm` collision). To keep `CEK.lean` aligned with
`docs/lurk-design.md` Section 6.1 while keeping `PoseidonCollision` strictly a two-input
`poseidonPerm` collision (`D60`), `proofs/LurkProofs/VM/Collision.lean` proves
`hashSym_eq_imp_eq_or_collision_of_same_blocks` for arbitrary equal-block-count symbols and
`hashSym_eq_imp_eq_or_collision` unconditionally for single-block symbols (`utf8ByteSize ≤ 93`),
carrying `*.ShortSyms` alongside `*.WellFormed` in `StepSoundness.lean`.

Reason: 93 UTF-8 bytes covers all practical Lurk identifiers while keeping the collision-extraction
proposition purely a single-permutation collision with zero extra hashing cost; adding a final
length-binding permutation (e.g., absorbing `utf8ByteSize` at the *end* of the fold) would lift the
93-byte bound for arbitrary-length symbols if desired later.

### I27. Lurk CLI and interactive REPL via `leanprover/lean4-cli` (`v4.36.0`) (Implemented, not reviewed, 2026-11-23)

Added `leanprover/lean4-cli` (`v4.36.0`) to `lakefile.toml` (pure Lean, zero Mathlib imports,
preserving `D4`) and implemented `Lurk/CLI.lean` + `Main.lean` (`[[lean_exe]] name = "lurk"`)
mirroring `lurk-beta`'s core workflows without `lurk-beta`-specific quirks: `lurk [FILE]` (or
`eval`, `repl`, `prove`, `parse`, `-l/--limit`, `--prove`, `--trace`/`--steps`), plus an interactive
multi-line REPL supporting `!(def ...)`, `!(defrec ...)`, `!(load ...)`, `!(assert ...)`,
`!(assert-eq ...)`, `!(assert-error ...)`, `!(commit ...)`, `!(hide ...)`, `!(open ...)`,
`!(prove ...)` (lazily caching `Nova.PublicParams 6 Store`), `!(limit ...)`, `!(clear)`, `!(help)`,
and `!(quit)` / `:q`.

Reason: keeping the entry point in a thin `Main.lean` lets `Tests/LurkCLI.lean` import and test
`Lurk.CLI` directly without clashing on top-level `main`, and `lean4-cli` provides standard flag,
subcommand, and help parsing with minimal boilerplate.

## Open questions

- **Q7. What to build next.** The candidate work and a suggested order are in [TODO.md](TODO.md). The
  order has not been agreed.

## Answered questions

Q1 became D9, Q2 became D6, Q4 became D41, Q5 became D60, Q6 became D5. Q3 (variable bookkeeping in
proofs) is answered in part under "What we learned" in [poc-results.md](poc-results.md) and survives
as gap 1.
