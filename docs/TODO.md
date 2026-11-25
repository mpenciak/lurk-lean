# To do

Things to do and things to consider, in no fixed commitment. The design notes in `docs/` record
what has been decided; this file records what has not been done yet. Nothing here is started unless
it says so.

Items marked **(Matej)** were raised by Matej on 2026-11-19. The rest were added while writing this
file, mostly from the gaps the proof of concept left open (see `docs/poc-results.md`).

When an item is finished, delete it here and record any decision it produced in `docs/decisions.md`
(and note it in `docs/log.md`).

## Suggested order

This is a proposal, not an agreement. (Items B1–B8, C1–C8, D1–D4, E1–E7, F1–F4, F5a, and F6 are
complete; see [audit-2026-11-23.md](audit-2026-11-23.md), [audit-2026-11-24.md](audit-2026-11-24.md),
and [benchmarks.md](benchmarks.md).)

1. Nova `CompressedSNARK` via Spartan + IPA (`E8`), optional probabilistic cryptographic soundness
   modelling (`E9`), and optional further VM step-count reductions (`F5` uncurrying / continuation
   fusion).

## E. The rest of the proving stack

In rough dependency order. The design for `E8` is settled (`D79`–`D83`,
[compressed-snark-design.md](compressed-snark-design.md)) and ready for modular implementation
(`E8a`–`E8e`):

- **E8. Nova `CompressedSNARK` via Spartan + IPA (`D49`, `D79`–`D83`; full blueprint in
  [compressed-snark-design.md](compressed-snark-design.md))**:
  - **E8a**: MSB-first `MLE` / `EqPoly`, domain-separated SHA-256 `ByteTranscript` (`D81`), and
    compressed degree-2 / degree-3 `Sumcheck` prover & verifier (`Lurk/Nova/{Transcript,MLE,Sumcheck}.lean`,
    `Tests/NovaSumcheck.lean`).
  - **E8b**: Power-of-two `ipaKeySize` in `PublicParams.setup*`, `DomainTag` `U_ipa` derivation
    (`D80`), and blinded Schnorr ZK-IPA with single-MSM verification over Pallas & Vesta
    (`Lurk/Gadgets/DomainTag.lean`, `Lurk/Nova/{RelaxedR1CS,IVC,IPA}.lean`, `Tests/NovaIPA.lean`).
  - **E8c**: Zero-knowledge random-instance `RelaxedNIFS` folding, split-`Z` Relaxed-R1CS `Spartan`
    SNARK with shared-point evaluation batching (`D79`), cycle-of-curves `CompressedSNARK`, and
    33-byte point-compressed `toBytes`/`ofBytes` serialization (`D83`;
    `Lurk/Nova/{RelaxedNIFS,Spartan,CompressedSNARK}.lean`, `Tests/NovaCompressed.lean`).
  - **E8d**: Per-cycle random IVC `BlindingSchedule`, witness-free `LurkCompressedProof`,
    claim-bound `verifyCompressed{,Error}Claim{,Checked}`, CLI `--compress` & REPL
    `!(prove-compressed ...)`, and `lake exe bench` + `lurk-beta` compression benchmarks (`D83`;
    `Lurk/VM/StepCircuit.lean`, `Lurk/CLI.lean`, `Tests/{LurkCompressed,NovaBench,LurkBench}.lean`,
    `bench/lurk_beta_compare.rs`, `docs/benchmarks.md`).
  - **E8e**: Formal `proofs/` verification suite (`D82`): `MLE`/`EqPoly` & sparse matrix sumcheck
    identities, `Sumcheck` completeness & round-consistency, `RelaxedNIFS` completeness + 3-challenge
    extraction + OTP bijection, `IPA`/`Spartan`/`CompressedSNARK` completeness, and end-to-end
    `verifyCompressedClaim*` ↔ `BigStep` composition (`proofs/LurkProofs/Nova/*`,
    `proofs/LurkProofs/VM/CompressedComposition.lean`).
- **E9. Probabilistic / game-based cryptographic soundness modelling (Matej, D60):** explore
  modelling Poseidon collision resistance, Fiat-Shamir random-oracle reductions, Schwartz-Zippel
  sumcheck bounds, IPA rewinding-tree extraction, and Pedersen binding/hiding games using probability
  monads in `proofs/` on top of the finite-query collision-extraction and algebraic extraction proofs
  (`RG-138`, `RG-143`, `RG-144`, `D82`).

## F. Optional further VM step-count levers (high-water mark: [benchmarks.md](benchmarks.md))

- **F5 (optional follow-ups after `F5a` 4-hop lookup `RG-116`):**
  Multi-arg AST uncurrying (would revisit `D55`) or continuation push/pop fusion if further step
  reduction beyond `F5a` (`668 → 535` steps, `-19.9%`) is desired. Measure any change against
  `lake exe bench lurk` and preserve all `proofs/` theorems (`R4`).
