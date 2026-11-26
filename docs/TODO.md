# To do

Things to do and things to consider, in no fixed commitment. The design notes in `docs/` record
what has been decided; this file records what has not been done yet. Nothing here is started unless
it says so.

Items marked **(Matej)** were raised by Matej on 2026-11-19. The rest were added while writing this
file, mostly from the gaps the proof of concept left open (see `docs/poc-results.md`).

When an item is finished, delete it here and record any decision it produced in `docs/decisions.md`
(and note it in `docs/log.md`).

## Suggested order

This is a proposal, not an agreement. (Items B1–B8, C1–C8, D1–D4, E1–E8, F1–F4, F5a, and F6 are
complete; see [compressed-snark-design.md](compressed-snark-design.md),
[audit-2026-11-23.md](audit-2026-11-23.md), [audit-2026-11-24.md](audit-2026-11-24.md),
and [benchmarks.md](benchmarks.md).)

1. Remediate the open `E8` `CompressedSNARK` audit findings `AUD-38`–`AUD-42` (`C9`,
   [audit-2026-11-26.md](audit-2026-11-26.md)).
2. Optional probabilistic cryptographic soundness modelling (`E9`), and optional further VM
   step-count reductions (`F5` uncurrying / continuation fusion).

## C. Correctness & audit remediation

- **C9. `E8` `CompressedSNARK` audit remediation ([audit-2026-11-26.md](audit-2026-11-26.md),
  `AUD-38`–`AUD-42`):**
  - `AUD-38`: bind `U` (and shape dimensions) in `SpartanCore`, `U1` in `RelaxedNIFSCore.challenge`,
    and `rPoint` in `IPACore` so standalone `RelaxedR1CSSNARK`, `RelaxedNIFS`, and `IPA` calls are
    non-forgeable.
  - `AUD-39`: add `rTnifsU2 : PallasFp` to `CompressRandomness` and pass it to
    `Vesta.NIFS.proveChecked` in `CompressedSNARK.prove` so `nifsU2.commT` is blinded like
    `microsoft/Nova`.
  - `AUD-40`: refine `RelaxedR1CSSNARKExtractor` (and downstream NIFS unwinding in
    `CompressedSNARK.verify_sound`) to padded `ipaKeySize` commitment openings
    (`isSatRelaxedPadded` / `isSatPadded`) scoped to `PublicParams`, eliminating the uninhabited
    zero-slack assumption on `ck.gens[numAux..ipaKeySize)`.
  - `AUD-41`: guard `CompressedSNARK.proveIO` and `Lurk.VM.compressProofIO` against unblinded
    `BlindingSchedule.zero` IVC inputs.
  - `AUD-42`: eliminate `numSteps.toUInt64` truncation in `CompressedSNARK.initTranscript` (absorb
    `VestaFp.ofNat numSteps`) and enforce `arity < UInt32.size` in
    `PublicParams.isValidForCompression`.

## E. The rest of the proving stack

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
