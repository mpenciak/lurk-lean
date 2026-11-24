# To do

Things to do and things to consider, in no fixed commitment. The design notes in `docs/` record
what has been decided; this file records what has not been done yet. Nothing here is started unless
it says so.

Items marked **(Matej)** were raised by Matej on 2026-11-19. The rest were added while writing this
file, mostly from the gaps the proof of concept left open (see `docs/poc-results.md`).

When an item is finished, delete it here and record any decision it produced in `docs/decisions.md`
(and note it in `docs/log.md`).

## Suggested order

This is a proposal, not an agreement. (Items B1–B8, C1–C7, D1–D4, E1–E7, F1–F4, F5a, and F6 are
complete; see [audit-2026-11-23.md](audit-2026-11-23.md), [audit-2026-11-24.md](audit-2026-11-24.md),
and [benchmarks.md](benchmarks.md).)

1. Optional proof-maintenance cleanup from `RG-144` / `I36` (`NovaComposition.lean` Section 4
   deduplication and `mkPedersenHomomorphic` wiring).
2. Nova `CompressedSNARK` via Spartan + IPA (`E8`), optional probabilistic cryptographic soundness
   modelling (`E9`), and optional further VM step-count reductions (`F5` uncurrying / continuation
   fusion).

## C. Proof-maintenance follow-ups

- **C8. Deduplicate `NovaComposition.lean` Section 4 & wire `mkPedersenHomomorphic` (follow-up from `RG-144` / `I36`):**
  Factor `RecursiveSNARK.{init,step}_complete` in `proofs/LurkProofs/Nova/IVC.lean` through a shared
  "primary augmented circuit is satisfiable" hypothesis so that both the `StepDeterministic` and
  `ExactHonestStep` variants are short corollaries (removing ~1,000 duplicated lines in Section 4 of
  `proofs/LurkProofs/VM/NovaComposition.lean`), and discharge the `PedersenHomomorphic` hypotheses
  of the Lurk completeness theorems via `mkPedersenHomomorphic` (`proofs/LurkProofs/Nova/PedersenBridge.lean`, `RG-141`).

## E. The rest of the proving stack

In rough dependency order. Item E8 still needs design discussion before implementation.

- **E8. Nova `CompressedSNARK` via Spartan + IPA (deferred per D49)**: succinct zero-knowledge
  compression of the final folded `RecursiveSNARK` relaxed R1CS witnesses over Pallas/Vesta
  (sumcheck + IPA polynomial commitment opening; `AUD-18` `D62` state-hash blinding salt `r_i` and
  `AUD-19` `D63` full commitment-key binding in `ppDigest` are now in place; `E8` will add
  power-of-two IPA key sizing and zero-knowledge witness hiding for `hide`).
- **E9. Probabilistic / game-based cryptographic soundness modelling (Matej, D60):** explore
  modelling Poseidon collision resistance, Fiat-Shamir random-oracle reductions, and Pedersen binding/
  hiding games using probability monads in `proofs/` on top of the finite-query collision-extraction
  and algebraic extraction proofs (`RG-138`, `RG-143`, `RG-144`).

## F. Optional further VM step-count levers (high-water mark: [benchmarks.md](benchmarks.md))

- **F5 (optional follow-ups after `F5a` 4-hop lookup `RG-116`):**
  Multi-arg AST uncurrying (would revisit `D55`) or continuation push/pop fusion if further step
  reduction beyond `F5a` (`668 → 535` steps, `-19.9%`) is desired. Measure any change against
  `lake exe bench lurk` and preserve all `proofs/` theorems (`R4`).
