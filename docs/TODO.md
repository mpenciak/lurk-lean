# To do

Things to do and things to consider, in no fixed commitment. The design notes in `docs/` record
what has been decided; this file records what has not been done yet. Nothing here is started unless
it says so.

Items marked **(Matej)** were raised by Matej on 2026-11-19. The rest were added while writing this
file, mostly from the gaps the proof of concept left open (see `docs/poc-results.md`).

When an item is finished, delete it here and record any decision it produced in `docs/decisions.md`
(and note it in `docs/log.md`).

## Suggested order

This is a proposal, not an agreement. (Items B1–B8, C1–C9, D1–D4, E1–E8, F1–F4, F5a, F6, and
G1–G3 are complete; see [compressed-snark-design.md](compressed-snark-design.md),
[proof-modernization-design.md](proof-modernization-design.md),
[audit-2026-11-23.md](audit-2026-11-23.md), [audit-2026-11-24.md](audit-2026-11-24.md),
[audit-2026-11-26.md](audit-2026-11-26.md), and [benchmarks.md](benchmarks.md).)

1. Optional probabilistic cryptographic soundness modelling (`E9`), and optional further VM
   step-count reductions (`F5` uncurrying / continuation fusion).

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
