# To do

Things to do and things to consider, in no fixed commitment. The design notes in `docs/` record
what has been decided; this file records what has not been done yet. Nothing here is started unless
it says so.

Items marked **(Matej)** were raised by Matej on 2026-11-19. The rest were added while writing this
file, mostly from the gaps the proof of concept left open (see `docs/poc-results.md`).

When an item is finished, delete it here and record any decision it produced in `docs/decisions.md`
(and note it in `docs/log.md`).

## Suggested order

This is a proposal, not an agreement. (Items B2–B8 and C1–C3 are complete.)

1. Matej reviews the unreviewed implementation choices I1–I18 (B1).
2. Start the proving stack with the fast field (D1 to D4), concrete `Valid` / primality proofs
   (C5), native Pasta curves & MSM (E2–E3), full Nova prover (E4), and the Lurk VM (E5).

## B. From proof of concept to library

- **B1. Review the implementation choices. (Matej)** Entries I1 to I18 in `docs/open-questions.md`
  were made while writing code and have not been reviewed. Each one becomes a decision or gets changed.

## C. Audit follow-ups

- **C4. Circuit audit optimization targets (`AUD-17`).** `docs/audit-2026-11-22.md` findings
  `AUD-1` through `AUD-16` are complete (`RG-38`–`RG-63`). `AUD-17` (constraint-count optimization
  targets for `limbsMulMod`, `scalarMulBits`, and `toBitsStrict`) remains deferred to the R4
  optimization workflow; delete this item once those optimization targets are resolved or folded
  into R4 benchmarks.
- **C5. Discharge `PoseidonParams.Valid` for the concrete Neptune Pasta parameter sets.**
  `poseidonPerm_bijective` (RG-49) is proved for any `Valid` parameters, but `neptunePallasT3`/
  `T5` and `neptuneVestaT3`/`T5` are not yet shown `Valid` (the S-box exponent coprimality with
  `modulus - 1` and bijectivity of the Cauchy MDS matrix are unproved for the concrete moduli, which
  also needs primality of `Pasta.p`/`Pasta.q`; see D4). Delete when done.

## D. Fields

- **D1. The fast field (decision D5).** Montgomery arithmetic for the Pasta fields over four 64-bit
  limbs, with `@[extern]` only for the word primitives Lean lacks (decision D2), each with a Lean
  reference body.
- **D2. Evaluate `lean4-scalar-arrays`. (Matej)** github.com/fgdorais/lean4-scalar-arrays, as a
  possible way to make field arithmetic faster. Not yet looked at. Questions to answer: what it
  provides beyond `ByteArray` and structures of `UInt64`, whether it avoids an allocation per field
  element, what it depends on, and whether it fits the no-dependency rule for the runtime (D4).
- **D3. Benchmark against CompPoly (decision D5).** Compare our field with CompPoly's verified
  eight-limb implementation, use the faster one, and keep the other as a test oracle.
- **D4. Give a concrete field a `FieldModel` instance.** Needed before any gadget theorem applies to
  a field we actually run on (gap 3). Depends on Q4 in `docs/open-questions.md`: prove against
  `ZMod p` directly or reuse CompPoly's proofs, including primality of the Pasta moduli.

## E. The rest of the proving stack

In rough dependency order. None of this is designed yet; each needs its own discussion first.

- **E1. Poseidon over the Pasta fields (gadgets & Neptune constants done; `RG-47`–`RG-49`).**
  Neptune Grain-LFSR round constants, Cauchy MDS, native functions, materialized/`Lin.compact`
  gadgets (`neptunePallasT3`/`T5`, `neptuneVestaT3`/`T5`), BLS12-381 `Fr` bit-for-bit & Pasta KATs,
  and `PoseidonParams.Valid` / bijectivity are implemented. Remaining proof work is discharging
  `PoseidonParams.Valid` on the concrete Pasta parameter sets (tracked under `C5` above, depending
  on `D4`).
- **E2. The Pallas and Vesta curves**: point arithmetic tuned for these two curves.
- **E3. Multi-scalar multiplication**: parallel Pippenger, for Pedersen commitments.
- **E4. Nova**: relaxed R1CS, the folding scheme, and the verifier circuit. The verifier circuit
  needs in-circuit curve arithmetic and non-native field arithmetic as gadgets.
- **E5. The Lurk language and its reduction step**: decide the language subset, write the evaluator,
  and write the step circuit. Before building the step circuit, resolve `I15` (replace raw
  `pubInput i` / separate `numPub` with tracked public-input allocation or layout). This is where
  the top-level correctness statement lives, including how hash collision resistance is modelled (Q5
  in `docs/open-questions.md`).
