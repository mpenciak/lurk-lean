# To do

Things to do and things to consider, in no fixed commitment. `DESIGNS.md` records what has been
decided; this file records what has not been done yet. Nothing here is started unless it says so.

Items marked **(Matej)** were raised by Matej on 2026-11-19. The rest were added while writing this
file, mostly from the gaps the proof of concept left open (see "Proof of concept: results" in
`DESIGNS.md`).

When an item is finished, delete it here and record any decision it produced in `DESIGNS.md`.

## Suggested order

This is a proposal, not an agreement.

1. Commit what exists (A1), so every later change has a history to sit on.
2. Split the design notes into `docs/` (A2), while they are still small enough to move cheaply.
3. Matej reviews the proof of concept (B1).
4. Polish the proof of concept into a library (B2 to B6), using what the review decides.
5. Explore proof automation (C1) before writing many more proofs by hand.
6. Start the proving stack with the fast field (D1 to D3).

## A. Repository and documentation

- **A1. Start committing, with a readable history. (Matej)** Nothing is committed yet. The existing
  work should go in as a short series of commits that each make sense alone (project notes, field
  layer, circuit core, compiler and checker, gadgets and tests, proofs package), not as one commit.
  Agree on a commit message convention at the same time.
- **A2. Split `DESIGNS.md` and keep the design notes in `docs/`. (Matej)** The file is getting large.
  Split it by topic, for example decisions, requirements, proof-of-concept results, open questions
  and prior art. Update the wording of `AGENTS.md` to match, including where new entries go. This
  file should probably move to `docs/` too.
- **A3. Make agent instructions load automatically.** Claude Code reads `CLAUDE.md`, not
  `AGENTS.md`. A one-line `CLAUDE.md` containing `@AGENTS.md` would make every session pick the
  instructions up.
- **A4. Continuous integration.** Build and test the runtime package, build the proofs package, and
  fail on `sorry`. Worth having once commits start.
- **A5. A README.** What the project is, how to build it, and where the design notes are.

## B. From proof of concept to library

- **B1. Review the implementation choices. (Matej)** Entries I1 to I10 in `DESIGNS.md` were made
  while writing code and have not been reviewed. Each one becomes a decision or gets changed.
- **B2. Polish the proof of concept into a solid library that the Lurk and Nova circuits can be
  built on. (Matej)** After B1. This covers naming, the public API of the builder, documentation of
  every gadget, and a short guide to writing and verifying a gadget.
- **B3. Move to Lean's module system.** Mathlib already warns that our proofs package imports it
  without one (I10). CompPoly uses the module system to keep runtime definitions free of imports,
  which is the same split we want (D4).
- **B4. Close the gap between proofs and the witness program.** State and prove that the executable
  witness program produces an assignment that agrees with every generator, given that each generator
  reads only earlier variables (gap 1). Decide whether that property is proved per gadget or
  guaranteed by how generators are written.
- **B5. Verify the compiler.** Prove that a compiled row evaluates to the same value as its `Lin`
  tree, so that theorems about operations become theorems about the R1CS matrices (gap 2). ArkLib's
  definition of the R1CS relation is a possible target.
- **B6. Verify the remaining gadgets**: `mul`, `select`, `toBits`, `uncons` (gap 4). `toBits` also
  needs a full-width variant with a check that the bits encode a value below the modulus.
- **B7. Measure the DSL on a realistic circuit.** Build time, witness generation time and memory for
  something the size of a Poseidon permutation. This tests the cost of the builder representation
  (I1) and of one closure per allocation before more is built on them.
- **B8. Guard against blow-up of linear combinations.** The size report shows tree size next to
  non-zero count (D9). Decide whether to warn, or to normalize eagerly, when a tree grows far beyond
  the row it produces.

## C. Proof automation

- **C1. Find out how far `grind` gets on circuit proofs. (Matej)** Satisfiability and correctness of
  a circuit are close to a SAT/SMT problem, so `grind` may suit this domain. Things to try: `grind`
  directly on the goals the current proofs reach after unfolding; annotations on helper lemmas so
  that `grind` uses them well; and bespoke automation written with `SymM` tactics if neither is
  enough. The four existing proofs are the first test cases.
- **C2. A tactic for the opening of every gadget proof.** Each proof starts the same way: unfold the
  gadget, simplify to constraint equations, split cases. Whatever C1 finds, this opening should be
  one tactic, with its own simp set in place of the global one.
- **C3. Make verified gadgets easy to state.** Stating a theorem about a gadget written as a
  function of two arguments failed to infer its shape. Settle a convention for the signatures of
  gadgets that are to be verified.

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
  a field we actually run on (gap 3). Depends on Q4 in `DESIGNS.md`: prove against `ZMod p` directly
  or reuse CompPoly's proofs, including primality of the Pasta moduli.

## E. The rest of the proving stack

In rough dependency order. None of this is designed yet; each needs its own discussion first.

- **E1. Poseidon over the Pasta fields**, as a native function and as a gadget. It replaces the
  stand-in hash in `uncons` and is the first large gadget.
- **E2. The Pallas and Vesta curves**: point arithmetic tuned for these two curves.
- **E3. Multi-scalar multiplication**: parallel Pippenger, for Pedersen commitments.
- **E4. Nova**: relaxed R1CS, the folding scheme, and the verifier circuit. The verifier circuit
  needs in-circuit curve arithmetic and non-native field arithmetic as gadgets.
- **E5. The Lurk language and its reduction step**: decide the language subset, write the evaluator,
  and write the step circuit. This is where the top-level correctness statement lives, including how
  hash collision resistance is modelled (Q5 in `DESIGNS.md`).
