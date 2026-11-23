# Requirements

## Circuit DSL

These come from Matej's experience with bellpepper and Lurk. All four are **Decided**.

- **R1. Composability.** Large circuits are built from small gadgets, as in bellpepper. This is what
  makes non-trivial circuits writable at all.
- **R2. A gadget owns both its constraints and its witness generation.** Often the two are defined in
  tandem (allocate `z = x * y` and enforce `x * y = z` in one step). Non-deterministic hints are also
  essential, so it must be possible to write the witness generator by hand, separately from the
  constraints. For a large gadget made of smaller ones, combining the children's constraints and
  witness generation should be all that is needed.
- **R3. Observability.** Gadgets are uniquely named and constraints are identified by index within
  them. This makes an unsatisfied constraint easy to locate when witness generation is wrong, and it
  gives size metrics per gadget. Optimizing circuit size is planned work, so the metrics matter.
- **R4. Verification.** We want to argue that a circuit implements a desired semantics, and that a
  refinement of that circuit (an optimized version) implements the same semantics. This is the
  optimization workflow Matej intends to pursue once the infrastructure exists.

## Lurk Language and VM

Set by Matej on 2026-11-23 (`E5`; full specification in [lurk-design.md](lurk-design.md)). All seven
are **Decided**.

- **R5. Text parser.** Support parsing `.lurk` source files via a parser-combinator frontend
  (`fgdorais/lean4-parseit`, D53).
- **R6. Embedded Lean DSL.** Provide an embedded Lean macro DSL (`[lurk| ...]`) with Lean
  antiquotation support (`$(x)`) for writing and splicing Lurk programs directly inside Lean.
- **R7. Shared AST elaboration.** Both the text parser and the embedded Lean DSL elaborate through a
  shared surface S-expression pipeline into a single core AST representing the language.
- **R8. Native AST interpreter.** Provide an executable native Lean interpreter for the core AST.
- **R9. Formal semantics.** Encode clean, well-defined formal operational semantics in Lean for a
  usable, non-trivial subset of Lurk (restricting ill-specified or circuit-hostile surface corners
  where needed).
- **R10. Circuit-to-semantics verification.** Prove specification theorems showing that the Lurk VM
  step circuit accurately models the formal semantics of the native interpreter (up to explicit
  Poseidon hash collision extraction, D60).
- **R11. Unoptimized step circuit first.** Implement a straightforward, readable ("quick and dirty")
  step circuit first rather than replicating `lurk-beta`'s heavily optimized shared-coprocessor
  allocation upfront, deferring circuit size optimizations to verified refinement passes (`R4`).
