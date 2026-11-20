# Design notes

The running record of design decisions, goals and discussion points for (mini) Lurk 2.0.
`PROJECT.md` states what we are building; this file records how we have decided to build it and why.
`AGENTS.md` explains how to keep this file up to date.

Every entry carries a status:

- **Decided**: agreed with Matej. Do not reopen without a new reason.
- **Proposed**: a recommendation that has not been confirmed. Do not build on it as if it were settled.
- **Implemented, not reviewed**: a choice made while writing code that Matej has not yet seen. It is in
  the code, but it is still a proposal.
- **Open**: a question nobody has answered yet.

## Where things stand

The circuit DSL exists as a proof of concept (see "Proof of concept: results"). Nothing of the proving
stack exists yet: no fast field, no curves, no MSM, no Nova, no Poseidon, no Lurk language.

Code layout:

- The repository root is the runtime Lake package `lurk`, with no dependencies (D4).
  `Lurk/Field` is the field interface and the slow reference field. `Lurk/Circuit` is the DSL.
  `Lurk/Gadgets` is the gadget library. `Tests/Main.lean` is the test executable.
- `proofs/` is a second Lake package, `lurkProofs`, that depends on the runtime and on Mathlib.

## Requirements for the circuit DSL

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

## Decisions

### D1. We write our own circuit DSL (Decided, 2026-11-19)

We do not build on an existing Lean circuit library. The closest candidate was `clean`
(github.com/Verified-zkEVM/clean), rejected for these reasons:

- Its model is AIR-style: arbitrary-degree assertions, lookups and channels. R1CS exists only as an
  unverified export aimed at snarkjs, which adds intermediate signals that the Lean witness generator
  does not fill. Nova folds the R1CS shape and `z` vector directly, so we would rewrite that layer anyway.
- Its witness path is an interpreter over a small IR, polymorphic over a class that extends Mathlib's
  `Field`. That puts Mathlib in the prover's import closure and an interpreter in the hot loop.
- It has no in-circuit curve arithmetic and no non-native field arithmetic, which the Nova verifier
  circuit needs.
- It is pinned to its own Lean and Mathlib versions and its core is still changing quickly.

What we take from it: the shape of its verification interface (`FormalCircuit`: assumptions, spec,
soundness, completeness, composed through subcircuits), and the representation of the builder monad.
See D12 and I1.

Other projects looked at and ruled out: zkLean (spec-only, no witness generation), Ix/Aiur (Goldilocks
STARK with a Rust prover), ArkLib (formalizes protocols, not a circuit DSL). See "Prior art" below.

### D2. `@[extern]` C only for the lowest-level word operations (Decided, 2026-11-19)

C implementations are allowed only for primitive machine-word operations that the Lean runtime does
not expose, such as the high half of a `UInt64` multiply or add-with-carry. Each one must have a Lean
reference implementation as its definition, so that proofs reason about the Lean body and the C
function is the only trusted part. Field, curve and MSM algorithms are written in Lean on top of these
primitives. They are not written in C.

### D3. Design discussion is recorded here (Decided, 2026-11-19)

Decisions, goals and high-level discussion points go in this file so that a new agent can start with
full context. `AGENTS.md` carries the instructions for maintaining it.

### D4. Runtime code does not import Mathlib (Decided, 2026-11-19; was P6)

Everything the prover executes (fields, curves, MSM, the circuit DSL, gadgets, Nova) is free of
Mathlib. Circuits are generic over a small operational field class of our own. Proofs live in a
separate package that may import Mathlib.

Reason: Mathlib in the import closure of the prover slows builds and drags large instance structures
into code that must be fast.

### D5. Field arithmetic: write a four-limb `UInt64` version and benchmark it against CompPoly (Decided, 2026-11-19; was Q6)

We implement Montgomery arithmetic for the Pasta fields over four 64-bit limbs. This needs a
high-multiply primitive through `@[extern]`, which D2 allows. We then test and benchmark it against
CompPoly's verified implementation (eight 32-bit limbs held in `UInt64`, no extern) and use whichever
is faster. CompPoly's version also serves as a test oracle. Not started.

### D6. Advice is a typed parameter of the circuit, requested through capability classes (Decided, 2026-11-19; was Q2)

"Advice" is prover-side data that a witness generator needs but cannot compute from earlier wires.
The standard Lurk case is `car` of a pointer `(tag, h)`. The circuit allocates wires `a` and `d` and
enforces `hash(a, d) = h`. The generator must produce `a` and `d` from `h`, which means inverting the
hash. The prover can do it only because it holds the store, a map from hashes to preimages. The
circuit is built once, but the store exists only at proving time and changes from step to step, so a
witness closure cannot capture it when the circuit is built.

A circuit has type `Circuit F H α`, where `H` is the advice type. Witness closures have type
`H → Env F → F`, and witness generation takes one `H` value per step. Gadgets that need no advice
stay polymorphic in `H`. Gadgets that need some ask for a capability class (in the code,
`HasConsPreimage H F`) instead of a concrete type, so they compose without conversions.

Alternatives rejected:

- Private inputs supplied up front. All prover-side data enters as extra input wires that the driver
  fills before witness generation. The driver must then know in advance which data every allocation
  site needs and in what order, which duplicates the circuit's logic outside the circuit. A hint
  deep in the tree also has to be passed down through every parent's signature, against R1.
- A dynamic hint table keyed by strings, as `clean` has. Untyped, limited to field elements, and
  errors appear only at run time.
- Rebuilding the circuit every step with the advice captured in the closures, which is what
  bellpepper does in effect. It repeats construction every step, and the shape is no longer
  independent of prover data by construction.

### D7. A circuit is data, built once by a monad (Decided, 2026-11-19; was P1)

`Circuit F H α` is a builder monad that produces a list of operations:

- `alloc`: allocate witness variables together with the closure that computes their values.
- `enforce a b c`: one R1CS row.
- `scope name c`: run `c` inside a named scope. This is the gadget boundary.

The builder never sees witness values, so the shape cannot depend on them. That gives the uniformity
Nova needs (the same matrices at every step) by construction.

A compile step turns the operations into three things: the R1CS shape as sparse matrices, a witness
program (the allocation closures in order), and debugging data. The prover runs the witness program
once per step.

Alternatives rejected:

- Bellpepper's "synthesize twice" (the same generic code run against a shape-collecting and a
  witness-computing constraint system). Fast, but the circuit is never an object we can state theorems
  about, which conflicts with R4.
- A fully deep embedding with a witness IR, as `clean` now has. Inspectable, but the IR is interpreted
  and restricts what a hint can compute, which conflicts with R2.

### D8. Constraints are native R1CS rows over linear combinations (Decided, 2026-11-19; was P2)

The only constraint primitive is `enforce a b c`, meaning `a * b = c` with `a`, `b`, `c` linear
combinations. There are no arbitrary-degree assertions and no flattening pass. Constraint counts are
then predictable, and proofs are about exactly the object Nova folds.

Wires are linear combinations (`Lin F`), with a variable being the trivial case. Additions and
scalings are free and need no allocation. Bellpepper's split between `Num` and `AllocatedNum` forced
needless allocations and we avoid it.

### D9. A linear combination is an expression tree (Decided, 2026-11-19; was Q1)

`Lin F` is an inductive type (variable, constant, sum, difference, negation, scaling) with a
structurally recursive `eval`. The compiler normalizes each tree to a sparse row. The alternative, a
normalized sparse array, is cheaper to build but much harder to reason about.

The risk is blow-up when a large combination is reused without being allocated. The size report
therefore shows, per scope, the total size of the trees next to the number of non-zero entries they
produce.

### D10. Witness generation: tandem primitives and hand-written hints (Decided, 2026-11-19; was P3)

- Tandem style: a primitive such as `mul` or `select` allocates its result with the obvious
  generator and enforces it in one call.
- By-hand style: call `alloc` with any closure, then write `enforce` rows separately. `isZero` does
  this with an inverse as the hint.
- Larger gadgets only compose smaller ones and never touch a closure.

The risk of a hand-written generator disagreeing with its constraints is covered by the checker
(D11) and by completeness proofs (D12).

### D11. Scopes give naming, debugging and metrics (Decided, 2026-11-19; was P4)

Every constraint has a path of scope names plus an index within its innermost scope. From this:

- A checker runs the witness program and reports every unsatisfied constraint with its path, index,
  label and the three evaluated sides.
- A size report gives, per scope: constraints, allocated variables, non-zero entries in each matrix,
  and tree size (D9). Non-zeros matter because Nova's prover cost includes sparse matrix-vector
  products.

### D12. Verification interface modelled on `clean`'s `FormalCircuit` (Decided, 2026-11-19; was P5)

A gadget's meaning is a `Spec`: assumptions on its inputs and a relation between input values and
output values. A gadget implements a spec when two things are proved:

- Soundness: for any assignment, assumptions and satisfied constraints imply the spec.
- Completeness: under the assumptions, the gadget's own witness generators satisfy its constraints.

A parent's proof sees a child gadget only through the child's spec, never through its constraints.
Refinement in the sense of R4 has three forms:

1. Two gadgets that implement the same spec are interchangeable in every parent proof, and the size
   report says which is cheaper. Demonstrated in the proof of concept.
2. The whole step circuit refines the Lurk reduction relation, through a chain of intermediate
   machines (Lisp semantics, abstract machine, machine over tagged hash pointers, circuit). Not
   started.
3. Because a circuit is data, a rewriting pass over the operations can be proved
   semantics-preserving once and applied to any circuit. Not started.

Specs and proofs are separate from the gadget definition, so a gadget can run before it is verified.

### D13. Working defaults (Decided, 2026-11-19; was P8)

Small choices that are cheap to revisit.

- Variables are public inputs or auxiliary (witness) variables. The `z` vector is laid out as in
  Nova: auxiliary variables, then the constant one, then public inputs.
- Structured data such as a pointer is a plain Lean structure polymorphic in the wire type
  (`Ptr (Lin F)` in a circuit, `Ptr F` as a value).
- Witness closures are total. A hint that cannot find its data returns a default value, and the
  checker reports the constraint that fails as a result.
- Scope names are explicit strings.
- The runtime is a Lake package with no dependencies. Proofs are a second package in `proofs/`.

### D14. Keep a clean git history with small, focused commits (Decided, 2026-11-19)

Work is committed in small commits with clear separation of concerns, with each commit leaving the
repository in a clean, building state. `AGENTS.md` carries the commit guidelines.

## Choices made while implementing

All of these are **Implemented, not reviewed**. They were made while writing the proof of concept
and Matej has not yet seen them.

- **I1. The builder is `Nat → α × List (Op F H)`.** A circuit takes the index of the next free
  variable and returns its result and its operations. The next free index afterwards is computed
  from the operations, so no separate counter can disagree with them. This is `clean`'s
  representation. It costs time proportional to circuit size times nesting depth to build, which
  happens once.
- **I2. Scopes are `enter` and `exit` markers in a flat list**, not a nested tree. The semantics
  ignore the markers, so every definition and lemma is plain recursion on a list. The compiler
  rebuilds the tree for the report.
- **I3. Two allocation operations**: one variable, or `n` variables computed together. The second
  lets a hint do one lookup and return several values.
- **I4. An assignment (`Env`) is a pair of functions from indices to values.** At run time the
  functions read from arrays. Statements quantify over all such functions, which keeps array bounds
  out of proofs.
- **I5. The runtime field class is `PrimeField`**: zero, one, the four operations, negation,
  casts from `Nat`, a canonical `toNat`, and decidable equality. It has no laws.
- **I6. Proofs are stated over `FieldModel`**, a Mathlib `Field` with the same extra operations.
  Every `FieldModel` is a `PrimeField` whose arithmetic is the field's own, so Mathlib's lemmas and
  tactics apply directly to a gadget's constraints.
- **I7. A `Spec` has three parts**: `pre` (assumed of the inputs), `advice` (assumed of the advice,
  needed only for completeness, since a malicious prover is not bound by it) and `post`.
- **I8. A `Shape` class** describes containers of wires (`Single`, `Both`, `Ptr`), so that soundness
  can be stated once for all gadgets. D13 deferred a generic class until proofs needed one; stating
  `Sound` needed it.
- **I9. Sibling scopes with the same name are renamed apart** (`isZero`, `isZero[1]`), where
  bellpepper would panic.
- **I10. The code does not use Lean's module system.** Mathlib now warns about importers that do
  not. Moving to it is a mechanical change we should make before the code base grows.

## Proof of concept: results

Scope as agreed (was P7): the DSL only, on a slow reference field, with one verified gadget.
Finished 2026-11-19.

What exists and works:

- The builder, the compiler to an R1CS shape and witness program, the checker and the size report.
- Gadgets: `mul`, `square`, `assertEq`, `assertBool`, `isZero`, `isEqual`, `select`, `toBits`, and
  `uncons`/`car` over a tagged pointer with a stand-in hash and the `HasConsPreimage` capability.
- The reference field: the Pasta scalar fields as `Nat` arithmetic modulo `p`. Tests only.
- 30 tests pass (`lake test`). They cover satisfied and unsatisfied witnesses, a forged witness, a
  deliberately wrong generator located by the checker, missing advice, and sibling scope naming.
- Proofs, with no `sorry` and only Lean's standard axioms: `isZero` implements its spec; an equality
  test built on any implementation of that spec implements the equality spec; a second,
  three-constraint zero test implements the same spec, and the equality test on top of it is
  verified by the same theorem with no new proof.

What we learned:

- **Composition needed no reasoning about variable indices** (this was Q3). Soundness quantifies
  over all assignments and never mentions an index. Completeness assumes the assignment agrees with
  each generator and also never needs two indices to differ. The bookkeeping that is heavy in
  `clean` is confined here to one theorem we have not yet proved (gap 1 below).
- **Mathlib's tactics work on runtime gadgets unchanged.** `simp` unfolded a gadget to its
  constraint equations over the field, and `linear_combination` and field lemmas closed them. The
  bridge in I6 added no friction.
- **The proofs are short but repetitive.** Each one is: unfold, `simp`, split on a case, close. A
  small tactic should do the first two steps.
- **Shape parameters fight unification.** Stating a theorem about `fun xy => gadget xy.1 xy.2`
  failed to infer the shape. Gadgets that are to be verified should take one argument of an explicit
  shape type.

Gaps between what is proved and what runs:

1. **Honest assignments are not yet linked to the witness program.** Completeness says that an
   assignment agreeing with every generator satisfies the constraints. That the executable witness
   program produces such an assignment requires each generator to read only earlier variables. That
   property is neither stated nor proved, and this is where variable bookkeeping will appear.
2. **The compiler is not verified.** Theorems are about the list of operations. That a compiled row
   evaluates to the same value as its `Lin` tree is tested, not proved.
3. **No concrete field has a `FieldModel` instance.** The theorems hold for every `FieldModel`.
   Applying them to the reference field or the fast field needs a proof that the field is a field,
   which needs primality of the Pasta moduli. CompPoly has those proofs.
4. **Only `isZero` and the equality test are verified.** `mul`, `select`, `toBits` and `uncons` are
   tested only. `toBits` is sound only for widths below the field's bit length, which its
   documentation says and nothing enforces.

## Open questions

- **Q4. Reference model for field proofs.** Whether proofs about our fast field go directly to
  `ZMod p` or through CompPoly's verified Pasta fields. Bears on gap 3.
- **Q5. Modelling hash collision resistance** in the top-level statement about Lurk reduction.
- **Q7. What to build next.** The candidate work and a suggested order are in `TODO.md`. The order
  has not been agreed.

Answered questions: Q1 became D9, Q2 became D6, Q6 became D5. Q3 (variable bookkeeping in proofs)
is answered in part under "What we learned" and survives as gap 1.

## Prior art

Surveyed 2026-11-19 by reading the source. Nothing was built or benchmarked.

- `clean`, github.com/Verified-zkEVM/clean. See D1. Verification interface in
  `Clean/Circuit/Formal.lean`. Verified generic Poseidon gadget in `Clean/Circomlib/Poseidon`.
- CompPoly, github.com/Verified-zkEVM/CompPoly. Verified Montgomery arithmetic for the Pallas and
  Vesta fields in `CompPoly/Fields/Pasta/Fast.lean`, with a ring equivalence to `ZMod p` and
  primality certificates. No curves and no MSM.
- zkLean, github.com/GaloisInc/zk-lean. R1CS-native specification DSL with no witness generation.
- Ix / Aiur, github.com/argumentcomputer/ix. Goldilocks multi-STARK with a Rust prover.
- ArkLib, github.com/Verified-zkEVM/ArkLib. Defines the R1CS relation in
  `ArkLib/ProofSystem/ConstraintSystem/R1CS.lean`. A possible target for an extraction theorem.
- bellpepper and lurk-beta (github.com/lurk-lab/lurk-beta). The Rust designs that R1 to R3 come from.

## Log

- 2026-11-19. Surveyed existing Lean circuit DSLs and decided to write our own (D1). Matej set
  requirements R1 to R4, the extern policy (D2) and the documentation practice (D3). Proposals P1 to P6
  and questions Q1 to Q6 were written in response.
- 2026-11-19. Matej confirmed the Mathlib-free runtime (P6 became D4) and the field plan (Q6 became
  D5), then chose the typed advice parameter with capability classes (Q2 became D6).
- 2026-11-19. Matej confirmed P1 to P5, the proof-of-concept scope (P7), the working defaults (P8)
  and the expression tree for linear combinations (Q1). These became D7 to D13.
- 2026-11-19. The proof of concept was written and passes its tests and proofs. Implementation
  choices I1 to I10, the results and four gaps are recorded above. Q7 (what to build next) is open.
- 2026-11-19. Matej listed next steps: evaluate `lean4-scalar-arrays`, explore `grind` and `SymM`
  for proof automation, polish the proof of concept after his review, start committing, and split
  this file into `docs/`. They are in `TODO.md` with further items. None is started.
- 2026-11-19. Matej set the git history practice (small commits with clear separation of concerns,
  D14) and asked to add it to `AGENTS.md`. Committed the existing documentation, runtime package,
  tests, and proofs package as a series of incremental commits.
