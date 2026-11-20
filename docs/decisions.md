# Decisions

All entries here are **Decided**: agreed with Matej. Do not reopen without a new reason. Numbering
(`D1`, `D2`, ...) is never reused.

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
See D12 and I1 (in [open-questions.md](open-questions.md)).

Other projects looked at and ruled out: zkLean (spec-only, no witness generation), Ix/Aiur (Goldilocks
STARK with a Rust prover), ArkLib (formalizes protocols, not a circuit DSL). See [prior-art.md](prior-art.md).

### D2. `@[extern]` C only for the lowest-level word operations (Decided, 2026-11-19)

C implementations are allowed only for primitive machine-word operations that the Lean runtime does
not expose, such as the high half of a `UInt64` multiply or add-with-carry. Each one must have a Lean
reference implementation as its definition, so that proofs reason about the Lean body and the C
function is the only trusted part. Field, curve and MSM algorithms are written in Lean on top of these
primitives. They are not written in C.

### D3. Design discussion is recorded in docs/ (Decided, 2026-11-19)

Decisions, goals and high-level discussion points are recorded in `docs/` (originally a single
`DESIGNS.md` file, split into `docs/` on 2026-11-19) so that a new agent can start with full context.
`AGENTS.md` carries the instructions for maintaining them.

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

### D15. Every commit comes with a review guide (Decided, 2026-11-20)

Every commit adds a short, tagged entry (`RG-1`, `RG-2`, ...) to
[review-guide.md](review-guide.md) and includes a matching `Review-Guide: RG-<n>` trailer in its
commit message. When an agent makes commits, it also includes a short review-guide blurb in its
response to the user.

Reason: Matej relies primarily on agents to write the implementation and cannot read thousands of
lines of code across commits, but wants continuous human verification of high-leverage items —
especially designs, library structure and infrastructure, and top-level specifications (both prose
and Lean, particularly for ZK circuits) that determine correctness. A per-commit guide lets human
review focus directly on the exact files, declarations, and design entries that matter.

Alternatives rejected:

- Putting the review guide only in git commit messages. Harder to scan across sessions and keep
  cross-referenced with `docs/`.
- Putting the review guide only in agent chat responses. Lost between sessions and detached from the
  commit history.
- Reviewing raw git diffs without a guide. Does not scale when agents produce large implementations
  and proofs.
