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
is faster. CompPoly's version also serves as a test oracle. **Done (2026-11-22, `RG-66`–`RG-70`)**:
the 4-limb `UInt64` implementation (`PallasFp`/`VestaFp`) is 1.9–4.1× faster than CompPoly's 8-limb
implementation and 6.6–77× faster than native `Nat` `Fp` across all operations and Neptune Poseidon
permutations (see [poc-results.md](poc-results.md)), so we adopt the 4-limb implementation and keep
CompPoly's 8-limb implementation in `Tests/FieldBench.lean` as a differential test oracle in `lake test`.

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
- The runtime is a Lake package with no dependencies *(revised by D53 on 2026-11-23 to allow
  `fgdorais/lean4-parseit` while keeping D4's Mathlib-free rule)*. Proofs are a second package in
  `proofs/`.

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

### D16. `PrimeField` carries `modulus`, `Op.fail` rejects invalid parameters, and canonical gadgets avoid free bounds (Decided, 2026-11-22; AUD-4, revises I5 and I11)

`PrimeField` carries `modulus : Nat` (matching `FieldModel.modulus` definitionally with zero
typeclass diamond). `Op F H` gains `Op.fail (msg : String)` so gadgets can reject invalid
compile-time parameters via `guard` — compiling `.fail msg` returns `.error msg`, and its
`ConstraintsHold` semantics is `False`. Affected gadgets enforce their parameter preconditions at
circuit build time, and canonical parameterless forms (`toBitsCanonical`, and removing the free
`bound` argument from `novaNIFSVerifyCompact`) eliminate caller-supplied moduli in the Nova
verifier path.

Reason: soundness preconditions such as `2 ^ k ≤ modulus`, `bound ≤ modulus`, `mLimbs ≠ 0`, and
canonical challenge bit-width were previously only hypotheses on theorems in `proofs/`. A runtime
caller could supply `bound = 2 ^ fullBits` or an out-of-range bit width, compile without error, and
pass honest-witness tests while permitting forged witnesses.

Alternatives rejected:

- Keeping `PrimeField` without `modulus` and adding top-level checked wrappers (leaves the
  underlying gadgets unguarded when called directly).
- Documenting parameter preconditions in prose and relying only on Pasta unit tests (does not
  prevent misparameterized circuits from compiling).

### D17. Cycle-aware Nova folding verifier folds `arity` public inputs via non-native `Limbs k` modulo a second modulus (Decided, 2026-11-22; AUD-1)

Add a cycle-aware Nova folding verifier folding `arity` public inputs (default `2`, matching Nova's
`(z_0, z_i)` state hashes) via non-native `Limbs k` modulo an explicit second modulus `m` (the other
Pasta curve's scalar field order), with an explicit no-wrap condition for the native scalar fold
`u' = u₁ + r`. Existing single-field fold theorems (`novaFoldSpec`, `novaNIFSVerifySpec`, etc.)
remain intact until replaced and are documented as the abstract single-field NIFS verifier.

Reason: on the Pallas/Vesta cycle (`PROJECT.md`), commitment coordinates live in the circuit's base
field `F`, whereas scalar `u` and public inputs `x` belong to the other curve's scalar field with
modulus `m ≠ modulus F`. Reducing `x₁ + r · x₂` modulo `modulus F` instead of `m` computes the
wrong folded instance on the cycle.

Alternatives rejected:

- Keeping only the single-field fold (unsound on the Pallas/Vesta cycle).
- Immediately replacing or deleting the single-field theorems before the non-native cycle gadgets
  are ready (needlessly breaks intermediate builds).

### D18. SAFE-style transcript pattern binding, central domain-tag registry, non-empty sponge permutation, and `ppDigest` binding (Decided, 2026-11-22; AUD-3)

Adopt SAFE-style static I/O-pattern binding in `Transcript.initPattern` (matching
`lurk-lab/neptune/src/sponge/api.rs` by encoding the static absorb/squeeze sequence into the
initial capacity lane), centralize all domain tags in a single `Lurk/Gadgets/DomainTag.lean`
registry with distinctness tests, force `poseidonSponge` to permute at least once even on `[]`, and
bind NIFS challenge transcripts to an explicit public-parameter digest `ppDigest`.

Reason: ad-hoc caller tags, unpadded absorb trails (`[a]` vs. `[a, 0]`), a no-op `poseidonSponge []`,
and unbound NIFS challenge transcripts permitted cross-protocol domain collisions when fixed-arity
hashes, sponges, and transcripts share one Poseidon permutation.

Alternatives rejected:

- Per-call padding with domain-separation constraints (adds constraint overhead at every call).
- Caller-supplied tags documented by convention without static I/O-pattern binding (easy to collide
  across protocols).

### D19. Rename toy-hash and unchecked cons helpers; unqualified `uncons` requires a hash gadget and checks `consTag` (Decided, 2026-11-22; AUD-5)

Rename toy-hash helpers to explicit `*Toy` (`unconsUncheckedToy`, `unconsCheckedToy`,
`carUncheckedToy`, `cdrUncheckedToy`), make unqualified `uncons` take a hash gadget parameter and
enforce `p.tag = consTag`, name unchecked variants `*Unchecked`, and document/remove unchecked
standalone `car`/`cdr` (recommending single-opening `uncons` so two halves cannot be opened with
inconsistent preimages). Enforce the rule that no definition in `Lurk/Gadgets/` whose name lacks
`Toy` or `Unchecked` may use `toyHash` or skip the tag check.

Reason: the shortest, default-looking names (`uncons`, `car`, `cdr`) previously defaulted to the
non-collision-resistant `toyHash` and omitted the `consTag` check, inviting accidental misuse.

Alternatives rejected:

- Deleting `toyHash` completely (unnecessarily breaks small self-contained DSL tests).
- Keeping the insecure defaults under short names and documenting the safe variants separately.

### D20. Curve group-law soundness via homomorphism to Mathlib's `WeierstrassCurve.Affine.Point` (Decided, 2026-11-22; AUD-7)

Prove a homomorphism in `proofs/LurkProofs/Gadgets/CurveGroup.lean` from valid canonical
`CurvePoint F` (`3 < modulus F`, `b ≠ 0`) to Mathlib's `WeierstrassCurve.Affine.Point` sending
`pointAdd ↦ +`, and derive associativity of `pointAdd` and
`toWeierstrassPoint (scalarMulBits p bits) = bitsToNat bits • toWeierstrassPoint p`. This work lives
entirely in `proofs/`; the runtime package is untouched.

Reason: prior curve specifications only proved equivalence to the hand-written native functions
`pointAdd` and `scalarMulBits`, without tying those functions to the actual elliptic-curve group
law required by Nova (`commW' = commW₁ + [r] · commW₂`).

Alternatives rejected:

- Leaving the elliptic-curve group law as an unproved trusted assumption tested only against
  external vectors.

### D21. Target `lurk-lab/neptune` Pasta Poseidon instantiation with validated parameters and bijectivity proof (Decided, 2026-11-22; AUD-9)

Target `lurk-lab/neptune`'s Pasta Poseidon instantiation: `Strength::Standard`, `SboxExp.pow5`,
Grain LFSR round constants (`FIELD = 1`, `SBOX = 1`, `field_size = 255`, `RF = 8` i.e.
`halfFullRounds = 4`, `RP = 55` for `t = 3` and `RP = 56` for `t = 5`), Cauchy MDS matrix
`M[i][j] = (i + j + t)⁻¹`, and Neptune `HashType::MerkleTree` domain-separation tags `2^arity - 1`
(`3` for `t = 3`, `15` for `t = 5`). Add known-answer tests validating against Neptune's published
BLS12-381 `Fr` vectors AND Pasta Pallas/Vesta vectors, define `PoseidonParams.Valid`, prove
`Function.Bijective (poseidonPerm params)`, and rename `mkBenchParams` to `mkTestBenchParams`.

Reason: `lurk-beta` uses Neptune, so matching Neptune's exact Pasta parameters ensures hash
compatibility and provides independent test vectors, while `PoseidonParams.Valid` and bijectivity
rule out degenerate parameter sets (such as zero rounds or non-invertible S-box/MDS matrices).

Alternatives rejected:

- Targeting Halo2's Pasta Poseidon instantiation or defining a custom parameter set (incompatible with
  Neptune/`lurk-beta`).

### D22. The builder is a well-formed `Array` accumulator (Decided, 2026-11-22; was I1)

`Circuit F H α` is a structure carrying
`run : Nat → Array (Op F H) → α × Array (Op F H) × Nat` together with a proved well-formedness
invariant (`wf`) ensuring the accumulator is strictly append-only, the result and emitted
operations depend only on the starting index `n`, and the returned counter equals `n + allocCount`.
Threading the `Array` accumulator and counter through `bind` and `scope` eliminates the quadratic
`allocCount` + `List.append` cost of left-nested loops (`O(N)` build time) while keeping the pure
`output`/`ops`/`size` interface (`run n #[]`) so no counter can disagree with the operations.
`Circuit`, `output`, `ops`, `pure`, `bind`, `Monad`, `mapVec`, and the primitive ops (`alloc`,
`allocN`, `enforce`, `fail`, `scope`) sit in non-exposed `public section`s so importing modules
rewrite through the `public theorem` equational API instead of unfolding `run` or `Array.push` in
`whnf`.

### D23. Scopes are `enter` and `exit` markers in a flat list (Decided, 2026-11-22; was I2)

Scopes are represented as flat `enter` and `exit` markers in the operation list rather than a
nested tree. The semantics ignore the markers, so every definition and lemma is plain recursion on
a list, and the compiler rebuilds the scope tree for reporting and debugging.

### D24. Two allocation operations: single and batched (Decided, 2026-11-22; was I3)

The builder provides two allocation primitives: one variable (`alloc`), or `n` variables computed
together (`allocN`). The batched form lets a hint do one lookup or computation and return several
values at once.

### D25. Assignments (`Env`) are pairs of functions from indices to values (Decided, 2026-11-22; was I4)

An assignment (`Env F`) is a pair of total functions from indices to field values (`pub` and `aux`).
At run time the functions read from arrays. Specifications quantify over all such functions, which
keeps array-bounds bookkeeping out of proofs.

### D26. The runtime field class is `PrimeField` (Decided, 2026-11-22; was I5, revised by D16)

`PrimeField` carries zero, one, the four arithmetic operations, negation, casts from `Nat`, a
canonical `toNat`, `modulus : Nat` (D16), and decidable equality. It carries no algebraic laws;
proof laws live on `FieldModel` (D27/D32) to keep the runtime free of Mathlib (D4).

### D27. Proofs are stated over `FieldModel` (Decided, 2026-11-22; was I6)

Verification theorems are stated over `FieldModel`, a Mathlib `Field` carrying the same extra
operations as `PrimeField`. Every `FieldModel` induces a `PrimeField` whose arithmetic is the
field's own, so Mathlib's lemmas and tactics apply directly to a gadget's constraints.

### D28. A `Spec` has three parts: `pre`, `advice`, and `post` (Decided, 2026-11-22; was I7)

A gadget specification (`Spec`) separates `pre` (input preconditions), `advice` (assumptions on the
prover's advice, used only for completeness since a malicious prover is not bound by them), and
`post` (the input-output relation).

### D29. A `Shape` class describes containers of wires (Decided, 2026-11-22; was I8)

A `Shape` typeclass describes wire containers (`Single`, `Both`, `Ptr`, and combinators in D33) so
that soundness and completeness can be stated uniformly once for all gadgets.

### D30. Sibling scopes with the same name are renamed apart (Decided, 2026-11-22; was I9)

Sibling scopes sharing a name are automatically disambiguated (`isZero`, `isZero[1]`, …) instead of
panicking as bellpepper does.

### D31. Both packages use Lean's `module` system (Decided, 2026-11-22; supersedes I10)

Both `lurk` and `lurkProofs` use Lean's `module` system (`module`, `public import`,
`@[expose] public section`, plain `public section` for encapsulated proof-carrying structures, and
`public meta section` for tactics and simp attributes), eliminating Mathlib import warnings and
allowing `--wfail` on both packages.

### D32. `modulus` and `toNat` laws live directly on `FieldModel` (Decided, 2026-11-22; was I11, revised by D16)

Rather than adding a separate prime-field subclass above `FieldModel`, `FieldModel` directly
requires `modulus : ℕ`, `toNat_lt`, `cast_toNat`, and `toNat_natCast`, from which `CharP F modulus`
and `Nat.Prime modulus` are derived (with a `ZMod p` reference instance). Per D16,
`FieldModel.modulus` feeds `PrimeField.modulus` definitionally so runtime parameter guards and
proof-side hypotheses share the exact same modulus without an extra typeclass layer.

### D33. Spec-first dot notation and `AssertSpec` for assertion gadgets (Decided, 2026-11-22; was I12)

To avoid `Shape` unification failures on curried multi-argument gadgets, `Spec` provides spec-first
dot-notation `abbrev`s (`Spec.Sound`, `Spec.Complete`, `Spec.Implements`) that fix `In`/`Out`
before elaborating `main`, along with `Spec.ofFun` and standard `Shape` combinators
(`Const`/`UnitShape`, `Pair`/`Triple`/`Quad`, `VecOf`/`Vec`, `ListOf`/`ArrayOf`). For
`Unit`-returning assertion gadgets (`assertEq`, `assertBool`, `assertOnCurve`), a dedicated
`AssertSpec` separates input preconditions (`pre`) from the enforced property (`prop`): `Sound`
concludes `prop` from `pre` and `ConstraintsHold` alone (excluding `advice`), while `Complete`
assumes `pre ∧ prop ∧ advice`.

### D34. Dual-tool `Lin` blow-up mitigation and `Compiled.blowupWarnings` (Decided, 2026-11-22; was I13)

To manage linear-combination tree blow-up (D9) without sacrificing constraint count or sparse-row
density, the DSL provides zero-constraint `Lin.compact`/`compactIfLarge` (flattening and merging
terms via `List.mergeSort`), optional `materialize`/`materializeIfLarge` (1 constraint `x * 1 = v`
to reduce `nnz`), and automatic per-scope `Compiled.blowupWarnings` (default `ratio := 4`,
`minNodes := 64`, surfaced by `Compiled.report`).

### D35. Compositional per-gadget causality (`GadgetCausal`) rather than a witness IR (Decided, 2026-11-22; was I14)

To bridge executable `Compiled.witgen` to `Honest` without restricting witness generators to an
interpreted IR (rejected in D7) or adding array-bounds bookkeeping to `Env` (D25), causal ordering
(`GenCausal`, `OpsCausal`, `GadgetCausal`) is proved compositionally per gadget over `Lin.auxBelow`
and `AllWires`, with `Compiled.witgen_honest_of_extract` and `compileOps_witgen_honest` proving
that causal circuits yield honest witness assignments.

### D36. Raw public-input indices for now; replace before the Lurk VM step circuit (Decided, 2026-11-22; was I15, AUD-16)

Public inputs are currently referenced by raw indices (`pubInput (i : Nat)` in
`Lurk/Gadgets/Basic.lean`) with `numPub` passed separately to `compile`. This is accepted as a
temporary state for the gadget library, with the requirement to replace it (for example, via
tracked public-input allocation or a structured public-input layout) before building the Lurk VM
step circuit (TODO E5).

### D37. `ppDigest` is a caller-supplied field element absorbed first (Decided, 2026-11-22; was I16, AUD-3, D18)

`NovaNIFSInput` carries `ppDigest : α`, absorbed before everything else by the SAFE transcript
(`DomainTag.novaNIFSIOPattern = [.absorb 16, .squeeze 1]`). The library neither computes it nor
constrains it to be a hash of the R1CS shape or public parameters: that is the surrounding
circuit's responsibility (as a public input or fixed constant).

Rejected: hashing the shape inside the verifier (the shape is not available as data to a circuit).

### D38. The checked NIFS verifier asserts only the prover-supplied points (Decided, 2026-11-22; was I17, AUD-6)

`novaNIFSVerifyCheckedWith` runs `assertOnCurve'` on `fresh.commW` and `commT` only. The running
commitments are an invariant carried from the previous verified fold (`onCurve_novaNIFSVerifyWith`),
so the specification takes `onCurve b` of them as `pre` and the surrounding circuit establishes it
in the base case. `assertOnCurve'` is a parameter so the proof depends only on `assertOnCurveSpec`
(D12).

Rejected: asserting all four points (2 × 7 extra constraints per fold for an invariant already
guaranteed by induction).

### D39. Cycle-aware NIFS verifier instance layout, transcript order, and caller-owned `u'` no-wrap invariant (Decided, 2026-11-22; was I18, AUD-1, D17)

`CycleRelaxedR1CSInstance arity k` and `CycleR1CSInstance arity k` store `arity` public inputs as
`Vector (Limbs k α) arity`, and `limbsVecFlat` absorbs them in index order (`x[0]`'s little-endian
limbs first) into a SAFE transcript with pattern
`DomainTag.novaCycleNIFSIOPattern (14 + 2 * arity * k)` and separator
`DomainTag.novaCycleNIFSDomainSep` (`ppDigest` first, then `running`, `fresh`, `commT`).
`cycleNovaNIFSVerifyCheckedWith` enforces `assertOnCurve'` on `fresh.commW` / `commT` and
`assertLimbsCanonical w mLimbs` on every prover-supplied `fresh.x[j]`, while leaving
`running.{commW, commE}` on-curve, `running.x` `limbsBounded w` (and `< m` for completeness), and
the `u' = u₁ + r` no-wrap bound (`toNat running.u + 2 ^ challBits < min(modulus F, m)`) as
caller-owned invariants / explicit specification hypotheses.

Rejected: hard-coding `arity = 2`, adding an in-circuit range check on `u'`, or re-checking
`running` on every fold.

### D40. Plain 4-`UInt64` struct and single `@[extern]` `mulHi` for Pasta fields; reject `lean4-scalar-arrays` for single elements (Decided, 2026-11-22; closes TODO D2)

Individual 255-bit Pasta field elements are represented as a plain 4-limb little-endian structure
`Limbs4` (`l0 l1 l2 l3 : UInt64`) wrapped in a canonical `< p` Montgomery carrier (`PallasFp`,
`VestaFp`, where the `Prop` invariant erases at runtime), with **only one** `@[extern]` C primitive:
`mulHi (a b : UInt64) : UInt64` computing `(uint64_t)(((__uint128_t)#1 * (__uint128_t)#2) >> 64)`
with the exact Lean reference body `UInt64.ofNat ((a.toNat * b.toNat) >>> 64)` (D2). Add-with-carry,
subtract-with-borrow, and multiply-accumulate are written in pure Lean on top of `UInt64` and
`mulHi`.

`fgdorais/lean4-scalar-arrays` was evaluated and rejected for individual field elements: a 4-`UInt64`
`structure` compiles to a 40-byte 0-object-field constructor (`lean_alloc_ctor(0, 0, 32)`) whose
limbs unbox into registers across `@[inline]` calls, whereas a 4-element `UInt64Array` still
allocates a 56-byte `lean_sarray_object` with memory loads/stores and capacity bookkeeping, and
would add an external runtime dependency against D4/D13. `lean4-scalar-arrays` (or a flat `UInt64`
buffer) remains a candidate only for bulk arrays (witness vectors, MSM buckets/scalars in E2–E4) if
profiling later shows pointer-chasing overhead.

### D41. Prove fast field correctness and Pasta primality directly against `ZMod p` (Decided, 2026-11-22; was Q4)

Field-model proofs for our runtime Pasta fields (`Fp`, `PallasFp`, `VestaFp`) go directly to
Mathlib's `ZMod p` in `proofs/LurkProofs/` rather than depending on CompPoly's `proofs` package,
with self-contained kernel-checked primality certificates for `Pasta.p` and `Pasta.q` (no
`native_decide`, standard Lean axioms only).

Reason: CompPoly's proofs target its 8-limb `Limbs8` representation rather than our 4-limb `Limbs4`
representation, and keeping `proofs/lakefile.toml` dependent only on `lurk` and `mathlib` avoids
external toolchain/API churn (see `b-mehta/PrimeCert` in [prior-art.md](prior-art.md) for
Pocklington/cube-root primality certificates if larger primes are needed later).

### D42. Native Pasta curve arithmetic starts with a fast Jacobian PoC, with further tuning deferred (Decided, 2026-11-22)

Native Pallas ($y^2 = x^3 + 5$ over `PallasFp`, scalars in `VestaFp`) and Vesta ($y^2 = x^3 + 5$
over `VestaFp`, scalars in `PallasFp`) arithmetic uses Jacobian coordinates `(X, Y, Z)` exploiting
$a = 0$ (`dbl-2009-l` doubling, `madd-2007-bl` mixed Jacobian+Affine addition, `add-2007-bl`
Jacobian+Jacobian addition) with explicit edge-case handling (infinity $Z = 0$, $P = Q$, $P = -Q$)
and Montgomery batch inversion for affine conversion. This gives a fast, straightforward initial
implementation for MSM and Nova; deeper curve/MSM optimizations (such as benchmarking against XYZZ
or Renes-Costello-Batina complete projective coordinates, GLV endomorphism scalar multiplication,
and flat-buffer bucket layouts) are tracked as a separate optimization TODO once Nova is running.

Reason: performance is critical for the prover, and Jacobian $a = 0$ mixed addition is the standard
fast path for Pippenger MSM while keeping the initial implementation compact and easy to test.

### D43. Signed-bucket Pippenger MSM with Lean `Task.spawn` window parallelism (Decided, 2026-11-22)

Multi-scalar multiplication (`E3`) uses signed-bucket Pippenger's algorithm—recoding scalar windows
into signed digits so point negation (`-y`, one field negation) halves the number of buckets from
$2^c - 1$ to $2^{c-1}$—parallelized across independent scalar windows using Lean's built-in
`Task.spawn`.

Reason: signed buckets cut both bucket memory and bucket-reduction cost in half at negligible
recoding cost, and `Task.spawn` provides multi-core parallelism with zero external runtime
dependencies (D4).

### D44. Pure-Lean Poseidon try-and-increment for Pedersen commitment generators (Decided, 2026-11-22)

Pedersen commitment generators (`E3`) are derived deterministically via try-and-increment
hash-to-curve using our existing verified Neptune Poseidon permutation (`Lurk/Gadgets/Poseidon.lean`)
with a dedicated domain tag registered in `Lurk/Gadgets/DomainTag.lean` (computing candidate
$x$-coordinates, checking whether $x^3 + 5$ is a quadratic residue via Euler's criterion / Tonelli-Shanks,
and selecting a canonical square root).

Reason: reuses the audited, Neptune-compatible Poseidon permutation already in the runtime package,
avoiding adding an unrelated hash function (SHA-256 / Blake2b) or external dependency (D4).

Alternatives rejected:
- Implementing a separate pure-Lean SHA-256 or Blake2b hash solely for generator derivation.
- Leaving generator derivation unspecified until `E4`.

### D45. Differential-test native curves and MSM first; defer their formal proofs until after Nova (E4) (Decided, 2026-11-22)

Native Pasta curve operations (`E2`) and parallel Pippenger MSM (`E3`) are validated first by
extensive differential testing—comparing native curve arithmetic against the already-verified
`CurvePoint` reference (`pointAdd`/`scalarMulBits`, tied to Mathlib's `WeierstrassCurve.Affine.Point`
by D20) and comparing parallel Pippenger MSM against naive $\sum s_i \cdot P_i$ across edge cases
(infinity, zero/negative/max scalars, duplicate bases, `P = Q`, `P = -Q`, multiple window widths).
Formal proofs of native Jacobian arithmetic and Pippenger MSM equivalence in `proofs/` are deferred
until after the Nova prover (`E4`) is running end to end (tracked in `docs/TODO.md`).

Reason: gets the full Nova proving stack running and benchmarkable faster while keeping strong
confidence via differential tests against the already-verified affine curve model; proofs can then
target the final stabilized curve/MSM representation without reproving throwaway intermediate layouts.

### D46. Canonical square root selects the even representative (`sqrtCanonical`) (Decided, 2026-11-22; was I19)

`PallasFp.sqrtCanonical` and `VestaFp.sqrtCanonical` return the unique square root $y$ whose
canonical representative in $[0, \text{modulus})$ is even (`(y.toLimbs4.l0 &&& 1) == 0`), and `0`
for `0`. Used by Pedersen try-and-increment hash-to-curve (`Lurk/Curve/Pedersen.lean`) so generator
$y$-coordinates are deterministic and independent of Tonelli-Shanks's internal sign choice or future
`sqrt` optimizations (TODO E6).

### D47. Prefix-stable Pedersen generator domain tags and Poseidon input layout (Decided, 2026-11-22; was I20)

`Lurk/Gadgets/DomainTag.lean` allocates four Neptune `customTag` identifiers (`customTag 2..5`)
separating Pallas $G_i$, Pallas $H$, Vesta $G_i$, and Vesta $H$. `hashToCurveWithParams` feeds
`#v[tag, idx, attempt]` into Neptune Poseidon (`t = 3`) and reads lane 1 as the candidate
$x$-coordinate, so `GeneratorParams.generate n` is prefix-stable as $n$ grows, parallelizable
across generator indices, and keeps $H$ independent of $n$.

### D48. On-the-fly signed-digit `carryIntoWindow` and `optimalWindowBits` heuristic (Decided, 2026-11-22; was I21)

`Lurk/Curve/MSM.lean` computes each window's incoming signed-digit carry on the fly directly from
`Limbs4` via `carryIntoWindow` (amortized $O(1)$ with zero recoded digit-matrix allocation, keeping
`Task.spawn` windows read-only and independent), uses `optimalWindowBits` (`c = 4..16` across $n$),
and runs sequentially for $n < 64$ to avoid thread-spawn overhead on tiny inputs. Deeper heuristic
and layout tuning remains deferred to TODO `E6` (D42).

### D49. Scope `E4` to full Pallas/Vesta `RecursiveSNARK` (IVC); defer Spartan/IPA `CompressedSNARK` (Decided, 2026-11-22)

`E4` delivers the complete cycle-of-curves Nova IVC prover and verifier (`RecursiveSNARK`):
native Relaxed R1CS (`Shape`, `Instance`, `Witness`, `RelaxedInstance`, `RelaxedWitness`),
native NIFS prove/verify, `PublicParams` (including `ppDigest` hashing the primary and secondary
R1CS shapes and generator parameters), primary and secondary augmented step circuits wired to
`cycleNovaNIFSVerifyCheckedCompact` (D17), and `RecursiveSNARK.proveStep` / `verify` (verifying
the final folded primary and secondary relaxed R1CS witnesses and IVC public I/O hashes directly).
Final succinct compression via Spartan + IPA (`CompressedSNARK`) is tracked as a separate follow-up
item (`E8`) so it does not block `E5` (the Lurk VM step circuit).

Reason: `RecursiveSNARK` is the complete recursive folding engine needed to run and test multi-step
Lurk reductions; Spartan+IPA is an orthogonal final compression layer.

### D50. Blinded (hiding) Pedersen commitments in Nova from the start (Decided, 2026-11-22)

`RelaxedR1CSWitness` and native NIFS carry blinding scalars (`r_W`, `r_E`, `r_T`) committed via
`Pedersen.commitBlinded` (`Lurk/Curve/Pedersen.lean`) and folded as `r_W' = r_W₁ + r · r_W₂`,
`r_E' = r_E₁ + r · r_T`, with caller-supplied / zero-blinding support for deterministic tests.

Reason: `commitBlinded` is already implemented in `E3`, folding blinding scalars adds two field
operations, and keeping blinding in the core witness/instance types avoids a later refactor when
adding zero-knowledge compression (`E8`).

### D51. Resolve tracked public-input allocation (`D36`) at the start of `E4` (Decided, 2026-11-22; refines D36)

Replace raw `pubInput (i : Nat)` indices and the separate `numPub` parameter to `compile` with
tracked public-input allocation / structured public-input layout at the start of `E4`, so Nova's
primary and secondary augmented circuits (and later the Lurk VM step circuit in `E5`) allocate and
specify public inputs safely by construction.

Reason: Nova's augmented circuits are the first top-level circuits with structured public I/O
(`h_primary`, `h_secondary`); fixing `D36` now avoids writing ad-hoc raw-index plumbing twice.

### D52. Verification scope for `E4`: verified in-circuit gadgets + end-to-end native IVC tests (Decided, 2026-11-22)

In `E4`, the in-circuit folding verifier reuses our already-verified
`cycleNovaNIFSVerifyCheckedCompact` (`Causality/NovaFold.lean`), and any new augmented-circuit
helper gadgets (such as IVC state-hash and base-case mux gadgets) are given `Spec` and `Verified`
proofs in `proofs/`. The native Nova prover and verifier (`RelaxedR1CS`, NIFS, `RecursiveSNARK`)
are validated via comprehensive end-to-end positive and negative tests (multi-step IVC folding on
Pallas/Vesta with a concrete test step circuit, plus tampered commitment/witness/state/step-count
rejection tests); formalizing the native Nova protocol algebra in `proofs/` is deferred alongside
`E7`.

Reason: keeps our circuit soundness guarantees intact while getting the full recursive prover
running end to end before investing in native-prover protocol proofs.

### D53. Frontend parser via `fgdorais/lean4-parseit`, `[lurk| ...]` DSL with antiquotations, and shared `SExpr → Expr` elaboration (Decided, 2026-11-23; revises D13)

The Lurk text parser (`R5`) uses `fgdorais/lean4-parseit` (`v1.0.0`, which already targets
`leanprover/lean4:v4.36.0` and Lean's `module` system with pure-Lean dependencies and zero Mathlib
imports, revising D13's zero-dependency working default while preserving D4). Both `.lurk` files and
the embedded Lean DSL (`[lurk_sexp| ...]` / `[lurk| ...]`, `R6`) elaborate through a shared
`SurfaceSExpr Hole → Expr` pass (`R7`) supporting Lean antiquotations (`$(x)` via `ToLurkSExpr` /
`ToLurkExpr`) and compile-time syntax/scope validation in `[lurk| ...]`. Full specification in
[lurk-design.md](lurk-design.md).

Reason: `fgdorais/lean4-parser` is deprecated upstream in favor of `lean4-parseit` (total `Std.Iter`
combinators); sharing one `SurfaceSExpr` elaborator eliminates semantic drift between `.lurk` files
and Lean macros while catching arity and scope errors before proving.

Alternatives rejected:

- Using deprecated `fgdorais/lean4-parser`.
- Separate elaboration codepaths for `.lurk` text and `[lurk| ...]`.

### D54. Language subset: `VestaFp` + `UInt64` numbers, `quote`, Poseidon commitments, and no dynamic `eval` (Decided, 2026-11-23)

The supported Lurk subset (`R9`, [lurk-design.md](lurk-design.md)) includes both native `VestaFp`
field elements (`Num`: `+`, `-`, `*`, `/`, `=`) and 64-bit unsigned integers (`U64`: `+`, `-`, `*`,
`/`, `%`, `=`, `<`, `<=`, `>`, `>=`), explicit `(num x)` / `(u64 x)` / `(comm x)` casts (stepping
mixed `(Num, U64)` arithmetic to `Cont.error`), quoted S-expression data (`quote`), list primitives
(`cons`, `car`, `cdr`, `atom`, `eq`), and cryptographic commitments (`commit`, `hide`, `open`,
`secret`, including over closures for functional commitments), while **omitting dynamic `eval`**.

Reason: omitting `eval` avoids embedding an S-expression parser and symbol-to-de-Bruijn compiler
inside the R1CS step circuit while retaining Lisp list manipulation (`quote`) and higher-order
functional commitments (`commit`/`open` operate directly on evaluated `Closure` values, as in
`lurk-beta`); restricting `%` and `<`/`<=`/`>`/`>=` to `U64` avoids `lurk-beta`'s 255-bit half-field
sign convention in the unoptimized circuit.

Alternatives rejected:

- Supporting dynamic `(eval sexp)` in-circuit (conflicts with static `SExpr → de Bruijn Expr`
  compilation in `R7` / `D55`).
- Implicit `U64 → Num` coercion and 255-bit half-field `<` on `Num`.

### D55. Curried unary core AST with de Bruijn indices and `RecClosure` `letrec` (Decided, 2026-11-23)

Core `Expr` uses curried unary `lam`, binary `app`, unary `let_`, and de Bruijn lexical variable
indices (`Expr.var idx`), desugaring multi-argument `lambda`/`fn`/calls, sequential multi-binding
`let`/`letrec`, `begin`, `and`, `or`, and `cond` during elaboration. Recursive `letrec` bindings use
a dedicated `Val.recClosure fnBody env` tag (inspired by `lurk-beta`'s `Expr::Rec`) restricted
statically to syntactic `lambda` right-hand sides (non-recursive non-lambda bindings in `letrec`
lower to `let_`). Full rules in [lurk-design.md](lurk-design.md).

Reason: currying and de Bruijn indices shrink the VM continuation set and make formal capture-free
semantics clean; restricting self-referential `letrec` bindings to syntactic `lambda`s avoids cyclic
hashes (impossible under Poseidon), eliminates uninitialized `Dummy` environment slots, and prevents
de Bruijn index shifts when extending `closedEnv` with `RecClosure` on application.

Alternatives rejected:

- Named-symbol alist environments in the VM (slower lookup and symbol-aliasing proof overhead).
- Allowing arbitrary non-lambda self-referential `letrec` expressions (cannot evaluate to a value in
  strict CBV Lisp without cyclic pointers, and shifts `closedEnv` indices if inner `let`s wrap a
  `lambda`).

### D56. `lurk-beta`-style deterministic `Cont.error`, `nil` falsiness, and `Terminal`/`Error` stutter (Decided, 2026-11-23)

Following `lurk-beta`, `Val.nil` is the sole falsy value (all other values are truthy; predicates
return `'t` or `nil`), dynamic runtime errors (type mismatches, unbound empty-env lookups, `/ 0`,
`% 0`, applying non-closures) transition deterministically to canonical `State.errorState`
(`⟨.expr (.val .nil), [], .error⟩`), `Cont.outermost` clears `env := []` when transitioning to
`Cont.terminal`, and both `Cont.terminal` and `Cont.error` stutter (`s ↦ s`). Calling `open`/`secret`
on a `Comm`/`Num` digest with no known preimage is stuck (`none`) rather than `Cont.error`.

Reason: deterministic `Cont.error` makes evaluation total on all non-commitment-opening steps;
clearing `env` (and `control` on `errorState`) prevents leaking private environment state in public
Nova outputs and lets all circuit error branches share one constant target; keeping missing
commitment preimages stuck (`none`) preserves monotonicity so a malicious prover cannot withhold a
commitment preimage from `Store` to force an `Error` transition.

### D57. Total 1-step tree `CEK.step?` as primary semantics, plus `BigStep` equivalence in `proofs/` (Decided, 2026-11-23)

The primary formal semantics (`R9`) is the non-recursive (zero-fuel) single-step tree transition
`CEK.step? : CommOracle → State → Option State`, paired with a `CommMap`-threaded `evalFuel` runner
(`R8`) in `Lurk/Lang/CEK.lean`, plus a fuel-free inductive `BigStep` relation over `Expr` in
`proofs/LurkProofs/Lang/BigStep.lean` proved equivalent to multi-step `CEK` for terminating runs.

Reason: `CEK.step?` aligns 1-to-1 with Nova IVC steps and handles non-terminating programs without
fuel in its single-step definition, while `BigStep` provides continuation-free compositional
reasoning over Lurk programs.

### D58. 6-wire `(control, env, cont)` pointer VM with uniform `neptuneVestaT5` pair and commitment hashing (Decided, 2026-11-23)

The backend VM represents machine states as three `Ptr VestaFp` values (`6` `VestaFp` wires,
`StepCircuitWithAdvice 6 Store`) using disjoint tag ranges (`Val` `0..7`, `Env`/`Aux` `16..19`,
`Lookup` `24`, `Expr` `32..39`, `Cont` `48..58`, with `Tag.cons = 1 = Lurk.consTag`). Multi-field
AST and continuation nodes nest binary `Tag.pair` cells so every heap node hashes uniformly via our
already-verified `neptuneVestaT5` permutation (`lane 0 = 15`), while commitments (`lane 0 = customTag 6`)
and chained symbol hashes (`lane 0 = customTag 7`) reuse `neptuneVestaT5` with disjoint capacity
domain tags (`D18`, `D21`; [lurk-design.md](lurk-design.md)).

Reason: reuses the audited, bijectivity-proved `neptuneVestaT5` parameter set with zero new Poseidon
instantiations, uses a single uniform 2-pointer `Store.pairs` map, and reduces all hash collisions
across pairs, commitments, and symbols to lane 1 of `poseidonPerm neptuneVestaT5`.

### D59. Unoptimized muxed CEK step circuit first with conditional openings and zero-gated `U64` gadgets (Decided, 2026-11-23)

`lurkStepCircuit` (`R11`, [lurk-design.md](lurk-design.md)) synthesizes one candidate block per CEK
rule using `poseidonPermCompactGadget`, `condUnconsPair` / `condOpenComm` (gating preimage equality
checks on the active rule selector), zero-gated `U64` inputs (`mul active v.hash` before sub-modulus
`toBits` so 255-bit `Num` wires on inactive branches never break bit-width completeness), and
`caseSelectOneHot`. Shared Poseidon coprocessor pooling (as in `lurk-beta`) is deferred to verified
`R4` optimization passes.

Reason: prioritizes clarity and end-to-end formal verification (`R10`); compacted `neptuneVestaT5`
(`288` constraints/permutation) keeps even the unpooled step circuit small relative to Nova's
~28k-constraint folding verifier.

### D60. Finite-query Poseidon collision extraction for top-level circuit soundness; defer probability monads (Decided, 2026-11-23; revised 2026-11-24 per AUD-27, RG-143; was Q5)

Top-level soundness of `lurkStepCircuit`, `lurkMultiStepCircuit rc`, and end-to-end Lurk-in-Nova
claims (`R10`, resolving `Q5` and `AUD-27`; [lurk-design.md](lurk-design.md)) is stated via
**explicit finite-query collision extraction**: any satisfying R1CS witness for a step or trace
either decodes to a valid `CEK.step?` / `BigStep` transition (or `StepOpensOpaqueCompound` under
`D67`) or witnesses `HasLane1Collision qs` — two distinct entries `x ≠ y` in an explicit,
choice-free finite list `qs : List (Vector VestaFp 5)` of the inputs actually hashed under the
three active capacity tags (`merkleArity4`, `lurkCommTag`, `lurkSymTag`) such that
`(poseidonPerm neptuneVestaT5 x)[1] = (poseidonPerm neptuneVestaT5 y)[1]`. Likewise, `evalFuel`
theorems in `BigStep.lean` replace the refutable `CommitHashInjective` assumption with finite-query
collision disjuncts over the actual recorded commitments in `CommMap`. Probabilistic / game-based
cryptographic soundness modelling using probability monads remains tracked as future work (`E9`) in
[TODO.md](TODO.md).

Reason: as `AUD-27` demonstrated (and `oldPoseidonCollision_provable` machine-checks), the original
closed existential `∃ x ≠ y, (poseidonPerm x)[1] = (poseidonPerm y)[1]` is unconditionally provable
from bijectivity by pigeonhole, rendering any `PoseidonCollision ∨ …` statement vacuously true.
Extracting collisions exclusively from the explicit finite list of queries made by the witness and
execution keeps the theorem self-contained, non-vacuous, and standard-axioms-only without pulling
probability/measure theory into the core soundness stack.

### D61. `PubShape` and `PubCircuit` tracked public-input allocation (Decided, 2026-11-23; was I22)

Tracked public-input allocation (resolving `D36` per `D51`) uses a `PubShape` typeclass extending
`Shape` (`pubWidth`, `pubWires`, `encodePub`, `decodePub`), a sequential `PubCircuit F H α` builder
monad (`allocPub`, `allocPubVec`, `allocPubShape`, `exposePub`, single-pass `PubCircuit.compile`),
and `compileWithPubShape` (automatically deriving `numPub := PubShape.pubWidth (T := In)`). Core
instances live in `Lurk/Circuit/PubInput.lean`; gadget instances live in `Lurk/Gadgets/PubInput.lean`
to avoid circular imports; low-level `pubInput` and `Circuit.compile` remain intact so existing
gadget proofs stay unbroken. Verified end-to-end in `proofs/LurkProofs/PublicInput.lean`.

### D62. 250-bit cross-field IVC state hash, `assertNativeMatchesLimbs`, and per-step blinding salt `r_i` (Decided, 2026-11-23; implemented 2026-11-24 in RG-125; was I23, resolves AUD-18)

Primary (`stateArity = arity`) and Secondary (`stateArity = 0`) augmented circuits share
`ivcStateHashCompact` (`Lurk/Nova/AugmentedGadgets.lean`) absorbing
`(ppDigest, i, z0, zi, U, r_i)` into a SAFE pattern-bound Neptune Poseidon `t = 3` sponge
(`"IVCS"`, absorb count `10 + 2*stateArity + ioArity*k`, fitting in the existing rate-2 spare lane
with zero extra Poseidon permutations or constraints), truncating the output to 250 bits
(`< 2^250 < min(Pasta.p, Pasta.q)`), and enforcing `assertNativeMatchesLimbs 64 250` in Secondary to
prevent `Pasta.q > Pasta.p` wraparound aliasing. Per `AUD-18` ([audit-2026-11-23.md](audit-2026-11-23.md)),
`r_i` / `r_next` are threaded through `PrimaryAdvice`, `SecondaryAdvice`, `BlindingSchedule`
(`rNext1`/`rNext2`, defaulting to `0` in `BlindingSchedule.zero` for deterministic tests), and
`RecursiveSNARK` (`ri1`/`ri2`, verified in `RecursiveSNARK.verify`) in `RG-125` so `E8`
`CompressedSNARK` zero-knowledge is a drop-in addition (`D50`).

### D63. Fast pure-Lean byte-hashed `ppDigest` binding full commitment keys and `arity` (Decided, 2026-11-23; supersedes I24, resolves AUD-19, AUD-24, F6)

Off-circuit `computePPDigest` (`Lurk/Nova/Digest.lean`) switches from streaming Poseidon `t = 5`
(`23.52 s` = 95.5% of setup) to a fast pure-Lean byte hash (e.g., SHA-256 or SHA3-256, zero
external dependencies per `D4`) truncated to 250 bits, binding `arity`, `shapePrimary`,
`shapeSecondary`, and the full `ckPrimary` and `ckSecondary` generator coordinates, with
`PublicParams` encapsulated (`private` constructor or `isValid` validation) so callers cannot
substitute mismatched `(shape, ck, digest)` records.

Reason: `ppDigest` is never computed in-circuit, so hashing 1.08M sparse matrix entries with
Poseidon paid a ~35× setup penalty for no circuit benefit; switching to a pure-Lean byte hash and
binding full commitment keys + `arity` resolves `AUD-19`, `AUD-24`, and `F6` in one step while
aligning with `D49` and `microsoft/Nova` / `arecibo`.

### D64. Pallas/Vesta cycle role assignment, standalone compiled `evalStep`, and `BlindingSchedule` (Decided, 2026-11-23; was I25)

Primary circuits run over `VestaFp` (committing on Pallas) and execute the user's
`StepCircuit` / `StepCircuitWithAdvice`; Secondary circuits run over `PallasFp` (committing on
Vesta) with `stateArity = 0`. `PublicParams.setupWithAdvice` compiles the step circuit standalone
as `evalStep` so `RecursiveSNARK.proveStep` computes `z_{i+1}` directly via `evalStep.witgen`
(eliminating native-vs-circuit drift), and Pedersen blinding scalars are passed via an explicit
pure `BlindingSchedule` (zero default in deterministic tests, random in production).

### D65. `ShortSyms` (`≤ 93` UTF-8 bytes) boundary in `hashSym` collision extraction (Decided, 2026-11-23; was I26)

`hashSym` (`Lurk/Lang/CEK.lean`) folds 3-limb (93-byte) UTF-8 blocks through lane-1
`poseidonPerm neptuneVestaT5` starting from `acc₀ = VestaFp.ofNat s.utf8ByteSize`. Keeping
`PoseidonCollision` strictly a single-permutation collision (`D60`), `Collision.lean` and
`StepSoundness.lean` carry `*.ShortSyms` (`utf8ByteSize ≤ 93`, single-block symbols) alongside
`*.WellFormed` without adding an extra final length-binding permutation.

### D66. Lurk CLI and interactive REPL via `leanprover/lean4-cli` (`v4.36.0`) (Decided, 2026-11-23; was I27)

The `lurk` executable (`Main.lean` + `Lurk/CLI.lean`, tested by `Tests/LurkCLI.lean`) uses
`leanprover/lean4-cli` (`v4.36.0`, pure Lean, Mathlib-free per `D4`) for standard CLI subcommands
(`eval`, `repl`, `prove`, `parse`) and an interactive multi-line REPL mirroring `lurk-beta`'s core
workflows (`!(def ...)`, `!(defrec ...)`, `!(commit ...)`, `!(prove ...)`, etc.).

### D67. Lazy in-circuit value well-formedness checks on advice-derived pointers (Decided, 2026-11-24; resolves AUD-26, RG-134)

Per `AUD-26` Option 1 ([audit-2026-11-24.md](audit-2026-11-24.md)), `lurkStepCircuit` enforces
value well-formedness (`condAssertValTag` for `tag ∈ 0..7`, `condAssertNilCanon` for `nil → hash = 0`,
and a single pooled 64-bit `toBits` check via `condU64HashGate` for `u64 → hash < 2^64`) wherever
an advice-derived pointer enters the control register (`open` / `secret` payloads and `car`/`cdr`
results in `stepOp1`, variable-lookup hits in `stepVarLookup`, and `outCtrl` in `lurkStepBody`,
adding 96 constraints: `6,132c → 6,228c`). `PointerStep.ptrStep` mirrors the same checks
(`checkWellFormedValPtr`, `checkCanonicalCtrl`). Top-level VM and Lurk-in-Nova soundness theorems
drop the `CommOracleCoversStep` (`hcov`) assumption: uncovered openings of atomic payloads and
encoded values monotonically extend the oracle (`OracleExtends co co'`), non-value tags and
non-canonical `nil`/`u64` are ruled out unconditionally, and uncovered openings to well-formed
compound/symbol pointers outside the image of `encodeVal` are exposed explicitly as
`StepOpensOpaqueCompound`.

Reason: closes the `AUD-26` soundness break and binding break with minimal circuit overhead
(`+1.56%`) while keeping the tree-level CEK semantics (`D57`) intact.

Alternatives rejected:
- Redefining the formal Lurk semantics over arbitrary raw pointer graphs (as in `lurk-beta`).
- Restricting `open` to commitments created in the current trace (breaks functional commitments over
  pre-existing digests).

### D68. Claim-bound Lurk verifiers, fail-closed fuel exhaustion, public `LurkProof` split, and verified `reifyVal` (Decided, 2026-11-24; resolves AUD-29 & AUD-33, RG-139–RG-140)

Per `AUD-29` and `AUD-33` ([audit-2026-11-24.md](audit-2026-11-24.md)):
1. `LurkProof` (`Lurk/VM/StepCircuit.lean`) contains strictly public proof data (`snark`, `z0`,
   `zOut`, `numCycles` — no `Store` and no unauthenticated `numSteps`/`rc`), separated from
   prover-side `LurkProveReport` (explicitly documenting that `hide` provides no zero-knowledge
   privacy against a `RecursiveSNARK` holder until `E8`).
2. `Store.reifyVal` / `reifyExpr` / `reifyEnv` (`Lurk/VM/Store.lean`) re-hash every pair and symbol
   preimage and enforce canonical `nil`/`u64`/short-symbol invariants, proved unconditionally sound
   (`reifyVal_sound` in `proofs/LurkProofs/VM/ReifySoundness.lean`, `RG-141`).
3. `ptrRunCheckpoints`, `prepareTrace`, `proveWithRC`, and `prove` fail closed with
   `INCOMPLETE (fuel exhausted)` when fuel runs out before reaching `Tag.terminal` or `Tag.error`,
   and the `lurk` CLI exits non-zero (never printing `VERIFIED` for an incomplete run).
4. Claim-bound verifiers `verifyClaim{,Checked}` and `verifyErrorClaim{,Checked}` enforce
   `isWellFormed`/`hasShortSyms`, recompute `z0 = encodeState (State.init expr)` and terminal/error
   `zOut`, and verify the SNARK against those exact endpoints (with CLI `prove` verifying through
   them).

Reason: binds verification to an actual end-to-end Lurk evaluation claim ("`expr` evaluates to `v`"
or errors), prevents misleading `VERIFIED` output on truncated runs, and removes the prover's
private `Store` from public proof objects.

### D69. Neptune-compatible `ioPatternTag` with `< 2^31` count validation and static `TranscriptState.remaining` tracking (Decided, 2026-11-24; resolves AUD-36, RG-129)

Per `AUD-36` Option 1 ([audit-2026-11-24.md](audit-2026-11-24.md)), `DomainTag.ioPatternTag` keeps
its Neptune/SAFE-compatible wrapping `u128` encoding bit-for-bit identical (preserving upstream
test-vector compatibility), while `IOPattern.valid` / `ioPatternTag?` reject empty patterns,
zero-count operations, and raw or coalesced operation counts `≥ 2^31` (`SpongeOp.countBound`), and
`TranscriptState` carries static `remaining : DomainTag.IOPattern` enforced via compile-time
`guard`s in `initPatternGadget`, `absorbFieldGadgetWith`, `squeezeFieldGadgetWith`, and
`finishGadget`.

Reason: prevents silent 31-bit count wraparound and accidental absorb/squeeze pattern drift at
circuit-construction time with zero constraint overhead and full Neptune compatibility.

Alternatives rejected:
- Replacing `ioPatternTag`'s wrapping `u128` encoding with a prime-modulus reduction or hash
  (breaks Neptune SAFE compatibility).

### D70. SHA-256 parallel tree-hash layout and 250-bit LE truncation for `computePPDigest` (Decided, 2026-11-24; was I28, implements D63 / F6 / AUD-19 / AUD-24)

`Lurk/Nova/Digest.lean` implements pure-Lean FIPS 180-4 SHA-256 with fixed 24-byte ASCII domain
tags (`"lurk2/nova/{shape_mat,mat_chunk,r1csShape,ck_pallas,ck__vesta,pp_digest}/v01"`),
deterministic `4096`-row parallel matrix chunking (`ppDigestMatrixChunkRows = 4096`), canonical
non-Montgomery `toLimbs4` little-endian encoding of field elements, and little-endian 250-bit
truncation (`bytesToTrunc250`) embedded identically in both `VestaFp` and `PallasFp`.

### D71. Compile-time `PublicParams` encapsulation via `private mk` + validated constructors (Decided, 2026-11-24; was I29, implements D63 / AUD-19)

`Lurk/Nova/IVC.lean` encapsulates `PublicParams` with `private mk` and exposes validated
`fromComponents`, `fromPrecomputed`, and `isValid`, preventing mismatched `(shape, ck, digest)`
substitution without re-hashing ~48 MB inside `RecursiveSNARK.verify`.

### D72. Modular per-block Poseidon & `U64` slot pooling in `lurkStepCircuit` (Decided, 2026-11-24; was I30, implements F2 / R4)

`Lurk/VM/StepCircuit.lean` pools 52 dedicated `neptuneVestaT5` permutations down to 14 (5 in
`stepCompoundExpr`, 5 in `stepValCont`, 1 in `stepOp1`, 1 in `stepOp2`, 2 in `stepVarLookup`)
and 7 `U64` `toBits` calls down to 3 (`u64ArithPool`), preserving the modular boundaries of all 5
step sub-gadgets so `StepOps`/`StepRules`/`StepSoundness` proofs stay decoupled.

### D73. Recursive `lurkMultiStepBody` (`rc > 1`) with `D56` stutter padding and `ptrRunCheckpoints` `zNext?` wiring (Decided, 2026-11-24; was I31, implements F4 / R4)

`Lurk/VM/StepCircuit.lean` chains `rc` sequential `scope s!"frame_{k}" (lurkStepBody proj)` calls
with zero extra in-circuit padding muxes (relying on `D56` `Tag.terminal`/`Tag.error` stuttering),
and wires per-cycle checkpoints `zNext?` from `ptrRunCheckpoints` into `RecursiveSNARK.{init,step}`.

### D74. `D12`-additive `*Fast` Nova folding gadget variants (Decided, 2026-11-24; was I32, implements F1 / C4 / AUD-17, AUD-35)

Optimized gadget implementations (`toBitsCanonicalFast`, `assertLimbsCanonicalFast`,
`limbsMulAddModFast`, `pointDoubleCanonGadget`, `scalarMulBitsFast`) sit alongside the baseline
gadgets and are wired into `cycleNovaNIFSVerify{,Checked}Compact` and `ivcStateHashCompact`,
keeping baseline gadgets and existing count tests intact. Four variants satisfy the exact baseline
`D12` specs, while `scalarMulBitsFast` implements `scalarMulBitsOnCurveSpec b` (requiring
`onCurve b inp.point`, discharged at all Nova call sites by `assertOnCurve` / `RunningValid`).

### D75. Branchless 64-bit masked `Limbs4` reduction & non-exposed `PallasFp.inv`/`VestaFp.inv` (Decided, 2026-11-24; was I33, implements E6)

`Lurk/Field/Limbs4.lean` uses branchless `0 - borrow` 64-bit masks (`condSub`, `subMod`,
`negMod`) to eliminate intermediate heap allocations, and `Lurk/Field/Pasta.lean` places the
4-bit sliding-window addition-chain `inv` in a non-exposed `public section` with `inv_zero`/
`inv_of_ne_zero` equational lemmas so downstream proof kernels never zeta-reduce the 27-step DAG.

### D76. Flat 12-`UInt64` `Jacobian` + parallel-chunked `ByteArray` / `FlatXYZZ` MSM buckets (Decided, 2026-11-24; was I34, implements E6, verified in E7)

`Lurk/Curve/Pasta.lean` uses a scalar-only 12-`UInt64` `Jacobian` struct, and `Lurk/Curve/MSM.lean`
packs bases/scalars in parallel into flat `ByteArray`s (read via `USize` `ByteArray.uget` with
zero atomic RC traffic), mutates 16-`UInt64` `FlatXYZZ` buckets in-place via `Array.modify`, and
uses L2-resident windows (`c = 12` for `2048 ≤ n < 32768`, `c = 13` with 3 sub-window splits at
`n ≥ 32768`).

### D77. 4-hop variable lookup in `CEK.step?` / `ptrStep` / `stepVarLookup` with `VarLookupStoreReady` (Decided, 2026-11-24; was I35, implements F5a)

Rules 3/4 resolve `idx ∈ {0..3}` in one step (advancing 4 `envCons` cells per step for `idx ≥ 4`)
with zero-`toBits` index dispatch, preserving `D55`–`D58` and the `BigStep` relation while
extending `VarLookupStoreReady` to cover the first 4 `envCons` cells (`668 → 535` steps, `-19.9%`).

### D78. `ExactHonestStep` honest-trace completeness contract for Lurk-in-Nova (Decided, 2026-11-24; was I36, implements AUD-31)

Because `lurkStepCircuit` / `lurkMultiStepCircuit rc` read Poseidon hash preimages from advice and
Poseidon is many-to-one (making global collision-freedom refutable per `AUD-27`), Lurk-in-Nova
completeness uses `ExactHonestStep step adv z zNext` (the honest witness for concrete `(adv, z)`
satisfies the step constraints and outputs `zNext`, discharged from a real CEK transition, ready
`Store` advice, and no finite-query `eq` collision) rather than `StepDeterministic`. As of `RG-147`
(`C8`), `ExactHonestStep` and the shared `RecursiveSNARK.{init,step,proveSteps}_complete_exact`
core live in `proofs/LurkProofs/Nova/{StepContract,Augmented,IVC}.lean`, with both
`StepDeterministic` and Lurk-in-Nova completeness derived as short corollaries and
`PedersenHomomorphic` discharged via `proofs/LurkProofs/Nova/PedersenBridge.lean`.

### D79. Zero-knowledge Relaxed-R1CS Spartan + batched blinded Schnorr ZK-IPA for Nova `CompressedSNARK` (Decided, 2026-11-25; E8, extends D49, D50, D62, D68)

`CompressedSNARK` ([compressed-snark-design.md](compressed-snark-design.md)) compresses a
Pallas/Vesta `RecursiveSNARK` into a witness-free, zero-knowledge proof via four stages:

1. **Final Secondary fold**: folds `(l_u2, l_w2)` into `(rU2, rW2)` using existing Poseidon
   `Vesta.NIFS.{proveChecked, verify}` (`nifsU2`), reducing Secondary to one relaxed obligation.
2. **Zero-knowledge random-instance folding (`RelaxedNIFS`) + per-cycle IVC blinding**: samples a
   fresh random satisfying Relaxed R1CS pair `(U_rand, W_rand)` on each curve (`E_rand := Az_rand ∘
   Bz_rand - u_rand · Cz_rand` with independent Pedersen blindings `rW_rand, rE_rand, rT_rand`) and
   folds `(U, W)` with `(U_rand, W_rand)` under a non-zero challenge `ρ ∈ Fˣ` before Spartan,
   one-time-padding `(W*, u*, X*, rW*, rE*)`. In `IO` / CLI compressed proving, every IVC cycle
   additionally receives a fresh random `BlindingSchedule` (`IO.getRandomBytes`), closing `AUD-18`
   and `AUD-33` end-to-end so Lurk's `hide` / `commit` are genuinely hiding against proof holders.
3. **MSB-first split-`Z` Spartan sumchecks**: lays out `Z*_pad = W*_pad ++ UX*_pad` (`2 · N_W`) with
   zero compiler or circuit changes (`spartanCol` remapping), runs compressed degree-3 outer sumcheck
   and degree-2 inner sumcheck, and runs one degree-2 evaluation-batching sumcheck reducing
   `commW*` (at `r'_y`) and `commE*` (at `r_x`) to a single shared evaluation point `r_u`.
4. **Blinded Schnorr ZK-IPA with single-MSM verification**: opens `commW* + [α] · commE*` at `r_u`
   in **one** blinded IPA per curve (carrying round blindings on `H` and closing with a 2-scalar
   Schnorr opening `(R_schnorr, z1, z2)` for standalone HVZK), verified in one `msmPrepacked` call
   via Montgomery batch-inverted `u_j` challenges and expanded folded scalars.

Reason: random-instance folding masks the witness before Spartan exposes multilinear evaluations and
sumcheck coefficients; batching `commW*` and `commE*` via a shared-point sumcheck halves IPA curve
and MSM work (both prover and verifier) and saves ~2.2 KB over 2 separate IPAs per curve; single-MSM
verification keeps compressed verification at ~25–30 ms independent of step count.

Alternatives rejected:
- Running Spartan directly without random-instance folding (leaks linear/quadratic equations on `W`
  through sumcheck polynomials and `(v_A, v_B, v_C)`).
- Running two unbatched IPAs per curve (`4` total IPAs: 2× slower curve/MSM work and larger proofs).
- Reusing a single constant/zero `BlindingSchedule` across IVC cycles when producing compressed
  proofs (leaks `z_1` through `rU2.x[0]` per `AUD-18`).

### D80. Power-of-two `ipaKeySize` in `PublicParams.setup*` and `DomainTag` `U_ipa` derivation (Decided, 2026-11-25; E8, extends D44, D47, D63, D70, D71)

`R1CSShape` defines `paddedCons = nextPow2 (max numCons 2)`, `paddedVarsHalf = nextPow2 (max numAux
(max (1 + numPub) 2))`, and `ipaKeySize = max paddedCons paddedVarsHalf` (`≥ max minGenerators 2`).
`PublicParams.setupWithAdvice` / `setup` generate `shapePrimary.ipaKeySize` and
`shapeSecondary.ipaKeySize` Pedersen generators, while keeping `GeneratorParams`, `computePPDigest`,
`PublicParams.isValid`, and `CompiledPublicParams` (`gens.size ≥ minGenerators`) backwards-compatible
and adding `PublicParams.isValidForCompression` (`gens.size ≥ ipaKeySize`). The IPA inner-product
scaling generators `U_ipa` on Pallas and Vesta are derived deterministically via
`hashToCurveWithParams` under `DomainTag.ipaInnerProdPallasTag` (`customTag 8`) and
`DomainTag.ipaInnerProdVestaTag` (`customTag 9`), absorbed into the transcript alongside `pp.digest`,
and scaled per opening by a non-zero transcript challenge.

Reason: avoids breaking any existing `PublicParams`, `Digest`, or `proofs/LurkProofs/Nova/` APIs,
adds negligible setup cost (~5 ms for Lurk `rc = 1`, 0 ms per IVC step since `msmPrepacked` slices
to `scalars.size`), and derives nothing-up-my-sleeve `U_ipa` generators via our audited Poseidon
hash-to-curve infrastructure.

Alternatives rejected:
- Adding `uIpa` as a breaking structural field on `GeneratorParams` and changing `computePPDigest`'s
  wire format.
- Keeping `setupWithAdvice` at non-power-of-two `minGenerators` and requiring separate setup keys
  for `CompressedSNARK`.

### D81. Domain-separated SHA-256 `ByteTranscript` for off-circuit `RelaxedNIFS`, Spartan, and IPA (Decided, 2026-11-25; E8, extends D18, D37, D63, D70)

Off-circuit Fiat-Shamir challenges in `RelaxedNIFS`, Spartan, and IPA use `ByteTranscript`
(`Lurk/Nova/Transcript.lean`), a type-tagged, length-framed, forward-ratcheting transcript built on
our pure-Lean `Lurk.Nova.Sha256` (`Lurk/Nova/Digest.lean`, zero external dependencies per `D4`) with
counter-mode rejection sampling producing unbiased challenges in `F` and `Fˣ`. The initial Secondary
fold `rU2 + l_u2 → rU2'` continues to use existing Poseidon `Vesta.NIFS` so `LurkProofs.Nova.NIFS`
applies directly without duplication.

Reason: `CompressedSNARK` is never verified inside an R1CS circuit, so SHA-256 is ~60× faster than
Poseidon across ~130 sumcheck/IPA rounds (<0.2 ms vs. ~9 ms) and absorbs mixed `(PallasFp, VestaFp)`
coordinates and scalars natively as canonical 32-byte LE `Limbs4` without cross-field limb splitting.

Alternatives rejected:
- Using SAFE Poseidon for off-circuit Spartan/IPA (~9 ms overhead plus cross-field limb splitting on
  every IPA curve point).
- Modulo-reducing 256-bit hashes without rejection sampling (introduces slight challenge bias on
  255-bit Pasta primes).

### D82. Formal verification scope for `E8`: algebraic MLE / Sumcheck / `RelaxedNIFS` / IPA / Spartan proofs and Lurk claim composition; defer probabilistic rewinding to `E9` (Decided, 2026-11-25; E8, extends D52, D60)

In `E8`, `proofs/LurkProofs/` formally verifies (with zero `sorry` and standard Lean axioms only):
1. `MLE` / `EqPoly` hypercube Lagrange basis laws, split-`Z` evaluation, and sparse matrix-vector
   multilinear sum identities (`Nova/MLE.lean`).
2. Degree-2 and degree-3 `Sumcheck` completeness and the deterministic round-consistency soundness
   lemma (`Nova/Sumcheck.lean`).
3. `sampleRandomSatisfyingRelaxed` + `RelaxedNIFS` completeness, 3-challenge Vandermonde witness
   extraction, and the one-time-pad bijection proving `(W*, u*, X*, rW*, rE*)` uniformity when
   `ρ ≠ 0` (`Nova/RelaxedNIFS.lean`).
4. Algebraic completeness of blinded Schnorr ZK-IPA, Spartan, and `CompressedSNARK` (discharged from
   concrete `GeneratorParams` via `PedersenBridge`), exact `CompressedSNARK.verify{,Checked}` iff
   specs, and end-to-end `CompressedSNARK.verify_sound` +
   `lurk{MultiStep,Step}_verifyCompressed{,Error}Claim{,Checked}_{sound,complete}` bridged to
   `BigStep` (`Nova/{IPA,CompressedSNARK}.lean`, `VM/CompressedComposition.lean`).

Probabilistic Schwartz-Zippel error bounds, Fiat-Shamir random-oracle rewinding, and $2^{\log N}$
IPA transcript-tree extraction remain deferred to `E9` (`D60`).

Reason: matches the clean deterministic/probabilistic split established in `D60` and `Nova/IVC.lean`,
giving complete machine-checked algebraic correctness, witness-masking bijection, and end-to-end
Lurk claim composition without pulling measure/probability theory into `E8`.

### D83. 33-byte point-compressed `CompressedSNARK` serialization, `LurkCompressedProof`, CLI `--compress`, and `lurk-beta` benchmark parity (Decided, 2026-11-25; E8, extends D46, D66, D68)

`CompressedSNARK` provides non-malleable canonical binary serialization (`toBytes`/`ofBytes`, magic
`"LRK2CS01"`) encoding Pasta affine points in 33 bytes (`flag` byte distinguishing even `y`, odd
`y ≠ 0`, and canonical infinity `0x80` + 32B LE `x`, decompressed via verified `sqrtCanonical` per
`D46`) and scalars in 32B canonical LE (~10.3 KB total at `rc = 1`). `Lurk/VM/StepCircuit.lean`
exposes witness-free `LurkCompressedProof`, `proveCompressed*`, and claim-bound
`verifyCompressed{,Error}Claim{,Checked}` (`D68`); `Lurk/CLI.lean` adds `--compress` on
`prove`/`eval`/root commands and `!(prove-compressed <expr>)` in the REPL; and `lake exe bench` +
`bench/lurk_beta_compare.rs` benchmark compress time, compressed verify time, and byte size against
`lurk-beta`.

Reason: 33-byte point compression halves curve-point wire size at ~0.5 ms total decompression cost
using `sqrtCanonical`, strict canonical flag/range checks prevent proof malleability, and parallel
CLI/benchmark integration directly measures end-to-end compression parity with `lurk-beta`.

### D84. Domain-separated `curve_branch` transcript fork for concurrent Primary/Secondary `CompressedSNARK` (Decided, 2026-11-26; was I37, implements E8c)

`CompressedSNARK` (`Lurk/Nova/CompressedSNARK.lean`) initializes a single shared SHA-256
`ByteTranscript` (`"lurk2/nova/compressed_snark/v1"`, `D81`) binding the full cross-curve IVC
boundary (`pp.digest`, `VestaFp.ofNat numSteps`, `z0`, `zi`, `rU1`, `rU2`, `l_u2`, `nifsU2.commT`,
`ri1`, and `ri2`), and then forks two domain-separated sub-transcripts via
`trBase.absorbU64 "curve_branch" 0` (Primary, `Pallas`) and `trBase.absorbU64 "curve_branch" 1`
(Secondary, `Vesta`) before running `RelaxedNIFS` + `RelaxedR1CSSNARK` (`Spartan` + `IPA`).

Reason: Primary (`Pallas`) and Secondary (`Vesta`) proving and verification have no data dependency
once `rU2'` is folded by `Vesta.NIFS` and the full IVC boundary is bound into `trBase`. Forking
`trBase` with an explicit `"curve_branch"` tag lets both `prove` and `verify` execute the two curve
halves concurrently via `Task.spawn` while binding every Primary and Secondary Fiat-Shamir challenge
to the complete cycle statement and preventing cross-proof splicing — verified sound in
[audit-2026-11-26.md](audit-2026-11-26.md) and strictly stronger than `microsoft/Nova`'s unlinked
Primary/Secondary transcripts.

Alternatives rejected:
- Running two independent per-curve transcripts seeded only with `pp.digest` (as in `microsoft/Nova`,
  which leaves `zi`, `ri1`, `ri2`, and cross-curve boundary instances outside Spartan's transcript).
- Threading one sequential transcript through Primary and then Secondary (serializes Primary and
  Secondary proving and verification, giving up 2-way `Task.spawn` concurrency).

### D85. Single-pass 4-mode `Std.WP.WPMonad (Circuit F H)`, `SymM` `vcgen` / `register_sym_simp`, and `LawfulShape` for circuit verification (Decided, 2026-11-26; G1–G2, extends D11, D22, D24–D27)

Circuit gadgets and VM subcircuits in `proofs/LurkProofs/` will be verified in a single offset-free
pass by equipping `Circuit F H` with a 4-mode weakest-precondition `Std.WP.WPMonad` instance over
`CMode F H := sound env | complete h env | causal (noPub : Bool)` paired with Lean `v4.36.0`'s
`SymM`-backed `vcgen` (`set_option experimental.vcgen true`), a `register_sym_simp` hash-consed
DAG simplifier (`lurk_sym_simp`) + `Sym.liftLets`, and a proof-side `LawfulShape` / `LawfulPubShape`
class unifying `Shape` and `AllWires` laws (`all_mono`, generic `assertShapeEq`,
`condAssertShapeEq`, `selectShape`). A single `vcgen` pass via `cwp_to_relocVerified` establishes
`Sound`, `Complete` (feeding earlier `Sound` postconditions into downstream `Complete`
preconditions without re-running `child.sound`), `GadgetCausal` (`noPub = false`), and
relocation-ready `OpsNoPub ∧ OpsAuxOnlyCausal` (`noPub = true`), retiring the separate
`proofs/LurkProofs/Causality/*` directory tree and `NovaComposition.lean`'s `RelocMode`
([proof-modernization-design.md](proof-modernization-design.md) §3, §5.1).

Reason: walking every circuit `do`-block 3 to 7 separate times across `Gadgets/*`, `Causality/*`,
`StepSoundness`, and `NovaComposition` accounts for tens of thousands of lines of brittle manual
wire-offset arithmetic (`n + 1 + ...`) and causes quadratic $O(N^2)$ `MetaM` continuation
unification (`maxHeartbeats 4800000` in `StepSoundness.lean`). Running `vcgen` and `Sym.Simp` inside
`SymM` processes 50-bind `do`-blocks and shared `let`-DAGs in $O(N)$ / $O(\text{DAG size})$ while
making proofs resilient to inserting `materialize`, `guard`, or helper wires.

Alternatives rejected:
- Extending the existing `MetaM` `circuit_step` / `circuit_causal` tactics (`0` calls across
  `proofs/`, fails on inline `let`s, `if`, `guard`, and tail calls, and still separates `Sound`,
  `Complete`, `Causal`, and `RelocMode` into multiple passes).
- Using `Std.Do.WPMonad` (`mvcgen`) without `Std.WP` (`Std.WP`'s `vcgen` executes directly in
  `SymM`/`GrindM` with hash-consed `ExprPtr` sharing and supports deep embeddings as well as monads).

### D86. Project-wide `@[grind]` (`@[grind hom]`, `@[grind hom_pred]`) and kernel-only `bv_normalize` automation, `FieldModel.charP` instance, and diamond-free `[PrimeField F]` parameter on `TranscriptField` (Decided, 2026-11-26; G1, extends D41, D81)

Proof automation across `proofs/LurkProofs/` will standardize on Lean `v4.36.0`'s `grind` SMT
framework and kernel-only `bv_normalize`:

1. Change `class TranscriptField (F : Type) extends PrimeField F` (`Lurk/Nova/Transcript.lean`) to
   `class TranscriptField (F : Type) [PrimeField F]` so `TranscriptField` and `FieldModel` share one
   definitional `[PrimeField F]` parameter instead of forming a diamond on abstract `F`.
2. Import `Mathlib.Algebra.CharP.Basic` in `proofs/LurkProofs/Field.lean`, register `FieldModel.charP`
   as a `CharP F (FieldModel.modulus F)` instance (activating `Lean.Grind.IsCharP` alongside
   `Grind.Field`), and weaken `Lin.auxBelow_compact` in `Compiler.lean` from `[FieldModel F]` to
   `[PrimeField F]` while tagging `Lin.eval_compact` with `@[lurk_circuit, grind =]`.
3. Provide declarative `@[grind]` APIs (`@[grind hom]`, `@[grind hom_pred]`, `@[grind =]`,
   `@[grind →]`, `@[grind ext]`, `@[grind inj]`) for `Lin.eval` → `F`, `FieldModel.toNat` → bounded
   `Nat` (`toNat_lt`), `toWeierstrassPoint` → Mathlib `AddCommGroup`, `QuerySub` /
   `HasLane1Collision`, `Tag` / `mkPair` collision inversion, `IsBool` / one-hot selectors,
   `OracleExtends`, SAFE `Transcript` `IOPattern` stepping, and `Nova/ArrayLemmas`.
4. For 64-bit limb and bitvector goals, use `bv_normalize` and `Init.Grind.Homo.UInt64`
   (`@[grind hom]`), strictly prohibiting `bv_decide`.

Reason: `bv_decide` relies on `Lean.ofReduceBool` (trusting the compiler evaluator and violating
`D41`'s requirement that `#print axioms` contain only `[propext, Classical.choice, Quot.sound]`),
whereas `bv_normalize` and `grind` construct pure kernel proof terms that remain robust to local
implementation details so long as the `@[grind]` boundary lemmas hold. Fixing the `TranscriptField`
diamond and `CharP` instance removes pervasive `_aux` / `subst hpf` boilerplate and unlocks
1-line Gröbner-basis + `cutsat` proofs across R1CS, curve, limb, and collision goals.

Alternatives rejected:
- Adopting `bv_decide` or `native_decide` for bit-manipulation lemmas (introduces
  `Lean.ofReduceBool` / `Lean.trustCompiler` into `#print axioms`, violating `D41`).
- Keeping `TranscriptField extends PrimeField` and working around non-defeq `PrimeField` instances
  with `_aux` duplicate theorems.

### D87. Proof-only `FlatCurveModel` and `(wLen, eLen)`-parameterized `LawfulCommitmentCurve` abstractions with concrete runtime layouts preserved (Decided, 2026-11-26; G2, extends D4, D40, D75, D76, D82)

To eliminate ~10,000 lines of Pallas/Vesta mirror proofs and padded/unpadded (`RG-158`) protocol
cloning **without risking any runtime slowdown**, all hot runtime structures and loops in `Lurk/`
(`PallasFp`, `VestaFp`, `Limbs4`, 12-`UInt64` `Jacobian`, 16-`UInt64` `FlatXYZZ`, `ByteArray`
bucket windows, and register-unboxed `evalRow{Vesta,Pallas}Loop`) remain concrete and unchanged.
Unification typeclasses live exclusively in `proofs/LurkProofs/`:

1. `FlatCurveModel` (and shared 4-limb Montgomery/`sqrt` models) in `proofs/LurkProofs/` proves
   field, `sqrt`, Jacobian/affine, `FlatXYZZ`, Pippenger MSM (unifying `accumChunk` and
   `accumPrepackedChunk`), and Pedersen theorems once, specializing to Pallas and Vesta as thin
   wrappers.
2. `LawfulCommitmentCurve` in `proofs/LurkProofs/Nova/` consolidates `IPACurveOps`,
   `RelaxedNIFSOps`, `SpartanOps`, `IPACoreModel`, `CoreBridge`, and `PedersenHomomorphic`, and
   parameterizes Relaxed R1CS satisfaction by commitment opening lengths `(wLen, eLen : Nat)` so
   unpadded IVC `(numAux, numCons)` and padded `CompressedSNARK` `(ipaKeySize, paddedCons)` share
   one proof development.

Any minor outer-layer runtime helper extraction (`Lurk/Util/Parallel.lean` for `Task.spawn` chunk
loops, and `initTranscript` helpers in `Lurk/Nova/{IPA,RelaxedNIFS,Spartan}.lean`) must be `@[inline]
@[specialize]` and verified neutral on `lake exe bench`.

Reason: introducing polymorphic field or curve typeclasses into hot runtime loops risks boxing flat
`UInt64` structs or defeating Lean specialization, whereas placing `FlatCurveModel` and
`LawfulCommitmentCurve` in `proofs/` guarantees zero runtime overhead by the `D4` package boundary
and `Prop` erasure while cutting ~10,000 lines of duplicated proofs.

Alternatives rejected:
- Replacing concrete `Pallas.Jacobian` / `Vesta.Jacobian` or `PallasFp` / `VestaFp` in `Lurk/` with
  a polymorphic runtime curve/field structure (risks heap allocation and dictionary dispatch in MSM
  and SpMV inner loops).
- Keeping separate Pallas/Vesta and padded/unpadded copies of `Curve/*` and `Nova/*` proofs (doubles
  every protocol audit fix, as seen in `RG-156`–`RG-158`).

### D88. `vcgen`/`mvcgen` verification of `Except`/`Id` code and `PointerStep.ptrStep`, `PoseidonPort` coprocessor specs, `BigStep` omni-WP, and `ClaimTarget` / `rc = 1` claim-matrix unification (Decided, 2026-11-26; G2–G3, extends D58, D60, D72, D73, D78, D82)

Imperative prover/verifier functions, pointer-VM execution, and Lurk-in-Nova composition in
`proofs/LurkProofs/` will be restructured around four mechanisms
([proof-modernization-design.md](proof-modernization-design.md) §5, §7):

1. Verify `Except String` provers/verifiers (`RecursiveSNARK`, `CompressedSNARK`, `IPA`, `Spartan`,
   `RelaxedNIFS`) with `Std.WP` `vcgen` (`eposts := ⊥` for completeness, `eposts := ⊤` + named
   `Prop` spec `structure`s instead of positional `∧`-tuples for soundness) and `Id.run do` loops
   with `mvcgen` / range invariants + shared `Util/Parallel.lean`.
2. Formally verify `Lurk/VM/PointerStep.lean` (`ptrStep`, `prepareTrace`, `ptrRunCheckpoints`) once
   via `vcgen` on `Except`/`Option`, discharging `ExactHonestStep` (`D78`) directly on the
   executable trace builder and removing duplicated CEK transition and `evalPtrOp1` case-splits.
3. Parameterize VM subcircuit specs (`stepOp1`, `stepOp2`, `stepValCont`, `stepVarLookup`,
   `stepCompoundExpr`) over a semantic `PoseidonPort` request/response capability (retiring
   syntactic `Op.enforce` gate-scraping in `StepOps.lean` and isolating future `R4` global Poseidon
   pooling to the pool multiplexer), and equip `Lang/BigStep.lean` with a bespoke `Std.WP.WP`
   omni-semantics so each AST/continuation form has a local `@[spec]` triple (`F5` readiness).
4. Unify the 32 Lurk IVC / `CompressedSNARK` claim theorems in
   `VM/{NovaComposition,CompressedComposition}.lean` via `lurkStepCircuit` ↔ `lurkMultiStepCircuit 1`,
   `ClaimTarget := Option Lang.Val`, a single `cek_steps_terminal_has_val`, and `ValidNovaGenerators pp`.

Reason: closes the remaining unverified `PointerStep` trace-builder gap (`D78`), eliminates 15-deep
`by_cases` pyramids and 32-way theorem repetition, and makes future circuit/VM optimizations (`R4`
global Poseidon pooling, `F5` continuation fusion, or header/transcript additions) local edits
instead of multi-thousand-line proof rewrites.

Alternatives rejected:
- Continuing to bypass `PointerStep.lean` in `proofs/` and duplicating 25-branch CEK case-splits
  across `StepOps`, `StepRules`, `StepSoundness`, and `BigStep`.
- Syntactically scraping compiled `Array (Op VestaFp Store)` for `.enter "poseidonPermCompact"`
  gates (`StepOps.lean`), which couples soundness proofs directly to physical gate layout.
