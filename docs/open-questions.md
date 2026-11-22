# Open questions, proposals, and unreviewed choices

Unsettled items live here: **Proposed** recommendations (`P`), **Implemented, not reviewed** choices
made while writing code (`I`), and **Open** questions (`Q`). When a proposal or implementation
choice is confirmed, move it to [decisions.md](decisions.md) with a new `D` number (noting any old
`P` or `I` number).

## Proposals

None currently awaiting confirmation. Earlier proposals P1 to P8 were confirmed or completed (see
[decisions.md](decisions.md) and [poc-results.md](poc-results.md)).

## Choices made while implementing

All of these are **Implemented, not reviewed**. They were made while writing the proof of concept
and Matej has not yet seen them.

- **I1. The builder is a well-formed `Array` accumulator (`Circuit`, updated 2026-11-22 for
  AUD-14).** `Circuit F H α` is a structure carrying
  `run : Nat → Array (Op F H) → α × Array (Op F H) × Nat` together with a proved well-formedness
  invariant (`wf`) ensuring the accumulator is strictly append-only, the result and emitted
  operations depend only on the starting index `n`, and the returned counter equals
  `n + allocCount`. Threading the `Array` accumulator and counter through `bind` and `scope`
  eliminates the quadratic `allocCount` + `List.append` cost of left-nested loops (`O(N)` build
  time) while keeping the pure `output`/`ops`/`size` interface (`run n #[]`) so no counter can
  disagree with the operations. `Circuit`, `output`, `ops`, `pure`, `bind`, `Monad`, `mapVec`,
  and the primitive ops (`alloc`, `allocN`, `enforce`, `fail`, `scope`) sit in non-exposed `public
  section`s so importing modules rewrite through the `public theorem` equational API instead of
  unfolding `run` or `Array.push` in `whnf`. *(Replaces the earlier `Nat → α × List (Op F H)`
  representation.)*
- **I2. Scopes are `enter` and `exit` markers in a flat list**, not a nested tree. The semantics
  ignore the markers, so every definition and lemma is plain recursion on a list. The compiler
  rebuilds the tree for the report.
- **I3. Two allocation operations**: one variable, or `n` variables computed together. The second
  lets a hint do one lookup and return several values.
- **I4. An assignment (`Env`) is a pair of functions from indices to values.** At run time the
  functions read from arrays. Statements quantify over all such functions, which keeps array bounds
  out of proofs.
- **I5. The runtime field class is `PrimeField` (revised 2026-11-22 by D16)**: zero, one, the four
  operations, negation, casts from `Nat`, a canonical `toNat`, `modulus : Nat`, and decidable
  equality. It still carries no laws (proof laws live on `FieldModel`, I6/I11).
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
- **I10. The code does not use Lean's module system (superseded 2026-11-22).** Both `lurk` and
  `lurkProofs` (all 48 `.lean` files) now use Lean's `module` system (`module`, `public import`,
  `@[expose] public section`, and `public meta section` for tactics/simp attrs), eliminating all
  Mathlib import warnings and enabling `build-args: "--wfail"` on `proofs/` in CI (TODO B3).
- **I11. `modulus` and `toNat` laws live directly on `FieldModel` (2026-11-22; revised 2026-11-22 by
  D16).** Rather than introducing a separate prime-field subclass on top of `FieldModel` (I6),
  `FieldModel` directly requires `modulus : ℕ`, `toNat_lt`, `cast_toNat`, and `toNat_natCast`, from
  which `CharP F modulus` and `Nat.Prime modulus` are derived (with a `ZMod p` reference instance).
  Per D16, `FieldModel.modulus` now feeds `PrimeField.modulus` definitionally so runtime parameter
  guards and proof-side hypotheses share the exact same modulus without an extra typeclass layer.
- **I12. Spec-first dot notation and `AssertSpec` for assertion gadgets (2026-11-22).** To avoid
  `Shape` unification failures on curried multi-argument gadgets (TODO C3), `Spec` provides
  spec-first dot-notation `abbrev`s (`Spec.Sound`, `Spec.Complete`, `Spec.Implements`) that fix
  `In`/`Out` before elaborating `main`, plus `Spec.ofFun` and standard `Shape` combinators
  (`Const`/`UnitShape`, `Pair`/`Triple`/`Quad`, `VecOf`/`Vec`, `ListOf`/`ArrayOf`). For
  `Unit`-returning assertion gadgets (`assertEq`, `assertBool`, `assertOnCurve`), a dedicated
  `AssertSpec` separates input preconditions (`pre`) from the enforced property (`prop`): `Sound`
  concludes `prop` from `pre` and `ConstraintsHold` alone (never vacuous, excluding `advice`), while
  `Complete` assumes `pre ∧ prop ∧ advice`.
- **I13. Dual-tool `Lin` blow-up mitigation and `Compiled.blowupWarnings` (2026-11-22).** To address
  linear-combination tree blow-up (D9, TODO B8) without sacrificing constraint count or sparse-row
  density, the DSL provides three complementary mechanisms: zero-constraint `Lin.compact`/
  `compactIfLarge` (flattening and merging terms via `List.mergeSort`), optional `materialize`/
  `materializeIfLarge` (1 constraint `x * 1 = v` to reduce `nnz`), and automatic per-scope
  `Compiled.blowupWarnings` (default `ratio := 4`, `minNodes := 64`, surfaced by `Compiled.report`).
- **I14. Compositional per-gadget causality (`GadgetCausal`) rather than a witness IR (2026-11-22).**
  To bridge executable `Compiled.witgen` to `Honest` (TODO B4, PoC gap 1) without restricting witness
  generators to an interpreted IR (rejected in D7) or adding array-bounds bookkeeping to `Env` (I4),
  causal ordering (`GenCausal`, `OpsCausal`, `GadgetCausal`) is proved compositionally per gadget
  over `Lin.auxBelow` and `AllWires`, with `Compiled.witgen_honest_of_extract` and
  `compileOps_witgen_honest` proving that causal circuits yield honest witness assignments.
- **I15. Raw public input indices (`pubInput i`) and separate `numPub` parameter (2026-11-22;
  AUD-16).** Public inputs are referenced by raw indices (`pubInput (i : Nat)` in
  `Lurk/Gadgets/Basic.lean`), and `numPub` is passed separately to `compile`. Nothing allocates
  public inputs or prevents different parts of a circuit from reusing the same index, and a
  top-level circuit specification has no standard way to state which wires are public. Address this
  (for example, via tracked public-input allocation or a structured public-input layout) before
  building the Lurk VM step circuit (TODO E5).
- **I16. `ppDigest` is a caller-supplied field element absorbed first (2026-11-22; AUD-3, D18).**
  `NovaNIFSInput` gains `ppDigest : α`, absorbed before everything else by the SAFE transcript
  (`DomainTag.novaNIFSIOPattern = [.absorb 16, .squeeze 1]`). The library neither computes it nor
  constrains it to be a hash of the R1CS shape or the public parameters: that is the surrounding
  circuit's job (it should be a public input, or a constant, fixed by the circuit being folded).
  Rejected: hashing the shape inside the verifier (the shape is not available as data to a circuit).
- **I17. The checked NIFS verifier asserts only the prover-supplied points (2026-11-22; AUD-6).**
  `novaNIFSVerifyCheckedWith` runs `assertOnCurve'` on `fresh.commW` and `commT` only. The running
  commitments are an invariant carried from the previous verified fold (the output of
  `novaNIFSVerifyWith` is on the curve whenever its four inputs are, `onCurve_novaNIFSVerifyWith`),
  so the specification takes `onCurve b` of them as `pre`, and the surrounding circuit owes it for
  the base case. `assertOnCurve'` is a parameter so the proof depends only on `assertOnCurveSpec`
  (D12). Rejected: asserting all four points (2 × 7 extra constraints per fold for a fact already
  guaranteed by induction).
- **I18. Cycle-aware NIFS verifier instance layout, transcript order, and caller-owned `u'` no-wrap invariant (2026-11-22; AUD-1, D17).**
  `CycleRelaxedR1CSInstance arity k` and `CycleR1CSInstance arity k` store `arity` public inputs
  as `Vector (Limbs k α) arity`, and `limbsVecFlat` absorbs them in index order (`x[0]`'s
  little-endian limbs first) into a SAFE transcript with pattern
  `DomainTag.novaCycleNIFSIOPattern (14 + 2 * arity * k)` and separator
  `DomainTag.novaCycleNIFSDomainSep` (`ppDigest` first, then `running`, `fresh`, `commT`).
  `cycleNovaNIFSVerifyCheckedWith` enforces `assertOnCurve'` on `fresh.commW` / `commT` and
  `assertLimbsCanonical w mLimbs` on every prover-supplied `fresh.x[j]`, while leaving
  `running.{commW, commE}` on-curve, `running.x` `limbsBounded w` (and `< m` for completeness),
  and the `u' = u₁ + r` no-wrap bound (`toNat running.u + 2 ^ challBits < min(modulus F, m)`) as
  caller-owned invariants / explicit specification hypotheses. Rejected: hard-coding `arity = 2`,
  adding an in-circuit range check on `u'`, or re-checking `running` on every fold.

## Open questions

- **Q4. Reference model for field proofs.** Whether proofs about our fast field go directly to
  `ZMod p` or through CompPoly's verified Pasta fields. Bears on gap 3 (see [poc-results.md](poc-results.md)).
- **Q5. Modelling hash collision resistance** in the top-level statement about Lurk reduction.
- **Q7. What to build next.** The candidate work and a suggested order are in [TODO.md](TODO.md). The
  order has not been agreed.

## Answered questions

Q1 became D9, Q2 became D6, Q6 became D5. Q3 (variable bookkeeping in proofs) is answered in part
under "What we learned" in [poc-results.md](poc-results.md) and survives as gap 1.
