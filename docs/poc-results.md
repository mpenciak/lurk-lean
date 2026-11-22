# Proof of concept: results

Scope as agreed (was P7): the DSL only, on a slow reference field, with one verified gadget.
Finished 2026-11-19.

## What exists and works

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

## What we learned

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

## Gaps between what is proved and what runs

1. **Honest assignments are not yet linked to the witness program (closed 2026-11-22;
   full library coverage closed in AUD-8, `RG-56`–`RG-62`).**
   `proofs/LurkProofs/Witness.lean` formalizes causal ordering (`Env.AgreeBelow`, `Lin.auxBelow`,
   `GenCausal`, `OpsCausal`, `GadgetCausal`, and `Verified`/`AssertSpec.Verified` bundling
   `Implements ∧ GadgetCausal`; I14) and proves `Compiled.witgen_honest_of_extract`
   (linked to `compileOps` in `proofs/LurkProofs/Compiler.lean`). Every verified gadget across
   `proofs/LurkProofs/Causality/*` (`Basic`, `Bool`, `Bits`, `Mux`, `Cons`, `Curve`, `Transcript`,
   `Poseidon`, `Merkle`, `NonNative`, `NovaFold`) now has both `GadgetCausal` and `Verified`
   proofs, including end-to-end `Fp p` `R1CS.isSat` soundness and completeness theorems for both
   `novaNIFSVerifyCheckedCompact` and `cycleNovaNIFSVerifyCheckedCompact`.
2. **The compiler is not verified (closed 2026-11-22).** `proofs/LurkProofs/Compiler.lean` proves
   `Lin.eval_compact`, `Row.eval_toRow`, `compileOps_witgen_honest`,
   `compileOps_isSat_iff_constraintsHold`, and end-to-end `Circuit`/`AssertSpec.compile_{sound,complete}_isSat`.
3. **No concrete field has a `FieldModel` instance (partially closed 2026-11-22).**
   `proofs/LurkProofs/ReferenceField.lean` provides `FieldModel (Fp p)` for every odd prime `p`
   (`[Fact (Nat.Prime p)] [Fact (2 < p)]`) definitionally matching runtime `PrimeField (Fp p)`
   (note: `Fp.inv (0 : Fp 2) = 1 ≠ 0` excludes `p = 2`). Applying theorems directly to
   `Pasta.PallasScalar`/`VestaScalar` or the future fast field still needs primality proofs for
   `Pasta.p`/`Pasta.q` (directly or via CompPoly, Q4).
4. **Only `isZero` and the equality test are verified (closed 2026-11-22).** `assertEq`,
   `assertBool`, `mul`, `square`, `select`, `uncons`/`car`, `toBits`, and full-width `toBitsStrict`
   (with `< modulus` range check) are now all verified in `proofs/LurkProofs/Gadgets/`.
