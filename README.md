# (mini) Lurk.lean

A minimal re-implementation of the zero-knowledge Lisp [Lurk](https://github.com/lurk-lab/lurk-beta)
in Lean 4, targeting recursive SNARKs via Nova over the Pallas/Vesta cycle of curves.

## Status

The R1CS circuit DSL exists as a working proof of concept:

- **Runtime (`lurk`)**: dependency-free operational field interface (`PrimeField`), slow `Nat`
  reference Pasta fields for testing (`Fp`), expression-tree linear combinations (`Lin`), circuit
  builder monad (`Circuit`), R1CS compiler and witness generator (`compile` / `witgen`), constraint
  checker and per-scope size report (`check` / `report`), basic gadgets (`mul`, `square`, `assertEq`,
  `assertBool`, `isZero`, `isEqual`, `select`, `toBits`, `uncons`/`car` with `HasConsPreimage`), and
  30 tests.
- **Proofs (`lurkProofs`)**: `FieldModel` bridge over Mathlib's `Field`, `Sound` / `Complete` /
  `Implements` specification interface, verification of `isZero` and `isEqualWith`, and a
  gadget-refinement example.

The proving stack (fast Montgomery field arithmetic, Pallas/Vesta curve operations, parallel
Pippenger MSM, Poseidon, Nova folding, and the Lurk evaluator) has not been implemented yet.

## Repository layout

- `Lurk/` — Runtime Lean library (zero external dependencies):
  - `Lurk/Field/` — `PrimeField` class and slow `Fp` reference field.
  - `Lurk/Circuit/` — `Lin`, `Circuit` monad, semantics, gadget `Spec`, R1CS compiler, checker, and size report.
  - `Lurk/Gadgets/` — Basic arithmetic/comparison gadgets, bit decomposition, and tagged pointers.
- `Tests/Main.lean` — Executable test suite (`lake test`).
- `proofs/` — Separate `lurkProofs` Lake package depending on `lurk` and Mathlib.
- `PROJECT.md` — Project goals and fixed cryptographic constraints.
- `docs/` — Design notes, decisions, open questions, PoC results, prior art, and `TODO.md`.

## Building and testing

### Runtime package

From the repository root:

```bash
lake build
lake test
```

### Proofs package

From `proofs/` (fetch Mathlib's precompiled cache on the first build):

```bash
cd proofs
lake exe cache get
lake build
```

## Documentation

- [Project goals and constraints](PROJECT.md)
- [Design notes](docs/README.md) ([decisions](docs/decisions.md), [requirements](docs/requirements.md), [open questions](docs/open-questions.md), [PoC results](docs/poc-results.md), [review guide](docs/review-guide.md))
- [Planned work (`TODO`)](docs/TODO.md)
