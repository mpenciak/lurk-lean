# Design notes

The running record of design decisions, goals and discussion points for (mini) Lurk 2.0.
[`PROJECT.md`](../PROJECT.md) states what we are building; this directory records how we have
decided to build it and why. [`AGENTS.md`](../AGENTS.md) explains how to keep these notes up to
date.

Every entry carries a status:

- **Decided**: agreed with Matej. Do not reopen without a new reason.
- **Proposed**: a recommendation that has not been confirmed. Do not build on it as if it were settled.
- **Implemented, not reviewed**: a choice made while writing code that Matej has not yet seen. It is in
  the code, but it is still a proposal.
- **Open**: a question nobody has answered yet.

## Where things stand

The circuit DSL, proof automation, end-to-end compiler/witness verification, and a full verified
gadget library are implemented and passing `lake build --wfail`, `lake test` (724/724 checks), and
`cd proofs && lake build --wfail` (zero `sorry`, standard Lean axioms only, Lean `module` system
enabled across both packages):

- **Circuit DSL (`Lurk/Circuit/`)**: builder monad, `Lin` combinators and zero-constraint
  `Lin.compact`, `materialize`, collection combinators, `Shape` library, `Spec` / `AssertSpec`,
  O(n log n) `List.mergeSort` R1CS compiler, checker, and per-scope `BlowupWarning` reports (B2,
  B3, B8, C3; [gadget-guide.md](gadget-guide.md)).
- **Gadget library (`Lurk/Gadgets/`)**: `Basic`, `Bool` (boolean ops, `assertNotZero`, `condSwap`,
  `safeDiv`, `divChecked`), `Bits` (`fromBits`, `toBits`, `lessThanConst`, `toBitsStrict`,
  `lessThan`), `Mux` (`mux2`, `mux2Const`, `assertOneHot*`, `caseSelect*`), `Cons` (tagged pointers,
  `assertTag`, `isPtrEqual`, `consWith`/`unconsCheckedWith`), `Poseidon` (materialized and
  zero-extra-constraint `Lin.compact` 240c/288c permutations, hashes, sponge), `Merkle` (generic +
  Poseidon), `Transcript` (duplex Poseidon Fiat-Shamir), `Curve` (in-circuit Pasta curves),
  `NonNative` (multi-limb modular arithmetic), and `NovaFold` (both single-field NIFS at 10,383c and
  cycle-aware non-native NIFS at 21,450c / checked 22,652c on full Pasta parameters).
- **Verification & automation (`proofs/LurkProofs/`)**: `FieldModel` with prime-field `toNat` laws
  and concrete runtime `FieldModel (Fp p)` (odd prime `p`), `Tactics` (`@[lurk_circuit]`,
  `circuit_sound!`/`complete!`/`implements!`/`use`/`step`/`split`/`causal`, `Loops`, `Causality`),
  verified witness generation (`Witness.lean`, B4) and R1CS compiler (`Compiler.lean`, B5),
  end-to-end runtime `Fp p` `R1CS.isSat` theorems (`Causality.lean`), and full `Sound`/`Complete`/
  `Implements` proofs for every gadget above.
- **Not yet built**: fast four-limb Pasta field (D1–D3), native Pasta curve arithmetic / parallel
  Pippenger MSM / full Nova prover (E2–E4), audited Grain-LFSR Poseidon round constants (E1), and
  the Lurk language/VM step circuit (E5).

Code layout:

- The repository root is the runtime Lake package `lurk`, with no dependencies (D4).
  `Lurk/Field` is the field interface and the slow reference field. `Lurk/Circuit` is the DSL.
  `Lurk/Gadgets` is the gadget library. `Tests/` is the modular test library with `Tests/Main.lean`
  as the test executable.
- `proofs/` is a second Lake package, `lurkProofs`, that depends on the runtime and on Mathlib.

## Files in this directory

| File | Contents |
| --- | --- |
| [requirements.md](requirements.md) | Decided requirements (`R` entries). |
| [decisions.md](decisions.md) | Confirmed design decisions (`D` entries). |
| [open-questions.md](open-questions.md) | Proposals (`P`), unreviewed implementation choices (`I`), open questions (`Q`), and answered questions. |
| [poc-results.md](poc-results.md) | Circuit DSL proof-of-concept results, lessons learned, and remaining gaps. |
| [prior-art.md](prior-art.md) | Surveyed external projects. |
| [review-guide.md](review-guide.md) | Per-commit human review guides (`RG` entries). |
| [gadget-guide.md](gadget-guide.md) | Practical developer guide to writing and verifying gadgets. |
| [audit-2026-11-22.md](audit-2026-11-22.md) | Audit of the circuit definitions and specifications: `D16`–`D21` confirmed (`AUD-1`–`AUD-16` in progress, `AUD-17` deferred). |
| [log.md](log.md) | Chronological log of sessions that changed the design. |
| [TODO.md](TODO.md) | Planned work and items under consideration. |
