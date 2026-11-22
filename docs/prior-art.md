# Prior art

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
- `lean4-scalar-arrays`, github.com/fgdorais/lean4-scalar-arrays (evaluated 2026-11-22; see D40).
  Zero-dependency unboxed scalar arrays (`UInt64Array`, etc.) over `lean_sarray_object`. Larger and
  heavier than a 4-`UInt64` struct for single field elements, but a candidate for bulk witness/MSM
  buffers in E2–E4.
- `PrimeCert`, github.com/b-mehta/PrimeCert (surveyed 2026-11-22; see D41). Kernel-checked
  Pocklington and cube-root Pocklington primality certificates in Lean 4 over Mathlib (no
  `native_decide`). Good reference if we later need certificates for additional large primes.
