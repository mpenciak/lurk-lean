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
