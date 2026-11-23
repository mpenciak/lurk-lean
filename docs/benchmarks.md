# Benchmark baselines

Performance baselines comparing our native Lean implementations (`lake exe bench`) against
the Rust crates used by `lurk-beta` / `arecibo` on the same hardware. See also
[poc-results.md](poc-results.md) for the internal Lean-vs-CompPoly8-vs-`Nat` field comparison
(D5).

## Lean (`lurk`) vs. Rust (`pasta_curves` v0.5.2) — 2026-11-22

### Environment & methodology

- **Host**: AMD Ryzen 9 7950X (16 cores / 32 threads), Linux x86-64.
- **Lean**: `lake exe bench` (`Tests/FieldBench.lean`, `Tests/CurveBench.lean`), 4-limb `UInt64`
  CIOS Montgomery `PallasFp` (`Lurk/Field/Limbs4.lean`, `Lurk/Field/Pasta.lean`), Jacobian
  $a = 0$ `Pallas` (`Lurk/Curve/Pasta.lean`), `Task.spawn` signed-bucket Pippenger MSM
  (`Lurk/Curve/MSM.lean`).
- **Rust**: `pasta_curves` v0.5.2 (the exact crate used by `lurk-beta` / `arecibo` for Pallas
  and Vesta; `halo2curves` is only used by `lurk-beta` for BN256/Grumpkin), `rustc 1.91.0`,
  `--release` (`opt-level = 3`, `lto = "thin"`, `codegen-units = 1`), both default target and
  `-C target-cpu=native`.
- **Workload parity**: Identical dependent-chain microbenchmarks and iteration counts; identical
  signed-bucket Pippenger MSM algorithm and window widths (`c = 10, 13, 14`), parallelized with
  `rayon` in Rust vs. `Task.spawn` in Lean.

### 1. Field arithmetic (`PallasFp` vs. `pasta_curves::Fp`)

| Operation | Lean (`PallasFp`) | Rust (default `--release`) | Rust (`-C target-cpu=native`) | Lean / Rust (default) |
| :--- | ---: | ---: | ---: | ---: |
| `add` (1M) | 2.7 ns/op | 3.25 ns/op | 3.02 ns/op | 0.83× |
| `sub` (1M) | 1.9 ns/op | 2.61 ns/op | 2.42 ns/op | 0.73× |
| `mul` (1M) | 17.1 ns/op | 15.75 ns/op | 15.09 ns/op | 1.09× |
| `sqr` (1M) | 16.0 ns/op | 14.18 ns/op | 15.21 ns/op | 1.13× |
| `inv` (2k) | 6.65 µs/op | 4.82 µs/op | 4.77 µs/op | 1.38× |
| `sqrt` (2k) | 10.8 µs/op | 4.40 µs/op | 4.43 µs/op | 2.45× |

### 2. Elliptic curve primitives (`Pallas` vs. `pasta_curves::pallas`)

| Operation | Lean (`Pallas`) | Rust (default `--release`) | Rust (`-C target-cpu=native`) | Lean / Rust (default) |
| :--- | ---: | ---: | ---: | ---: |
| `double` (100k) | 168.1 ns/op | 127.3 ns/op | 128.1 ns/op | 1.32× |
| `addMixed` (100k) | 245.2 ns/op | 191.3 ns/op | 186.9 ns/op | 1.28× |
| `add` (100k) | 333.9 ns/op | 252.9 ns/op | 248.9 ns/op | 1.32× |
| `batchToAffine` (10×1,024) | 144.9 ns/pt | 110.8 ns/pt | 110.0 ns/pt | 1.31× |
| `scalarMul` (255-bit, 200) | 72.9 µs/op | 83.4 µs/op | 80.9 µs/op | 0.87×\* |

*\*`pasta_curves` scalar multiplication is constant-time (255 unconditional additions with
`conditional_select`), whereas Lean's `scalarMul` is variable-time (~127 additions on average).*

### 3. Signed-bucket Pippenger MSM (`Pallas`, identical algorithm & windows)

| Size (`n`, window `c`) | Lean Seq | Rust Seq | Seq Overhead | Lean Par (`Task.spawn`) | Rust Par (`rayon`) | Par Overhead |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `2^10` (1,024, `c=10`) | 15.64 ms | 9.86 ms | 1.59× | 2.46 ms (2,406 ns/pt) | 1.46 ms (1,428 ns/pt) | 1.68× |
| `2^14` (16,384, `c=13`) | 161.29 ms | 93.42 ms | 1.73× | 17.98 ms (1,097 ns/pt) | 8.54 ms (521 ns/pt) | 2.11× |
| `2^16` (65,536, `c=14`) | 561.90 ms | 302.98 ms | 1.85× | 69.00 ms (1,053 ns/pt) | 26.33 ms (402 ns/pt) | 2.62× |

### Root-cause breakdown

1. **Core field ops (`add`/`sub`/`mul`/`sqr`) are at ~0.73×–1.13× of Rust**: in tight loops,
   `PallasFp` unboxes into four `uint64_t` registers and compiles via `clang` to nearly identical
   code (`add`/`sub` are faster than `pasta_curves` because `pasta_curves` uses branchless
   constant-time masking; `PallasFp.sqr` currently aliases `mul` rather than a dedicated squaring
   routine).
2. **`inv` (1.38×) and `sqrt` (2.45×) are algorithmic**: `pasta_curves` uses hand-tuned addition
   chains for `p - 2` and the Tonelli-Shanks exponent, whereas our Lean code uses generic binary
   exponentiation.
3. **Curve ops sit at ~1.3×**: `Pallas.Jacobian` stores three boxed `PallasFp` heap objects
   (40 bytes each) rather than Rust's flat 96-byte `[u64; 12]` value, adding box/unbox and heap
   allocation overhead on top of ~1.1× `mul`.
4. **MSM widens to ~1.85× sequential and ~2.62× parallel at `2^16`**: `Array Pallas.Jacobian` is
   an array of pointers to heap-allocated `Jacobian` boxes whose fields are pointers to `PallasFp`
   boxes (pointer-chasing and RC/allocator traffic vs. Rust's contiguous `Vec<Point>`), and
   cross-thread allocator contention limits `Task.spawn` scaling (8.1× vs. `rayon`'s 11.5×).

Closing these gaps is tracked in [TODO.md](TODO.md) (`E6`).

## Nova `RecursiveSNARK` (IVC) benchmarks (`lake exe bench`, 2026-11-22, E4 / `RG-81`–`RG-90`)

End-to-end cycle-of-curves Nova `RecursiveSNARK` benchmarks (`Tests/NovaBench.lean`, `cubicStep`
with `arity = 1`, `y = x³ + x + 5`, full blinded Pedersen commitments per D50) on the same AMD
Ryzen 9 7950X Linux x86-64 host:

- **Primary R1CS** (`VestaFp` circuit, Pallas commitments): `28,428` constraints, `28,312` aux,
  `2` public inputs, `309,694` nnz, `28,428` Pallas generators, `0` blowup warnings.
- **Secondary R1CS** (`PallasFp` circuit, Vesta commitments): `28,208` constraints, `28,068` aux,
  `2` public inputs, `298,155` nnz, `28,208` Vesta generators, `0` blowup warnings.

| Stage | Time (ms) |
| :--- | ---: |
| Setup: compile Primary + Secondary + `evalStep` | 161.57 |
| Setup: parallel Pedersen keygen (Pallas + Vesta) | 378.50 |
| Setup: parallel dual-shape `ppDigest` | 9,755.86 |
| **Setup total** | **10,295.93** |
| `proveStep` base (`i = 0 → 1`, blinded) | 142.60 |
| `proveStep` recursive (`i = 1 → 6`, blinded, avg of 5) | 222.90 |
| `proveStep` recursive (min / max / total for 5 steps) | 215.83 / 227.82 / 1,114.48 |
| `proveStep` base / recursive (zero-blinded) | 145.59 / 207.12 |
| `verify` (5-step blinded proof) | 173.05 |
| `verify` (6-step blinded proof) | 169.20 |

Setup time is dominated by `ppDigest` (`9.76 s`, hashing ~608k matrix entries across both shapes
with `t = 5` Poseidon in parallel); compilation and parallel Pedersen generator derivation together
take `540 ms`, recursive proving runs at `~223 ms/step`, and constant-time IVC verification runs in
`~170 ms` independent of step count.
