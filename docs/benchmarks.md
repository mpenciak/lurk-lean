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

## Lean (`lurk2`) vs. Rust (`lurk-beta`) End-to-End Lurk VM + Nova `RecursiveSNARK` High-Water Mark — 2026-11-23

End-to-end Lurk VM + cycle-of-curves Nova `RecursiveSNARK` high-water-mark baselines comparing our
unoptimized Lean implementation (`Tests/LurkBench.lean`, `lake exe bench lurk`) against upstream
Rust `lurk-beta` (`bench/lurk_beta_compare.rs`) on the same Pallas/Vesta curve cycle and hardware.

### Environment & methodology

- **Host**: AMD Ryzen 9 7950X (16 cores / 32 threads), Linux x86-64.
- **Lean (`lurk2`)**: `lake exe bench lurk` (`Tests/LurkBench.lean`), 6-wire `lurkStepCircuit`
  (`Lurk/VM/StepCircuit.lean`, 1 Lurk step per Nova fold cycle, non-zero Pedersen blinding per D50),
  compiled with Lean `v4.36.0`. Quick eval-only step counts: `lake exe bench lurk-eval`.
- **Rust (`lurk-beta`)**: `lurk-lab/lurk-beta` commit `399c4f3` (`2024-12-02`), `rustc 1.91.0`,
  `--release`, `NovaProver<pasta_curves::pallas::Scalar, ...>` (`PallasEngine` — exact same
  Pallas/Vesta curve cycle), measured at both **`rc = 1`** (1 Lurk frame per Nova fold cycle,
  direct 1:1 comparison with Lean) and **`rc = 10`** (`lurk-beta`'s standard reduction-count
  batching). Reproducible harness in [bench/lurk_beta_compare.rs](../bench/lurk_beta_compare.rs).
- **Workloads**: 5 representative, nontrivial Lurk programs run from identical source text on both
  implementations (verified bit-for-bit equal outputs), plus upstream `lurk-beta`'s `sha256_ivc`
  coprocessor benchmark:
  1. `fib-3` (`lurk-beta/benches/synthesis.rs`) — iterative tail-recursive Fibonacci → `2`
  2. `go-base-10-1` (`lurk-beta/benches/end2end.rs`) — nested `letrec` accumulator with lexical
     shadowing → `24`
  3. `func-comm` (`lurk-beta/demo/functional-commitment.lurk`) — Poseidon `commit` over closure +
     `open` + polynomial evaluation → `122`
  4. `minroot-vdf-1` (`lurk-beta/demo/vdf.lurk`) — MinRoot VDF inverse round over quoted lists
     (`car`/`cdr`/`cons`, `x^5`) → `454`
  5. `sha256-mix-1` — pure-Lurk `U64` 32-bit `rotr7`/`rotr18` + modular addition mixing round with
     SHA-256 constants (exercises `U64` `+`, `*`, `/`, `%`, `<`, `=`) → `4244615742u64`
  6. `sha256_ivc` (`lurk-beta/examples/sha256_ivc.rs` / `benches/sha256.rs`, arity 1) — Rust-only
     coprocessor baseline (`Sha256Coprocessor` via `eval`; `lurk2` has no coprocessors or `eval` per
     D54).

### 1. Circuit sizes (Lurk / Nova / Both)

| Component | Lean `lurk2` (1 step/cycle) | Rust `lurk-beta` (`rc = 1`) | Lean / Rust (`rc = 1`) | Rust `lurk-beta` (`rc = 10`) | Rust `sha256_ivc` (`rc = 1`) |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **Lurk step alone** | `16,452` (407,092 nnz) | `10,973` (`10,991` MF) | **1.50×** | `109,127` (10 frames) | `56,546` (Lurk + SHA-256) |
| **Primary Nova overhead** (`Primary - Lurk`) | `30,801` (373,480 nnz) | `11,358` | **2.71×** | `11,358` | `11,358` |
| **Primary total** (`Lurk + Primary Nova`) | **`47,253`** (`47,178` aux, 780,572 nnz) | **`22,349`** (`20,321` vars) | **2.11×** | `120,485` (`100,205` vars) | `67,904` (`65,775` vars) |
| **Secondary total** (`Secondary Nova`) | **`28,208`** (`28,068` aux, 298,155 nnz) | **`10,349`** (`10,329` vars) | **2.73×** | `10,349` (`10,329` vars) | `10,349` (`10,329` vars) |
| **Combined per cycle** (`Primary + Secondary`) | **`75,461`** (`75,246` aux, 1,078,727 nnz) | **`32,698`** (`30,650` vars) | **2.31×** | `130,834` (`110,534` vars) | `78,253` (`76,104` vars) |

Lean `lurkStepCircuit` per-scope breakdown (`16,452` constraints, `0 blowupWarnings`):

| Sub-gadget Scope | Constraints | % of Step | Aux Vars | NNZ |
| :--- | ---: | ---: | ---: | ---: |
| `stepValCont` | 9,351 | 56.84% | 9,380 | 221,339 |
| &nbsp;&nbsp;↳ `stepOp1` (inside `stepValCont`) | 1,449 | 8.81% | 1,451 | 25,541 |
| &nbsp;&nbsp;↳ `stepOp2` (inside `stepValCont`) | 1,152 | 7.00% | 1,147 | 18,072 |
| `stepCompoundExpr` | 6,064 | 36.86% | 6,080 | 161,855 |
| `stepVarLookup` | 890 | 5.41% | 894 | 23,231 |
| top-level dispatch & mux (`lurkStepBody`) | 147 | 0.89% | — | — |

### 2. Setup time (`PublicParams`, uncached)

| Implementation | Compile + Keygen | `ppDigest` | **Setup Total** |
| :--- | ---: | ---: | ---: |
| Lean `lurk2` (`Lurk.VM.setup`, `RG-103` baseline) | `781.21` + `333.73` = `1,114.94 ms` | `23,524.59 ms` | **`24,639.53 ms`** |
| Lean `lurk2` (`Lurk.VM.setup`, `RG-106` SHA-256 `D63`) | `1,102.43 ms` | **`87.43 ms`** (**269×**) | **`1,189.86 ms`** (**20.7×**) |
| Rust `lurk-beta` (`rc = 1`) | — | — | **`710.94 ms`** |
| Rust `lurk-beta` (`rc = 10`) | — | — | **`1,024.51 ms`** |
| Rust `lurk-beta` `sha256_ivc` (`rc = 1` / `rc = 10`) | — | — | **`790.47 ms`** / **`2,031.90 ms`** |

### 3. End-to-end proving & verification (Pallas/Vesta Nova `RecursiveSNARK`)

| Benchmark | Lean Steps | Rust Frames | Step Ratio | Lean Prove (ms) | Rust `rc=1` Prove (ms) | Rust `rc=10` Prove (ms) | Lean ms/Cycle | Rust `rc=1` ms/Cycle | Cycle Ratio (`rc=1`) | Lean Verify (ms) | Rust `rc=1` Verify (ms) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `fib-3` | 137 | 66 | 2.08× | 49,581.92 | 1,960.22 | 932.53 | 361.91 | 29.70 | 12.19× | 203.79 | 18.90 |
| `go-base-10-1` | 124 | 53 | 2.34× | 44,735.52 | 1,460.49 | 349.92 | 360.77 | 27.56 | 13.09× | 207.99 | 17.36 |
| `func-comm` | 30 | 24 | 1.25× | 10,666.92 | 650.47 | 147.43 | 355.56 | 27.10 | 13.12× | 204.27 | 18.82 |
| `minroot-vdf-1` | 147 | 88 | 1.67× | 53,372.04 | 2,497.73 | 577.99 | 363.08 | 28.38 | 12.79× | 210.15 | 20.27 |
| `sha256-mix-1` | 230 | 108 | 2.13× | 83,712.56 | 3,273.95 | 707.73 | 363.97 | 30.31 | 12.01× | 210.51 | 18.32 |
| **Total / Avg** | **668** | **339** | **1.97×** | **242,068.96** | **9,842.86** | **2,715.60** | **362.38** | **29.03** | **12.48×** | **~207 ms** | **~18.7 ms** |

Lean cycle breakdown across the 5 benchmarks: base step (`i = 0 → 1`) takes `265–278 ms`; recursive
steps (`i ≥ 1`) average `359–364 ms/cycle` (min `329 ms`, max `387 ms`); native pointer-VM
evaluation takes `3.4–16.1 ms` (vs. `0.6–4.0 ms` in Rust).

Upstream Rust `lurk-beta` `sha256_ivc` coprocessor baseline (arity 1, Pallas/Vesta Nova, 44 frames):

- **`rc = 1`**: `44` cycles, eval `4.48 ms`, prove `1,761.49 ms` (`40.03 ms/cycle`), verify `27.60 ms`.
- **`rc = 10`**: `5` cycles, eval `4.59 ms`, prove `1,876.57 ms` (`375.31 ms/cycle`, `42.65 ms/frame`), verify `98.31 ms`.

### 4. High-water-mark takeaways & optimization levers

The overall `24.6×` (`rc = 1`) / `89.1×` (`rc = 10`) end-to-end proving gap decomposes cleanly into
five independent optimization targets:

1. **Nova folding circuit size (`2.71×`–`2.73×`, `59,009` vs. `21,707` constraints)**: our
   unoptimized non-native `limbsMulMod`, `scalarMulBits`, and `toBitsStrict` gadgets (`AUD-17` in
   `TODO.md` C4) dominate Primary and Secondary Nova overhead.
2. **Lurk step circuit size (`1.50×`, `16,452` vs. `10,973` constraints)**: `stepValCont` (`9,351c`,
   56.8%) and `stepCompoundExpr` (`6,064c`, 36.9%) currently allocate dedicated Poseidon hashes per
   rule rather than sharing hash slots across mutually exclusive branches (R4 / R11).
3. **Per-cycle prover throughput (`12.48×` at `rc = 1`, `362.4 ms` vs. `29.0 ms`)**: combines the
   `2.31×` larger combined R1CS circuit, `~2.5×` slower parallel Pippenger MSM (`E6`), and sequential
   witness generation / sparse matrix-vector products (`R1CS` + `NIFS` cross-term) vs. `arecibo`'s
   `rayon`-parallelized synthesis and SpMV.
4. **VM step count (`1.97×`, `668` vs. `339` frames) & multi-frame batching (`3.6×` on `lurk-beta`
   from `rc = 1` → `rc = 10`)**: curried unary applications and 1-hop de Bruijn lookups double frame
   count, and folding 1 step per Nova cycle pays the full Nova folding overhead on every Lurk step.
5. **Setup `ppDigest` (`23.5 s`, 95.5% of setup)**: hashing `1.08M` sparse R1CS entries via `t = 5`
   Poseidon accounts for almost the entire `34.7×` setup gap (`24.64 s` vs. `0.71 s`).

---

## Post-Optimization Results (`E6`, `C4`/`AUD-17`, `F1`–`F6`, `RG-106`–`RG-116`) — 2026-11-23

Quiet `lake exe bench all` measurements on the same AMD Ryzen 9 7950X (16 cores / 32 threads) after
landing all verified optimization tracks (`RG-106`–`RG-116`; zero `sorry`, zero warnings, standard
Lean axioms only, zero new `@[extern]` beyond `mulHi`):

### 1. Summary: Before (`RG-103`) vs. After (`RG-116`) vs. Rust (`lurk-beta` / `pasta_curves`)

| Metric | Lean Baseline (`RG-103`) | Lean Optimized (`RG-116`) | Speedup / Reduction | Rust Baseline | Lean / Rust |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `PallasFp.inv` (2k) | `6.65 µs` | **`4.98 µs`** | **1.34×** | `4.82 µs` | **1.03×** |
| `PallasFp.sqrt` (2k) | `10.8 µs` | **`7.2 µs`** | **1.50×** | `4.40 µs` | 1.64× |
| `Pallas.Jacobian.{double,addMixed,add}` | `168 / 245 / 334 ns` | **`140 / 200 / 274 ns`** | **1.20–1.22×** | `127 / 191 / 253 ns` | **1.05–1.10×** |
| `MSM 2^16` seq / par (`Task.spawn` vs `rayon`) | `561.9 / 69.0 ms` | **`277.9 / 26.7 ms`** | **2.02× / 2.58×** | `303.0 / 26.3 ms` | **0.92× / 1.01×** |
| Nova `cubicStep` setup / rec prove / verify | `10,296 / 222.9 / 169.2 ms` | **`348.7 / 59.1 / 30.8 ms`** | **29.5× / 3.77× / 5.49×** | — | — |
| Lurk step circuit (`rc = 1`) | `16,452`c | **`6,132`c** (`0` warnings) | **2.68× smaller** | `10,973`c | **0.56× (1.79× smaller)** |
| Nova folding overhead (`Primary - Lurk + Secondary`) | `59,009`c | **`35,217`c** | **1.68× smaller (-40.3%)** | `21,707`c | 1.62× |
| Combined circuit (`rc = 1`) | `75,461`c | **`41,349`c** | **1.82× smaller** | `32,698`c | 1.26× |
| Combined circuit (`rc = 10`) | — | **`96,537`c** (`61,320`c step) | — | `130,834`c (`109,127`c step) | **0.74× (1.36× smaller)** |
| Lurk setup (`rc = 1`, uncached) | `24,639.5 ms` | **`522.1 ms`** (`67.1 ms` digest) | **47.2× faster** | `710.9 ms` | **0.73× (27% faster!)** |
| Total VM steps (5 benchmarks) | `668` steps | **`535` steps** | **-19.9%** | `339` frames | 1.58× |
| Lurk prove (`rc = 1`, 5 benchmarks) | `242,069 ms` (`362.4 ms/cyc`) | **`40,226 ms`** (`75.2 ms/cyc`) | **6.02× faster** | `9,843 ms` (`29.0 ms/cyc`) | 4.09× |
| Lurk prove (`rc = 10`, 5 benchmarks) | `242,069 ms` (`rc = 1` base) | **`8,916 ms`** (`16.7 ms/step`, 56 cyc) | **27.15× faster** | `2,716 ms` | 3.28× |
| Lurk verify (`rc = 1` / `rc = 10`) | `~207 ms` | **`~34.9 ms` / `~63.5 ms`** | **5.9× faster (`rc = 1`)** | `~18.7 ms` (`rc = 1`) | 1.87× |

### 2. Per-Workload End-to-End Lurk Results (`RG-116`, `rc = 1` and `rc = 10`)

| Benchmark | Steps | `rc = 1` Prove (ms) | `rc = 1` ms/Cycle | `rc = 1` Verify (ms) | `rc = 10` Cycles | `rc = 10` Prove (ms) | `rc = 10` ms/Step | `rc = 10` Verify (ms) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `fib-3` | 113 | 8,467.11 | 74.93 | 35.56 | 12 | 1,910.13 | 16.90 | 64.28 |
| `go-base-10-1` | 92 | 6,911.15 | 75.12 | 35.18 | 10 | 1,581.14 | 17.19 | 63.74 |
| `func-comm` | 30 | 2,213.85 | 73.79 | 34.51 | 3 | 431.54 | 14.38 | 59.55 |
| `minroot-vdf-1` | 123 | 9,283.82 | 75.48 | 34.75 | 13 | 2,072.72 | 16.85 | 63.97 |
| `sha256-mix-1` | 177 | 13,349.98 | 75.42 | 34.60 | 18 | 2,920.89 | 16.50 | 65.82 |
| **Total / Avg** | **535** | **40,225.91** | **75.19** | **34.92** | **56** | **8,916.43** | **16.67** | **63.47** |
