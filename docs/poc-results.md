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
3. **No concrete field has a `FieldModel` instance (closed 2026-11-22, `RG-67`, `RG-69`).**
   `proofs/LurkProofs/PastaPrime.lean` proves `Nat.Prime Pasta.p` and `Nat.Prime Pasta.q` via
   kernel-checked Lucas/Pratt certificates (standard Lean axioms only), unlocking `FieldModel` for
   `Pasta.PallasScalar` (`Fp q`) and `Pasta.VestaScalar` (`Fp p`). `proofs/LurkProofs/PastaField.lean`
   provides `FieldModel PallasFp` and `FieldModel VestaFp` for the fast 4-limb Montgomery Pasta
   fields, definitionally matching runtime `PrimeField` (`rfl`).
4. **Only `isZero` and the equality test are verified (closed 2026-11-22).** `assertEq`,
   `assertBool`, `mul`, `square`, `select`, `uncons`/`car`, `toBits`, and full-width `toBitsStrict`
   (with `< modulus` range check) are now all verified in `proofs/LurkProofs/Gadgets/`.

## Fast Pasta field benchmarks (`lake exe bench`, 2026-11-22, `RG-68`/`RG-70`)

Native compiled benchmarks on Pallas (`Pasta.p`) comparing our 4-limb `UInt64` CIOS Montgomery
field (`PallasFp`, single `@[extern]` `mulHi` + branchless carries + zero-GMP `montPowLimbs4`),
CompPoly's 8-limb 32-in-64 Montgomery field (`CompPoly8`), and native `Nat` reference (`Fp Pasta.p`):

| Operation | 4-limb `PallasFp` | 8-limb `CompPoly8` | `Nat` `Fp Pasta.p` | 4-limb vs CompPoly8 | 4-limb vs `Nat` Fp |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `add` (1M) | 2.7 ns/op | 8.1 ns/op | 93.7 ns/op | 2.94× | 34.28× |
| `sub` (1M) | 1.9 ns/op | 4.0 ns/op | 145.5 ns/op | 2.13× | 77.10× |
| `mul` (1M) | 17.1 ns/op | 42.5 ns/op | 119.8 ns/op | 2.49× | 7.02× |
| `sqr` (1M) | 16.0 ns/op | 40.4 ns/op | 110.5 ns/op | 2.52× | 6.90× |
| `inv` (2k) | 6.65 µs/op | 27.0 µs/op | 60.0 µs/op | 4.06× | 9.02× |
| Poseidon `t=3` (1k) | 25.6 µs/perm | 49.5 µs/perm | 169.7 µs/perm | 1.93× | 6.63× |
| Poseidon `t=5` (1k) | 54.5 µs/perm | 110.5 µs/perm | 403.3 µs/perm | 2.03× | 7.40× |

Per D5, we adopt the 4-limb `PallasFp`/`VestaFp` implementation and retain `CompPoly8` in
`Tests/FieldBench.lean` as a 3-way differential test oracle in `lake test`.

## Native Pasta curve & parallel Pippenger MSM benchmarks (`lake exe bench`, 2026-11-22, `RG-73`–`RG-77`)

Native compiled benchmarks on Pallas (`y² = x³ + 5` over `PallasFp`, scalars in `VestaFp`, 32-core
Linux host):

### Curve primitives & Pedersen setup

| Operation | Iterations | Time |
| :--- | ---: | ---: |
| `Pallas.Jacobian.double` (`dbl-2009-l`, 2M+5S) | 100k | 168.4 ns/op |
| `Pallas.Jacobian.addMixed` (`madd-2007-bl`, 7M+4S) | 100k | 254.8 ns/op |
| `Pallas.Jacobian.add` (`add-2007-bl`, 11M+5S) | 100k | 336.5 ns/op |
| `Pallas.Affine.scalarMul` (255-bit) | 200 | 71.3 µs/op |
| `PallasFp.sqrt` (Tonelli-Shanks, `S = 32`) | 2k | 10.9 µs/op |
| `Pallas.batchToAffine` (Montgomery batch inv) | 10×1,024 | 144.2 ns/pt (0.15 ms/batch) |
| `Pallas.GeneratorParams.generate` (Neptune Poseidon `t=3`, parallel) | 1,024 | 8.29 ms (8.1 µs/pt) |

### Signed-bucket Pippenger MSM (`Pallas`, `Task.spawn` window parallelism)

| Size (`n`) | Window (`c`) | Sequential | Parallel (`Task.spawn`) | Amortized (par) | Speedup |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `2^10` (1,024) | 10 | 15.85 ms | 2.51 ms | 2,454.1 ns/pt | 6.31× |
| `2^14` (16,384) | 13 | 164.01 ms | 18.57 ms | 1,133.5 ns/pt | 8.83× |
| `2^16` (65,536) | 14 | 575.96 ms | 70.35 ms | 1,073.4 ns/pt | 8.19× |

## Nova `RecursiveSNARK` (IVC) benchmarks (`lake exe bench`, 2026-11-22, `RG-81`–`RG-90`)

End-to-end cycle-of-curves Nova `RecursiveSNARK` (`Lurk/Nova/IVC.lean`, `Tests/NovaBench.lean`) for
`cubicStep` (`arity = 1`, blinded Pedersen commitments per D50) on the 32-core Linux host:

- **Compiled shapes** (0 `blowupWarnings`): Primary (`VestaFp`/Pallas) = `28,428` constraints /
  `28,312` aux / `309,694` nnz; Secondary (`PallasFp`/Vesta) = `28,208` constraints / `28,068` aux /
  `298,155` nnz.

| Operation | Time |
| :--- | ---: |
| `PublicParams.setup` (compile `161.57 ms` + keygen `378.50 ms` + `ppDigest` `9,755.86 ms`) | 10,295.93 ms |
| `RecursiveSNARK.proveStep` base (`i = 0 → 1`, blinded) | 142.60 ms |
| `RecursiveSNARK.proveStep` recursive (`i = 1 → 6`, blinded, avg of 5; min `215.83` / max `227.82`) | 222.90 ms/step |
| `RecursiveSNARK.proveStep` base / recursive (zero-blinded) | 145.59 ms / 207.12 ms |
| `RecursiveSNARK.verify` (5-step / 6-step blinded proof) | 173.05 ms / 169.20 ms |

See [benchmarks.md](benchmarks.md) for the full breakdown and baseline comparisons.
