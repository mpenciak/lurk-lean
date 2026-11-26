# Nova `CompressedSNARK` via Zero-Knowledge Spartan + IPA (`E8`)

This document is the authoritative specification and implementation blueprint for Nova's transparent,
zero-knowledge `CompressedSNARK` over the Pallas/Vesta curve cycle, together with its Lurk VM
claim-bound wrappers, CLI integration, binary serialization, benchmark suite, and formal
verification layer (`TODO.md` item `E8`; decisions `D79`–`D84` in [decisions.md](decisions.md),
extending `D49`, `D50`, `D60`, `D62`–`D64`, `D68`, `D70`–`D71`).

Every architectural choice in this document is **Decided** (`D79`–`D84`). Agents implementing any
slice of `E8` must follow the exact bit-ordering conventions, transcript framing, protocol
equations, type signatures, and theorem shapes specified here; if an unforeseen implementation
choice arises, record it as an `I` entry in [open-questions.md](open-questions.md) per
[`AGENTS.md`](../AGENTS.md).

---

## 1. Architecture Overview & Security Invariants

`RecursiveSNARK` ([IVC.lean](../Lurk/Nova/IVC.lean)) proves $N \ge 1$ steps of a Lurk / Nova
computation in $O(1)$ recursive verifier circuit overhead per step, but its proof carries three
uncompressed witness vectors (`rW1`, `rW2`, `l_w2`, ~3–5 MB total) that both scale linearly in the
augmented circuit size and expose private computation witnesses in the clear (`AUD-33`, `D68`).

`CompressedSNARK` compresses a `RecursiveSNARK` into a **~10.3 KB**, **witness-free**,
**zero-knowledge** proof verified in **~25–30 ms** off-circuit:

```mermaid
flowchart TD
  Rec["RecursiveSNARK (rU1, rW1, rU2, rW2, l_u2, l_w2, z0, zi, i, ri1, ri2)"]
  Rec -->|"1. Vesta.NIFS.proveChecked (Poseidon)"| FoldSec["Single Secondary Relaxed Pair (rU2', rW2') + nifsU2"]
  Rec --> PrimIn["Primary Relaxed Pair (rU1, rW1)"]
  PrimIn -->|"2a. Pallas RelaxedNIFS + random (U_rand1, W_rand1)"| ZKPrim["OTP-Masked Primary Pair (U1*, W1*)"]
  FoldSec -->|"2b. Vesta RelaxedNIFS + random (U_rand2, W_rand2)"| ZKSec["OTP-Masked Secondary Pair (U2*, W2*)"]
  ZKPrim -->|"3a. Spartan Outer (deg-3) + Inner (deg-2) + Batch (deg-2) Sumchecks"| ClaimsP["Shared-Point Eval (U1*, r_u1 ↦ w_u1, e_u1)"]
  ZKSec -->|"3b. Spartan Outer (deg-3) + Inner (deg-2) + Batch (deg-2) Sumchecks"| ClaimsS["Shared-Point Eval (U2*, r_u2 ↦ w_u2, e_u2)"]
  ClaimsP -->|"4a. Pallas Blinded Schnorr ZK-IPA (1 MSM verify)"| Comp["CompressedSNARK (~10.3 KB, witness-free, ZK)"]
  ClaimsS -->|"4b. Vesta Blinded Schnorr ZK-IPA (1 MSM verify)"| Comp
  Comp -->|"Lurk.VM.verifyCompressedClaim*"| LurkClaim["End-to-End Lurk Claim (expr ⇓ v)"]
```

### Fixed Invariants

1. **Mathlib-free, zero-new-dependency runtime (`D2`, `D4`, `D40`, `D53`, `D66`)**: All runtime
   modules (`Lurk/Nova/*`, `Lurk/VM/*`, `Lurk/CLI.lean`) use zero Mathlib imports, zero new Lake
   dependencies, and zero new `@[extern]` C primitives beyond the existing `Limbs4.mulHi`.
2. **Lean `module` system (`D31`)**: Every new `.lean` file in `Lurk/`, `Tests/`, and
   `proofs/LurkProofs/` begins with `module` and builds cleanly under `lake build --wfail`.
3. **MSB-first multilinear indexing everywhere (Section 3.2)**: All multilinear extensions (`MLE`),
   Lagrange equality tables (`EqPoly`), sumcheck round bindings (`bindFirst`), split-`Z` halves, and
   IPA halving rounds (`a_L = a[0..N/2)`, `a_R = a[N/2..N)`) use **big-endian (MSB-first)** variable
   order so variable $0$ always selects the first half (`0`) vs. second half (`1`) of an array with
   zero bit-reversal permutations.
4. **End-to-end Zero-Knowledge (`D50`, `D62`, `D68`, `D79`)**:
   - During IVC proving for compressed proofs, every cycle $c \in [0, \text{numCycles})$ MUST receive
     an **independent random `BlindingSchedule`** (`rW1, rT1, rW2, rT2, rNext1, rNext2` sampled via
     `IO.getRandomBytes`), preventing intermediate state leakage through `rU2.x[0]` (`AUD-18`).
   - During `CompressedSNARK.prove`, the final Secondary NIFS fold (`nifsU2`) blinds `commT` with
     fresh `rTnifsU2 : PallasFp` (`CompressRandomness.rTnifsU2`), both `(rU1, rW1)` and
     `(rU2', rW2')` are folded via `RelaxedNIFS` with fresh random satisfying Relaxed R1CS pairs
     `(U_rand, W_rand)` before running Spartan, one-time-padding $(W^*, u^*, X^*, r_W^*, r_E^*)$,
     and IPA closes with blinded round commitments plus a 2-scalar Schnorr base proof
     (defense-in-depth HVZK).
   - Pure entrypoints take explicit randomness structures (`BlindingSchedule`, `CompressRandomness`)
     with `.zero` constructors for deterministic unit tests and `.sample` / `.sampleIO` constructors
     for cryptographic zero-knowledge in `IO` and the `lurk` CLI. `CompressedSNARK.proveIO` and
     `Lurk.VM.compressProofIO` reject unblinded IVC inputs (`ri1 == 0 || ri2 == 0 || rW1.rW == 0 ||
     l_w2.rW == 0`).

---

## 2. Package and Module Layout

### 2.1 Runtime Modules (`Lurk/`)

| Module | Responsibility |
| :--- | :--- |
| `Lurk/Gadgets/DomainTag.lean` | Allocate `ipaInnerProdPallasTag := customTag 8` and `ipaInnerProdVestaTag := customTag 9` in `customTags` / `registryEntries` (updating `decide` `Nodup` theorems). |
| `Lurk/Nova/RelaxedR1CS.lean` | Add power-of-two sizing helpers (`nextPow2`, `log2Pow2`, `R1CSShape.paddedCons`, `paddedVarsHalf`, `ipaKeySize`, `spartanCol`). |
| `Lurk/Nova/Transcript.lean` | Off-circuit domain-separated, length-framed SHA-256 `ByteTranscript` (`D81`) with unbiased rejection-sampled `squeezeScalar` and `squeezeNonZeroScalar` for `VestaFp` and `PallasFp`. |
| `Lurk/Nova/MLE.lean` | MSB-first multilinear extension operations (`eval`, `bindFirst`, `EqPoly.eval`, `EqPoly.evals`, `padPow2Zero`, split-`Z` evaluation, sparse matrix $\widetilde{M}(r_x, r_y)$ and bound row-combination $M_{r_x}$). |
| `Lurk/Nova/Sumcheck.lean` | Compressed univariate polynomials (`UniPolyDeg2`, `UniPolyDeg3`) and generic/specialized degree-2 and degree-3 sumcheck provers & verifiers. |
| `Lurk/Nova/IPA.lean` | Blinded Schnorr ZK Inner-Product Argument (`Pallas.IPA`, `Vesta.IPA`) with `U_ipa` derivation, $O(N)$ halving prover, and single-`msmPrepacked` folded-scalar verifier. |
| `Lurk/Nova/RelaxedNIFS.lean` | General Relaxed+Relaxed NIFS folding (`Pallas.RelaxedNIFS`, `Vesta.RelaxedNIFS`) and `sampleRandomSatisfyingRelaxed` for ZK witness masking. |
| `Lurk/Nova/Spartan.lean` | Relaxed-R1CS Spartan SNARK (`Pallas.RelaxedR1CSSNARK`, `Vesta.RelaxedR1CSSNARK`): outer degree-3 sumcheck, inner degree-2 sumcheck, shared-point degree-2 batching sumcheck, and 1-IPA opening. |
| `Lurk/Nova/CompressedSNARK.lean` | Cycle-of-curves `CompressedSNARK.{prove, proveIO, verify, verifyChecked}`, `PublicParams.isValidForCompression`, `BlindingSchedule.sampleIO`, `CompressRandomness`, and 33-byte point-compressed `toBytes` / `ofBytes` serialization (`D83`). |
| `Lurk/Nova/IVC.lean` | Upgrade `PublicParams.setupWithAdvice` key generation from `minGenerators` to `ipaKeySize` (`D80`, backwards-compatible with `isValid`). |
| `Lurk/VM/StepCircuit.lean` | Per-cycle blinding support (`proveTraceWithBlinding`), `LurkCompressedProof`, `compressProof{,IO}`, `proveCompressed{,WithRC,IO}`, and claim-bound `verifyCompressed{,Error}Claim{,Checked}` (`D83`). |
| `Lurk/CLI.lean` | `--compress` flag on `lurk prove`, `lurk eval --prove`, and `lurk [FILE] --prove`, plus REPL `!(prove-compressed <expr>)`, displaying compress time, compressed verify time, and serialized byte size. |

Export the new Nova modules from `Lurk.lean`.

### 2.2 Test & Benchmark Modules (`Tests/`, `bench/`)

- `Tests/NovaSumcheck.lean`: `MLE` / `EqPoly` hypercube identities, `ByteTranscript` framing/domain-separation and non-zero challenge tests, degree-2 & degree-3 sumcheck round-trips, and tampered polynomial/claim rejection tests.
- `Tests/NovaIPA.lean`: Pallas & Vesta blinded Schnorr ZK-IPA completeness across sizes $2^1 \dots 2^{10}$ (zero-blinded and random-blinded) and negative tests (tampered $L_j/R_j$, $R_{\text{schnorr}}$, $z_1/z_2$, evaluation scalar, commitment, or key).
- `Tests/NovaCompressed.lean`: `RelaxedNIFS` + `Spartan` + end-to-end `CompressedSNARK` positive tests (1, 2, 5 steps on `cubicStep`, `fibStep`, advice circuits), binary `toBytes`/`ofBytes` round-trip & non-canonical byte rejection tests, witness-hiding statistical sanity checks (`U*` independence), and comprehensive negative tamper tests.
- `Tests/LurkCompressed.lean`: End-to-end `LurkCompressedProof` + `verifyCompressedClaim{,Checked}` / `verifyCompressedErrorClaim{,Checked}` positive & negative tests (including `(hide secret payload)` + `(open ...)` functional commitments and CLI `--compress` tests).
- `Tests/NovaBench.lean`, `Tests/LurkBench.lean`, `bench/lurk_beta_compare.rs`: `CompressedSNARK` compress time, verify time, and byte size benchmarks vs. `lurk-beta`.

### 2.3 Formal Verification Modules (`proofs/LurkProofs/`)

- `LurkProofs/Nova/MLE.lean`: `EqPoly` Lagrange basis laws, `bindFirst` step lemma, split-`Z` evaluation theorem, and sparse matrix multilinear sum identity.
- `LurkProofs/Nova/Sumcheck.lean`: `Sumcheck.verify` iff spec, degree-2 & degree-3 completeness, and deterministic round-consistency soundness lemma.
- `LurkProofs/Nova/RelaxedNIFS.lean`: `sampleRandomSatisfyingRelaxed` + `RelaxedNIFS` completeness, 3-challenge Vandermonde extraction, and one-time-pad witness-hiding bijection.
- `LurkProofs/Nova/IPA.lean`: Algebraic completeness of IPA halving rounds and Schnorr base verification over `PallasCurve` / `VestaCurve` via `PedersenBridge`.
- `LurkProofs/Nova/CompressedSNARK.lean`: Spartan & `CompressedSNARK` completeness, exact `verify{,Checked}` iff specs, and `CompressedSNARK.verify_sound` (parameterized by `RelaxedR1CSSNARKExtractor` and `NIFSExtractor pp`).
- `LurkProofs/VM/CompressedComposition.lean`: End-to-end `lurk{MultiStep,Step}_verifyCompressed{,Error}Claim{,Checked}_{sound,complete}` bridged to `BigStep` (`D82`).

---

## 3. Power-of-Two Sizing, MSB-First MLE Indexing, & Split-`Z` Layout (`D80`)

### 3.1 Power-of-Two Dimensions on `R1CSShape`

For any `s : R1CSShape F`:

- `nextPow2 (n : Nat) : Nat`: smallest $2^k \ge \max(n, 1)$ (specifically, for Spartan/IPA dimensions we enforce a minimum of $2^1 = 2$ so every sumcheck and IPA has $\ge 1$ round):
  - `s.paddedCons : Nat := nextPow2 (max s.numCons 2)` — write $M = 2^{s_x}$ with $s_x = \log_2 M \ge 1$.
  - `s.paddedVarsHalf : Nat := nextPow2 (max s.numAux (max (1 + s.numPub) 2))` — write $N_W = 2^{s_w}$ with $s_w = \log_2 N_W \ge 1$.
  - `s.ipaKeySize : Nat := max s.paddedCons s.paddedVarsHalf` — write $K = 2^k$ with $k = \max(s_x, s_w) \ge 1$. Note `s.ipaKeySize ≥ max s.minGenerators 2`.

In `PublicParams`:
- `PublicParams.setupWithAdvice` calls `GeneratorParams.generateChecked shapePrimary.ipaKeySize` and `GeneratorParams.generateChecked shapeSecondary.ipaKeySize`.
- `PublicParams.isValid` remains unchanged (`ck.gens.size ≥ shape.minGenerators`), preserving 100% compatibility with existing IVC tests and proofs.
- `PublicParams.isValidForCompression (pp)` checks `pp.isValid && pp.arity < UInt32.size && pp.ckPrimary.gens.size ≥ pp.shapePrimary.ipaKeySize && pp.ckSecondary.gens.size ≥ pp.shapeSecondary.ipaKeySize` (`arity < UInt32.size` matches `CompressedSNARK.toBytes`'s 4-byte LE header). If `ck.gens.size > ipaKeySize`, IPA slices the exact prefix `ck.take ipaKeySize` (which agrees with `commitBlinded` on vectors of length $\le \text{ipaKeySize}$ since trailing entries are zero).

### 3.2 MSB-First Multilinear Convention

A table `v : Array F` of length $2^s$ represents a function on $\{0, 1\}^s$ where index $i \in [0, 2^s)$ corresponds to the **big-endian** bit tuple $(x_0, x_1, \dots, x_{s-1}) \in \{0, 1\}^s$:
$$i = \sum_{j=0}^{s-1} x_j \cdot 2^{s - 1 - j}, \qquad x_j = \text{bit}_{s - 1 - j}(i).$$

Under this convention:

1. **Equality polynomial `EqPoly`**:
   $$\widetilde{\text{eq}}(r, x) = \prod_{j=0}^{s-1} \big(r_j x_j + (1 - r_j)(1 - x_j)\big).$$
   Its hypercube table `EqPoly.evals (r : Array F) : Array F` of length $2^s$ is built iteratively in $2^s$ multiplications: start with `#[1]`, and for each $r_j$ ($j = 0 \dots s-1$), map every existing entry `e` to `(1 - r_j) * e` (left half, $x_j = 0$) followed by `r_j * e` (right half, $x_j = 1$).
2. **Binding the first variable (`MLE.bindFirst`)**:
   Given `v` of length $2^s$ ($s \ge 1$) and scalar $r_0 \in F$, let `half := 2^(s - 1)`:
   $$(\text{bindFirst } v\; r_0)[j] = (1 - r_0) \cdot v[j] + r_0 \cdot v[j + \text{half}] \qquad (0 \le j < \text{half}).$$
   Evaluating `MLE.eval v r` equals $\langle v, \text{EqPoly.evals } r \rangle = (\text{foldl bindFirst } v\; r)[0]$.
3. **Zero-padding to a larger power of two (`padPow2Zero`)**:
   Appending trailing zeros to extend `v` from length $2^{s'}$ to $2^k$ ($s' \le k$) places non-zero entries exclusively where the top $d = k - s'$ MSB coordinates $(x_0, \dots, x_{d-1})$ are all $0$. Consequently, for any $r' \in F^{s'}$:
   $$\widetilde{v_{\text{pad}}}(\underbrace{0, \dots, 0}_{k - s'}, r') = \widetilde{v}(r').$$

### 3.3 Split-`Z` Vector and Sparse Column Remapping

In `R1CS F`, a relaxed assignment `z = assembleRelaxed W u X` has length `numAux + 1 + numPub` with `W` at `[0, numAux)` and `(u, X)` at `[numAux, numAux + 1 + numPub)`.

Define the padded length-$2 N_W$ ($s_y = s_w + 1$ variables) vector:
$$Z_{\text{pad}} := \underbrace{(W_0, \dots, W_{n_{\text{aux}}-1}, 0, \dots, 0)}_{W_{\text{pad}} \text{ of length } N_W\; (y_0 = 0)} \;\mathbin{+\!\!+}\; \underbrace{(u, X_0, \dots, X_{n_{\text{pub}}-1}, 0, \dots, 0)}_{UX_{\text{pad}} \text{ of length } N_W\; (y_0 = 1)}$$
and column index map:
$$\text{spartanCol}(n_{\text{aux}}, N_W, j) := \begin{cases} j & \text{if } j < n_{\text{aux}}, \\ N_W + (j - n_{\text{aux}}) & \text{if } j \ge n_{\text{aux}}. \end{cases}$$

For any well-formed `R1CSShape` (`col < numAux + 1 + numPub`), every row dot product satisfies $\sum_{(j, c) \in M_i} c \cdot z[j] = \sum_{(j, c) \in M_i} c \cdot Z_{\text{pad}}[\text{spartanCol}(j)]$, and for any $r_y = (r_{y,0}, r'_y) \in F \times F^{s_w}$:
$$\widetilde{Z_{\text{pad}}}(r_{y,0}, r'_y) = (1 - r_{y,0}) \cdot \widetilde{W_{\text{pad}}}(r'_y) + r_{y,0} \cdot \widetilde{UX_{\text{pad}}}(r'_y).$$
Because $UX_{\text{pad}}$ has at most $1 + n_{\text{pub}}$ non-zero entries at indices $0 \dots n_{\text{pub}}$, the verifier computes $\widetilde{UX_{\text{pad}}}(r'_y) = \sum_{t=0}^{n_{\text{pub}}} UX_{\text{pad}}[t] \cdot \widetilde{\text{eq}}(r'_y, \text{bits}_{s_w}(t))$ in $O((1 + n_{\text{pub}}) \cdot s_w)$ field multiplications without materializing a length-$N_W$ array.

---

## 4. Off-Circuit SHA-256 `ByteTranscript` (`D81`)

`Lurk/Nova/Transcript.lean` wraps `Lurk.Nova.Sha256` ([Digest.lean](../Lurk/Nova/Digest.lean)) in a stateful, domain-separated, forward-ratcheting transcript:

- **Initialization (`ByteTranscript.init (domainSep : String)`)**:
  Starts `Sha256.init`, writes `0x00 : UInt8`, `domainSep.utf8ByteSize : UInt64 LE`, and `domainSep.toUTF8`.
  Top-level `CompressedSNARK` initializes with `"lurk2/nova/compressed_snark/v1"`, immediately absorbing `pp.digest.primary`, `pp.digest.secondary`, `VestaFp.ofNat numSteps` (`"num_steps"`, lossless across `numSteps * 2^128 < min(p, q)`), `z0`, `zi`, `rU1`, `rU2`, `l_u2`, `nifsU2.commT`, `ri1`, and `ri2`, and then forks two domain-separated curve branches via `absorbU64 "curve_branch" 0` (Primary, `Pallas`) and `absorbU64 "curve_branch" 1` (Secondary, `Vesta`) (`D84`) for concurrent `Task.spawn` proving and verification.
- **Typed, length-framed absorbs** (each writes `typeTag : UInt8`, `label.utf8ByteSize : UInt64 LE`, `label.toUTF8`, then canonical payload bytes):
  - `0x01` (`absorbU64`): `x : UInt64` (8B LE).
  - `0x02` (`absorbVesta`): `x : VestaFp` (`x.toLimbs4`, 32B LE).
  - `0x03` (`absorbPallas`): `x : PallasFp` (`x.toLimbs4`, 32B LE).
  - `0x04` (`absorbPallasPoint`): `p : Pallas.Affine` (`1B` `if p.isInf then 1 else 0`, followed by `64B` LE `(0, 0)` if `p.isInf` else `(p.x.toLimbs4, p.y.toLimbs4)`).
  - `0x05` (`absorbVestaPoint`): `p : Vesta.Affine` (same 65B canonical layout).
  - Arrays (`absorbVestaArray`, etc.) write `0x10 | elemTag`, label, `arr.size : UInt64 LE`, then each element's raw canonical bytes.
- **Ratcheting & unbiased challenge squeeze**:
  - `ratchet (tr : ByteTranscript) (label : String) : ByteArray × ByteTranscript`:
    Writes `0xFE`, `label.utf8ByteSize : UInt64 LE`, `label.toUTF8` into `tr.state`, finalizes to a 32-byte `seed`, and resets `tr.state` to `Sha256.init` with `"lurk2/nova/tr_ratchet/v1"` (`24B`) + `seed` (`32B`).
  - `squeezeVesta` / `squeezePallas` (`squeezeNonZeroVesta` / `squeezeNonZeroPallas`):
    Calls `ratchet`, then for `ctr = 0, 1, ...` hashes `"lurk2/nova/tr_expand/v01"` (`24B`) + `seed` (`32B`) + `ctr.toUInt64` (`8B LE`), masks the 32-byte output to 255 bits (`byte[31] &&& 0x7f`, LE `Limbs4`), and returns the first sample strictly `< modulus` (and `≠ 0` for `NonZero` variants; fallback after 1024 iterations maps `0 ↦ 1`, unreachable in practice since acceptance probability per try is $> 0.35$, i.e. $1 - 0.65^{1024} \approx 1 - 2^{-635}$).

---

## 5. Zero-Knowledge Random-Instance Folding (`RelaxedNIFS`, `D79`)

### 5.1 Sampling `(U_rand, W_rand)`

Given `shape : R1CSShape F`, commitment key `ck` (of size $\ge \text{shape.minGenerators}$), and randomness `rnd : RandomRelaxedSeed F` containing `W : Array F` (`numAux`), `u : F`, `x : Array F` (`numPub`), and `rW, rE, rT : F`:

1. Set `zRand := R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x`.
2. Compute `ERand[i] := (A zRand)[i] * (B zRand)[i] - rnd.u * (C zRand)[i]` for $i \in [0, \text{numCons})$ in one parallel row pass.
3. Commit `commW := commitBlindedAffine ck rnd.W rnd.rW` and `commE := commitBlindedAffine ck ERand rnd.rE`.
4. Return `U_rand := { commW, commE, u := rnd.u, x := rnd.x }` and `W_rand := { W := rnd.W, E := ERand, rW := rnd.rW, rE := rnd.rE }`.

*(In deterministic `.zero` test mode, `W = 0`, `u = 0`, `x = 0`, `rW = rE = rT = 0`, yielding `ERand = 0` and `U_rand = default`.)*

### 5.2 General Relaxed+Relaxed NIFS (`RelaxedNIFS`)

Given running relaxed pair `(U1, W1)`, second relaxed pair `(U2, W2)` (`U_rand, W_rand`), cross-term blinding `rT`, and `ByteTranscript`:

1. Compute general cross-term `T := computeCrossTermGeneral shape U1.u U2.u z1 z2` ([RelaxedR1CS.lean](../Lurk/Nova/RelaxedR1CS.lean#L250)) and `commT := commitBlindedAffine ck T rT`.
2. Absorb `U1` (`"rnifs_U1_commW"`, `"rnifs_U1_commE"`, `"rnifs_U1_u"`, `"rnifs_U1_x"`), `U2` (`"rnifs_U2_commW"`, `"rnifs_U2_commE"`, `"rnifs_U2_u"`, `"rnifs_U2_x"`), and `commT` (`"rnifs_commT"`) into `tr`, then squeeze non-zero $\rho \in F^\times$ via `squeezeNonZero*` (`"rnifs_rho"`, matching `microsoft/Nova`'s `NIFSRelaxed`).
3. Fold with $\rho$ and $\rho^2$:
   - `W* := W1.W + ρ · W2.W`, `rW* := W1.rW + ρ · W2.rW`
   - `E* := W1.E + ρ · T + ρ² · W2.E`, `rE* := W1.rE + ρ · rT + ρ² · W2.rE`
   - `commW* := U1.commW + [ρ] · U2.commW`
   - `commE* := U1.commE + [ρ] · commT + [ρ²] · U2.commE`
   - `u* := U1.u + ρ · U2.u`, `x* := U1.x + ρ · U2.x`.
4. Proof object `RelaxedNIFSProof` carries `{ U2 : RelaxedR1CSInstance, commT : Affine }`.
   `RelaxedNIFS.verify` checks `isOnCurve` on `U1.commW`, `U1.commE`, `U2.commW`, `U2.commE`, `commT`, checks `U1.x.size == U2.x.size`, derives $\rho$, and returns `U*`.

---

## 6. Relaxed-R1CS Spartan + Shared-Point Batching Sumcheck (`D79`)

### 6.1 Compressed Univariate Round Polynomials (`Lurk/Nova/Sumcheck.lean`)

In round $j$ with current sum claim $S_j = g_j(0) + g_j(1)$, omitting the linear coefficient $c_1$ saves one field element per round:

- **Degree-2 (`UniPolyDeg2 F`)**: $g(X) = c_0 + c_1 X + c_2 X^2$ stored as `(c0, c2 : F)`.
  Given $S_j$, reconstruct $c_1 := S_j - 2 c_0 - c_2$, so $g(0) + g(1) = c_0 + (c_0 + c_1 + c_2) = S_j$ by construction, and $g(r) = c_0 + r (c_1 + r c_2)$.
  From evaluations $(y_0, y_1, y_2) = (g(0), g(1), g(2))$: $c_0 = y_0$ and $c_2 = 2^{-1} (y_2 - 2 y_1 + y_0)$ (using precomputed $2^{-1} = (\text{modulus} + 1) / 2$).
- **Degree-3 (`UniPolyDeg3 F`)**: $g(X) = c_0 + c_1 X + c_2 X^2 + c_3 X^3$ stored as `(c0, c2, c3 : F)`.
  Given $S_j$, reconstruct $c_1 := S_j - 2 c_0 - c_2 - c_3$, and evaluate $g(r) = c_0 + r (c_1 + r (c_2 + r c_3))$.
  From evaluations $(y_0, y_1, y_2, y_3) = (g(0), g(1), g(2), g(3))$ (where at hypercube pair $(a_0, a_1)$, $a(X) = a_0 + X(a_1 - a_0)$ gives $a(2) = 2 a_1 - a_0$ and $a(3) = 3 a_1 - 2 a_0$ with additions only):
  - $c_0 = y_0$,
  - $c_3 = 6^{-1} (y_3 - 3 y_2 + 3 y_1 - y_0)$,
  - $c_2 = 2^{-1} (y_2 - 2 y_1 + y_0) - 3 c_3$.

Each round absorbs `(c0, c2[, c3])` into `ByteTranscript` and squeezes $r_j \in F$, updating $S_{j+1} := g_j(r_j)$.

### 6.2 Stage 1 — Outer Sumcheck ($s_x$ rounds, degree 3)

Given `(shape, U*, W*)` with $M = 2^{s_x}$:

1. **Public statement binding (`SpartanCore.absorbStatement`)**: after checking `shape.isWellFormed`, key length, and `isOnCurve` on `U*.commW` / `U*.commE`, absorb shape dimensions (`"spartan_numCons"`, `"spartan_numAux"`, `"spartan_numPub"` as `UInt64`) and `U*` (`"spartan_U_commW"`, `"spartan_U_commE"`, `"spartan_U_u"`, `"spartan_U_x"`) in $O(1)$ time before squeezing $\tau \in F^{s_x}$ (`"outer_tau"`).
2. Prover builds length-$M$ arrays `eqTau := EqPoly.evals τ`, zero-padded `Az, Bz, Cz` (from `mulVecABC`), and zero-padded `E := padPow2Zero W*.E M`.
3. Run $s_x$-round degree-3 sumcheck on initial claim $S_0 = 0$ for the point-wise cubic comb:
   $$F_{\text{outer}}(q, a, b, c, e) := q \cdot (a \cdot b - u^* \cdot c - e),$$
   folding all five tables via `MLE.bindFirst` after each round challenge $r_{x,j}$.
4. After $s_x$ rounds, the tables have length 1: `vA := Az[0]`, `vB := Bz[0]`, `vC := Cz[0]`, `vE := E[0]`. Prover emits `(outerProof, vA, vB, vC, vE)` and absorbs `(vA, vB, vC, vE)` into `tr`.
5. **Verifier check**: replays `outerProof` from $S_0 = 0$ to obtain $(r_x, e_{\text{outer}})$ and checks:
   $$e_{\text{outer}} == \widetilde{\text{eq}}(\tau, r_x) \cdot (v_A \cdot v_B - u^* \cdot v_C - v_E).$$

### 6.3 Stage 2 — Inner Sumcheck ($s_y = s_w + 1$ rounds, degree 2)

1. Squeeze $r_{\text{in}} \in F$ (`"inner_r"`). Initial claim is $S^{\text{in}}_0 := v_A + r_{\text{in}} v_B + r_{\text{in}}^2 v_C$.
2. Prover computes `eqRx := EqPoly.evals r_x` (length $M$) and accumulates `M_rx : Array F` of length $2 N_W$ in one sparse pass over $A, B, C$ (`M_rx[spartanCol j] += eqRx[i] * coeff`, scaled by $1, r_{\text{in}}, r_{\text{in}}^2$).
3. Run $s_y$-round degree-2 sumcheck on $\sum_{y \in \{0,1\}^{s_y}} M_{r_x}[y] \cdot Z^*_{\text{pad}}[y] = S^{\text{in}}_0$, obtaining $r_y = (r_{y,0}, r'_y) \in F \times F^{s_w}$.
4. Prover computes `vW := MLE.eval W*_pad r'_y`, emits `(innerProof, vW)`, and absorbs `vW` into `tr`.
5. **Verifier check**:
   - Replays `innerProof` from $S^{\text{in}}_0$ to obtain $(r_y, e_{\text{inner}})$ with $r_{y,0} := r_y[0]$ and $r'_y := r_y[1..]$.
   - Computes `eqRx := EqPoly.evals r_x` ($M$) and `eqRy := EqPoly.evals r_y` ($2 N_W$), evaluates $(\widetilde{A}(r_x, r_y), \widetilde{B}(r_x, r_y), \widetilde{C}(r_x, r_y))$ in one parallel sparse pass over `shape.r1cs.{a,b,c}`, computes $v_{UX} := \widetilde{UX^*_{\text{pad}}}(r'_y)$, sets $v_Z := (1 - r_{y,0}) v_W + r_{y,0} v_{UX}$, and checks:
     $$e_{\text{inner}} == \big(\widetilde{A}(r_x, r_y) + r_{\text{in}} \widetilde{B}(r_x, r_y) + r_{\text{in}}^2 \widetilde{C}(r_x, r_y)\big) \cdot v_Z.$$

### 6.4 Stage 3 — Shared-Point Evaluation-Batching Sumcheck ($k = \max(s_x, s_w)$ rounds, degree 2)

To open both `U*.commW` (at $r'_y \in F^{s_w} \mapsto v_W$) and `U*.commE` (at $r_x \in F^{s_x} \mapsto v_E$) in **one** IPA of size $K = 2^k$:

1. Lift both evaluation points to $F^k$ by prepending MSB zeros (Section 3.2):
   $$\hat{r}_W := 0^{k - s_w} \mathbin{+\!\!+} r'_y, \qquad \hat{r}_E := 0^{k - s_x} \mathbin{+\!\!+} r_x.$$
2. Squeeze batching scalar $\beta \in F$ (`"batch_beta"`). Initial claim is $S^{\text{bat}}_0 := v_W + \beta \cdot v_E$.
3. Prover pads $W^*$ and $E^*$ with trailing zeros to length $K$, builds `bW := EqPoly.evals r̂_W` and `bE := EqPoly.evals r̂_E` (length $K$), and runs $k$-round degree-2 sumcheck on:
   $$\sum_{u \in \{0, 1\}^k} \Big( W^*_{\text{pad}}[u] \cdot b_W[u] + \beta \cdot E^*_{\text{pad}}[u] \cdot b_E[u] \Big) = v_W + \beta \cdot v_E,$$
   yielding shared point $r_u \in F^k$ and final values `w_u := W*_pad_bound[0]` and `e_u := E*_pad_bound[0]`.
4. Prover emits `(batchProof, w_u, e_u)` and absorbs `(w_u, e_u)` into `tr`.
5. **Verifier check**: replays `batchProof` from $S^{\text{bat}}_0$ to get $(r_u, e_{\text{batch}})$ and checks:
   $$e_{\text{batch}} == w_u \cdot \widetilde{\text{eq}}(\hat{r}_W, r_u) + \beta \cdot e_u \cdot \widetilde{\text{eq}}(\hat{r}_E, r_u).$$
6. Squeeze combination scalar $\alpha \in F$ (`"ipa_alpha"`). Both prover and verifier form the single combined IPA opening instance of size $K = 2^k$:
   - Commitment: $C := U^*.\text{commW} + [\alpha] \cdot U^*.\text{commE}$
   - Point: $r_u \in F^k$, claimed inner product: $v_u := w_u + \alpha \cdot e_u$
   - Prover witness: $\mathbf{a} := W^*_{\text{pad}} + \alpha \cdot E^*_{\text{pad}} \in F^K$, blinding $r_a := W^*.r_W + \alpha \cdot W^*.r_E$.

---

## 7. Blinded Schnorr ZK-IPA & Single-MSM Verifier (`D79`, `D80`)

Given commitment key `ck` (`gens` $\mathbf{G}$ of length $K = 2^k$, blinding generator $H$), inner-product generator $U_{\text{ipa}}$ (`hashToCurveWithParams` at `ipaInnerProd{Pallas,Vesta}Tag`, `idx = 0`), public `(C, r_u, v_u)`, and prover secret `(a, r_a)` with `C = ⟨a, G⟩ + r_a H` and `⟨a, eq(r_u)⟩ = v_u`:

1. **Generator & statement binding & scaling**:
   Absorb `U_ipa` (`"ipa_U"`), `C` (`"ipa_C"`), `r_u` (`"ipa_r"`, `TranscriptField.absorbArray`), and `v_u` (`"ipa_v"`) into `tr`, squeeze non-zero $w \in F^\times$ (`"ipa_u_scale"`), and set $U' := [w] \cdot U_{\text{ipa}}$.
   Initialize $\mathbf{b} := \text{EqPoly.evals } r_u$ (length $K$).
2. **$k$ Halving Rounds ($j = 0 \dots k - 1$, current length $2 m = 2^{k - j}$)**:
   - Split $\mathbf{a} = (\mathbf{a}_L, \mathbf{a}_R)$, $\mathbf{b} = (\mathbf{b}_L, \mathbf{b}_R)$, $\mathbf{G} = (\mathbf{G}_L, \mathbf{G}_R)$ at midpoint $m$.
   - Compute $c_L := \langle \mathbf{a}_L, \mathbf{b}_R \rangle$ and $c_R := \langle \mathbf{a}_R, \mathbf{b}_L \rangle$.
   - Sample round blindings $r_{L,j}, r_{R,j} \in F$ from `IPARandomness` ($0$ in `.zero` mode) and commit via `msm`:
     $$L_j := \langle \mathbf{a}_L, \mathbf{G}_R \rangle + [c_L] U' + [r_{L,j}] H, \qquad R_j := \langle \mathbf{a}_R, \mathbf{G}_L \rangle + [c_R] U' + [r_{R,j}] H.$$
   - Absorb $(L_j, R_j)$ into `tr`, squeeze non-zero $u_j \in F^\times$ (`"ipa_round"`), and compute $u_j^{-1}$.
   - Update:
     $$\mathbf{a} \leftarrow u_j \mathbf{a}_L + u_j^{-1} \mathbf{a}_R, \quad \mathbf{b} \leftarrow u_j^{-1} \mathbf{b}_L + u_j \mathbf{b}_R, \quad \mathbf{G} \leftarrow u_j^{-1} \mathbf{G}_L + u_j \mathbf{G}_R, \quad r_a \leftarrow r_a + u_j^2 r_{L,j} + u_j^{-2} r_{R,j}.$$
3. **Schnorr Base Opening ($N = 1$)**:
   Now $\mathbf{a} = [a_0]$, $\mathbf{b} = [b_0]$, $\mathbf{G} = [G_0]$, and $P_{\text{final}} := C + [v_u] U' + \sum_{j=0}^{k-1} ([u_j^2] L_j + [u_j^{-2}] R_j) = [a_0](G_0 + [b_0] U') + [r_a] H$.
   - Sample Schnorr nonces $d, s \in F$ from `IPARandomness` ($0$ in `.zero` mode), compute:
     $$R_{\text{schnorr}} := [d](G_0 + [b_0] U') + [s] H,$$
     absorb $R_{\text{schnorr}}$ into `tr`, squeeze $c \in F$ (`"ipa_schnorr"`), and emit:
     $$z_1 := c \cdot a_0 + d, \qquad z_2 := c \cdot r_a + s.$$
   - `IPAProof` consists of `{ L : Array Affine, R : Array Affine, RSchnorr : Affine, z1 : F, z2 : F }` ($2k + 1$ curve points + $2$ scalars).
4. **Fast Single-MSM Verifier (`IPA.verify`)**:
   - Check `L.size == k && R.size == k`, `C.isOnCurve`, `RSchnorr.isOnCurve`, and `isOnCurve` on every $L_j, R_j$.
   - Replay transcript to obtain $w$, $u_0 \dots u_{k-1} \in F^\times$, and $c$.
   - Batch-invert $u_0 \dots u_{k-1}$ in **1 field inversion** (Montgomery batch inversion).
   - Compute $b_0 := \prod_{j=0}^{k-1} \big(u_j^{-1}(1 - r_{u,j}) + u_j r_{u,j}\big)$ in $O(k)$ muls, and expand the $K$ folded generator scalars $s_i = \prod_{j=0}^{k-1} u_j^{\pm 1}$ (`z1`-scaled: $s'_i := z_1 \cdot s_i$) in $K$ muls: start `#[z_1]`, and for $j = 0 \dots k-1$ map `x ↦ (x * u_j⁻¹, x * u_j)`.
   - Compute $G_{\text{acc}} := \text{msmPrepacked}(ck.\text{packedBases}[0..64K], s') = [z_1] G_0$, and verify the projective identity:
     $$[c] C + [c \cdot v_u] U' + \sum_{j=0}^{k-1} \Big([c \cdot u_j^2] L_j + [c \cdot u_j^{-2}] R_j\Big) + R_{\text{schnorr}} \stackrel{?}{=} G_{\text{acc}} + [z_1 \cdot b_0] U' + [z_2] H.$$

---

## 8. Canonical 33-Byte Point-Compressed Binary Serialization (`D83`)

`CompressedSNARK.toBytes` / `ofBytes` uses a fixed, deterministic, non-malleable binary wire format:

- **Header (`12` bytes)**: 8-byte ASCII magic `"LRK2CS01"` + `arity : UInt32 LE`.
- **Scalars (`32` bytes)**: canonical non-Montgomery `toLimbs4` in little-endian byte order (`l0..l3`). Deserialization rejects any 32-byte value $\ge \text{modulus}$ (preventing non-canonical scalar malleability).
- **Compressed Pasta affine points (`33` bytes)**:
  - Byte `0` (`flag`):
    - `0x00`: finite point with **even** canonical $y$ (`(y.toLimbs4.l0 &&& 1) == 0`, matching `sqrtCanonical` per `D46`).
    - `0x01`: finite point with **odd** canonical $y$ (`y ≠ 0` and `(y.toLimbs4.l0 &&& 1) == 1`).
    - `0x80`: canonical point at infinity $\mathcal{O}$ (bytes `1..32` MUST all be `0x00`).
    - Any other `flag` byte is rejected.
  - Bytes `1..32`: canonical 32-byte LE `x`.
  - Deserialization checks `x < modulus`; if `flag == 0x80` requires `x == 0`; otherwise computes `yEven ← (x³ + 5).sqrtCanonical`, rejects if `flag == 0x01 && yEven == 0` (preventing `-0 == +0` malleability), sets `y := if flag == 0x01 then -yEven else yEven`, and returns `⟨x, y, false⟩`.
- **Variable-length arrays**: `len : UInt32 LE` (bounded against expected protocol round counts before allocation to prevent OOM DoS on untrusted inputs) followed by `len` elements.

At `rc = 1` (`s_x = 15, s_w = 15` Primary; `s_x = 14, s_w = 14` Secondary), total proof size is **~10.3 KB** (`~10,290` bytes).

---

## 9. `CompressedSNARK`, Lurk VM, CLI, & Benchmark Interfaces (`D83`)

### 9.1 `Lurk/Nova/CompressedSNARK.lean`

```lean
structure CompressedSNARK (arity : Nat) where
  rU1             : Pallas.RelaxedR1CSInstance
  rU2             : Vesta.RelaxedR1CSInstance
  l_u2            : Vesta.R1CSInstance
  nifsU2          : Vesta.NIFSProof
  zkFoldPrimary   : Pallas.RelaxedNIFSProof
  zkFoldSecondary : Vesta.RelaxedNIFSProof
  snarkPrimary    : Pallas.RelaxedR1CSSNARK
  snarkSecondary  : Vesta.RelaxedR1CSSNARK
  zi              : Vector VestaFp arity
  ri1             : VestaFp
  ri2             : PallasFp

namespace CompressedSNARK
def prove (pp : PublicParams arity UserH) (recSnark : RecursiveSNARK arity)
    (rand : CompressRandomness := CompressRandomness.zero) :
    Except String (CompressedSNARK arity)
def proveIO (pp : PublicParams arity UserH) (recSnark : RecursiveSNARK arity) :
    IO (Except String (CompressedSNARK arity))
def verify (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) :
    Except String (Vector VestaFp arity)
def verifyChecked (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) :
    Except String (Vector VestaFp arity)
def toBytes (proof : CompressedSNARK arity) : ByteArray
def ofBytes (arity : Nat) (bytes : ByteArray) : Except String (CompressedSNARK arity)
end CompressedSNARK
```

`CompressedSNARK.prove` takes `rand : CompressRandomness` (carrying `rTnifsU2 : PallasFp` for blinding `nifsU2.commT`, plus per-curve `RandomRelaxedSeed` and `IPARandomness`), folds `(rU2, rW2)` with `(l_u2, l_w2)` via `Vesta.NIFS.proveChecked … rand.rTnifsU2`, initializes `trBase` (`CompressedSNARK.initTranscript`, absorbing `VestaFp.ofNat numSteps` without `UInt64` truncation), and forks `"curve_branch"` `0` (Primary) and `1` (Secondary) (`D84`) for concurrent `Task.spawn` proving. `CompressedSNARK.proveIO` additionally rejects unblinded IVC inputs (`ri1 == 0 || ri2 == 0 || rW1.rW == 0 || l_w2.rW == 0`) before sampling fresh OS randomness.

`CompressedSNARK.verify` performs the exact same IVC structural, `D39` no-wrap, curve-membership, and `ivcHashPrimary` / `ivcHashSecondary` checks as `RecursiveSNARK.verify` ([IVC.lean](../Lurk/Nova/IVC.lean#L477-L513)), folds `rU2' ← Vesta.NIFS.verify pp.digest.primary proof.rU2 proof.l_u2 proof.nifsU2`, initializes the shared `ByteTranscript` and forks `"curve_branch"` `0`/`1` (`D84`), verifies `zkFoldPrimary` (`rU1 → U1*`) and `zkFoldSecondary` (`rU2' → U2*`), verifies `snarkPrimary` and `snarkSecondary` (parallelizing Primary and Secondary sparse matrix evaluations + IPA MSMs via `Task.spawn`), and returns `.ok proof.zi`. `verifyChecked` additionally validates `pp.isValidForCompression` (including `pp.arity < UInt32.size`).

### 9.2 `Lurk/VM/StepCircuit.lean` & `Lurk/CLI.lean`

- `LurkCompressedProof`: public witness-free bundle `{ snark : Nova.CompressedSNARK 6, z0 : Vector VestaFp 6, zOut : Vector VestaFp 6, numCycles : Nat }` with `toBytes` / `ofBytes` (`numCycles < UInt64.size` enforced in `verify`, `compressProof{,IO}`, and `verifyCompressed{,Error}Claim{,Checked}` to match `toBytes`'s 8-byte LE `numCycles`).
- `proveTraceWithBlinding (pp) (trace) (schedule : Nat → Nova.BlindingSchedule)` + `proveCompressedIO` / `proveCompressedWithRCIO` (sampling fresh `BlindingSchedule.sampleIO` per cycle and `CompressedSNARK.proveIO`; `compressProofIO` rejects unblinded `LurkProof` inputs with `ri1 == 0 || ri2 == 0 || rW1.rW == 0 || l_w2.rW == 0`).
- Claim-bound verifiers (`D68`):
  - `verifyCompressedClaim (pp) (proof : LurkCompressedProof) (expr : Lang.Expr) (v : Lang.Val) : Bool`
  - `verifyCompressedClaimChecked (pp) (proof : LurkCompressedProof) (expr : Lang.Expr) (v : Lang.Val) : Except String Unit`
  - `verifyCompressedErrorClaim{,Checked}` for deterministic `State.errorState` claims.
- CLI (`Lurk/CLI.lean`):
  - Add `--compress` flag to `prove`, `eval`, and root `lurk` commands, plus REPL `!(prove-compressed <expr>)`.
  - Output adds `Compress    : prove=<ms> ms, verify=<ms> ms, size=<bytes> B` and verifies via `verifyCompressedClaim` / `verifyCompressedErrorClaim`.

### 9.3 Benchmarks (`docs/benchmarks.md`)

- `Tests/NovaBench.lean`: `CompressedSNARK.prove`, `CompressedSNARK.verify`, and `toBytes.size` on `cubicStep`.
- `Tests/LurkBench.lean` & `bench/lurk_beta_compare.rs`: measure `compress` latency, `compressed_verify` latency, and serialized proof size across all 5 Lurk workloads (`fib-3`, `go-base-10-1`, `func-comm`, `minroot-vdf-1`, `sha256-mix-1`) at `rc = 1` and `rc = 10` side-by-side with `lurk-beta`'s `NovaProver` `CompressedSNARK`.

---

## 10. Formal Verification Blueprint (`proofs/`, `D82`) & Implementation Plan

### 10.1 Key Theorem Targets in `proofs/LurkProofs/`

1. **`Nova/MLE.lean`**:
   - `EqPoly.evals_get_bool`: on Boolean hypercube index $i$, `(EqPoly.evals b)[i] = if i == bitsToIdx b then 1 else 0`, and `∑ x, EqPoly.eval r x = 1`.
   - `MLE.eval_bindFirst`: `MLE.eval (MLE.bindFirst v r0) rRest = MLE.eval v (#[r0] ++ rRest)`.
   - `MLE.eval_splitZ` & `MLE.sparseMat_sum_eq`: algebraic equivalence of Spartan's outer/inner matrix reductions and split-`Z` reconstruction.
2. **`Nova/Sumcheck.lean`**:
   - `Sumcheck.proveDeg2_complete` & `Sumcheck.proveDeg3_complete`: honest provers pass `Sumcheck.verify` and yield true multilinear evaluations at `r`.
   - `Sumcheck.soundness_step_disjunct`: if claimed initial sum $\ne$ true hypercube sum and final oracle check holds, $\exists j < s$, the prover's degree-$d$ round polynomial $g_j \ne s_j$ agrees with the true partial-sum polynomial $s_j$ at challenge $r_j$.
3. **`Nova/RelaxedR1CS.lean` & `Nova/RelaxedNIFS.lean`**:
   - `{Pallas,Vesta}.{isSatPadded,isSatRelaxedPadded}`: length-`shape.ipaKeySize` Pedersen openings paired with `SatConstraints`/`SatRelaxedConstraints` on the `extract 0 shape.numAux` / `extract 0 shape.numCons` prefixes (matching `microsoft/Nova`'s `S.pad()`), with upward lifts `{isSat_to_isSatPadded,isSatRelaxed_to_isSatRelaxedPadded}` and machine-checked `U_slack` non-vacuity (`isSatRelaxedPadded_slack_nonvacuous{,_of_generators}`).
   - `RelaxedNIFS.prove_complete`: under `PedersenHomomorphic ck`, folding any satisfying `(U1, W1)` with `sampleRandomSatisfyingRelaxed` yields a satisfying `(U*, W*)` accepted by `RelaxedNIFS.verify`.
   - `RelaxedNIFS.extract_of_three_challenges` & `extract_of_three_challenges_padded`: 3 distinct non-zero challenges $(\rho_0, \rho_1, \rho_2)$ with satisfying (or padded-satisfying) folded witnesses extract valid witnesses for both `U1` and `U2` (or a concrete `PedersenCollision ck`) via $3 \times 3$ Vandermonde inversion.
   - `RelaxedNIFS.otp_bijection`: for every secret `(W1, U1)` and $\rho \neq 0$, `(W_rand, u_rand, x_rand, rW_rand, rT_rand) ↦ (W*, u*, x*, rW*, rE*)` (at any fixed `rE_rand`) is a bijection on $F^{n_{\text{aux}} + 1 + n_{\text{pub}} + 2}$.
4. **`Nova/IPA.lean`, `Nova/IVC.lean`, `Nova/CompressedSNARK.lean`, & `VM/CompressedComposition.lean`**:
   - `IPA.prove_complete` & `Spartan.prove_complete`: algebraic completeness over `Pallas` and `Vesta` via `PedersenBridge`.
   - `CompressedSNARK.verify_eq_ok_iff` & `CompressedSNARK.prove_complete_of_generators` (generalized to arbitrary `rand.rTnifsU2`).
   - `CompressedSNARK.verify_sound`: parameterized by scoped padded `RelaxedR1CSSNARKExtractor pp` and `CompressedNIFSExtractor pp`, unwinding `U1* → rU1` and `U2* → rU2' → (rU2, l_u2)` through `unwindIVCPadded_sound` (`StepChain` $\lor$ concrete `PrimaryHashCollision` / `SecondaryHashCollision`).
   - `lurk{MultiStep,Step}_verifyCompressed{,Error}Claim{,Checked}_{sound,complete}`: end-to-end `BigStep` soundness (via `CompressedNIFSExtractor pp`, up to finite-query `HasLane1Collision` / `StepOpensOpaqueCompound`) and completeness (with zero `PedersenHomomorphic` hypotheses).

*(Probabilistic Schwartz-Zippel bounds and $2^{\log N}$-transcript IPA rewinding trees are deferred to `E9` per `D60`/`D82`.)*

### 10.2 Modular Commit Plan (`E8a`–`E8e`)

1. **`E8a` — `MLE` / `EqPoly`, `ByteTranscript`, & `Sumcheck` (`Lurk/Nova/{Transcript,MLE,Sumcheck}.lean` + `Tests/NovaSumcheck.lean`)**: self-contained polynomial, Fiat-Shamir, and degree-2/degree-3 sumcheck primitives with positive and negative tests.
2. **`E8b` — Power-of-two sizing, `DomainTag` `U_ipa`, & Blinded Schnorr ZK-IPA (`Lurk/Gadgets/DomainTag.lean`, `Lurk/Nova/{RelaxedR1CS,IVC,IPA}.lean` + `Tests/NovaIPA.lean`)**: `ipaKeySize` setup upgrade (updating `setupWithAdvice_compiled` in `proofs/`), `U_ipa` derivation, and single-MSM ZK-IPA over Pallas and Vesta.
3. **`E8c` — ZK `RelaxedNIFS`, `Spartan`, & `CompressedSNARK` (`Lurk/Nova/{RelaxedNIFS,Spartan,CompressedSNARK}.lean` + `Tests/NovaCompressed.lean`)**: random-instance ZK folding, Relaxed-R1CS Spartan SNARK, cycle-of-curves `CompressedSNARK`, and 33-byte point-compressed `toBytes`/`ofBytes`.
4. **`E8d` — Lurk `LurkCompressedProof`, CLI `--compress`, & Benchmarks (`Lurk/VM/StepCircuit.lean`, `Lurk/CLI.lean`, `Tests/{LurkCompressed,NovaBench,LurkBench}.lean`, `bench/lurk_beta_compare.rs`, `docs/benchmarks.md`)**: per-cycle random IVC blinding, claim-bound compressed verifiers, CLI/REPL flags, and benchmark comparison against `lurk-beta`.
5. **`E8e` — Formal `proofs/` Suite (`proofs/LurkProofs/Nova/{MLE,Sumcheck,RelaxedNIFS,IPA,CompressedSNARK}.lean`, `VM/CompressedComposition.lean`)**: full algebraic completeness, `RelaxedNIFS` 3-challenge extraction + OTP bijection, and end-to-end Lurk `verifyCompressedClaim*` ↔ `BigStep` theorems (zero `sorry`, standard Lean axioms only).
