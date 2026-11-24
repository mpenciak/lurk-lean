module

public import Lurk.Nova.RelaxedR1CS
public import Lurk.Gadgets.NovaFold

/-!
# Native Nova Non-Interactive Folding Scheme (NIFS) on the Pallas/Vesta Cycle

Implements native NIFS `prove` and `verify` on BOTH sides of the Pallas/Vesta cycle
(docs/decisions.md, D17, D18, D37, D39, D49, D50), matching the in-circuit verifier
`cycleNovaNIFSVerifyCheckedCompact` (`Lurk/Gadgets/NovaFold.lean`) **bit-for-bit**:

- **Pallas side (`Lurk.Nova.Pallas.NIFS`)**: folds Primary circuits over `VestaFp` (`𝔽_q`) whose
  commitments lie on Pallas (coordinates in `PallasFp`, `𝔽_p`). Because the corresponding in-circuit
  verifier runs inside the Secondary circuit over `PallasFp` (non-native modulus `m = Pasta.q`),
  the Fiat-Shamir SAFE Poseidon transcript runs over **`PallasFp`** (`Lurk.Pallas.poseidonT3Params`),
  absorbs `ppDigest`, `U1`, `u2`, `commT` (`14 + 2 * arity * 4 = 30` elements for `arity = 2`),
  squeezes `rFull : PallasFp`, truncates to its low `128` bits (`rNat = rFull.toNat % 2^128`), and
  lifts `r := VestaFp.ofNat rNat` to fold `(commW, commE, u, x)` and `(W, E, rW, rE)`.

- **Vesta side (`Lurk.Nova.Vesta.NIFS`)**: exact dual for Secondary circuits over `PallasFp` (`𝔽_p`)
  whose commitments lie on Vesta (coordinates in `VestaFp`, `𝔽_q`). The in-circuit verifier runs
  inside the Primary circuit over `VestaFp` (non-native modulus `m = Pasta.p`), so the SAFE Poseidon
  transcript runs over **`VestaFp`** (`Lurk.Vesta.poseidonT3Params`), squeezes `rFull : VestaFp`,
  truncates to its low `128` bits, and lifts `r := PallasFp.ofNat rNat`.

Blinding scalars (`rW`, `rE`, `rT`) are supported throughout with deterministic `rT := 0` default
(D50). `verify` enforces curve membership (and canonical infinity encoding) on all four commitment
points, public-input arity agreement, and the cycle `u` no-wrap invariant
(`U1.u.toNat + 2^128 < min(Pasta.p, Pasta.q)`).
-/

@[expose] public section

namespace Lurk.Nova

/-! ## Standard cycle-aware NIFS parameters (matching `cycleNovaNIFSVerifyCheckedCompact`) -/

/-- Default public-input arity for Nova IVC augmented circuits (`(X[0], X[1])`). -/
def nifsArity : Nat := 2

/-- Number of 64-bit limbs encoding a 255-bit Pasta scalar as a non-native integer. -/
def nifsLimbs : Nat := 4

/-- Bit width of each non-native limb (`4 * 64 = 256 ≥ 255`). -/
def nifsLimbWidth : Nat := 64

/-- Carry width for `limbsMulAddMod` (`k = 4, w = 64` → `cw = 66`). -/
def nifsCarryWidth : Nat := 66

/-- Canonical bit width of full Pasta field elements (`p, q < 2^255`). -/
def nifsFullBits : Nat := 255

/-- Bit width of the truncated NIFS folding challenge (`128` bits). -/
def nifsChallBits : Nat := 128

/-- Sponge rate for `t = 3` Neptune Poseidon (`rate = 2`). -/
def nifsRate : Nat := 2

/-- `Pasta.q` (Pallas scalar modulus) encoded as `Limbs 4 PallasFp` for the Secondary verifier. -/
def qLimbsInPallasFp : Limbs 4 PallasFp :=
  natToLimbs nifsLimbs nifsLimbWidth Pasta.q

/-- `Pasta.p` (Vesta scalar modulus) encoded as `Limbs 4 VestaFp` for the Primary verifier. -/
def pLimbsInVestaFp : Limbs 4 VestaFp :=
  natToLimbs nifsLimbs nifsLimbWidth Pasta.p

/-! ## Pallas-side NIFS (`VestaFp` circuits, Pallas commitments, `PallasFp` transcript) -/

namespace Pallas

/-- Native NIFS folding proof on Pallas: the blinded Pedersen commitment `commT` to the cross-term
vector `T`. -/
structure NIFSProof where
  commT : Lurk.Pallas.Affine
  deriving DecidableEq, Inhabited

/-- Convert native Pallas folding inputs `(ppDigest, U1, u2, commT)` into the in-circuit
`CycleNovaNIFSInput arity 4 PallasFp` consumed by `cycleNovaNIFSVerify` /
`cycleNovaNIFSVerifyCheckedCompact` (running inside the Secondary circuit over `PallasFp`). -/
def toCycleNIFSInputWith (arity : Nat) (ppDigest : PallasFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Pallas.Affine) :
    CycleNovaNIFSInput arity 4 PallasFp :=
  ⟨ppDigest, U1.toCycleInstanceWith arity, u2.toCycleInstanceWith arity, commT.toCurvePoint⟩

/-- Convert native Pallas folding inputs with standard Nova IVC arity `2` into
`CycleNovaNIFSInput 2 4 PallasFp`. -/
def toCycleNIFSInput (ppDigest : PallasFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Pallas.Affine) :
    CycleNovaNIFSInput 2 4 PallasFp :=
  toCycleNIFSInputWith nifsArity ppDigest U1 u2 commT

namespace NIFS

/-- Derive the full-field Fiat-Shamir challenge `rFull : PallasFp` (before 128-bit truncation)
using the SAFE pattern-bound Neptune Poseidon transcript (`t = 3`, `rate = 2`,
`DomainTag.novaCycleNIFSIOPattern (14 + 2 * arity * 4)`, `DomainTag.novaCycleNIFSDomainSep`)
matching `cycleNovaNIFSChallengeWith` bit-for-bit. `ppDigest` is absorbed first (D18, D37). -/
def challengeFull (ppDigest : PallasFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (commT : Lurk.Pallas.Affine) : PallasFp :=
  let arity := U1.x.size
  let inp : CycleNovaNIFSInput arity 4 PallasFp :=
    toCycleNIFSInputWith arity ppDigest U1 u2 commT
  cycleNovaNIFSChallengeWith (rate := nifsRate) (by decide)
    (poseidonPerm Lurk.Pallas.poseidonT3Params) inp

/-- Derive the truncated `128`-bit folding challenge `r : VestaFp` (`r.toNat = rFull.toNat % 2^128`)
used to fold Pallas commitments and `VestaFp` witnesses/instances. -/
def challenge (ppDigest : PallasFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (commT : Lurk.Pallas.Affine) : VestaFp :=
  let rFull := challengeFull ppDigest U1 u2 commT
  VestaFp.ofNat (rFull.toNat % 2 ^ nifsChallBits)

/-- Prove a NIFS folding step on the Pallas side (folding a fresh `VestaFp` R1CS pair `(u2, W2)`
into a running relaxed pair `(U1, W1)` with cross-term blinding scalar `rT`, defaulting to `0`
per D50). Returns `(proof, U', W')`.

Preconditions: `shape.isWellFormed`, `shape.minGenerators ≤ ck.gens.size`,
`W1.W.size == shape.numAux`, `W1.E.size == shape.numCons`, `W2.W.size == shape.numAux`,
`U1.x.size == shape.numPub`, `u2.x.size == shape.numPub` (use `proveChecked` to enforce,
AUD-21). -/
def prove (ppDigest : PallasFp) (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness VestaFp)
    (u2 : R1CSInstance) (W2 : R1CSWitness VestaFp)
    (rT : VestaFp := 0) :
    NIFSProof × RelaxedR1CSInstance × RelaxedR1CSWitness VestaFp :=
  let (T, commT) := commitT shape ck U1 W1 u2 W2 rT
  let r := challenge ppDigest U1 u2 commT
  let uTask : Task RelaxedR1CSInstance :=
    Task.spawn fun _ => RelaxedR1CSInstance.fold U1 u2 commT r
  let W' := RelaxedR1CSWitness.fold W1 W2 T rT r
  ({ commT }, uTask.get, W')

/-- Checked NIFS folding prover on the Pallas side enforcing shape well-formedness, sufficient
Pedersen commitment generators (`shape.minGenerators ≤ ck.gens.size`), matching witness vector
lengths (`W1.W.size == shape.numAux`, `W1.E.size == shape.numCons`, `W2.W.size == shape.numAux`),
and matching public-input arities (`U1.x.size == shape.numPub`, `u2.x.size == shape.numPub`) before
committing `T` and folding `(U1, W1)` with `(u2, W2)` (AUD-21). -/
def proveChecked (ppDigest : PallasFp) (shape : R1CSShape VestaFp)
    (ck : Lurk.Pallas.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness VestaFp)
    (u2 : R1CSInstance) (W2 : R1CSWitness VestaFp)
    (rT : VestaFp := 0) :
    Except String (NIFSProof × RelaxedR1CSInstance × RelaxedR1CSWitness VestaFp) := do
  if !shape.isWellFormed then
    throw "Pallas NIFS.proveChecked: R1CS shape is not well-formed"
  if shape.minGenerators > ck.gens.size then
    throw s!"Pallas NIFS.proveChecked: undersized commitment key ({ck.gens.size} < {shape.minGenerators})"
  if W1.W.size != shape.numAux then
    throw s!"Pallas NIFS.proveChecked: running W1.W length mismatch ({W1.W.size} vs {shape.numAux})"
  if W1.E.size != shape.numCons then
    throw s!"Pallas NIFS.proveChecked: running W1.E length mismatch ({W1.E.size} vs {shape.numCons})"
  if W2.W.size != shape.numAux then
    throw s!"Pallas NIFS.proveChecked: fresh W2.W length mismatch ({W2.W.size} vs {shape.numAux})"
  if U1.x.size != shape.numPub then
    throw s!"Pallas NIFS.proveChecked: running U1.x length mismatch ({U1.x.size} vs {shape.numPub})"
  if u2.x.size != shape.numPub then
    throw s!"Pallas NIFS.proveChecked: fresh u2.x length mismatch ({u2.x.size} vs {shape.numPub})"
  let (T, commT) ← commitTChecked shape ck U1 W1 u2 W2 rT
  let r := challenge ppDigest U1 u2 commT
  let uTask : Task (Except String RelaxedR1CSInstance) :=
    Task.spawn fun _ => RelaxedR1CSInstance.foldChecked U1 u2 commT r
  let W' ← RelaxedR1CSWitness.foldChecked W1 W2 T rT r
  let U' ← uTask.get
  pure ({ commT }, U', W')

/-- Verify a NIFS folding proof on the Pallas side.
Checks:
1. All four commitment points (`U1.commW`, `U1.commE`, `u2.commW`, `proof.commT`) lie on Pallas
   with canonical infinity encoding (`Affine.isOnCurve`).
2. `U1.x.size == u2.x.size` (matching public-input arity).
3. `U1.u.toNat + 2^128 < min(Pasta.p, Pasta.q)` (cycle `u` no-wrap invariant, D39).

Returns the folded `RelaxedR1CSInstance`, bit-for-bit agreeing with `cycleNovaNIFSVerify` and
`cycleNovaNIFSVerifyCheckedCompact` over `PallasFp`. -/
def verify (ppDigest : PallasFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (proof : NIFSProof) : Except String RelaxedR1CSInstance := do
  if !U1.commW.isOnCurve then
    throw "Pallas NIFS.verify: running commW is not a valid curve point"
  if !U1.commE.isOnCurve then
    throw "Pallas NIFS.verify: running commE is not a valid curve point"
  if !u2.commW.isOnCurve then
    throw "Pallas NIFS.verify: fresh commW is not a valid curve point"
  if !proof.commT.isOnCurve then
    throw "Pallas NIFS.verify: cross-term commT is not a valid curve point"
  if U1.x.size != u2.x.size then
    throw s!"Pallas NIFS.verify: public input arity mismatch ({U1.x.size} vs {u2.x.size})"
  if U1.u.toNat + 2 ^ nifsChallBits >= min Pasta.p Pasta.q then
    throw "Pallas NIFS.verify: running scalar u violates cycle no-wrap bound"
  let r := challenge ppDigest U1 u2 proof.commT
  pure (RelaxedR1CSInstance.fold U1 u2 proof.commT r)

end NIFS

end Pallas

/-! ## Vesta-side NIFS (`PallasFp` circuits, Vesta commitments, `VestaFp` transcript) -/

namespace Vesta

/-- Native NIFS folding proof on Vesta: the blinded Pedersen commitment `commT` to the cross-term
vector `T`. -/
structure NIFSProof where
  commT : Lurk.Vesta.Affine
  deriving DecidableEq, Inhabited

/-- Convert native Vesta folding inputs `(ppDigest, U1, u2, commT)` into the in-circuit
`CycleNovaNIFSInput arity 4 VestaFp` consumed by `cycleNovaNIFSVerify` /
`cycleNovaNIFSVerifyCheckedCompact` (running inside the Primary circuit over `VestaFp`). -/
def toCycleNIFSInputWith (arity : Nat) (ppDigest : VestaFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Vesta.Affine) :
    CycleNovaNIFSInput arity 4 VestaFp :=
  ⟨ppDigest, U1.toCycleInstanceWith arity, u2.toCycleInstanceWith arity, commT.toCurvePoint⟩

/-- Convert native Vesta folding inputs with standard Nova IVC arity `2` into
`CycleNovaNIFSInput 2 4 VestaFp`. -/
def toCycleNIFSInput (ppDigest : VestaFp)
    (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Vesta.Affine) :
    CycleNovaNIFSInput 2 4 VestaFp :=
  toCycleNIFSInputWith nifsArity ppDigest U1 u2 commT

namespace NIFS

/-- Derive the full-field Fiat-Shamir challenge `rFull : VestaFp` (before 128-bit truncation)
using the SAFE pattern-bound Neptune Poseidon transcript (`t = 3`, `rate = 2`,
`DomainTag.novaCycleNIFSIOPattern (14 + 2 * arity * 4)`, `DomainTag.novaCycleNIFSDomainSep`)
matching `cycleNovaNIFSChallengeWith` bit-for-bit. `ppDigest` is absorbed first (D18, D37). -/
def challengeFull (ppDigest : VestaFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (commT : Lurk.Vesta.Affine) : VestaFp :=
  let arity := U1.x.size
  let inp : CycleNovaNIFSInput arity 4 VestaFp :=
    toCycleNIFSInputWith arity ppDigest U1 u2 commT
  cycleNovaNIFSChallengeWith (rate := nifsRate) (by decide)
    (poseidonPerm Lurk.Vesta.poseidonT3Params) inp

/-- Derive the truncated `128`-bit folding challenge `r : PallasFp` (`r.toNat = rFull.toNat % 2^128`)
used to fold Vesta commitments and `PallasFp` witnesses/instances. -/
def challenge (ppDigest : VestaFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (commT : Lurk.Vesta.Affine) : PallasFp :=
  let rFull := challengeFull ppDigest U1 u2 commT
  PallasFp.ofNat (rFull.toNat % 2 ^ nifsChallBits)

/-- Prove a NIFS folding step on the Vesta side (folding a fresh `PallasFp` R1CS pair `(u2, W2)`
into a running relaxed pair `(U1, W1)` with cross-term blinding scalar `rT`, defaulting to `0`
per D50). Returns `(proof, U', W')`.

Preconditions: `shape.isWellFormed`, `shape.minGenerators ≤ ck.gens.size`,
`W1.W.size == shape.numAux`, `W1.E.size == shape.numCons`, `W2.W.size == shape.numAux`,
`U1.x.size == shape.numPub`, `u2.x.size == shape.numPub` (use `proveChecked` to enforce,
AUD-21). -/
def prove (ppDigest : VestaFp) (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness PallasFp)
    (u2 : R1CSInstance) (W2 : R1CSWitness PallasFp)
    (rT : PallasFp := 0) :
    NIFSProof × RelaxedR1CSInstance × RelaxedR1CSWitness PallasFp :=
  let (T, commT) := commitT shape ck U1 W1 u2 W2 rT
  let r := challenge ppDigest U1 u2 commT
  let uTask : Task RelaxedR1CSInstance :=
    Task.spawn fun _ => RelaxedR1CSInstance.fold U1 u2 commT r
  let W' := RelaxedR1CSWitness.fold W1 W2 T rT r
  ({ commT }, uTask.get, W')

/-- Checked NIFS folding prover on the Vesta side enforcing shape well-formedness, sufficient
Pedersen commitment generators (`shape.minGenerators ≤ ck.gens.size`), matching witness vector
lengths (`W1.W.size == shape.numAux`, `W1.E.size == shape.numCons`, `W2.W.size == shape.numAux`),
and matching public-input arities (`U1.x.size == shape.numPub`, `u2.x.size == shape.numPub`) before
committing `T` and folding `(U1, W1)` with `(u2, W2)` (AUD-21). -/
def proveChecked (ppDigest : VestaFp) (shape : R1CSShape PallasFp)
    (ck : Lurk.Vesta.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness PallasFp)
    (u2 : R1CSInstance) (W2 : R1CSWitness PallasFp)
    (rT : PallasFp := 0) :
    Except String (NIFSProof × RelaxedR1CSInstance × RelaxedR1CSWitness PallasFp) := do
  if !shape.isWellFormed then
    throw "Vesta NIFS.proveChecked: R1CS shape is not well-formed"
  if shape.minGenerators > ck.gens.size then
    throw s!"Vesta NIFS.proveChecked: undersized commitment key ({ck.gens.size} < {shape.minGenerators})"
  if W1.W.size != shape.numAux then
    throw s!"Vesta NIFS.proveChecked: running W1.W length mismatch ({W1.W.size} vs {shape.numAux})"
  if W1.E.size != shape.numCons then
    throw s!"Vesta NIFS.proveChecked: running W1.E length mismatch ({W1.E.size} vs {shape.numCons})"
  if W2.W.size != shape.numAux then
    throw s!"Vesta NIFS.proveChecked: fresh W2.W length mismatch ({W2.W.size} vs {shape.numAux})"
  if U1.x.size != shape.numPub then
    throw s!"Vesta NIFS.proveChecked: running U1.x length mismatch ({U1.x.size} vs {shape.numPub})"
  if u2.x.size != shape.numPub then
    throw s!"Vesta NIFS.proveChecked: fresh u2.x length mismatch ({u2.x.size} vs {shape.numPub})"
  let (T, commT) ← commitTChecked shape ck U1 W1 u2 W2 rT
  let r := challenge ppDigest U1 u2 commT
  let uTask : Task (Except String RelaxedR1CSInstance) :=
    Task.spawn fun _ => RelaxedR1CSInstance.foldChecked U1 u2 commT r
  let W' ← RelaxedR1CSWitness.foldChecked W1 W2 T rT r
  let U' ← uTask.get
  pure ({ commT }, U', W')

/-- Verify a NIFS folding proof on the Vesta side.
Checks:
1. All four commitment points (`U1.commW`, `U1.commE`, `u2.commW`, `proof.commT`) lie on Vesta
   with canonical infinity encoding (`Affine.isOnCurve`).
2. `U1.x.size == u2.x.size` (matching public-input arity).
3. `U1.u.toNat + 2^128 < min(Pasta.p, Pasta.q)` (cycle `u` no-wrap invariant, D39).

Returns the folded `RelaxedR1CSInstance`, bit-for-bit agreeing with `cycleNovaNIFSVerify` and
`cycleNovaNIFSVerifyCheckedCompact` over `VestaFp`. -/
def verify (ppDigest : VestaFp) (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance)
    (proof : NIFSProof) : Except String RelaxedR1CSInstance := do
  if !U1.commW.isOnCurve then
    throw "Vesta NIFS.verify: running commW is not a valid curve point"
  if !U1.commE.isOnCurve then
    throw "Vesta NIFS.verify: running commE is not a valid curve point"
  if !u2.commW.isOnCurve then
    throw "Vesta NIFS.verify: fresh commW is not a valid curve point"
  if !proof.commT.isOnCurve then
    throw "Vesta NIFS.verify: cross-term commT is not a valid curve point"
  if U1.x.size != u2.x.size then
    throw s!"Vesta NIFS.verify: public input arity mismatch ({U1.x.size} vs {u2.x.size})"
  if U1.u.toNat + 2 ^ nifsChallBits >= min Pasta.p Pasta.q then
    throw "Vesta NIFS.verify: running scalar u violates cycle no-wrap bound"
  let r := challenge ppDigest U1 u2 proof.commT
  pure (RelaxedR1CSInstance.fold U1 u2 proof.commT r)

end NIFS

end Vesta

end Lurk.Nova
