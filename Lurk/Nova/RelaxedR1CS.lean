module

public import Lurk.Circuit.Compile
public import Lurk.Curve.Pedersen
public import Lurk.Gadgets.NovaFold

/-!
# Native Relaxed R1CS for Nova on the Pallas/Vesta Cycle

Implements Nova's native Relaxed R1CS shapes, witnesses, cross-term computation, blinded Pedersen
instances, folding arithmetic, satisfiability checks, and lossless conversions to in-circuit
`CycleR1CSInstance` / `CycleRelaxedR1CSInstance` (docs/decisions.md D49, D50).

## Variable Layout

Matching `Lurk/Circuit/Compile.lean` (`R1CS.assemble aux pub = (aux.push 1) ++ pub`), a relaxed
variable vector has the Nova layout `z = (W, u, X)`:
- `W` (`numAux` elements): auxiliary / private witness variables,
- `u` (1 element): relaxation scalar (`u = 1` for a standard R1CS instance),
- `X` (`numPub` elements): public inputs.

A relaxed instance-witness pair satisfies `(A z) ∘ (B z) = u · (C z) + E`, together with blinded
Pedersen commitments `commW = Commit(ck, W, rW)` and `commE = Commit(ck, E, rE)` (D50).

## Pallas / Vesta Curve-Cycle Pairing

- **`Lurk.Nova.Pallas`** (Primary circuits): R1CS constraints and witnesses live over `VestaFp`
  (`𝔽_q`, Pallas's scalar field), commitments are points on `Lurk.Pallas` with affine coordinates
  in `PallasFp` (`𝔽_p`), and in-circuit cycle instances live over `PallasFp` (for the Secondary
  verifier circuit).
- **`Lurk.Nova.Vesta`** (Secondary circuits): R1CS constraints and witnesses live over `PallasFp`
  (`𝔽_p`, Vesta's scalar field), commitments are points on `Lurk.Vesta` with affine coordinates
  in `VestaFp` (`𝔽_q`), and in-circuit cycle instances live over `VestaFp` (for the Primary
  verifier circuit).
-/

@[expose] public section

namespace Lurk.Nova

/-! ## Field-Generic Relaxed R1CS Shapes, Cross-Terms, and Witnesses -/

/-- Wrapper around a compiled `R1CS F` shape providing Nova Relaxed R1CS operations. -/
structure R1CSShape (F : Type) where
  r1cs : R1CS F

namespace R1CSShape

variable {F H : Type}

/-- Wrap an existing `R1CS F`. -/
@[inline] def ofR1CS (r1cs : R1CS F) : R1CSShape F := ⟨r1cs⟩

/-- Extract the `R1CSShape` from a compiled circuit. -/
@[inline] def ofCompiled (c : Compiled F H) : R1CSShape F := ⟨c.shape⟩

/-- Number of R1CS constraints (`m`). -/
@[inline] def numCons (s : R1CSShape F) : Nat := s.r1cs.numConstraints

/-- Number of auxiliary witness variables (`|W|`). -/
@[inline] def numAux (s : R1CSShape F) : Nat := s.r1cs.numAux

/-- Number of public inputs (`|X|`). -/
@[inline] def numPub (s : R1CSShape F) : Nat := s.r1cs.numPub

/-- Total length of the variable vector `z = (W, u, X)`. -/
@[inline] def numVars (s : R1CSShape F) : Nat := s.r1cs.numVars

/-- Minimum number of Pedersen message generators required to commit to both `W` and `E`. -/
@[inline] def minGenerators (s : R1CSShape F) : Nat := max s.numAux s.numCons

/-- Check that `A`, `B`, and `C` have identical row counts. -/
@[inline] def isWellFormed (s : R1CSShape F) : Bool :=
  s.r1cs.a.size == s.r1cs.b.size && s.r1cs.a.size == s.r1cs.c.size

/-- Assemble the relaxed variable vector `z = (W, u, X)`. -/
@[inline] def assembleRelaxed (W : Array F) (u : F) (X : Array F) : Array F :=
  (W.push u) ++ X

/-- Assemble a standard (non-relaxed, `u = 1`) variable vector `z = (W, 1, X)`. -/
@[inline] def assemble [PrimeField F] (W : Array F) (X : Array F) : Array F :=
  assembleRelaxed W 1 X

/-- Sparse matrix-vector product `M · z`. -/
def mulVec [PrimeField F] (M : Array (Row F)) (z : Array F) : Array F :=
  M.map fun row => row.eval z

/-- Compute `(A · z, B · z, C · z)` for the shape's three sparse constraint matrices. -/
def mulVecABC [PrimeField F] (s : R1CSShape F) (z : Array F) :
    Array F × Array F × Array F :=
  (mulVec s.r1cs.a z, mulVec s.r1cs.b z, mulVec s.r1cs.c z)

end R1CSShape

/-- Vector linear combination `a + r · b` (elementwise over `max a.size b.size`, zero-padded). -/
def vecAddScaled {F : Type} [PrimeField F] (a b : Array F) (r : F) : Array F := Id.run do
  let n := max a.size b.size
  let mut out := Array.emptyWithCapacity n
  for i in [:n] do
    out := out.push (a.getD i 0 + r * b.getD i 0)
  return out

/-- General Nova cross-term vector `T` for folding two relaxed instances with scalars `u1, u2`:
`T[i] = (A z1)[i] * (B z2)[i] + (A z2)[i] * (B z1)[i] - u1 * (C z2)[i] - u2 * (C z1)[i]`. -/
def computeCrossTermGeneral {F : Type} [PrimeField F] (shape : R1CSShape F)
    (u1 u2 : F) (z1 z2 : Array F) : Array F := Id.run do
  let (az1, bz1, cz1) := shape.mulVecABC z1
  let (az2, bz2, cz2) := shape.mulVecABC z2
  let m := shape.numCons
  let mut T := Array.emptyWithCapacity m
  for i in [:m] do
    let term := az1.getD i 0 * bz2.getD i 0 + az2.getD i 0 * bz1.getD i 0
      - u1 * cz2.getD i 0 - u2 * cz1.getD i 0
    T := T.push term
  return T

/-- Nova cross-term vector `T` for folding a fresh standard instance (`u2 = 1`) into a running
relaxed instance (`u1`):
`T[i] = (A z1)[i] * (B z2)[i] + (A z2)[i] * (B z1)[i] - u1 * (C z2)[i] - (C z1)[i]`. -/
def computeCrossTerm {F : Type} [PrimeField F] (shape : R1CSShape F)
    (u1 : F) (z1 z2 : Array F) : Array F := Id.run do
  let (az1, bz1, cz1) := shape.mulVecABC z1
  let (az2, bz2, cz2) := shape.mulVecABC z2
  let m := shape.numCons
  let mut T := Array.emptyWithCapacity m
  for i in [:m] do
    let term := az1.getD i 0 * bz2.getD i 0 + az2.getD i 0 * bz1.getD i 0
      - u1 * cz2.getD i 0 - cz1.getD i 0
    T := T.push term
  return T

/-- Check algebraic standard R1CS satisfiability `(A z) ∘ (B z) = C z` for `z = (W, 1, X)` and
exact vector lengths (`W.size == numAux`, `X.size == numPub`, well-formed shape). -/
def isSatConstraints {F : Type} [PrimeField F] (shape : R1CSShape F)
    (W X : Array F) : Bool := Id.run do
  if !shape.isWellFormed then return false
  if W.size != shape.numAux || X.size != shape.numPub then return false
  let z := R1CSShape.assemble W X
  let m := shape.numCons
  for i in [:m] do
    let aVal := (shape.r1cs.a.getD i #[]).eval z
    let bVal := (shape.r1cs.b.getD i #[]).eval z
    let cVal := (shape.r1cs.c.getD i #[]).eval z
    if aVal * bVal != cVal then return false
  return true

/-- Check algebraic relaxed R1CS satisfiability `(A z) ∘ (B z) = u · (C z) + E` for
`z = (W, u, X)` and exact vector lengths (`W.size == numAux`, `E.size == numCons`,
`X.size == numPub`, well-formed shape). -/
def isSatRelaxedConstraints {F : Type} [PrimeField F] (shape : R1CSShape F)
    (W E : Array F) (u : F) (X : Array F) : Bool := Id.run do
  if !shape.isWellFormed then return false
  if W.size != shape.numAux || E.size != shape.numCons || X.size != shape.numPub then
    return false
  let z := R1CSShape.assembleRelaxed W u X
  let m := shape.numCons
  for i in [:m] do
    let aVal := (shape.r1cs.a.getD i #[]).eval z
    let bVal := (shape.r1cs.b.getD i #[]).eval z
    let cVal := (shape.r1cs.c.getD i #[]).eval z
    if aVal * bVal != u * cVal + E.getD i 0 then return false
  return true

/-- Witness for a standard (non-relaxed) R1CS instance: auxiliary vector `W` and Pedersen blinding
scalar `rW` (D50). -/
structure R1CSWitness (F : Type) where
  W : Array F
  rW : F
  deriving DecidableEq, Inhabited

namespace R1CSWitness

/-- Construct an unblinded (`rW = 0`) R1CS witness. -/
@[inline] def mkUnblinded {F : Type} [Zero F] (W : Array F) : R1CSWitness F :=
  ⟨W, 0⟩

/-- Execute a compiled circuit's witness generator to build an `R1CSWitness`. -/
def ofCompiled {F H : Type} [PrimeField F] (c : Compiled F H) (h : H) (x : Array F)
    (rW : F := 0) : R1CSWitness F :=
  ⟨c.witgen h x, rW⟩

end R1CSWitness

/-- Witness for a Relaxed R1CS instance: auxiliary vector `W`, error vector `E`, and Pedersen
blinding scalars `rW`, `rE` (D50). -/
structure RelaxedR1CSWitness (F : Type) where
  W : Array F
  E : Array F
  rW : F
  rE : F
  deriving DecidableEq, Inhabited

namespace RelaxedR1CSWitness

/-- Trivial/default relaxed witness (`W = 0`, `E = 0`, `rW = 0`, `rE = 0`), satisfying
`RelaxedR1CSInstance.default`. -/
def default {F : Type} [Zero F] (shape : R1CSShape F) : RelaxedR1CSWitness F where
  W := Array.replicate shape.numAux 0
  E := Array.replicate shape.numCons 0
  rW := 0
  rE := 0

/-- Lift a standard `R1CSWitness` to a `RelaxedR1CSWitness` (`E = 0`, `rE = 0`). -/
def fromR1CS {F : Type} [Zero F] (shape : R1CSShape F) (w : R1CSWitness F) :
    RelaxedR1CSWitness F where
  W := w.W
  E := Array.replicate shape.numCons 0
  rW := w.rW
  rE := 0

/-- Fold a fresh standard witness `u2` into a running relaxed witness `U1` using cross-term `T`,
cross-term blinding `rT`, and folding challenge `r` (D50):
- `W'  = W1 + r · W2`
- `E'  = E1 + r · T`
- `rW' = rW1 + r · rW2`
- `rE' = rE1 + r · rT` -/
def fold {F : Type} [PrimeField F] (U1 : RelaxedR1CSWitness F) (u2 : R1CSWitness F)
    (T : Array F) (rT : F) (r : F) : RelaxedR1CSWitness F where
  W := vecAddScaled U1.W u2.W r
  E := vecAddScaled U1.E T r
  rW := U1.rW + r * u2.rW
  rE := U1.rE + r * rT

end RelaxedR1CSWitness

/-! ## Pallas-Committed Relaxed R1CS (Primary Circuits over `VestaFp`, Commitments on `Pallas`) -/

namespace Pallas

/-- Standard R1CS instance committed on `Lurk.Pallas` (base field `PallasFp`, circuit field
`VestaFp`). -/
structure R1CSInstance where
  commW : Lurk.Pallas.Affine
  x : Array VestaFp
  deriving DecidableEq, Inhabited

/-- Relaxed R1CS instance committed on `Lurk.Pallas` (base field `PallasFp`, circuit field
`VestaFp`). -/
structure RelaxedR1CSInstance where
  commW : Lurk.Pallas.Affine
  commE : Lurk.Pallas.Affine
  u : VestaFp
  x : Array VestaFp
  deriving DecidableEq, Inhabited

namespace R1CSInstance

/-- Convert to an in-circuit `CycleR1CSInstance arity 4 PallasFp` (for the Secondary verifier
circuit running over `PallasFp`), encoding each public input `x[j] : VestaFp` as 4 little-endian
64-bit limbs. -/
def toCycleInstanceWith (arity : Nat) (inst : R1CSInstance) :
    CycleR1CSInstance arity 4 PallasFp where
  commW := inst.commW.toCurvePoint
  x := Vector.ofFn fun j : Fin arity =>
    natToLimbs (F := PallasFp) 4 64 (inst.x.getD j.val VestaFp.zero).toNat

/-- Convert to the standard 2-input in-circuit `CycleR1CSInstance 2 4 PallasFp`. -/
@[inline] def toCycleInstance (inst : R1CSInstance) : CycleR1CSInstance 2 4 PallasFp :=
  inst.toCycleInstanceWith 2

/-- Convert back from an in-circuit `CycleR1CSInstance arity 4 PallasFp`. -/
def ofCycleInstance {arity : Nat} (c : CycleR1CSInstance arity 4 PallasFp) : R1CSInstance where
  commW := Lurk.Pallas.Affine.ofCurvePoint c.commW
  x := c.x.toArray.map fun l => VestaFp.ofNat (limbsToNat 64 l)

end R1CSInstance

namespace RelaxedR1CSInstance

/-- Default/trivial relaxed instance (`commW = 𝒪`, `commE = 𝒪`, `u = 0`, `x = 0^numPub`). -/
def default (numPub : Nat) : RelaxedR1CSInstance where
  commW := Lurk.Pallas.Affine.inf
  commE := Lurk.Pallas.Affine.inf
  u := VestaFp.zero
  x := Array.replicate numPub VestaFp.zero

/-- Lift a standard `R1CSInstance` to a `RelaxedR1CSInstance` (`commE = 𝒪`, `u = 1`). -/
def fromR1CS (inst : R1CSInstance) : RelaxedR1CSInstance where
  commW := inst.commW
  commE := Lurk.Pallas.Affine.inf
  u := VestaFp.one
  x := inst.x

/-- Fold a fresh `R1CSInstance` `u2` into a running `RelaxedR1CSInstance` `U1` with cross-term
commitment `commT` and challenge scalar `r : VestaFp`:
- `commW' = U1.commW + [r] · u2.commW`
- `commE' = U1.commE + [r] · commT`
- `u'     = U1.u + r`
- `x'     = U1.x + r · u2.x` -/
def fold (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Pallas.Affine)
    (r : VestaFp) : RelaxedR1CSInstance :=
  let commW'J :=
    if r == VestaFp.zero then U1.commW.toJacobian
    else U1.commW.toJacobian.add (u2.commW.scalarMul r)
  let commE'J :=
    if r == VestaFp.zero then U1.commE.toJacobian
    else U1.commE.toJacobian.add (commT.scalarMul r)
  let aff := Lurk.Pallas.batchToAffine #[commW'J, commE'J]
  { commW := aff.getD 0 Lurk.Pallas.Affine.inf
    commE := aff.getD 1 Lurk.Pallas.Affine.inf
    u := U1.u + r
    x := vecAddScaled U1.x u2.x r }

/-- Convert to an in-circuit `CycleRelaxedR1CSInstance arity 4 PallasFp` (for the Secondary
verifier circuit running over `PallasFp`). Assumes Nova's no-wrap invariant `u.toNat < Pasta.p`
so `PallasFp.ofNat inst.u.toNat` is lossless. -/
def toCycleInstanceWith (arity : Nat) (inst : RelaxedR1CSInstance) :
    CycleRelaxedR1CSInstance arity 4 PallasFp where
  commW := inst.commW.toCurvePoint
  commE := inst.commE.toCurvePoint
  u := PallasFp.ofNat inst.u.toNat
  x := Vector.ofFn fun j : Fin arity =>
    natToLimbs (F := PallasFp) 4 64 (inst.x.getD j.val VestaFp.zero).toNat

/-- Convert to the standard 2-input in-circuit `CycleRelaxedR1CSInstance 2 4 PallasFp`. -/
@[inline] def toCycleInstance (inst : RelaxedR1CSInstance) :
    CycleRelaxedR1CSInstance 2 4 PallasFp :=
  inst.toCycleInstanceWith 2

/-- Convert back from an in-circuit `CycleRelaxedR1CSInstance arity 4 PallasFp`. -/
def ofCycleInstance {arity : Nat} (c : CycleRelaxedR1CSInstance arity 4 PallasFp) :
    RelaxedR1CSInstance where
  commW := Lurk.Pallas.Affine.ofCurvePoint c.commW
  commE := Lurk.Pallas.Affine.ofCurvePoint c.commE
  u := VestaFp.ofNat c.u.toNat
  x := c.x.toArray.map fun l => VestaFp.ofNat (limbsToNat 64 l)

end RelaxedR1CSInstance

/-- Commit to a standard witness `w` on Pallas using blinded Pedersen commitment `commW`. -/
def commitWitness (ck : Lurk.Pallas.GeneratorParams) (w : R1CSWitness VestaFp)
    (x : Array VestaFp) : R1CSInstance where
  commW := Lurk.Pallas.commitBlindedAffine ck w.W w.rW
  x := x

/-- Commit to a relaxed witness `w` on Pallas using blinded Pedersen commitments `(commW, commE)`. -/
def commitRelaxedWitness (ck : Lurk.Pallas.GeneratorParams) (w : RelaxedR1CSWitness VestaFp)
    (u : VestaFp) (x : Array VestaFp) : RelaxedR1CSInstance where
  commW := Lurk.Pallas.commitBlindedAffine ck w.W w.rW
  commE := Lurk.Pallas.commitBlindedAffine ck w.E w.rE
  u := u
  x := x

/-- Compute the cross-term vector `T` and its blinded Pallas Pedersen commitment `commT` for
folding a fresh instance-witness pair `(U2, W2)` into a running relaxed pair `(U1, W1)`. -/
def commitT (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness VestaFp)
    (U2 : R1CSInstance) (W2 : R1CSWitness VestaFp)
    (rT : VestaFp := 0) : Array VestaFp × Lurk.Pallas.Affine :=
  let z1 := R1CSShape.assembleRelaxed W1.W U1.u U1.x
  let z2 := R1CSShape.assemble W2.W U2.x
  let T := computeCrossTerm shape U1.u z1 z2
  let commT := Lurk.Pallas.commitBlindedAffine ck T rT
  (T, commT)

/-- Verify that `(inst, wit)` is a satisfying Pallas-committed standard R1CS pair:
checks shape well-formedness, generator sufficiency (`shape.numAux ≤ ck.gens.size`), vector sizes,
`(A z) ∘ (B z) = C z`, and `inst.commW == commitBlindedAffine ck wit.W wit.rW`. -/
def isSat (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (inst : R1CSInstance) (wit : R1CSWitness VestaFp) : Bool :=
  shape.numAux ≤ ck.gens.size &&
  isSatConstraints shape wit.W inst.x &&
  inst.commW == Lurk.Pallas.commitBlindedAffine ck wit.W wit.rW

/-- Verify that `(inst, wit)` is a satisfying Pallas-committed Relaxed R1CS pair:
checks shape well-formedness, generator sufficiency (`shape.minGenerators ≤ ck.gens.size`),
vector sizes, `(A z) ∘ (B z) = u · (C z) + E`, `inst.commW == commitBlindedAffine ck wit.W wit.rW`,
and `inst.commE == commitBlindedAffine ck wit.E wit.rE`. -/
def isSatRelaxed (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (inst : RelaxedR1CSInstance) (wit : RelaxedR1CSWitness VestaFp) : Bool :=
  shape.minGenerators ≤ ck.gens.size &&
  isSatRelaxedConstraints shape wit.W wit.E inst.u inst.x &&
  inst.commW == Lurk.Pallas.commitBlindedAffine ck wit.W wit.rW &&
  inst.commE == Lurk.Pallas.commitBlindedAffine ck wit.E wit.rE

end Pallas

/-! ## Vesta-Committed Relaxed R1CS (Secondary Circuits over `PallasFp`, Commitments on `Vesta`) -/

namespace Vesta

/-- Standard R1CS instance committed on `Lurk.Vesta` (base field `VestaFp`, circuit field
`PallasFp`). -/
structure R1CSInstance where
  commW : Lurk.Vesta.Affine
  x : Array PallasFp
  deriving DecidableEq, Inhabited

/-- Relaxed R1CS instance committed on `Lurk.Vesta` (base field `VestaFp`, circuit field
`PallasFp`). -/
structure RelaxedR1CSInstance where
  commW : Lurk.Vesta.Affine
  commE : Lurk.Vesta.Affine
  u : PallasFp
  x : Array PallasFp
  deriving DecidableEq, Inhabited

namespace R1CSInstance

/-- Convert to an in-circuit `CycleR1CSInstance arity 4 VestaFp` (for the Primary verifier
circuit running over `VestaFp`), encoding each public input `x[j] : PallasFp` as 4 little-endian
64-bit limbs. -/
def toCycleInstanceWith (arity : Nat) (inst : R1CSInstance) :
    CycleR1CSInstance arity 4 VestaFp where
  commW := inst.commW.toCurvePoint
  x := Vector.ofFn fun j : Fin arity =>
    natToLimbs (F := VestaFp) 4 64 (inst.x.getD j.val PallasFp.zero).toNat

/-- Convert to the standard 2-input in-circuit `CycleR1CSInstance 2 4 VestaFp`. -/
@[inline] def toCycleInstance (inst : R1CSInstance) : CycleR1CSInstance 2 4 VestaFp :=
  inst.toCycleInstanceWith 2

/-- Convert back from an in-circuit `CycleR1CSInstance arity 4 VestaFp`. -/
def ofCycleInstance {arity : Nat} (c : CycleR1CSInstance arity 4 VestaFp) : R1CSInstance where
  commW := Lurk.Vesta.Affine.ofCurvePoint c.commW
  x := c.x.toArray.map fun l => PallasFp.ofNat (limbsToNat 64 l)

end R1CSInstance

namespace RelaxedR1CSInstance

/-- Default/trivial relaxed instance (`commW = 𝒪`, `commE = 𝒪`, `u = 0`, `x = 0^numPub`). -/
def default (numPub : Nat) : RelaxedR1CSInstance where
  commW := Lurk.Vesta.Affine.inf
  commE := Lurk.Vesta.Affine.inf
  u := PallasFp.zero
  x := Array.replicate numPub PallasFp.zero

/-- Lift a standard `R1CSInstance` to a `RelaxedR1CSInstance` (`commE = 𝒪`, `u = 1`). -/
def fromR1CS (inst : R1CSInstance) : RelaxedR1CSInstance where
  commW := inst.commW
  commE := Lurk.Vesta.Affine.inf
  u := PallasFp.one
  x := inst.x

/-- Fold a fresh `R1CSInstance` `u2` into a running `RelaxedR1CSInstance` `U1` with cross-term
commitment `commT` and challenge scalar `r : PallasFp`:
- `commW' = U1.commW + [r] · u2.commW`
- `commE' = U1.commE + [r] · commT`
- `u'     = U1.u + r`
- `x'     = U1.x + r · u2.x` -/
def fold (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Vesta.Affine)
    (r : PallasFp) : RelaxedR1CSInstance :=
  let commW'J :=
    if r == PallasFp.zero then U1.commW.toJacobian
    else U1.commW.toJacobian.add (u2.commW.scalarMul r)
  let commE'J :=
    if r == PallasFp.zero then U1.commE.toJacobian
    else U1.commE.toJacobian.add (commT.scalarMul r)
  let aff := Lurk.Vesta.batchToAffine #[commW'J, commE'J]
  { commW := aff.getD 0 Lurk.Vesta.Affine.inf
    commE := aff.getD 1 Lurk.Vesta.Affine.inf
    u := U1.u + r
    x := vecAddScaled U1.x u2.x r }

/-- Convert to an in-circuit `CycleRelaxedR1CSInstance arity 4 VestaFp` (for the Primary verifier
circuit running over `VestaFp`). Assumes Nova's no-wrap invariant `u.toNat < Pasta.q` (which
holds automatically since `Pasta.p < Pasta.q`). -/
def toCycleInstanceWith (arity : Nat) (inst : RelaxedR1CSInstance) :
    CycleRelaxedR1CSInstance arity 4 VestaFp where
  commW := inst.commW.toCurvePoint
  commE := inst.commE.toCurvePoint
  u := VestaFp.ofNat inst.u.toNat
  x := Vector.ofFn fun j : Fin arity =>
    natToLimbs (F := VestaFp) 4 64 (inst.x.getD j.val PallasFp.zero).toNat

/-- Convert to the standard 2-input in-circuit `CycleRelaxedR1CSInstance 2 4 VestaFp`. -/
@[inline] def toCycleInstance (inst : RelaxedR1CSInstance) :
    CycleRelaxedR1CSInstance 2 4 VestaFp :=
  inst.toCycleInstanceWith 2

/-- Convert back from an in-circuit `CycleRelaxedR1CSInstance arity 4 VestaFp`. -/
def ofCycleInstance {arity : Nat} (c : CycleRelaxedR1CSInstance arity 4 VestaFp) :
    RelaxedR1CSInstance where
  commW := Lurk.Vesta.Affine.ofCurvePoint c.commW
  commE := Lurk.Vesta.Affine.ofCurvePoint c.commE
  u := PallasFp.ofNat c.u.toNat
  x := c.x.toArray.map fun l => PallasFp.ofNat (limbsToNat 64 l)

end RelaxedR1CSInstance

/-- Commit to a standard witness `w` on Vesta using blinded Pedersen commitment `commW`. -/
def commitWitness (ck : Lurk.Vesta.GeneratorParams) (w : R1CSWitness PallasFp)
    (x : Array PallasFp) : R1CSInstance where
  commW := Lurk.Vesta.commitBlindedAffine ck w.W w.rW
  x := x

/-- Commit to a relaxed witness `w` on Vesta using blinded Pedersen commitments `(commW, commE)`. -/
def commitRelaxedWitness (ck : Lurk.Vesta.GeneratorParams) (w : RelaxedR1CSWitness PallasFp)
    (u : PallasFp) (x : Array PallasFp) : RelaxedR1CSInstance where
  commW := Lurk.Vesta.commitBlindedAffine ck w.W w.rW
  commE := Lurk.Vesta.commitBlindedAffine ck w.E w.rE
  u := u
  x := x

/-- Compute the cross-term vector `T` and its blinded Vesta Pedersen commitment `commT` for
folding a fresh instance-witness pair `(U2, W2)` into a running relaxed pair `(U1, W1)`. -/
def commitT (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness PallasFp)
    (U2 : R1CSInstance) (W2 : R1CSWitness PallasFp)
    (rT : PallasFp := 0) : Array PallasFp × Lurk.Vesta.Affine :=
  let z1 := R1CSShape.assembleRelaxed W1.W U1.u U1.x
  let z2 := R1CSShape.assemble W2.W U2.x
  let T := computeCrossTerm shape U1.u z1 z2
  let commT := Lurk.Vesta.commitBlindedAffine ck T rT
  (T, commT)

/-- Verify that `(inst, wit)` is a satisfying Vesta-committed standard R1CS pair:
checks shape well-formedness, generator sufficiency (`shape.numAux ≤ ck.gens.size`), vector sizes,
`(A z) ∘ (B z) = C z`, and `inst.commW == commitBlindedAffine ck wit.W wit.rW`. -/
def isSat (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (inst : R1CSInstance) (wit : R1CSWitness PallasFp) : Bool :=
  shape.numAux ≤ ck.gens.size &&
  isSatConstraints shape wit.W inst.x &&
  inst.commW == Lurk.Vesta.commitBlindedAffine ck wit.W wit.rW

/-- Verify that `(inst, wit)` is a satisfying Vesta-committed Relaxed R1CS pair:
checks shape well-formedness, generator sufficiency (`shape.minGenerators ≤ ck.gens.size`),
vector sizes, `(A z) ∘ (B z) = u · (C z) + E`, `inst.commW == commitBlindedAffine ck wit.W wit.rW`,
and `inst.commE == commitBlindedAffine ck wit.E wit.rE`. -/
def isSatRelaxed (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (inst : RelaxedR1CSInstance) (wit : RelaxedR1CSWitness PallasFp) : Bool :=
  shape.minGenerators ≤ ck.gens.size &&
  isSatRelaxedConstraints shape wit.W wit.E inst.u inst.x &&
  inst.commW == Lurk.Vesta.commitBlindedAffine ck wit.W wit.rW &&
  inst.commE == Lurk.Vesta.commitBlindedAffine ck wit.E wit.rE

end Vesta

end Lurk.Nova
