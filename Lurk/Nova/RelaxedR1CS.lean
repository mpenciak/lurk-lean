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

/-! ## Power-of-Two Sizing Helpers -/

/-- Smallest power of two `≥ max n 1`. -/
@[inline] def nextPow2 (n : Nat) : Nat :=
  if n ≤ 1 then 1 else 2 ^ (Nat.log2 (n - 1) + 1)

/-- Base-2 logarithm of a power of two. -/
@[inline] def log2Pow2 (n : Nat) : Nat :=
  Nat.log2 n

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

/-- Padded constraint count `M = 2^{s_x} ≥ max numCons 2`. -/
@[inline] def paddedCons (s : R1CSShape F) : Nat :=
  nextPow2 (max s.numCons 2)

/-- Padded half-width of the split-`Z` vector `N_W = 2^{s_w} ≥ max numAux (1 + numPub) 2`. -/
@[inline] def paddedVarsHalf (s : R1CSShape F) : Nat :=
  nextPow2 (max s.numAux (max (1 + s.numPub) 2))

/-- Power-of-two IPA generator vector size `K = max paddedCons paddedVarsHalf`. -/
@[inline] def ipaKeySize (s : R1CSShape F) : Nat :=
  max s.paddedCons s.paddedVarsHalf

/-- Number of outer Spartan sumcheck rounds (`s_x = log₂ paddedCons ≥ 1`). -/
@[inline] def numRoundsX (s : R1CSShape F) : Nat :=
  log2Pow2 s.paddedCons

/-- Number of rounds for `W_pad` and `UX_pad` (`s_w = log₂ paddedVarsHalf ≥ 1`). -/
@[inline] def numRoundsW (s : R1CSShape F) : Nat :=
  log2Pow2 s.paddedVarsHalf

/-- Number of inner Spartan sumcheck rounds over `Z_pad = W_pad ++ UX_pad` (`s_y = s_w + 1`). -/
@[inline] def numRoundsY (s : R1CSShape F) : Nat :=
  s.numRoundsW + 1

/-- Number of IPA halving / batching sumcheck rounds (`k = log₂ ipaKeySize ≥ 1`). -/
@[inline] def numRoundsK (s : R1CSShape F) : Nat :=
  log2Pow2 s.ipaKeySize

/-- Map R1CS column index `j` into the split-`Z` layout `Z_pad = W_pad ++ UX_pad` of width
`2 * paddedVarsHalf`. -/
@[inline] def spartanCol (numAux paddedVarsHalf j : Nat) : Nat :=
  if j < numAux then j else paddedVarsHalf + (j - numAux)

/-- Check that every sparse matrix entry `(col, _)` references a valid variable column
`col < numVars`. -/
def rowsInBounds (rows : Array (Row F)) (numVars : Nat) : Bool := Id.run do
  for row in rows do
    for (col, _) in row do
      if col >= numVars then return false
  return true

/-- Check that `A`, `B`, and `C` have identical row counts, all dimension counters fit strictly
below `2^64` (`UInt64.size`, so `.toUInt64` encoding in `Lurk/Nova/Digest.lean` cannot alias or
truncate, AUD-30), and every sparse matrix entry references a valid variable column
`col < s.numVars` (AUD-25). -/
def isWellFormed (s : R1CSShape F) : Bool :=
  s.numVars < UInt64.size &&
  s.numPub < UInt64.size &&
  s.numAux < UInt64.size &&
  s.numCons < UInt64.size &&
  s.r1cs.a.size == s.r1cs.b.size &&
  s.r1cs.a.size == s.r1cs.c.size &&
  rowsInBounds s.r1cs.a s.numVars &&
  rowsInBounds s.r1cs.b s.numVars &&
  rowsInBounds s.r1cs.c s.numVars

/-- Assemble the relaxed variable vector `z = (W, u, X)`. -/
@[inline] def assembleRelaxed (W : Array F) (u : F) (X : Array F) : Array F :=
  (W.push u) ++ X

/-- Assemble a standard (non-relaxed, `u = 1`) variable vector `z = (W, 1, X)`. -/
@[inline] def assemble [PrimeField F] (W : Array F) (X : Array F) : Array F :=
  assembleRelaxed W 1 X

/-- Tail-recursive inner loop for `evalRowFast`, avoiding `Range.forIn'` overhead. -/
@[specialize] def evalRowLoop [PrimeField F] (row : Row F) (z : Array F) (negOne : F)
    (k : Nat) (acc : F) : F :=
  if hk : k < row.size then
    let (j, c) := row[k]
    let acc' :=
      if hj : j < z.size then
        let v := z[j]
        if c == 1 then acc + v
        else if c == negOne then acc - v
        else if v != 0 then acc + c * v
        else acc
      else acc
    evalRowLoop row z negOne (k + 1) acc'
  else
    acc
termination_by row.size - k

/-- Fast specialized dot product of a sparse row with `z`, avoiding field multiplication for
unit coefficients `±1` and zero witness entries. -/
@[specialize, inline] def evalRowFast [PrimeField F] (row : Row F) (z : Array F) : F :=
  evalRowLoop row z (-(1 : F)) 0 0

/-- Tail-recursive inner loop for `evalRowDualFast`, passing `acc1` and `acc2` as separate
registers to avoid per-nonzero `Prod` heap allocation. -/
@[specialize] def evalRowDualLoop [PrimeField F] (row : Row F) (z1 z2 : Array F) (negOne : F)
    (k : Nat) (acc1 acc2 : F) : F × F :=
  if hk : k < row.size then
    let (j, c) := row[k]
    if c == 1 then
      let acc1' := if hj1 : j < z1.size then acc1 + z1[j] else acc1
      let acc2' := if hj2 : j < z2.size then acc2 + z2[j] else acc2
      evalRowDualLoop row z1 z2 negOne (k + 1) acc1' acc2'
    else if c == negOne then
      let acc1' := if hj1 : j < z1.size then acc1 - z1[j] else acc1
      let acc2' := if hj2 : j < z2.size then acc2 - z2[j] else acc2
      evalRowDualLoop row z1 z2 negOne (k + 1) acc1' acc2'
    else
      let acc1' :=
        if hj1 : j < z1.size then
          let v1 := z1[j]
          if v1 != 0 then acc1 + c * v1 else acc1
        else acc1
      let acc2' :=
        if hj2 : j < z2.size then
          let v2 := z2[j]
          if v2 != 0 then acc2 + c * v2 else acc2
        else acc2
      evalRowDualLoop row z1 z2 negOne (k + 1) acc1' acc2'
  else
    (acc1, acc2)
termination_by row.size - k

/-- Fast specialized simultaneous dot product `(row · z1, row · z2)` in a single pass over `row`,
halving sparse matrix memory traffic and amortizing coefficient classification across both vectors. -/
@[specialize, inline] def evalRowDualFast [PrimeField F] (row : Row F)
    (z1 z2 : Array F) : F × F :=
  evalRowDualLoop row z1 z2 (-(1 : F)) 0 0 0

/-- Sparse matrix-vector product `M · z`, parallelized over row chunks via `Task.spawn`. -/
@[specialize] def mulVec [PrimeField F] (M : Array (Row F)) (z : Array F) : Array F := Id.run do
  let m := M.size
  if m < 512 then
    let mut out := Array.emptyWithCapacity m
    for h : i in [:m] do
      out := out.push (evalRowFast M[i] z)
    return out
  let numTasks := min 16 ((m + 255) / 256)
  let chunkSize := (m + numTasks - 1) / numTasks
  let mut tasks : Array (Task (Array F)) := Array.emptyWithCapacity (numTasks - 1)
  for t in [:numTasks - 1] do
    let lo := t * chunkSize
    let hi := min m (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo)
        for i in [lo:hi] do
          if hiM : i < M.size then
            chunk := chunk.push (evalRowFast M[i] z)
        return chunk)
  let lastLo := (numTasks - 1) * chunkSize
  let lastHi := min m (lastLo + chunkSize)
  let lastChunk : Array F := Id.run do
    let mut chunk := Array.emptyWithCapacity (lastHi - lastLo)
    for i in [lastLo:lastHi] do
      if hiM : i < M.size then
        chunk := chunk.push (evalRowFast M[i] z)
    return chunk
  let mut out := Array.emptyWithCapacity m
  for task in tasks do
    out := out ++ task.get
  out := out ++ lastChunk
  return out

/-- Compute `(A · z, B · z, C · z)` for the shape's three sparse constraint matrices. -/
@[specialize] def mulVecABC [PrimeField F] (s : R1CSShape F) (z : Array F) :
    Array F × Array F × Array F :=
  (mulVec s.r1cs.a z, mulVec s.r1cs.b z, mulVec s.r1cs.c z)

end R1CSShape

/-- Vector linear combination `a + r · b` (elementwise over `max a.size b.size`, zero-padded),
skipping multiplication on zero entries of `b` and parallelized over moderate chunks to avoid
allocator contention on boxed field elements. Callers requiring equal vector lengths should use
`vecAddScaledChecked` (AUD-21). -/
@[specialize] def vecAddScaled {F : Type} [PrimeField F] (a b : Array F) (r : F) : Array F :=
  Id.run do
    let n := max a.size b.size
    let asz := a.size
    let bsz := b.size
    let runRange := fun (lo hi : Nat) => Id.run do
      let mut chunk := Array.emptyWithCapacity (hi - lo)
      for i in [lo:hi] do
        let ai := if ha : i < asz then a[i] else 0
        let bi := if hb : i < bsz then b[i] else 0
        chunk := chunk.push (if bi == 0 then ai else ai + r * bi)
      return chunk
    if n < 16384 then
      return runRange 0 n
    let numTasks := 4
    let chunkSize := (n + numTasks - 1) / numTasks
    let mut tasks : Array (Task (Array F)) := Array.emptyWithCapacity (numTasks - 1)
    for t in [:numTasks - 1] do
      let lo := t * chunkSize
      let hi := min n (lo + chunkSize)
      if lo < hi then
        tasks := tasks.push (Task.spawn fun _ => runRange lo hi)
    let lastLo := (numTasks - 1) * chunkSize
    let lastHi := min n (lastLo + chunkSize)
    let lastChunk := runRange lastLo lastHi
    let mut out := Array.emptyWithCapacity n
    for task in tasks do
      out := out ++ task.get
    out := out ++ lastChunk
    return out

/-- Checked vector linear combination `a + r · b`, rejecting mismatched lengths (`a.size ≠ b.size`)
instead of silently zero-padding (AUD-21). -/
@[specialize] def vecAddScaledChecked {F : Type} [PrimeField F] (a b : Array F) (r : F) :
    Except String (Array F) := do
  if a.size != b.size then
    throw s!"vecAddScaledChecked: vector length mismatch ({a.size} vs {b.size})"
  pure (vecAddScaled a b r)

/-- General Nova cross-term vector `T` for folding two relaxed instances with scalars `u1, u2`:
`T[i] = (A z1)[i] * (B z2)[i] + (A z2)[i] * (B z1)[i] - u1 * (C z2)[i] - u2 * (C z1)[i]`.
Fuses all 6 sparse matrix-vector products into a single parallel pass over rows. -/
@[specialize] def computeCrossTermGeneral {F : Type} [PrimeField F] (shape : R1CSShape F)
    (u1 u2 : F) (z1 z2 : Array F) : Array F := Id.run do
  let m := shape.numCons
  let matA := shape.r1cs.a
  let matB := shape.r1cs.b
  let matC := shape.r1cs.c
  let aSz := matA.size
  let bSz := matB.size
  let cSz := matC.size
  let computeRange := fun (lo hi : Nat) => Id.run do
    let mut chunk := Array.emptyWithCapacity (hi - lo)
    for i in [lo:hi] do
      let (az1, az2) :=
        if ha : i < aSz then R1CSShape.evalRowDualFast matA[i] z1 z2 else (0, 0)
      let (bz1, bz2) :=
        if hb : i < bSz then R1CSShape.evalRowDualFast matB[i] z1 z2 else (0, 0)
      let (cz1, cz2) :=
        if hc : i < cSz then R1CSShape.evalRowDualFast matC[i] z1 z2 else (0, 0)
      let term := az1 * bz2 + az2 * bz1 - u1 * cz2 - u2 * cz1
      chunk := chunk.push term
    return chunk
  if m < 512 then
    return computeRange 0 m
  let numTasks := min 16 ((m + 255) / 256)
  let chunkSize := (m + numTasks - 1) / numTasks
  let mut tasks : Array (Task (Array F)) := Array.emptyWithCapacity (numTasks - 1)
  for t in [:numTasks - 1] do
    let lo := t * chunkSize
    let hi := min m (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => computeRange lo hi)
  let lastLo := (numTasks - 1) * chunkSize
  let lastHi := min m (lastLo + chunkSize)
  let lastChunk := computeRange lastLo lastHi
  let mut T := Array.emptyWithCapacity m
  for task in tasks do
    T := T ++ task.get
  T := T ++ lastChunk
  return T

/-- Nova cross-term vector `T` for folding a fresh standard instance (`u2 = 1`) into a running
relaxed instance (`u1`):
`T[i] = (A z1)[i] * (B z2)[i] + (A z2)[i] * (B z1)[i] - u1 * (C z2)[i] - (C z1)[i]`.
Fuses all 6 sparse matrix-vector products into a single parallel pass over rows. -/
@[specialize] def computeCrossTerm {F : Type} [PrimeField F] (shape : R1CSShape F)
    (u1 : F) (z1 z2 : Array F) : Array F := Id.run do
  let m := shape.numCons
  let matA := shape.r1cs.a
  let matB := shape.r1cs.b
  let matC := shape.r1cs.c
  let aSz := matA.size
  let bSz := matB.size
  let cSz := matC.size
  let computeRange := fun (lo hi : Nat) => Id.run do
    let mut chunk := Array.emptyWithCapacity (hi - lo)
    for i in [lo:hi] do
      let (az1, az2) :=
        if ha : i < aSz then R1CSShape.evalRowDualFast matA[i] z1 z2 else (0, 0)
      let (bz1, bz2) :=
        if hb : i < bSz then R1CSShape.evalRowDualFast matB[i] z1 z2 else (0, 0)
      let (cz1, cz2) :=
        if hc : i < cSz then R1CSShape.evalRowDualFast matC[i] z1 z2 else (0, 0)
      let term := az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1
      chunk := chunk.push term
    return chunk
  if m < 512 then
    return computeRange 0 m
  let numTasks := min 16 ((m + 255) / 256)
  let chunkSize := (m + numTasks - 1) / numTasks
  let mut tasks : Array (Task (Array F)) := Array.emptyWithCapacity (numTasks - 1)
  for t in [:numTasks - 1] do
    let lo := t * chunkSize
    let hi := min m (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => computeRange lo hi)
  let lastLo := (numTasks - 1) * chunkSize
  let lastHi := min m (lastLo + chunkSize)
  let lastChunk := computeRange lastLo lastHi
  let mut T := Array.emptyWithCapacity m
  for task in tasks do
    T := T ++ task.get
  T := T ++ lastChunk
  return T

/-- Check algebraic standard R1CS satisfiability `(A z) ∘ (B z) = C z` for `z = (W, 1, X)` and
exact vector lengths (`W.size == numAux`, `X.size == numPub`, well-formed shape).
Parallelized over row chunks via `Task.spawn`. -/
@[specialize] def isSatConstraints {F : Type} [PrimeField F] (shape : R1CSShape F)
    (W X : Array F) : Bool := Id.run do
  if !shape.isWellFormed then return false
  if W.size != shape.numAux || X.size != shape.numPub then return false
  let z := R1CSShape.assemble W X
  let m := shape.numCons
  let matA := shape.r1cs.a
  let matB := shape.r1cs.b
  let matC := shape.r1cs.c
  let aSz := matA.size
  let bSz := matB.size
  let cSz := matC.size
  let checkRange := fun (lo hi : Nat) => Id.run do
    for i in [lo:hi] do
      let aVal := if ha : i < aSz then R1CSShape.evalRowFast matA[i] z else 0
      let bVal := if hb : i < bSz then R1CSShape.evalRowFast matB[i] z else 0
      let cVal := if hc : i < cSz then R1CSShape.evalRowFast matC[i] z else 0
      if aVal * bVal != cVal then return false
    return true
  if m < 512 then
    return checkRange 0 m
  let numTasks := min 16 ((m + 255) / 256)
  let chunkSize := (m + numTasks - 1) / numTasks
  let mut tasks : Array (Task Bool) := Array.emptyWithCapacity (numTasks - 1)
  for t in [:numTasks - 1] do
    let lo := t * chunkSize
    let hi := min m (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => checkRange lo hi)
  let lastLo := (numTasks - 1) * chunkSize
  let lastHi := min m (lastLo + chunkSize)
  let mut ok := checkRange lastLo lastHi
  for task in tasks do
    if !task.get then ok := false
  return ok

/-- Check algebraic relaxed R1CS satisfiability `(A z) ∘ (B z) = u · (C z) + E` for
`z = (W, u, X)` and exact vector lengths (`W.size == numAux`, `E.size == numCons`,
`X.size == numPub`, well-formed shape). Parallelized over row chunks via `Task.spawn`. -/
@[specialize] def isSatRelaxedConstraints {F : Type} [PrimeField F] (shape : R1CSShape F)
    (W E : Array F) (u : F) (X : Array F) : Bool := Id.run do
  if !shape.isWellFormed then return false
  if W.size != shape.numAux || E.size != shape.numCons || X.size != shape.numPub then
    return false
  let z := R1CSShape.assembleRelaxed W u X
  let m := shape.numCons
  let matA := shape.r1cs.a
  let matB := shape.r1cs.b
  let matC := shape.r1cs.c
  let aSz := matA.size
  let bSz := matB.size
  let cSz := matC.size
  let eSz := E.size
  let checkRange := fun (lo hi : Nat) => Id.run do
    for i in [lo:hi] do
      let aVal := if ha : i < aSz then R1CSShape.evalRowFast matA[i] z else 0
      let bVal := if hb : i < bSz then R1CSShape.evalRowFast matB[i] z else 0
      let cVal := if hc : i < cSz then R1CSShape.evalRowFast matC[i] z else 0
      let eVal := if he : i < eSz then E[i] else 0
      if aVal * bVal != u * cVal + eVal then return false
    return true
  if m < 512 then
    return checkRange 0 m
  let numTasks := min 16 ((m + 255) / 256)
  let chunkSize := (m + numTasks - 1) / numTasks
  let mut tasks : Array (Task Bool) := Array.emptyWithCapacity (numTasks - 1)
  for t in [:numTasks - 1] do
    let lo := t * chunkSize
    let hi := min m (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => checkRange lo hi)
  let lastLo := (numTasks - 1) * chunkSize
  let lastHi := min m (lastLo + chunkSize)
  let mut ok := checkRange lastLo lastHi
  for task in tasks do
    if !task.get then ok := false
  return ok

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
- `rE' = rE1 + r · rT`

Preconditions: `U1.W.size == u2.W.size` and `U1.E.size == T.size` (use `foldChecked` to enforce
instead of zero-padding, AUD-21). -/
@[specialize] def fold {F : Type} [PrimeField F] (U1 : RelaxedR1CSWitness F) (u2 : R1CSWitness F)
    (T : Array F) (rT : F) (r : F) : RelaxedR1CSWitness F :=
  if max U1.W.size u2.W.size < 4096 then
    { W := vecAddScaled U1.W u2.W r
      E := vecAddScaled U1.E T r
      rW := U1.rW + r * u2.rW
      rE := U1.rE + r * rT }
  else
    let wTask : Task (Array F) := Task.spawn fun _ => vecAddScaled U1.W u2.W r
    let e' := vecAddScaled U1.E T r
    { W := wTask.get
      E := e'
      rW := U1.rW + r * u2.rW
      rE := U1.rE + r * rT }

/-- Checked witness folding rejecting mismatched witness vector lengths (`U1.W.size ≠ u2.W.size` or
`U1.E.size ≠ T.size`) instead of silently zero-padding (AUD-21). -/
@[specialize] def foldChecked {F : Type} [PrimeField F] (U1 : RelaxedR1CSWitness F)
    (u2 : R1CSWitness F) (T : Array F) (rT : F) (r : F) :
    Except String (RelaxedR1CSWitness F) := do
  if U1.W.size != u2.W.size then
    throw s!"RelaxedR1CSWitness.foldChecked: W length mismatch ({U1.W.size} vs {u2.W.size})"
  if U1.E.size != T.size then
    throw s!"RelaxedR1CSWitness.foldChecked: E/T length mismatch ({U1.E.size} vs {T.size})"
  pure (fold U1 u2 T rT r)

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
- `x'     = U1.x + r · u2.x`

Precondition: `U1.x.size == u2.x.size` (use `foldChecked` to enforce, AUD-21). -/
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

/-- Checked instance folding on Pallas rejecting mismatched public-input arities
(`U1.x.size ≠ u2.x.size`, AUD-21). -/
def foldChecked (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Pallas.Affine)
    (r : VestaFp) : Except String RelaxedR1CSInstance := do
  if U1.x.size != u2.x.size then
    throw s!"Pallas.RelaxedR1CSInstance.foldChecked: public input arity mismatch ({U1.x.size} vs {u2.x.size})"
  pure (fold U1 u2 commT r)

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

/-- Commit to a standard witness `w` on Pallas using blinded Pedersen commitment `commW`.
Precondition: `w.W.size ≤ ck.gens.size` (use `commitWitnessChecked` to enforce, AUD-21). -/
def commitWitness (ck : Lurk.Pallas.GeneratorParams) (w : R1CSWitness VestaFp)
    (x : Array VestaFp) : R1CSInstance where
  commW := Lurk.Pallas.commitBlindedAffine ck w.W w.rW
  x := x

/-- Checked standard witness commitment on Pallas rejecting undersized commitment keys
(`w.W.size > ck.gens.size`, AUD-21). -/
def commitWitnessChecked (ck : Lurk.Pallas.GeneratorParams) (w : R1CSWitness VestaFp)
    (x : Array VestaFp) : Except String R1CSInstance := do
  let commW ← Lurk.Pallas.commitBlindedAffineChecked ck w.W w.rW
  pure { commW, x }

/-- Commit to a relaxed witness `w` on Pallas using blinded Pedersen commitments `(commW, commE)`.
Preconditions: `w.W.size ≤ ck.gens.size` and `w.E.size ≤ ck.gens.size` (use
`commitRelaxedWitnessChecked` to enforce, AUD-21). -/
def commitRelaxedWitness (ck : Lurk.Pallas.GeneratorParams) (w : RelaxedR1CSWitness VestaFp)
    (u : VestaFp) (x : Array VestaFp) : RelaxedR1CSInstance where
  commW := Lurk.Pallas.commitBlindedAffine ck w.W w.rW
  commE := Lurk.Pallas.commitBlindedAffine ck w.E w.rE
  u := u
  x := x

/-- Checked relaxed witness commitment on Pallas rejecting undersized commitment keys
(`w.W.size > ck.gens.size` or `w.E.size > ck.gens.size`, AUD-21). -/
def commitRelaxedWitnessChecked (ck : Lurk.Pallas.GeneratorParams)
    (w : RelaxedR1CSWitness VestaFp) (u : VestaFp) (x : Array VestaFp) :
    Except String RelaxedR1CSInstance := do
  let commW ← Lurk.Pallas.commitBlindedAffineChecked ck w.W w.rW
  let commE ← Lurk.Pallas.commitBlindedAffineChecked ck w.E w.rE
  pure { commW, commE, u, x }

/-! ### Zero-RC, register-unboxed `VestaFp` SpMV kernels -/

@[inline] def toVestaFp (l : Limbs4) : VestaFp :=
  if h : Limbs4.lt l Pasta.qLimbs = true then
    ⟨l, Pasta.qLimbs_toNat ▸ (Limbs4.lt_iff l Pasta.qLimbs).mp h⟩
  else VestaFp.zero

/-- Unboxed 4-limb register loop for `row · z` over `VestaFp`: reads `z[j].val.l{0..3}`
borrowed (zero cross-thread atomic RC traffic) and keeps the accumulator in 4 `UInt64` registers
(zero per-nonzero heap allocation). -/
def evalRowVestaLoop (row : Row VestaFp) (z : Array VestaFp) (negOne : Limbs4)
    (k : Nat) (a0 a1 a2 a3 : UInt64) : VestaFp :=
  if hk : k < row.size then
    let entry := row[k]
    let j := entry.1
    if hj : j < z.size then
      let c := entry.2.val
      let c0 := c.l0; let c1 := c.l1; let c2 := c.l2; let c3 := c.l3
      let v := z[j].val
      let v0 := v.l0; let v1 := v.l1; let v2 := v.l2; let v3 := v.l3
      let acc : Limbs4 := ⟨a0, a1, a2, a3⟩
      let one := Pasta.qRMod
      let acc' :=
        if c0 == one.l0 && c1 == one.l1 && c2 == one.l2 && c3 == one.l3 then
          Limbs4.addMod Pasta.qLimbs acc ⟨v0, v1, v2, v3⟩
        else if c0 == negOne.l0 && c1 == negOne.l1 && c2 == negOne.l2 && c3 == negOne.l3 then
          Limbs4.subMod Pasta.qLimbs acc ⟨v0, v1, v2, v3⟩
        else if (v0 ||| v1 ||| v2 ||| v3) != 0 then
          Limbs4.addMod Pasta.qLimbs acc
            (Limbs4.montMul Pasta.qLimbs Pasta.qNegInv ⟨c0, c1, c2, c3⟩ ⟨v0, v1, v2, v3⟩)
        else acc
      evalRowVestaLoop row z negOne (k + 1) acc'.l0 acc'.l1 acc'.l2 acc'.l3
    else
      evalRowVestaLoop row z negOne (k + 1) a0 a1 a2 a3
  else
    toVestaFp ⟨a0, a1, a2, a3⟩
termination_by row.size - k

/-- Unboxed 8-limb register loop for simultaneous `(row · z1, row · z2)` over `VestaFp` with zero
cross-thread atomic RC traffic and zero per-nonzero heap allocation. -/
def evalRowDualVestaLoop (row : Row VestaFp) (z1 z2 : Array VestaFp) (negOne : Limbs4)
    (k : Nat) (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64) : VestaFp × VestaFp :=
  if hk : k < row.size then
    let entry := row[k]
    let j := entry.1
    let c := entry.2.val
    let c0 := c.l0; let c1 := c.l1; let c2 := c.l2; let c3 := c.l3
    let acc1 : Limbs4 := ⟨a0, a1, a2, a3⟩
    let acc2 : Limbs4 := ⟨b0, b1, b2, b3⟩
    let one := Pasta.qRMod
    if c0 == one.l0 && c1 == one.l1 && c2 == one.l2 && c3 == one.l3 then
      let acc1' :=
        if hj1 : j < z1.size then
          let v := z1[j].val
          Limbs4.addMod Pasta.qLimbs acc1 ⟨v.l0, v.l1, v.l2, v.l3⟩
        else acc1
      let acc2' :=
        if hj2 : j < z2.size then
          let v := z2[j].val
          Limbs4.addMod Pasta.qLimbs acc2 ⟨v.l0, v.l1, v.l2, v.l3⟩
        else acc2
      evalRowDualVestaLoop row z1 z2 negOne (k + 1)
        acc1'.l0 acc1'.l1 acc1'.l2 acc1'.l3 acc2'.l0 acc2'.l1 acc2'.l2 acc2'.l3
    else if c0 == negOne.l0 && c1 == negOne.l1 && c2 == negOne.l2 && c3 == negOne.l3 then
      let acc1' :=
        if hj1 : j < z1.size then
          let v := z1[j].val
          Limbs4.subMod Pasta.qLimbs acc1 ⟨v.l0, v.l1, v.l2, v.l3⟩
        else acc1
      let acc2' :=
        if hj2 : j < z2.size then
          let v := z2[j].val
          Limbs4.subMod Pasta.qLimbs acc2 ⟨v.l0, v.l1, v.l2, v.l3⟩
        else acc2
      evalRowDualVestaLoop row z1 z2 negOne (k + 1)
        acc1'.l0 acc1'.l1 acc1'.l2 acc1'.l3 acc2'.l0 acc2'.l1 acc2'.l2 acc2'.l3
    else
      let acc1' :=
        if hj1 : j < z1.size then
          let v := z1[j].val
          let v0 := v.l0; let v1 := v.l1; let v2 := v.l2; let v3 := v.l3
          if (v0 ||| v1 ||| v2 ||| v3) != 0 then
            Limbs4.addMod Pasta.qLimbs acc1
              (Limbs4.montMul Pasta.qLimbs Pasta.qNegInv ⟨c0, c1, c2, c3⟩ ⟨v0, v1, v2, v3⟩)
          else acc1
        else acc1
      let acc2' :=
        if hj2 : j < z2.size then
          let v := z2[j].val
          let v0 := v.l0; let v1 := v.l1; let v2 := v.l2; let v3 := v.l3
          if (v0 ||| v1 ||| v2 ||| v3) != 0 then
            Limbs4.addMod Pasta.qLimbs acc2
              (Limbs4.montMul Pasta.qLimbs Pasta.qNegInv ⟨c0, c1, c2, c3⟩ ⟨v0, v1, v2, v3⟩)
          else acc2
        else acc2
      evalRowDualVestaLoop row z1 z2 negOne (k + 1)
        acc1'.l0 acc1'.l1 acc1'.l2 acc1'.l3 acc2'.l0 acc2'.l1 acc2'.l2 acc2'.l3
  else
    (toVestaFp ⟨a0, a1, a2, a3⟩, toVestaFp ⟨b0, b1, b2, b3⟩)
termination_by row.size - k

/-- Fast unboxed parallel `computeCrossTerm` specialized for `VestaFp` (Primary circuits). -/
def computeCrossTermFast (shape : R1CSShape VestaFp) (u1 : VestaFp)
    (z1 z2 : Array VestaFp) : Array VestaFp := Id.run do
  let m := shape.numCons
  let matA := shape.r1cs.a
  let matB := shape.r1cs.b
  let matC := shape.r1cs.c
  let aSz := matA.size
  let bSz := matB.size
  let cSz := matC.size
  let negOne := (-VestaFp.one).val
  let computeRange := fun (lo hi : Nat) => Id.run do
    let mut chunk := Array.emptyWithCapacity (hi - lo)
    for i in [lo:hi] do
      let (az1, az2) :=
        if ha : i < aSz then evalRowDualVestaLoop matA[i] z1 z2 negOne 0 0 0 0 0 0 0 0 0
        else (VestaFp.zero, VestaFp.zero)
      let (bz1, bz2) :=
        if hb : i < bSz then evalRowDualVestaLoop matB[i] z1 z2 negOne 0 0 0 0 0 0 0 0 0
        else (VestaFp.zero, VestaFp.zero)
      let (cz1, cz2) :=
        if hc : i < cSz then evalRowDualVestaLoop matC[i] z1 z2 negOne 0 0 0 0 0 0 0 0 0
        else (VestaFp.zero, VestaFp.zero)
      let term := az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1
      chunk := chunk.push term
    return chunk
  if m < 512 then
    return computeRange 0 m
  let numTasks := min 16 ((m + 255) / 256)
  let chunkSize := (m + numTasks - 1) / numTasks
  let mut tasks : Array (Task (Array VestaFp)) := Array.emptyWithCapacity (numTasks - 1)
  for t in [:numTasks - 1] do
    let lo := t * chunkSize
    let hi := min m (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => computeRange lo hi)
  let lastLo := (numTasks - 1) * chunkSize
  let lastHi := min m (lastLo + chunkSize)
  let lastChunk := computeRange lastLo lastHi
  let mut T := Array.emptyWithCapacity m
  for task in tasks do
    T := T ++ task.get
  T := T ++ lastChunk
  return T

/-- Fused unboxed parallel `computeCrossTermFast` + standard R1CS satisfiability check for `z2`
(`(A z2) ∘ (B z2) = C z2`) in a single pass over `(A, B, C)` rows. Returns `(T, isSat2)`. -/
def computeCrossTermAndSatFast (shape : R1CSShape VestaFp) (u1 : VestaFp)
    (z1 z2 : Array VestaFp) : Array VestaFp × Bool := Id.run do
  let m := shape.numCons
  let matA := shape.r1cs.a
  let matB := shape.r1cs.b
  let matC := shape.r1cs.c
  let aSz := matA.size
  let bSz := matB.size
  let cSz := matC.size
  let negOne := (-VestaFp.one).val
  let computeRange := fun (lo hi : Nat) => Id.run do
    let mut chunk := Array.emptyWithCapacity (hi - lo)
    let mut ok := true
    for i in [lo:hi] do
      let (az1, az2) :=
        if ha : i < aSz then evalRowDualVestaLoop matA[i] z1 z2 negOne 0 0 0 0 0 0 0 0 0
        else (VestaFp.zero, VestaFp.zero)
      let (bz1, bz2) :=
        if hb : i < bSz then evalRowDualVestaLoop matB[i] z1 z2 negOne 0 0 0 0 0 0 0 0 0
        else (VestaFp.zero, VestaFp.zero)
      let (cz1, cz2) :=
        if hc : i < cSz then evalRowDualVestaLoop matC[i] z1 z2 negOne 0 0 0 0 0 0 0 0 0
        else (VestaFp.zero, VestaFp.zero)
      if az2 * bz2 != cz2 then ok := false
      let term := az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1
      chunk := chunk.push term
    return (chunk, ok)
  if m < 512 then
    return computeRange 0 m
  let numTasks := min 16 ((m + 255) / 256)
  let chunkSize := (m + numTasks - 1) / numTasks
  let mut tasks : Array (Task (Array VestaFp × Bool)) := Array.emptyWithCapacity (numTasks - 1)
  for t in [:numTasks - 1] do
    let lo := t * chunkSize
    let hi := min m (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => computeRange lo hi)
  let lastLo := (numTasks - 1) * chunkSize
  let lastHi := min m (lastLo + chunkSize)
  let (lastChunk, lastOk) := computeRange lastLo lastHi
  let mut T := Array.emptyWithCapacity m
  let mut allOk := lastOk
  for task in tasks do
    let (ch, ok) := task.get
    T := T ++ ch
    if !ok then allOk := false
  T := T ++ lastChunk
  return (T, allOk)

/-- Fast unboxed parallel `isSatConstraints` specialized for `VestaFp` (Primary circuits). -/
def isSatConstraintsFast (shape : R1CSShape VestaFp) (W X : Array VestaFp) : Bool := Id.run do
  if !shape.isWellFormed then return false
  if W.size != shape.numAux || X.size != shape.numPub then return false
  let z := R1CSShape.assemble W X
  let m := shape.numCons
  let matA := shape.r1cs.a
  let matB := shape.r1cs.b
  let matC := shape.r1cs.c
  let aSz := matA.size
  let bSz := matB.size
  let cSz := matC.size
  let negOne := (-VestaFp.one).val
  let checkRange := fun (lo hi : Nat) => Id.run do
    for i in [lo:hi] do
      let aVal := if ha : i < aSz then evalRowVestaLoop matA[i] z negOne 0 0 0 0 0 else VestaFp.zero
      let bVal := if hb : i < bSz then evalRowVestaLoop matB[i] z negOne 0 0 0 0 0 else VestaFp.zero
      let cVal := if hc : i < cSz then evalRowVestaLoop matC[i] z negOne 0 0 0 0 0 else VestaFp.zero
      if aVal * bVal != cVal then return false
    return true
  if m < 512 then
    return checkRange 0 m
  let numTasks := min 16 ((m + 255) / 256)
  let chunkSize := (m + numTasks - 1) / numTasks
  let mut tasks : Array (Task Bool) := Array.emptyWithCapacity (numTasks - 1)
  for t in [:numTasks - 1] do
    let lo := t * chunkSize
    let hi := min m (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => checkRange lo hi)
  let lastLo := (numTasks - 1) * chunkSize
  let lastHi := min m (lastLo + chunkSize)
  let mut ok := checkRange lastLo lastHi
  for task in tasks do
    if !task.get then ok := false
  return ok

/-- Fast unboxed parallel `isSatRelaxedConstraints` specialized for `VestaFp` (Primary circuits). -/
def isSatRelaxedConstraintsFast (shape : R1CSShape VestaFp) (W E : Array VestaFp)
    (u : VestaFp) (X : Array VestaFp) : Bool := Id.run do
  if !shape.isWellFormed then return false
  if W.size != shape.numAux || E.size != shape.numCons || X.size != shape.numPub then
    return false
  let z := R1CSShape.assembleRelaxed W u X
  let m := shape.numCons
  let matA := shape.r1cs.a
  let matB := shape.r1cs.b
  let matC := shape.r1cs.c
  let aSz := matA.size
  let bSz := matB.size
  let cSz := matC.size
  let eSz := E.size
  let negOne := (-VestaFp.one).val
  let checkRange := fun (lo hi : Nat) => Id.run do
    for i in [lo:hi] do
      let aVal := if ha : i < aSz then evalRowVestaLoop matA[i] z negOne 0 0 0 0 0 else VestaFp.zero
      let bVal := if hb : i < bSz then evalRowVestaLoop matB[i] z negOne 0 0 0 0 0 else VestaFp.zero
      let cVal := if hc : i < cSz then evalRowVestaLoop matC[i] z negOne 0 0 0 0 0 else VestaFp.zero
      let eVal := if he : i < eSz then E[i] else VestaFp.zero
      if aVal * bVal != u * cVal + eVal then return false
    return true
  if m < 512 then
    return checkRange 0 m
  let numTasks := min 16 ((m + 255) / 256)
  let chunkSize := (m + numTasks - 1) / numTasks
  let mut tasks : Array (Task Bool) := Array.emptyWithCapacity (numTasks - 1)
  for t in [:numTasks - 1] do
    let lo := t * chunkSize
    let hi := min m (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => checkRange lo hi)
  let lastLo := (numTasks - 1) * chunkSize
  let lastHi := min m (lastLo + chunkSize)
  let mut ok := checkRange lastLo lastHi
  for task in tasks do
    if !task.get then ok := false
  return ok

/-- Compute the cross-term vector `T` and its blinded Pallas Pedersen commitment `commT` for
folding a fresh instance-witness pair `(U2, W2)` into a running relaxed pair `(U1, W1)`.
Fast-paths the trivial base-fold case where `(W1.W, U1.u, U1.x)` is identically zero (`T = 0`).
Preconditions: `shape.isWellFormed`, `shape.numCons ≤ ck.gens.size`, `W1.W.size == shape.numAux`,
`W2.W.size == shape.numAux`, `U1.x.size == shape.numPub`, `U2.x.size == shape.numPub` (use
`commitTChecked` to enforce, AUD-21). -/
def commitT (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness VestaFp)
    (U2 : R1CSInstance) (W2 : R1CSWitness VestaFp)
    (rT : VestaFp := 0) : Array VestaFp × Lurk.Pallas.Affine :=
  if U1.u == VestaFp.zero && U1.x.all (· == VestaFp.zero) && W1.W.all (· == VestaFp.zero) then
    let T := Array.replicate shape.numCons VestaFp.zero
    let commT := (ck.h.scalarMul rT).toAffine
    (T, commT)
  else
    let z1 := R1CSShape.assembleRelaxed W1.W U1.u U1.x
    let z2 := R1CSShape.assemble W2.W U2.x
    let T := computeCrossTermFast shape U1.u z1 z2
    let commT := Lurk.Pallas.commitBlindedAffine ck T rT
    (T, commT)

/-- Checked cross-term computation and commitment on Pallas enforcing shape well-formedness,
sufficient commitment generators (`shape.numCons ≤ ck.gens.size`), and exact witness/public-input
vector lengths (AUD-21). -/
def commitTChecked (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness VestaFp)
    (U2 : R1CSInstance) (W2 : R1CSWitness VestaFp)
    (rT : VestaFp := 0) : Except String (Array VestaFp × Lurk.Pallas.Affine) := do
  if !shape.isWellFormed then
    throw "Pallas.commitTChecked: R1CS shape is not well-formed"
  if shape.numCons > ck.gens.size then
    throw s!"Pallas.commitTChecked: undersized commitment key ({ck.gens.size} < {shape.numCons})"
  if W1.W.size != shape.numAux then
    throw s!"Pallas.commitTChecked: running W1.W length mismatch ({W1.W.size} vs {shape.numAux})"
  if W2.W.size != shape.numAux then
    throw s!"Pallas.commitTChecked: fresh W2.W length mismatch ({W2.W.size} vs {shape.numAux})"
  if U1.x.size != shape.numPub then
    throw s!"Pallas.commitTChecked: running U1.x length mismatch ({U1.x.size} vs {shape.numPub})"
  if U2.x.size != shape.numPub then
    throw s!"Pallas.commitTChecked: fresh U2.x length mismatch ({U2.x.size} vs {shape.numPub})"
  if U1.u == VestaFp.zero && U1.x.all (· == VestaFp.zero) && W1.W.all (· == VestaFp.zero) then
    let T := Array.replicate shape.numCons VestaFp.zero
    let commT := (ck.h.scalarMul rT).toAffine
    pure (T, commT)
  else
    let z1 := R1CSShape.assembleRelaxed W1.W U1.u U1.x
    let z2 := R1CSShape.assemble W2.W U2.x
    let T := computeCrossTermFast shape U1.u z1 z2
    let commT ← Lurk.Pallas.commitBlindedAffineChecked ck T rT
    pure (T, commT)

/-- Verify that `(inst, wit)` is a satisfying Pallas-committed standard R1CS pair:
checks shape well-formedness, generator sufficiency (`shape.numAux ≤ ck.gens.size`), vector sizes,
`(A z) ∘ (B z) = C z`, and `inst.commW == commitBlindedAffine ck wit.W wit.rW`. -/
def isSat (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (inst : R1CSInstance) (wit : R1CSWitness VestaFp) : Bool :=
  if !(shape.numAux ≤ ck.gens.size && shape.isWellFormed &&
       wit.W.size == shape.numAux && inst.x.size == shape.numPub) then
    false
  else
    let satTask : Task Bool := Task.spawn fun _ => isSatConstraintsFast shape wit.W inst.x
    let commWOk := inst.commW == Lurk.Pallas.commitBlindedAffine ck wit.W wit.rW
    satTask.get && commWOk

/-- Verify that `(inst, wit)` is a satisfying Pallas-committed Relaxed R1CS pair:
checks shape well-formedness, generator sufficiency (`shape.minGenerators ≤ ck.gens.size`),
vector sizes, `(A z) ∘ (B z) = u · (C z) + E`, `inst.commW == commitBlindedAffine ck wit.W wit.rW`,
and `inst.commE == commitBlindedAffine ck wit.E wit.rE`. Runs constraint checking and both
Pedersen commitments concurrently via `Task.spawn`. -/
def isSatRelaxed (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (inst : RelaxedR1CSInstance) (wit : RelaxedR1CSWitness VestaFp) : Bool :=
  if !(shape.minGenerators ≤ ck.gens.size && shape.isWellFormed &&
       wit.W.size == shape.numAux && wit.E.size == shape.numCons &&
       inst.x.size == shape.numPub) then
    false
  else
    let satTask : Task Bool :=
      Task.spawn fun _ => isSatRelaxedConstraintsFast shape wit.W wit.E inst.u inst.x
    let commWTask : Task Bool :=
      Task.spawn fun _ => inst.commW == Lurk.Pallas.commitBlindedAffine ck wit.W wit.rW
    let commE :=
      if wit.E.all (· == VestaFp.zero) then (ck.h.scalarMul wit.rE).toAffine
      else Lurk.Pallas.commitBlindedAffine ck wit.E wit.rE
    let commEOk := inst.commE == commE
    satTask.get && commWTask.get && commEOk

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
- `x'     = U1.x + r · u2.x`

Precondition: `U1.x.size == u2.x.size` (use `foldChecked` to enforce, AUD-21). -/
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

/-- Checked instance folding on Vesta rejecting mismatched public-input arities
(`U1.x.size ≠ u2.x.size`, AUD-21). -/
def foldChecked (U1 : RelaxedR1CSInstance) (u2 : R1CSInstance) (commT : Lurk.Vesta.Affine)
    (r : PallasFp) : Except String RelaxedR1CSInstance := do
  if U1.x.size != u2.x.size then
    throw s!"Vesta.RelaxedR1CSInstance.foldChecked: public input arity mismatch ({U1.x.size} vs {u2.x.size})"
  pure (fold U1 u2 commT r)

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

/-- Commit to a standard witness `w` on Vesta using blinded Pedersen commitment `commW`.
Precondition: `w.W.size ≤ ck.gens.size` (use `commitWitnessChecked` to enforce, AUD-21). -/
def commitWitness (ck : Lurk.Vesta.GeneratorParams) (w : R1CSWitness PallasFp)
    (x : Array PallasFp) : R1CSInstance where
  commW := Lurk.Vesta.commitBlindedAffine ck w.W w.rW
  x := x

/-- Checked standard witness commitment on Vesta rejecting undersized commitment keys
(`w.W.size > ck.gens.size`, AUD-21). -/
def commitWitnessChecked (ck : Lurk.Vesta.GeneratorParams) (w : R1CSWitness PallasFp)
    (x : Array PallasFp) : Except String R1CSInstance := do
  let commW ← Lurk.Vesta.commitBlindedAffineChecked ck w.W w.rW
  pure { commW, x }

/-- Commit to a relaxed witness `w` on Vesta using blinded Pedersen commitments `(commW, commE)`.
Preconditions: `w.W.size ≤ ck.gens.size` and `w.E.size ≤ ck.gens.size` (use
`commitRelaxedWitnessChecked` to enforce, AUD-21). -/
def commitRelaxedWitness (ck : Lurk.Vesta.GeneratorParams) (w : RelaxedR1CSWitness PallasFp)
    (u : PallasFp) (x : Array PallasFp) : RelaxedR1CSInstance where
  commW := Lurk.Vesta.commitBlindedAffine ck w.W w.rW
  commE := Lurk.Vesta.commitBlindedAffine ck w.E w.rE
  u := u
  x := x

/-- Checked relaxed witness commitment on Vesta rejecting undersized commitment keys
(`w.W.size > ck.gens.size` or `w.E.size > ck.gens.size`, AUD-21). -/
def commitRelaxedWitnessChecked (ck : Lurk.Vesta.GeneratorParams)
    (w : RelaxedR1CSWitness PallasFp) (u : PallasFp) (x : Array PallasFp) :
    Except String RelaxedR1CSInstance := do
  let commW ← Lurk.Vesta.commitBlindedAffineChecked ck w.W w.rW
  let commE ← Lurk.Vesta.commitBlindedAffineChecked ck w.E w.rE
  pure { commW, commE, u, x }

/-! ### Zero-RC, register-unboxed `PallasFp` SpMV kernels -/

@[inline] def toPallasFp (l : Limbs4) : PallasFp :=
  if h : Limbs4.lt l Pasta.pLimbs = true then
    ⟨l, Pasta.pLimbs_toNat ▸ (Limbs4.lt_iff l Pasta.pLimbs).mp h⟩
  else PallasFp.zero

/-- Unboxed 4-limb register loop for `row · z` over `PallasFp`: reads `z[j].val.l{0..3}`
borrowed (zero cross-thread atomic RC traffic) and keeps the accumulator in 4 `UInt64` registers
(zero per-nonzero heap allocation). -/
def evalRowPallasLoop (row : Row PallasFp) (z : Array PallasFp) (negOne : Limbs4)
    (k : Nat) (a0 a1 a2 a3 : UInt64) : PallasFp :=
  if hk : k < row.size then
    let entry := row[k]
    let j := entry.1
    if hj : j < z.size then
      let c := entry.2.val
      let c0 := c.l0; let c1 := c.l1; let c2 := c.l2; let c3 := c.l3
      let v := z[j].val
      let v0 := v.l0; let v1 := v.l1; let v2 := v.l2; let v3 := v.l3
      let acc : Limbs4 := ⟨a0, a1, a2, a3⟩
      let one := Pasta.pRMod
      let acc' :=
        if c0 == one.l0 && c1 == one.l1 && c2 == one.l2 && c3 == one.l3 then
          Limbs4.addMod Pasta.pLimbs acc ⟨v0, v1, v2, v3⟩
        else if c0 == negOne.l0 && c1 == negOne.l1 && c2 == negOne.l2 && c3 == negOne.l3 then
          Limbs4.subMod Pasta.pLimbs acc ⟨v0, v1, v2, v3⟩
        else if (v0 ||| v1 ||| v2 ||| v3) != 0 then
          Limbs4.addMod Pasta.pLimbs acc
            (Limbs4.montMul Pasta.pLimbs Pasta.pNegInv ⟨c0, c1, c2, c3⟩ ⟨v0, v1, v2, v3⟩)
        else acc
      evalRowPallasLoop row z negOne (k + 1) acc'.l0 acc'.l1 acc'.l2 acc'.l3
    else
      evalRowPallasLoop row z negOne (k + 1) a0 a1 a2 a3
  else
    toPallasFp ⟨a0, a1, a2, a3⟩
termination_by row.size - k

/-- Unboxed 8-limb register loop for simultaneous `(row · z1, row · z2)` over `PallasFp` with zero
cross-thread atomic RC traffic and zero per-nonzero heap allocation. -/
def evalRowDualPallasLoop (row : Row PallasFp) (z1 z2 : Array PallasFp) (negOne : Limbs4)
    (k : Nat) (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64) : PallasFp × PallasFp :=
  if hk : k < row.size then
    let entry := row[k]
    let j := entry.1
    let c := entry.2.val
    let c0 := c.l0; let c1 := c.l1; let c2 := c.l2; let c3 := c.l3
    let acc1 : Limbs4 := ⟨a0, a1, a2, a3⟩
    let acc2 : Limbs4 := ⟨b0, b1, b2, b3⟩
    let one := Pasta.pRMod
    if c0 == one.l0 && c1 == one.l1 && c2 == one.l2 && c3 == one.l3 then
      let acc1' :=
        if hj1 : j < z1.size then
          let v := z1[j].val
          Limbs4.addMod Pasta.pLimbs acc1 ⟨v.l0, v.l1, v.l2, v.l3⟩
        else acc1
      let acc2' :=
        if hj2 : j < z2.size then
          let v := z2[j].val
          Limbs4.addMod Pasta.pLimbs acc2 ⟨v.l0, v.l1, v.l2, v.l3⟩
        else acc2
      evalRowDualPallasLoop row z1 z2 negOne (k + 1)
        acc1'.l0 acc1'.l1 acc1'.l2 acc1'.l3 acc2'.l0 acc2'.l1 acc2'.l2 acc2'.l3
    else if c0 == negOne.l0 && c1 == negOne.l1 && c2 == negOne.l2 && c3 == negOne.l3 then
      let acc1' :=
        if hj1 : j < z1.size then
          let v := z1[j].val
          Limbs4.subMod Pasta.pLimbs acc1 ⟨v.l0, v.l1, v.l2, v.l3⟩
        else acc1
      let acc2' :=
        if hj2 : j < z2.size then
          let v := z2[j].val
          Limbs4.subMod Pasta.pLimbs acc2 ⟨v.l0, v.l1, v.l2, v.l3⟩
        else acc2
      evalRowDualPallasLoop row z1 z2 negOne (k + 1)
        acc1'.l0 acc1'.l1 acc1'.l2 acc1'.l3 acc2'.l0 acc2'.l1 acc2'.l2 acc2'.l3
    else
      let acc1' :=
        if hj1 : j < z1.size then
          let v := z1[j].val
          let v0 := v.l0; let v1 := v.l1; let v2 := v.l2; let v3 := v.l3
          if (v0 ||| v1 ||| v2 ||| v3) != 0 then
            Limbs4.addMod Pasta.pLimbs acc1
              (Limbs4.montMul Pasta.pLimbs Pasta.pNegInv ⟨c0, c1, c2, c3⟩ ⟨v0, v1, v2, v3⟩)
          else acc1
        else acc1
      let acc2' :=
        if hj2 : j < z2.size then
          let v := z2[j].val
          let v0 := v.l0; let v1 := v.l1; let v2 := v.l2; let v3 := v.l3
          if (v0 ||| v1 ||| v2 ||| v3) != 0 then
            Limbs4.addMod Pasta.pLimbs acc2
              (Limbs4.montMul Pasta.pLimbs Pasta.pNegInv ⟨c0, c1, c2, c3⟩ ⟨v0, v1, v2, v3⟩)
          else acc2
        else acc2
      evalRowDualPallasLoop row z1 z2 negOne (k + 1)
        acc1'.l0 acc1'.l1 acc1'.l2 acc1'.l3 acc2'.l0 acc2'.l1 acc2'.l2 acc2'.l3
  else
    (toPallasFp ⟨a0, a1, a2, a3⟩, toPallasFp ⟨b0, b1, b2, b3⟩)
termination_by row.size - k

/-- Fast unboxed parallel `computeCrossTerm` specialized for `PallasFp` (Secondary circuits). -/
def computeCrossTermFast (shape : R1CSShape PallasFp) (u1 : PallasFp)
    (z1 z2 : Array PallasFp) : Array PallasFp := Id.run do
  let m := shape.numCons
  let matA := shape.r1cs.a
  let matB := shape.r1cs.b
  let matC := shape.r1cs.c
  let aSz := matA.size
  let bSz := matB.size
  let cSz := matC.size
  let negOne := (-PallasFp.one).val
  let computeRange := fun (lo hi : Nat) => Id.run do
    let mut chunk := Array.emptyWithCapacity (hi - lo)
    for i in [lo:hi] do
      let (az1, az2) :=
        if ha : i < aSz then evalRowDualPallasLoop matA[i] z1 z2 negOne 0 0 0 0 0 0 0 0 0
        else (PallasFp.zero, PallasFp.zero)
      let (bz1, bz2) :=
        if hb : i < bSz then evalRowDualPallasLoop matB[i] z1 z2 negOne 0 0 0 0 0 0 0 0 0
        else (PallasFp.zero, PallasFp.zero)
      let (cz1, cz2) :=
        if hc : i < cSz then evalRowDualPallasLoop matC[i] z1 z2 negOne 0 0 0 0 0 0 0 0 0
        else (PallasFp.zero, PallasFp.zero)
      let term := az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1
      chunk := chunk.push term
    return chunk
  if m < 512 then
    return computeRange 0 m
  let numTasks := min 16 ((m + 255) / 256)
  let chunkSize := (m + numTasks - 1) / numTasks
  let mut tasks : Array (Task (Array PallasFp)) := Array.emptyWithCapacity (numTasks - 1)
  for t in [:numTasks - 1] do
    let lo := t * chunkSize
    let hi := min m (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => computeRange lo hi)
  let lastLo := (numTasks - 1) * chunkSize
  let lastHi := min m (lastLo + chunkSize)
  let lastChunk := computeRange lastLo lastHi
  let mut T := Array.emptyWithCapacity m
  for task in tasks do
    T := T ++ task.get
  T := T ++ lastChunk
  return T

/-- Fast unboxed parallel `isSatConstraints` specialized for `PallasFp` (Secondary circuits). -/
def isSatConstraintsFast (shape : R1CSShape PallasFp) (W X : Array PallasFp) : Bool := Id.run do
  if !shape.isWellFormed then return false
  if W.size != shape.numAux || X.size != shape.numPub then return false
  let z := R1CSShape.assemble W X
  let m := shape.numCons
  let matA := shape.r1cs.a
  let matB := shape.r1cs.b
  let matC := shape.r1cs.c
  let aSz := matA.size
  let bSz := matB.size
  let cSz := matC.size
  let negOne := (-PallasFp.one).val
  let checkRange := fun (lo hi : Nat) => Id.run do
    for i in [lo:hi] do
      let aVal := if ha : i < aSz then evalRowPallasLoop matA[i] z negOne 0 0 0 0 0 else PallasFp.zero
      let bVal := if hb : i < bSz then evalRowPallasLoop matB[i] z negOne 0 0 0 0 0 else PallasFp.zero
      let cVal := if hc : i < cSz then evalRowPallasLoop matC[i] z negOne 0 0 0 0 0 else PallasFp.zero
      if aVal * bVal != cVal then return false
    return true
  if m < 512 then
    return checkRange 0 m
  let numTasks := min 16 ((m + 255) / 256)
  let chunkSize := (m + numTasks - 1) / numTasks
  let mut tasks : Array (Task Bool) := Array.emptyWithCapacity (numTasks - 1)
  for t in [:numTasks - 1] do
    let lo := t * chunkSize
    let hi := min m (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => checkRange lo hi)
  let lastLo := (numTasks - 1) * chunkSize
  let lastHi := min m (lastLo + chunkSize)
  let mut ok := checkRange lastLo lastHi
  for task in tasks do
    if !task.get then ok := false
  return ok

/-- Fast unboxed parallel `isSatRelaxedConstraints` specialized for `PallasFp` (Secondary circuits). -/
def isSatRelaxedConstraintsFast (shape : R1CSShape PallasFp) (W E : Array PallasFp)
    (u : PallasFp) (X : Array PallasFp) : Bool := Id.run do
  if !shape.isWellFormed then return false
  if W.size != shape.numAux || E.size != shape.numCons || X.size != shape.numPub then
    return false
  let z := R1CSShape.assembleRelaxed W u X
  let m := shape.numCons
  let matA := shape.r1cs.a
  let matB := shape.r1cs.b
  let matC := shape.r1cs.c
  let aSz := matA.size
  let bSz := matB.size
  let cSz := matC.size
  let eSz := E.size
  let negOne := (-PallasFp.one).val
  let checkRange := fun (lo hi : Nat) => Id.run do
    for i in [lo:hi] do
      let aVal := if ha : i < aSz then evalRowPallasLoop matA[i] z negOne 0 0 0 0 0 else PallasFp.zero
      let bVal := if hb : i < bSz then evalRowPallasLoop matB[i] z negOne 0 0 0 0 0 else PallasFp.zero
      let cVal := if hc : i < cSz then evalRowPallasLoop matC[i] z negOne 0 0 0 0 0 else PallasFp.zero
      let eVal := if he : i < eSz then E[i] else PallasFp.zero
      if aVal * bVal != u * cVal + eVal then return false
    return true
  if m < 512 then
    return checkRange 0 m
  let numTasks := min 16 ((m + 255) / 256)
  let chunkSize := (m + numTasks - 1) / numTasks
  let mut tasks : Array (Task Bool) := Array.emptyWithCapacity (numTasks - 1)
  for t in [:numTasks - 1] do
    let lo := t * chunkSize
    let hi := min m (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => checkRange lo hi)
  let lastLo := (numTasks - 1) * chunkSize
  let lastHi := min m (lastLo + chunkSize)
  let mut ok := checkRange lastLo lastHi
  for task in tasks do
    if !task.get then ok := false
  return ok

/-- Compute the cross-term vector `T` and its blinded Vesta Pedersen commitment `commT` for
folding a fresh instance-witness pair `(U2, W2)` into a running relaxed pair `(U1, W1)`.
Fast-paths the trivial base-fold case where `(W1.W, U1.u, U1.x)` is identically zero (`T = 0`).
Preconditions: `shape.isWellFormed`, `shape.numCons ≤ ck.gens.size`, `W1.W.size == shape.numAux`,
`W2.W.size == shape.numAux`, `U1.x.size == shape.numPub`, `U2.x.size == shape.numPub` (use
`commitTChecked` to enforce, AUD-21). -/
def commitT (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness PallasFp)
    (U2 : R1CSInstance) (W2 : R1CSWitness PallasFp)
    (rT : PallasFp := 0) : Array PallasFp × Lurk.Vesta.Affine :=
  if U1.u == PallasFp.zero && U1.x.all (· == PallasFp.zero) && W1.W.all (· == PallasFp.zero) then
    let T := Array.replicate shape.numCons PallasFp.zero
    let commT := (ck.h.scalarMul rT).toAffine
    (T, commT)
  else
    let z1 := R1CSShape.assembleRelaxed W1.W U1.u U1.x
    let z2 := R1CSShape.assemble W2.W U2.x
    let T := computeCrossTermFast shape U1.u z1 z2
    let commT := Lurk.Vesta.commitBlindedAffine ck T rT
    (T, commT)

/-- Checked cross-term computation and commitment on Vesta enforcing shape well-formedness,
sufficient commitment generators (`shape.numCons ≤ ck.gens.size`), and exact witness/public-input
vector lengths (AUD-21). -/
def commitTChecked (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness PallasFp)
    (U2 : R1CSInstance) (W2 : R1CSWitness PallasFp)
    (rT : PallasFp := 0) : Except String (Array PallasFp × Lurk.Vesta.Affine) := do
  if !shape.isWellFormed then
    throw "Vesta.commitTChecked: R1CS shape is not well-formed"
  if shape.numCons > ck.gens.size then
    throw s!"Vesta.commitTChecked: undersized commitment key ({ck.gens.size} < {shape.numCons})"
  if W1.W.size != shape.numAux then
    throw s!"Vesta.commitTChecked: running W1.W length mismatch ({W1.W.size} vs {shape.numAux})"
  if W2.W.size != shape.numAux then
    throw s!"Vesta.commitTChecked: fresh W2.W length mismatch ({W2.W.size} vs {shape.numAux})"
  if U1.x.size != shape.numPub then
    throw s!"Vesta.commitTChecked: running U1.x length mismatch ({U1.x.size} vs {shape.numPub})"
  if U2.x.size != shape.numPub then
    throw s!"Vesta.commitTChecked: fresh U2.x length mismatch ({U2.x.size} vs {shape.numPub})"
  if U1.u == PallasFp.zero && U1.x.all (· == PallasFp.zero) && W1.W.all (· == PallasFp.zero) then
    let T := Array.replicate shape.numCons PallasFp.zero
    let commT := (ck.h.scalarMul rT).toAffine
    pure (T, commT)
  else
    let z1 := R1CSShape.assembleRelaxed W1.W U1.u U1.x
    let z2 := R1CSShape.assemble W2.W U2.x
    let T := computeCrossTermFast shape U1.u z1 z2
    let commT ← Lurk.Vesta.commitBlindedAffineChecked ck T rT
    pure (T, commT)

/-- Verify that `(inst, wit)` is a satisfying Vesta-committed standard R1CS pair:
checks shape well-formedness, generator sufficiency (`shape.numAux ≤ ck.gens.size`), vector sizes,
`(A z) ∘ (B z) = C z`, and `inst.commW == commitBlindedAffine ck wit.W wit.rW`. -/
def isSat (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (inst : R1CSInstance) (wit : R1CSWitness PallasFp) : Bool :=
  if !(shape.numAux ≤ ck.gens.size && shape.isWellFormed &&
       wit.W.size == shape.numAux && inst.x.size == shape.numPub) then
    false
  else
    let satTask : Task Bool := Task.spawn fun _ => isSatConstraintsFast shape wit.W inst.x
    let commWOk := inst.commW == Lurk.Vesta.commitBlindedAffine ck wit.W wit.rW
    satTask.get && commWOk

/-- Verify that `(inst, wit)` is a satisfying Vesta-committed Relaxed R1CS pair:
checks shape well-formedness, generator sufficiency (`shape.minGenerators ≤ ck.gens.size`),
vector sizes, `(A z) ∘ (B z) = u · (C z) + E`, `inst.commW == commitBlindedAffine ck wit.W wit.rW`,
and `inst.commE == commitBlindedAffine ck wit.E wit.rE`. Runs constraint checking and both
Pedersen commitments concurrently via `Task.spawn`. -/
def isSatRelaxed (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (inst : RelaxedR1CSInstance) (wit : RelaxedR1CSWitness PallasFp) : Bool :=
  if !(shape.minGenerators ≤ ck.gens.size && shape.isWellFormed &&
       wit.W.size == shape.numAux && wit.E.size == shape.numCons &&
       inst.x.size == shape.numPub) then
    false
  else
    let satTask : Task Bool :=
      Task.spawn fun _ => isSatRelaxedConstraintsFast shape wit.W wit.E inst.u inst.x
    let commWTask : Task Bool :=
      Task.spawn fun _ => inst.commW == Lurk.Vesta.commitBlindedAffine ck wit.W wit.rW
    let commE :=
      if wit.E.all (· == PallasFp.zero) then (ck.h.scalarMul wit.rE).toAffine
      else Lurk.Vesta.commitBlindedAffine ck wit.E wit.rE
    let commEOk := inst.commE == commE
    satTask.get && commWTask.get && commEOk

end Vesta

end Lurk.Nova
