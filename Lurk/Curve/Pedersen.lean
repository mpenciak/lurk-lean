module

public import Lurk.Curve.MSM
public import Lurk.Gadgets.Poseidon
public import Lurk.Gadgets.DomainTag

/-!
# Pedersen Commitments & Deterministic Poseidon Generator Derivation

Pure-Lean try-and-increment hash-to-curve using our verified Neptune Poseidon (`t = 3`)
permutation (`Lurk/Gadgets/Poseidon.lean`) with dedicated domain tags in `DomainTag.lean`
(docs/decisions.md D44):
- Derives deterministic, prefix-stable Pedersen generator bases `(G_0, ..., G_{n-1}, H)` for
  both `Pallas` (base `PallasFp`, scalar `VestaFp`) and `Vesta` (base `VestaFp`, scalar `PallasFp`).
- Uses `sqrtCanonical` (even canonical representative) for deterministic `y`-coordinate selection.
- Since both Pasta curves have prime order (cofactor 1), every affine point on `y² = x³ + 5` is a
  valid generator of the full group.
- Provides `GeneratorParams`, `commit`, `commitBlinded`, `commitAffine`, and `commitBlindedAffine`
  backed by parallel signed-bucket Pippenger MSM (`Lurk/Curve/MSM.lean`).
-/

@[expose] public section

namespace Lurk

/-! ## Pallas Pedersen Commitments (base `PallasFp`, scalars `VestaFp`) -/

namespace Pallas

/-- Production Neptune Poseidon (`t = 3`, `R_F = 8`, `R_P = 55`, `x^5`) over `PallasFp`. -/
def poseidonT3Params : PoseidonParams PallasFp 3 :=
  PoseidonParams.mkNeptuneParams 3 4 55

/-- Try-and-increment hash-to-curve on Pallas using Neptune Poseidon (`t = 3`):
evaluates `x = poseidonPerm(tag, idx, attempt)[1]` for `attempt = 0, 1, ...` until
`x³ + 5` is a quadratic residue in `PallasFp`, then selects its canonical even square root `y`. -/
def hashToCurveWithParams (params : PoseidonParams PallasFp 3) (tag idx : Nat) : Affine :=
  Id.run do
    let tagF : PallasFp := PallasFp.ofNat tag
    let idxF : PallasFp := PallasFp.ofNat idx
    for attempt in [:1024] do
      let x := (poseidonPerm params #v[tagF, idxF, PallasFp.ofNat attempt])[1]
      let rhs := x.sqr * x + b
      match rhs.sqrtCanonical with
      | some y => return ⟨x, y, false⟩
      | none => pure ()
    return Affine.generator

/-- Derive the `idx`-th Pallas Pedersen message generator `G_idx` (`DomainTag.pedersenGenPallasTag`). -/
def deriveGenerator (idx : Nat) : Affine :=
  hashToCurveWithParams poseidonT3Params DomainTag.pedersenGenPallasTag idx

/-- Derive the Pallas Pedersen blinding generator `H` (`DomainTag.pedersenGenPallasBlindingTag`). -/
def deriveBlindingGenerator : Affine :=
  hashToCurveWithParams poseidonT3Params DomainTag.pedersenGenPallasBlindingTag 0

/-- Pedersen commitment generator parameters `(G_0, ..., G_{n-1}, H)` on Pallas, with a pre-packed
`64 * gens.size`-byte `ByteArray` cache (`packedBases`) so repeated MSM commitments avoid
re-packing immutable generator bases. -/
structure GeneratorParams where
  /-- Message generators `G_0, ..., G_{n-1}`. -/
  gens : Array Affine
  /-- Domain-separated blinding generator `H`. -/
  h : Affine
  /-- Pre-packed little-endian Montgomery limbs `(x, y)` for `gens` (`64` bytes/pt). -/
  packedBases : ByteArray := ByteArray.empty
  deriving DecidableEq, Inhabited

namespace GeneratorParams

/-- Deterministically generate `n` Pallas Pedersen message generators plus blinding generator `H`.
Parallelizes across chunks with `Task.spawn` when `n ≥ 64`, packing `packedBases` in the same
pass. -/
def generate (n : Nat) : GeneratorParams := Id.run do
  let params := poseidonT3Params
  let h := hashToCurveWithParams params DomainTag.pedersenGenPallasBlindingTag 0
  if n == 0 then
    return ⟨#[], h, ByteArray.empty⟩
  if n < 64 then
    let mut gens : Array Affine := Array.mkEmpty n
    for i in [:n] do
      gens := gens.push (hashToCurveWithParams params DomainTag.pedersenGenPallasTag i)
    return ⟨gens, h, packBases gens⟩
  let numChunks := min 16 ((n + 15) / 16)
  let chunkSize := (n + numChunks - 1) / numChunks
  let mut tasks : Array (Task (Array Affine × ByteArray)) := Array.mkEmpty numChunks
  for t in [:numChunks] do
    let lo := t * chunkSize
    let hi := min n (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => Id.run do
        let mut chunk : Array Affine := Array.mkEmpty (hi - lo)
        for i in [lo:hi] do
          chunk := chunk.push (hashToCurveWithParams params DomainTag.pedersenGenPallasTag i)
        return (chunk, packBases chunk))
  let mut gens : Array Affine := Array.mkEmpty n
  let mut packed : ByteArray := ByteArray.emptyWithCapacity (n * 64)
  for task in tasks do
    let (ch, chBytes) := task.get
    gens := gens ++ ch
    packed := packed ++ chBytes
  return ⟨gens, h, packed⟩

end GeneratorParams

/-- Unblinded Pedersen vector commitment `∑_{i} vals[i] · G_i` on Pallas. -/
def commit (params : GeneratorParams) (vals : Array VestaFp) : Jacobian :=
  if params.packedBases.size == params.gens.size * 64 then
    msmPrepacked params.packedBases vals
  else
    msm params.gens vals

/-- Blinded Pedersen vector commitment `∑_{i} vals[i] · G_i + blind · H` on Pallas. -/
def commitBlinded (params : GeneratorParams) (vals : Array VestaFp) (blind : VestaFp) : Jacobian :=
  (commit params vals).add (params.h.scalarMul blind)

/-- Unblinded Pedersen vector commitment in affine form on Pallas. -/
def commitAffine (params : GeneratorParams) (vals : Array VestaFp) : Affine :=
  (commit params vals).toAffine

/-- Blinded Pedersen vector commitment in affine form on Pallas. -/
def commitBlindedAffine (params : GeneratorParams) (vals : Array VestaFp) (blind : VestaFp) :
    Affine :=
  (commitBlinded params vals blind).toAffine

end Pallas

/-! ## Vesta Pedersen Commitments (base `VestaFp`, scalars `PallasFp`) -/

namespace Vesta

/-- Production Neptune Poseidon (`t = 3`, `R_F = 8`, `R_P = 55`, `x^5`) over `VestaFp`. -/
def poseidonT3Params : PoseidonParams VestaFp 3 :=
  PoseidonParams.mkNeptuneParams 3 4 55

/-- Try-and-increment hash-to-curve on Vesta using Neptune Poseidon (`t = 3`):
evaluates `x = poseidonPerm(tag, idx, attempt)[1]` for `attempt = 0, 1, ...` until
`x³ + 5` is a quadratic residue in `VestaFp`, then selects its canonical even square root `y`. -/
def hashToCurveWithParams (params : PoseidonParams VestaFp 3) (tag idx : Nat) : Affine :=
  Id.run do
    let tagF : VestaFp := VestaFp.ofNat tag
    let idxF : VestaFp := VestaFp.ofNat idx
    for attempt in [:1024] do
      let x := (poseidonPerm params #v[tagF, idxF, VestaFp.ofNat attempt])[1]
      let rhs := x.sqr * x + b
      match rhs.sqrtCanonical with
      | some y => return ⟨x, y, false⟩
      | none => pure ()
    return Affine.generator

/-- Derive the `idx`-th Vesta Pedersen message generator `G_idx` (`DomainTag.pedersenGenVestaTag`). -/
def deriveGenerator (idx : Nat) : Affine :=
  hashToCurveWithParams poseidonT3Params DomainTag.pedersenGenVestaTag idx

/-- Derive the Vesta Pedersen blinding generator `H` (`DomainTag.pedersenGenVestaBlindingTag`). -/
def deriveBlindingGenerator : Affine :=
  hashToCurveWithParams poseidonT3Params DomainTag.pedersenGenVestaBlindingTag 0

/-- Pedersen commitment generator parameters `(G_0, ..., G_{n-1}, H)` on Vesta, with a pre-packed
`64 * gens.size`-byte `ByteArray` cache (`packedBases`) so repeated MSM commitments avoid
re-packing immutable generator bases. -/
structure GeneratorParams where
  /-- Message generators `G_0, ..., G_{n-1}`. -/
  gens : Array Affine
  /-- Domain-separated blinding generator `H`. -/
  h : Affine
  /-- Pre-packed little-endian Montgomery limbs `(x, y)` for `gens` (`64` bytes/pt). -/
  packedBases : ByteArray := ByteArray.empty
  deriving DecidableEq, Inhabited

namespace GeneratorParams

/-- Deterministically generate `n` Vesta Pedersen message generators plus blinding generator `H`.
Parallelizes across chunks with `Task.spawn` when `n ≥ 64`, packing `packedBases` in the same
pass. -/
def generate (n : Nat) : GeneratorParams := Id.run do
  let params := poseidonT3Params
  let h := hashToCurveWithParams params DomainTag.pedersenGenVestaBlindingTag 0
  if n == 0 then
    return ⟨#[], h, ByteArray.empty⟩
  if n < 64 then
    let mut gens : Array Affine := Array.mkEmpty n
    for i in [:n] do
      gens := gens.push (hashToCurveWithParams params DomainTag.pedersenGenVestaTag i)
    return ⟨gens, h, packBases gens⟩
  let numChunks := min 16 ((n + 15) / 16)
  let chunkSize := (n + numChunks - 1) / numChunks
  let mut tasks : Array (Task (Array Affine × ByteArray)) := Array.mkEmpty numChunks
  for t in [:numChunks] do
    let lo := t * chunkSize
    let hi := min n (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => Id.run do
        let mut chunk : Array Affine := Array.mkEmpty (hi - lo)
        for i in [lo:hi] do
          chunk := chunk.push (hashToCurveWithParams params DomainTag.pedersenGenVestaTag i)
        return (chunk, packBases chunk))
  let mut gens : Array Affine := Array.mkEmpty n
  let mut packed : ByteArray := ByteArray.emptyWithCapacity (n * 64)
  for task in tasks do
    let (ch, chBytes) := task.get
    gens := gens ++ ch
    packed := packed ++ chBytes
  return ⟨gens, h, packed⟩

end GeneratorParams

/-- Unblinded Pedersen vector commitment `∑_{i} vals[i] · G_i` on Vesta. -/
def commit (params : GeneratorParams) (vals : Array PallasFp) : Jacobian :=
  if params.packedBases.size == params.gens.size * 64 then
    msmPrepacked params.packedBases vals
  else
    msm params.gens vals

/-- Blinded Pedersen vector commitment `∑_{i} vals[i] · G_i + blind · H` on Vesta. -/
def commitBlinded (params : GeneratorParams) (vals : Array PallasFp) (blind : PallasFp) : Jacobian :=
  (commit params vals).add (params.h.scalarMul blind)

/-- Unblinded Pedersen vector commitment in affine form on Vesta. -/
def commitAffine (params : GeneratorParams) (vals : Array PallasFp) : Affine :=
  (commit params vals).toAffine

/-- Blinded Pedersen vector commitment in affine form on Vesta. -/
def commitBlindedAffine (params : GeneratorParams) (vals : Array PallasFp) (blind : PallasFp) :
    Affine :=
  (commitBlinded params vals blind).toAffine

end Vesta

end Lurk
