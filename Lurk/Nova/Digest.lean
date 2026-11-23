module

public import Lurk.Nova.RelaxedR1CS
public import Lurk.Gadgets.DomainTag
public import Lurk.Gadgets.Poseidon
public import Lurk.Gadgets.Transcript

/-!
# Public-Parameter Digest (`ppDigest`) for Nova on the Pallas/Vesta Cycle

Computes the cryptographic public-parameter digest `PPDigest` binding both compiled R1CS shapes
(`shapePrimary : R1CSShape VestaFp` and `shapeSecondary : R1CSShape PallasFp`) for Nova IVC
(docs/decisions.md D18, D49).

## Construction

1. **Per-shape SAFE sponge hash (`t = 5`, `rate = 4`)**:
   - `shapePrimary` is hashed natively over `VestaFp` with Neptune Poseidon `t = 5`
     (`R_F = 8`, `R_P = 56`, `x^5`), initialized with
     `DomainTag.ioPatternTag (DomainTag.novaPPDigestIOPattern (shapeAbsorbCount shape)) DomainTag.novaPPDigestDomainSep`.
   - Absorbs an injective serialization of the shape:
     `(numPub, numAux, a.size, b.size, c.size, nnzA, nnzB, nnzC)` followed by every row of `a`,
     `b`, `c` encoded as `row.size` followed by `(col, coeff)` pairs.
   - Squeezes 1 field element and truncates to its low `250` bits (`h1 < 2^250 < min(Pasta.p, Pasta.q)`).
   - `shapeSecondary` is hashed symmetrically over `PallasFp` in parallel via `Task.spawn` to
     produce `h2 < 2^250`.
2. **Cross-field combination (`t = 3`, `DomainTag.novaPPDigestDomainSep`)**:
   - `digestPrimary : VestaFp` = `poseidonPerm Vesta.poseidonT3Params #v[tag, h1, h2][1]`
   - `digestSecondary : PallasFp` = `poseidonPerm Pallas.poseidonT3Params #v[tag, h1, h2][1]`
-/

@[expose] public section

namespace Lurk.Nova

/-- Truncation width (in bits) for per-shape digests so both `h1` and `h2` embed injectively into
both `PallasFp` (`Pasta.p`) and `VestaFp` (`Pasta.q`). -/
def ppDigestTruncBits : Nat := 250

/-- Public-parameter digest pair binding both Nova cycle R1CS shapes:
- `primary : VestaFp`: absorbed by the Primary augmented circuit (and Vesta-side NIFS verifier).
- `secondary : PallasFp`: absorbed by the Secondary augmented circuit (and Pallas-side NIFS verifier). -/
structure PPDigest where
  primary : VestaFp
  secondary : PallasFp
  deriving DecidableEq, Inhabited

/-- Production Neptune Poseidon `t = 5` (`rate = 4`, `R_F = 8`, `R_P = 56`, `x^5`) over `VestaFp`. -/
def poseidonT5Vesta : PoseidonParams VestaFp 5 :=
  PoseidonParams.mkNeptuneParams 5 4 56

/-- Production Neptune Poseidon `t = 5` (`rate = 4`, `R_F = 8`, `R_P = 56`, `x^5`) over `PallasFp`. -/
def poseidonT5Pallas : PoseidonParams PallasFp 5 :=
  PoseidonParams.mkNeptuneParams 5 4 56

/-- Exact number of field elements absorbed when serializing `shape` for `hashR1CSShapeFull`:
8 header fields `(numPub, numAux, a.size, b.size, c.size, nnzA, nnzB, nnzC)` plus `row.size` and
`2 * row.size` `(col, coeff)` pairs for every row of `a`, `b`, and `c`. -/
def shapeAbsorbCount {F : Type} (shape : R1CSShape F) : Nat :=
  8 + shape.r1cs.a.size + shape.r1cs.b.size + shape.r1cs.c.size + 2 * shape.r1cs.nnz

/-- Streaming SAFE rate-4 Poseidon duplex sponge hash of an `R1CSShape F`, matching
`Transcript.initPattern` (`DomainTag.novaPPDigestIOPattern`, `DomainTag.novaPPDigestDomainSep`) +
`Transcript.absorbFields` + `Transcript.squeezeField` bit-for-bit without allocating an
intermediate `List F`. -/
def hashR1CSShapeFull {F : Type} [PrimeField F] (params : PoseidonParams F 5)
    (shape : R1CSShape F) : F := Id.run do
  let count := shapeAbsorbCount shape
  let tag : F := ((DomainTag.ioPatternTag (DomainTag.novaPPDigestIOPattern count)
    DomainTag.novaPPDigestDomainSep : Nat) : F)
  let mut s0 : F := tag
  let mut s1 : F := 0
  let mut s2 : F := 0
  let mut s3 : F := 0
  let mut s4 : F := 0
  let mut pos : Nat := 0
  let absorb (s0 s1 s2 s3 s4 : F) (pos : Nat) (x : F) : F × F × F × F × F × Nat :=
    if pos >= 4 then
      let v := poseidonPerm params #v[s0, s1, s2, s3, s4]
      (v[0], v[1] + x, v[2], v[3], v[4], 1)
    else
      match pos with
      | 0 => (s0, s1 + x, s2, s3, s4, 1)
      | 1 => (s0, s1, s2 + x, s3, s4, 2)
      | 2 => (s0, s1, s2, s3 + x, s4, 3)
      | _ => (s0, s1, s2, s3, s4 + x, 4)
  -- Header: (numPub, numAux, a.size, b.size, c.size, nnzA, nnzB, nnzC)
  let header : Array F := #[
    ((shape.numPub : Nat) : F),
    ((shape.numAux : Nat) : F),
    ((shape.r1cs.a.size : Nat) : F),
    ((shape.r1cs.b.size : Nat) : F),
    ((shape.r1cs.c.size : Nat) : F),
    ((shape.r1cs.nnzA : Nat) : F),
    ((shape.r1cs.nnzB : Nat) : F),
    ((shape.r1cs.nnzC : Nat) : F)
  ]
  for x in header do
    let (n0, n1, n2, n3, n4, np) := absorb s0 s1 s2 s3 s4 pos x
    s0 := n0; s1 := n1; s2 := n2; s3 := n3; s4 := n4; pos := np
  -- Matrices A, B, C: for each row, absorb row.size followed by (col, coeff) pairs.
  let mats : Array (Array (Row F)) := #[shape.r1cs.a, shape.r1cs.b, shape.r1cs.c]
  for mat in mats do
    for row in mat do
      let (n0, n1, n2, n3, n4, np) := absorb s0 s1 s2 s3 s4 pos ((row.size : Nat) : F)
      s0 := n0; s1 := n1; s2 := n2; s3 := n3; s4 := n4; pos := np
      for (col, coeff) in row do
        let (c0, c1, c2, c3, c4, cp) := absorb s0 s1 s2 s3 s4 pos ((col : Nat) : F)
        let (v0, v1, v2, v3, v4, vp) := absorb c0 c1 c2 c3 c4 cp coeff
        s0 := v0; s1 := v1; s2 := v2; s3 := v3; s4 := v4; pos := vp
  -- Squeeze lane 1 (permute once since sponge was in absorbing phase).
  let out := poseidonPerm params #v[s0, s1, s2, s3, s4]
  return out[1]

/-- Hash an `R1CSShape F` and truncate the squeezed digest to its low `ppDigestTruncBits` (250)
bits (`< 2^250 < min(Pasta.p, Pasta.q)`). -/
def hashR1CSShape {F : Type} [PrimeField F] (params : PoseidonParams F 5)
    (shape : R1CSShape F) : Nat :=
  PrimeField.toNat (hashR1CSShapeFull params shape) % 2 ^ ppDigestTruncBits

/-- Hash the Primary R1CS shape (`VestaFp`) into a 250-bit natural number. -/
def hashShapePrimary (shapePrimary : R1CSShape VestaFp) : Nat :=
  hashR1CSShape poseidonT5Vesta shapePrimary

/-- Hash the Secondary R1CS shape (`PallasFp`) into a 250-bit natural number. -/
def hashShapeSecondary (shapeSecondary : R1CSShape PallasFp) : Nat :=
  hashR1CSShape poseidonT5Pallas shapeSecondary

/-- Compute the dual-field `PPDigest` binding both `shapePrimary` (`VestaFp`) and
`shapeSecondary` (`PallasFp`). Evaluates both `t = 5` shape hashes in parallel with `Task.spawn`,
then combines `(novaPPDigestDomainSep, h1, h2)` via `t = 3` Poseidon in each curve's field. -/
def computePPDigest (shapePrimary : R1CSShape VestaFp)
    (shapeSecondary : R1CSShape PallasFp) : PPDigest :=
  let h1Task : Task Nat := Task.spawn fun _ => hashShapePrimary shapePrimary
  let h2 : Nat := hashShapeSecondary shapeSecondary
  let h1 : Nat := h1Task.get
  let tagNat := DomainTag.novaPPDigestDomainSep.toNat
  let primary := (poseidonPerm Lurk.Vesta.poseidonT3Params
    #v[VestaFp.ofNat tagNat, VestaFp.ofNat h1, VestaFp.ofNat h2])[1]
  let secondary := (poseidonPerm Lurk.Pallas.poseidonT3Params
    #v[PallasFp.ofNat tagNat, PallasFp.ofNat h1, PallasFp.ofNat h2])[1]
  { primary, secondary }

end Lurk.Nova
