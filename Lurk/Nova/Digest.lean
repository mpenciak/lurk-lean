module

public import Lurk.Nova.RelaxedR1CS

/-!
# Public-Parameter Digest (`ppDigest`) for Nova on the Pallas/Vesta Cycle

Computes the cryptographic public-parameter digest `PPDigest` binding the user step arity, both
compiled R1CS shapes (`shapePrimary : R1CSShape VestaFp` and `shapeSecondary : R1CSShape PallasFp`),
and both Pedersen commitment keys (`ckPrimary : Lurk.Pallas.GeneratorParams` and
`ckSecondary : Lurk.Vesta.GeneratorParams`) for Nova IVC (docs/decisions.md D49, D63; AUD-19,
AUD-24).

## Construction (D63)

Because `ppDigest` is computed exclusively off-circuit during `PublicParams.setup` / verification,
it uses a self-contained, zero-dependency pure-Lean FIPS 180-4 SHA-256 implementation (`Sha256`,
zero `@[extern]` per D2/D40, zero Mathlib per D4):

1. **Domain-separated parallel sub-hashes (`Task.spawn`)**:
   - `hashShapePrimary` / `hashShapeSecondary`: hashes each sparse matrix (`a`, `b`, `c`) in
     parallel with tag `"lurk2/nova/shape_mat/v01"` (`mat.size`, then per row `row.size` and
     `(col : UInt64 LE, coeff.toLimbs4 : 32B LE)`), then combines
     `(numPub, numAux, a.size, b.size, c.size, nnzA, nnzB, nnzC, hA, hB, hC)` under tag
     `"lurk2/nova/r1csShape/v01"`.
   - `hashCKPrimary` / `hashCKSecondary`: hashes `(gens.size, G_0..G_{n-1}, H)` under tags
     `"lurk2/nova/ck_pallas/v01"` and `"lurk2/nova/ck__vesta/v01"`, encoding every affine point as
     `(x.toLimbs4 : 32B LE, y.toLimbs4 : 32B LE, isInf : 1B)`.
2. **Root hash & 250-bit cross-field embedding**:
   - Computes `root = SHA-256("lurk2/nova/pp_digest/v01" || arity || hShapeP || hShapeS || hCkP || hCkS)`.
   - Truncates `root` (little-endian) to its low `ppDigestTruncBits = 250` bits
     (`digestNat < 2^250 < min(Pasta.p, Pasta.q)`).
   - Embeds `digestNat` injectively into both fields:
     `primary = VestaFp.ofNat digestNat` and `secondary = PallasFp.ofNat digestNat`.
-/

@[expose] public section

namespace Lurk.Nova

/-! ## Pure-Lean FIPS 180-4 SHA-256 -/

namespace Sha256

/-- FIPS 180-4 SHA-256 round constants `K[0..63]`. -/
def roundConsts : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] def bigSigma0 (x : UInt32) : UInt32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

@[inline] def bigSigma1 (x : UInt32) : UInt32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

@[inline] def smallSigma0 (x : UInt32) : UInt32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

@[inline] def smallSigma1 (x : UInt32) : UInt32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

@[inline] def ch (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

@[inline] def maj (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

@[inline] def loadBE32 (buf : ByteArray) (off : Nat) : UInt32 :=
  ((buf.get! off).toUInt32 <<< 24) |||
  ((buf.get! (off + 1)).toUInt32 <<< 16) |||
  ((buf.get! (off + 2)).toUInt32 <<< 8) |||
  (buf.get! (off + 3)).toUInt32

/-- Streaming SHA-256 hasher state with a reusable 64-byte block buffer and 16-word schedule ring
buffer so block compression performs zero heap allocations when linearly owned. -/
structure State where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32
  buf : ByteArray
  bufLen : Nat
  totalBytes : UInt64
  w : Array UInt32

/-- Initialize a fresh SHA-256 streaming state with FIPS 180-4 IVs. -/
def init : State where
  h0 := 0x6a09e667
  h1 := 0xbb67ae85
  h2 := 0x3c6ef372
  h3 := 0xa54ff53a
  h4 := 0x510e527f
  h5 := 0x9b05688c
  h6 := 0x1f83d9ab
  h7 := 0x5be0cd19
  buf := ByteArray.mk (Array.replicate 64 0)
  bufLen := 0
  totalBytes := 0
  w := Array.replicate 16 0

/-- Compress the 64-byte block in `s.buf` into `s.h0..s.h7`, resetting `s.bufLen := 0`. -/
def compress (s : State) : State := Id.run do
  let buf := s.buf
  let mut w := s.w
  for i in [:16] do
    w := w.set! i (loadBE32 buf (i * 4))
  let mut a := s.h0
  let mut b := s.h1
  let mut c := s.h2
  let mut d := s.h3
  let mut e := s.h4
  let mut f := s.h5
  let mut g := s.h6
  let mut h := s.h7
  let kArr := roundConsts
  for i in [:64] do
    let mut wi : UInt32 := 0
    if i < 16 then
      wi := w[i]!
    else
      let idx := i &&& 15
      let wNew := smallSigma1 w[(i - 2) &&& 15]! + w[(i - 7) &&& 15]! +
                  smallSigma0 w[(i - 15) &&& 15]! + w[idx]!
      w := w.set! idx wNew
      wi := wNew
    let t1 := h + bigSigma1 e + ch e f g + kArr[i]! + wi
    let t2 := bigSigma0 a + maj a b c
    h := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return {
    s with
    h0 := s.h0 + a
    h1 := s.h1 + b
    h2 := s.h2 + c
    h3 := s.h3 + d
    h4 := s.h4 + e
    h5 := s.h5 + f
    h6 := s.h6 + g
    h7 := s.h7 + h
    bufLen := 0
    w
  }

/-- Absorb a single byte into the SHA-256 state. -/
@[inline] def updateByte (s : State) (byte : UInt8) : State :=
  let buf := s.buf.set! s.bufLen byte
  let bufLen := s.bufLen + 1
  let totalBytes := s.totalBytes + 1
  let s' := { s with buf, bufLen, totalBytes }
  if bufLen == 64 then compress s' else s'

/-- Absorb a `ByteArray` into the SHA-256 state. -/
def updateBytes (s : State) (data : ByteArray) : State := Id.run do
  let mut st := s
  let n := data.size
  for i in [:n] do
    st := updateByte st (data.get! i)
  return st

/-- Absorb a UTF-8 `String` into the SHA-256 state. -/
@[inline] def updateString (s : State) (str : String) : State :=
  updateBytes s str.toUTF8

/-- Absorb a `UInt64` in little-endian byte order (8 bytes), using a fast path when the 64-byte
block buffer has at least 8 bytes free. -/
@[inline] def updateUInt64LE (s : State) (x : UInt64) : State :=
  let pos := s.bufLen
  if pos <= 56 then
    let buf := s.buf
      |>.set! pos x.toUInt8
      |>.set! (pos + 1) (x >>> 8).toUInt8
      |>.set! (pos + 2) (x >>> 16).toUInt8
      |>.set! (pos + 3) (x >>> 24).toUInt8
      |>.set! (pos + 4) (x >>> 32).toUInt8
      |>.set! (pos + 5) (x >>> 40).toUInt8
      |>.set! (pos + 6) (x >>> 48).toUInt8
      |>.set! (pos + 7) (x >>> 56).toUInt8
    let bufLen := pos + 8
    let totalBytes := s.totalBytes + 8
    let s' := { s with buf, bufLen, totalBytes }
    if bufLen == 64 then compress s' else s'
  else
    let s := updateByte s x.toUInt8
    let s := updateByte s (x >>> 8).toUInt8
    let s := updateByte s (x >>> 16).toUInt8
    let s := updateByte s (x >>> 24).toUInt8
    let s := updateByte s (x >>> 32).toUInt8
    let s := updateByte s (x >>> 40).toUInt8
    let s := updateByte s (x >>> 48).toUInt8
    updateByte s (x >>> 56).toUInt8

/-- Absorb a 4-limb little-endian field element (`Limbs4`, 32 bytes). -/
@[inline] def updateLimbs4LE (s : State) (l : Limbs4) : State :=
  let s := updateUInt64LE s l.l0
  let s := updateUInt64LE s l.l1
  let s := updateUInt64LE s l.l2
  updateUInt64LE s l.l3

/-- Finalize the SHA-256 state with FIPS 180-4 padding and return the 32-byte digest. -/
def finalize (s : State) : ByteArray := Id.run do
  let bitLen : UInt64 := s.totalBytes * 8
  let mut st := updateByte s 0x80
  while st.bufLen != 56 do
    st := updateByte st 0x00
  -- Append 64-bit big-endian bit length (brings bufLen from 56 to 64 and compresses).
  st := updateByte st (bitLen >>> 56).toUInt8
  st := updateByte st (bitLen >>> 48).toUInt8
  st := updateByte st (bitLen >>> 40).toUInt8
  st := updateByte st (bitLen >>> 32).toUInt8
  st := updateByte st (bitLen >>> 24).toUInt8
  st := updateByte st (bitLen >>> 16).toUInt8
  st := updateByte st (bitLen >>> 8).toUInt8
  st := updateByte st bitLen.toUInt8
  let words : Array UInt32 := #[st.h0, st.h1, st.h2, st.h3, st.h4, st.h5, st.h6, st.h7]
  let mut out := ByteArray.emptyWithCapacity 32
  for w in words do
    out := out.push (w >>> 24).toUInt8
    out := out.push (w >>> 16).toUInt8
    out := out.push (w >>> 8).toUInt8
    out := out.push w.toUInt8
  return out

/-- One-shot SHA-256 hash of a `ByteArray` (returns 32 bytes). -/
def hash (data : ByteArray) : ByteArray :=
  finalize (updateBytes init data)

/-- One-shot SHA-256 hash of a UTF-8 `String` (returns 32 bytes). -/
def hashString (str : String) : ByteArray :=
  hash str.toUTF8

def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n.toNat)
  else Char.ofNat ('a'.toNat + (n.toNat - 10))

/-- Lowercase hexadecimal encoding of a `ByteArray` (useful for NIST KAT checks). -/
def toHex (data : ByteArray) : String := Id.run do
  let mut chars : Array Char := Array.mkEmpty (data.size * 2)
  for i in [:data.size] do
    let b := data.get! i
    chars := chars.push (hexDigit (b >>> 4))
    chars := chars.push (hexDigit (b &&& 0x0f))
  return String.ofList chars.toList

end Sha256

/-! ## Public-Parameter Digest (`PPDigest`) -/

/-- Truncation width (in bits) for `PPDigest` so the resulting canonical natural number embeds
injectively into both `PallasFp` (`Pasta.p`) and `VestaFp` (`Pasta.q`):
`2^250 < min(Pasta.p, Pasta.q)`. -/
def ppDigestTruncBits : Nat := 250

/-- Fixed 24-byte ASCII domain separators for the `computePPDigest` SHA-256 tree hash
(all exact multiples of 8 bytes so subsequent `UInt64`/`Limbs4` writes stay 8-byte aligned). -/
def ppDigestMatrixTag : String := "lurk2/nova/shape_mat/v01"
def ppDigestMatChunkTag : String := "lurk2/nova/mat_chunk/v01"
def ppDigestShapeTag : String := "lurk2/nova/r1csShape/v01"
def ppDigestCKPallasTag : String := "lurk2/nova/ck_pallas/v01"
def ppDigestCKVestaTag : String := "lurk2/nova/ck__vesta/v01"
def ppDigestRootTag : String := "lurk2/nova/pp_digest/v01"

/-- Fixed row-chunk size for deterministic parallel SHA-256 hashing of large sparse matrices. -/
def ppDigestMatrixChunkRows : Nat := 4096

/-- Public-parameter digest pair binding `arity`, both Nova cycle R1CS shapes, and both Pedersen
commitment keys:
- `primary : VestaFp`: absorbed by the Primary augmented circuit (and Vesta-side NIFS verifier).
- `secondary : PallasFp`: absorbed by the Secondary augmented circuit (and Pallas-side NIFS verifier).

Both fields carry the exact same 250-bit canonical value (`primary.toNat = secondary.toNat < 2^250`). -/
structure PPDigest where
  primary : VestaFp
  secondary : PallasFp
  deriving DecidableEq, Inhabited

/-- Interpret a 32-byte SHA-256 digest as little-endian and truncate to its low 250 bits
(`< 2^250 < min(Pasta.p, Pasta.q)`). -/
def bytesToTrunc250 (d : ByteArray) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | idx + 1, acc =>
      let byte := d.get! idx
      let masked := if idx == 31 then byte &&& 0x03 else byte
      go idx (acc * 256 + masked.toNat)
  go 32 0

/-- Hash a contiguous row slice `mat[lo..hi)` via SHA-256 under `ppDigestMatChunkTag`. -/
def hashSparseMatrixChunk {F : Type} (toLimbs : F → Limbs4) (mat : Array (Row F))
    (chunkIdx lo hi : Nat) : ByteArray := Id.run do
  let mut st := Sha256.updateString Sha256.init ppDigestMatChunkTag
  st := Sha256.updateUInt64LE st chunkIdx.toUInt64
  st := Sha256.updateUInt64LE st (hi - lo).toUInt64
  for r in [lo:hi] do
    let row := mat[r]!
    st := Sha256.updateUInt64LE st row.size.toUInt64
    for (col, coeff) in row do
      st := Sha256.updateUInt64LE st col.toUInt64
      st := Sha256.updateLimbs4LE st (toLimbs coeff)
  return Sha256.finalize st

/-- Hash a sparse R1CS matrix (`Array (Row F)`) via SHA-256 with domain tag `ppDigestMatrixTag`.
For matrices with `> ppDigestMatrixChunkRows` rows, hashes fixed `ppDigestMatrixChunkRows`-row
chunks in parallel via `Task.spawn` and combines the chunk hashes deterministically. -/
def hashSparseMatrix {F : Type} (toLimbs : F → Limbs4) (mat : Array (Row F)) : ByteArray :=
  Id.run do
    let n := mat.size
    if n <= ppDigestMatrixChunkRows then
      let mut st := Sha256.updateString Sha256.init ppDigestMatrixTag
      st := Sha256.updateUInt64LE st n.toUInt64
      st := Sha256.updateUInt64LE st 0 -- single-chunk mode marker
      for row in mat do
        st := Sha256.updateUInt64LE st row.size.toUInt64
        for (col, coeff) in row do
          st := Sha256.updateUInt64LE st col.toUInt64
          st := Sha256.updateLimbs4LE st (toLimbs coeff)
      return Sha256.finalize st
    else
      let chunkSize := ppDigestMatrixChunkRows
      let numChunks := (n + chunkSize - 1) / chunkSize
      let mut tasks : Array (Task ByteArray) := Array.mkEmpty numChunks
      for c in [:numChunks] do
        let lo := c * chunkSize
        let hi := min n (lo + chunkSize)
        tasks := tasks.push (Task.spawn fun _ => hashSparseMatrixChunk toLimbs mat c lo hi)
      let mut st := Sha256.updateString Sha256.init ppDigestMatrixTag
      st := Sha256.updateUInt64LE st n.toUInt64
      st := Sha256.updateUInt64LE st numChunks.toUInt64
      for t in tasks do
        st := Sha256.updateBytes st t.get
      return Sha256.finalize st

/-- Hash an `R1CSShape F` via SHA-256 with domain tag `ppDigestShapeTag`, hashing matrices
`A`, `B`, `C` in parallel via `Task.spawn` for non-trivial shapes (`nnz ≥ 4096`).
Callers must enforce `shape.isWellFormed` (ensuring `numVars`/`numPub`/`numAux`/`numCons` and
every column index are `< 2^64`) so `.toUInt64` encoding is injective (AUD-30). -/
def hashR1CSShape {F : Type} (toLimbs : F → Limbs4) (shape : R1CSShape F) : ByteArray :=
  let (hA, hB, hC) :=
    if shape.r1cs.nnz >= 4096 then
      let tA := Task.spawn fun _ => hashSparseMatrix toLimbs shape.r1cs.a
      let tB := Task.spawn fun _ => hashSparseMatrix toLimbs shape.r1cs.b
      let hC := hashSparseMatrix toLimbs shape.r1cs.c
      (tA.get, tB.get, hC)
    else
      (hashSparseMatrix toLimbs shape.r1cs.a,
       hashSparseMatrix toLimbs shape.r1cs.b,
       hashSparseMatrix toLimbs shape.r1cs.c)
  let st := Sha256.updateString Sha256.init ppDigestShapeTag
  let st := Sha256.updateUInt64LE st shape.numPub.toUInt64
  let st := Sha256.updateUInt64LE st shape.numAux.toUInt64
  let st := Sha256.updateUInt64LE st shape.r1cs.a.size.toUInt64
  let st := Sha256.updateUInt64LE st shape.r1cs.b.size.toUInt64
  let st := Sha256.updateUInt64LE st shape.r1cs.c.size.toUInt64
  let st := Sha256.updateUInt64LE st shape.r1cs.nnzA.toUInt64
  let st := Sha256.updateUInt64LE st shape.r1cs.nnzB.toUInt64
  let st := Sha256.updateUInt64LE st shape.r1cs.nnzC.toUInt64
  let st := Sha256.updateBytes st hA
  let st := Sha256.updateBytes st hB
  let st := Sha256.updateBytes st hC
  Sha256.finalize st

/-- Hash the Primary R1CS shape (`VestaFp`) to a 32-byte SHA-256 digest. -/
def hashShapePrimary (shapePrimary : R1CSShape VestaFp) : ByteArray :=
  hashR1CSShape VestaFp.toLimbs4 shapePrimary

/-- Hash the Secondary R1CS shape (`PallasFp`) to a 32-byte SHA-256 digest. -/
def hashShapeSecondary (shapeSecondary : R1CSShape PallasFp) : ByteArray :=
  hashR1CSShape PallasFp.toLimbs4 shapeSecondary

/-- Hash the full Pallas Pedersen commitment key (`gens.size`, every `G_i`, and `H`) to a 32-byte
SHA-256 digest under domain tag `ppDigestCKPallasTag`. -/
def hashCKPrimary (ck : Lurk.Pallas.GeneratorParams) : ByteArray := Id.run do
  let mut st := Sha256.updateString Sha256.init ppDigestCKPallasTag
  st := Sha256.updateUInt64LE st ck.gens.size.toUInt64
  for g in ck.gens do
    st := Sha256.updateLimbs4LE st g.x.toLimbs4
    st := Sha256.updateLimbs4LE st g.y.toLimbs4
    st := Sha256.updateByte st (if g.isInf then 1 else 0)
  st := Sha256.updateLimbs4LE st ck.h.x.toLimbs4
  st := Sha256.updateLimbs4LE st ck.h.y.toLimbs4
  st := Sha256.updateByte st (if ck.h.isInf then 1 else 0)
  return Sha256.finalize st

/-- Hash the full Vesta Pedersen commitment key (`gens.size`, every `G_i`, and `H`) to a 32-byte
SHA-256 digest under domain tag `ppDigestCKVestaTag`. -/
def hashCKSecondary (ck : Lurk.Vesta.GeneratorParams) : ByteArray := Id.run do
  let mut st := Sha256.updateString Sha256.init ppDigestCKVestaTag
  st := Sha256.updateUInt64LE st ck.gens.size.toUInt64
  for g in ck.gens do
    st := Sha256.updateLimbs4LE st g.x.toLimbs4
    st := Sha256.updateLimbs4LE st g.y.toLimbs4
    st := Sha256.updateByte st (if g.isInf then 1 else 0)
  st := Sha256.updateLimbs4LE st ck.h.x.toLimbs4
  st := Sha256.updateLimbs4LE st ck.h.y.toLimbs4
  st := Sha256.updateByte st (if ck.h.isInf then 1 else 0)
  return Sha256.finalize st

/-- Compute the dual-field `PPDigest` binding `arity`, `shapePrimary`, `shapeSecondary`,
`ckPrimary`, and `ckSecondary` (D49, D63; AUD-19, AUD-24).

Evaluates the four sub-hashes in parallel via `Task.spawn`, combines them with `arity` under
domain tag `ppDigestRootTag`, and truncates the SHA-256 digest to 250 bits
(`< 2^250 < min(Pasta.p, Pasta.q)`), producing matching `VestaFp` and `PallasFp` elements.
Callers must validate `shapePrimary.isWellFormed`, `shapeSecondary.isWellFormed`, and
`arity < 2^64` so all `.toUInt64` encodings are collision-free (AUD-30). -/
def computePPDigest (arity : Nat)
    (shapePrimary : R1CSShape VestaFp)
    (shapeSecondary : R1CSShape PallasFp)
    (ckPrimary : Lurk.Pallas.GeneratorParams)
    (ckSecondary : Lurk.Vesta.GeneratorParams) : PPDigest :=
  let tShapeP : Task ByteArray := Task.spawn fun _ => hashShapePrimary shapePrimary
  let tShapeS : Task ByteArray := Task.spawn fun _ => hashShapeSecondary shapeSecondary
  let tCkP : Task ByteArray := Task.spawn fun _ => hashCKPrimary ckPrimary
  let hCkS : ByteArray := hashCKSecondary ckSecondary
  let hShapeP : ByteArray := tShapeP.get
  let hShapeS : ByteArray := tShapeS.get
  let hCkP : ByteArray := tCkP.get
  let st := Sha256.updateString Sha256.init ppDigestRootTag
  let st := Sha256.updateUInt64LE st arity.toUInt64
  let st := Sha256.updateBytes st hShapeP
  let st := Sha256.updateBytes st hShapeS
  let st := Sha256.updateBytes st hCkP
  let st := Sha256.updateBytes st hCkS
  let digestNat := bytesToTrunc250 (Sha256.finalize st)
  {
    primary := VestaFp.ofNat digestNat
    secondary := PallasFp.ofNat digestNat
  }

end Lurk.Nova
