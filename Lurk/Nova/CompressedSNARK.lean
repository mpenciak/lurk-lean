module

public import Lurk.Nova.IVC
public import Lurk.Nova.RelaxedNIFS
public import Lurk.Nova.Spartan

/-!
# Cycle-of-Curves Nova `CompressedSNARK` and Non-Malleable Binary Serialization

Implements top-level compressed IVC proofs (`docs/compressed-snark-design.md` §8, §9.1,
decisions `D79`, `D81`, `D83`, `I37`):

1. **Randomness helpers**: `BlindingSchedule.{sample, sampleIO}` and
   `CompressRandomness.{zero, sample, sampleIO}` backed by `SeededRNG`.
2. **`CompressedSNARK` prove & verify**:
   - Enforces full IVC header invariants (`0 < numSteps`, `D39` no-wrap bound, arities `= 2`,
     `rU1.u < Pasta.p`, `rU2.u + 2^128 < min(p, q)`, curve membership, `ivcHashPrimary`,
     `ivcHashSecondary`, and `PublicParams.isValidForCompression` in `prove`/`verifyChecked`).
   - Folds `(rU2, l_u2) → rU2'` via `Vesta.NIFS`.
   - Initializes a shared `ByteTranscript` (`"lurk2/nova/compressed_snark/v1"`) over all
     public parameters and IVC boundary objects, then forks two domain-separated branches
     (`"curve_branch"` `0` for Primary, `1` for Secondary; `I37`) so Primary (`Pallas` /
     `VestaFp`) and Secondary (`Vesta` / `PallasFp`) proving & verification run concurrently
     via `Task.spawn`.
3. **Canonical 33-byte point-compressed wire format (`D83`)**:
   - `encodeVestaFp32` / `decodeVestaFp32`, `encodePallasFp32` / `decodePallasFp32`
   - `encodePallasAffine33` / `decodePallasAffine33`, `encodeVestaAffine33` / `decodeVestaAffine33`
   - `CompressedSNARK.toBytes` / `CompressedSNARK.ofBytes` (`"LRK2CS01"` + `arity : UInt32 LE`,
     strict `< modulus` checks without bit masking, strict `0x00`/`0x01`/`0x80` point decoding,
     bounded array headers before allocation, trailing-byte rejection).
-/

@[expose] public section

namespace Lurk.Nova

/-! ## Randomness Sampling Helpers -/

/-- Sample all six per-step IVC Pedersen blinding factors from `SeededRNG`. -/
def BlindingSchedule.sample (rng : SeededRNG) : BlindingSchedule × SeededRNG :=
  let (rW1, rng1) := rng.nextVesta
  let (rT1, rng2) := rng1.nextVesta
  let (rW2, rng3) := rng2.nextPallas
  let (rT2, rng4) := rng3.nextPallas
  let (rNext1, rng5) := rng4.nextVesta
  let (rNext2, rng6) := rng5.nextPallas
  ({ rW1, rT1, rW2, rT2, rNext1, rNext2 }, rng6)

/-- Sample a fresh `BlindingSchedule` using OS entropy (`SeededRNG.fromOS`). -/
def BlindingSchedule.sampleIO : IO BlindingSchedule := do
  let rng ← SeededRNG.fromOS
  pure (BlindingSchedule.sample rng).1

/-- Explicit compression randomness bundle for both curves: final Secondary NIFS cross-term
blinding `rTnifsU2` (`AUD-39`), `RelaxedNIFS` seeds, and `IPA` round/Schnorr blindings.
Default/zero gives deterministic zero-blinding for tests. -/
structure CompressRandomness where
  rTnifsU2 : PallasFp := 0
  randPrim : RandomRelaxedSeed VestaFp := {}
  randSec : RandomRelaxedSeed PallasFp := {}
  ipaPrim : IPARandomness VestaFp := {}
  ipaSec : IPARandomness PallasFp := {}
  deriving BEq, DecidableEq, Inhabited

namespace CompressRandomness

/-- Deterministic all-zero compression randomness for tests. -/
def zero : CompressRandomness := {}

/-- Sample independent `rTnifsU2` (`PallasFp`) and Primary (`VestaFp`) / Secondary (`PallasFp`)
`RelaxedNIFS` + `IPA` compression randomness matching `(shapePrim, shapeSec)`. -/
def sample (rng : SeededRNG)
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) :
    CompressRandomness × SeededRNG :=
  let (rTnifsU2, rng0) := rng.nextPallas
  let (randPrim, rng1) := RandomRelaxedSeed.sampleVesta rng0 shapePrim.numAux shapePrim.numPub
  let (randSec, rng2) := RandomRelaxedSeed.samplePallas rng1 shapeSec.numAux shapeSec.numPub
  let (ipaPrim, rng3) := IPARandomness.sampleVesta rng2 shapePrim.numRoundsK
  let (ipaSec, rng4) := IPARandomness.samplePallas rng3 shapeSec.numRoundsK
  ({ rTnifsU2, randPrim, randSec, ipaPrim, ipaSec }, rng4)

/-- Sample compression randomness from OS entropy (`SeededRNG.fromOS`). -/
def sampleIO
    (shapePrim : R1CSShape VestaFp) (shapeSec : R1CSShape PallasFp) :
    IO CompressRandomness := do
  let rng ← SeededRNG.fromOS
  pure (sample rng shapePrim shapeSec).1

end CompressRandomness

/-! ## Canonical Scalar & Point Wire Codecs (§8, `D83`) -/

namespace CompressedCodec

def compressedMagic : ByteArray := "LRK2CS01".toUTF8
def maxRoundArrayLen : Nat := 128
def maxPublicIOLen : Nat := 256

def pushUInt32LE (out : ByteArray) (v : UInt32) : ByteArray :=
  let b0 : UInt8 := UInt8.ofNat (v.toNat &&& 0xff)
  let b1 : UInt8 := UInt8.ofNat ((v.toNat >>> 8) &&& 0xff)
  let b2 : UInt8 := UInt8.ofNat ((v.toNat >>> 16) &&& 0xff)
  let b3 : UInt8 := UInt8.ofNat ((v.toNat >>> 24) &&& 0xff)
  (((out.push b0).push b1).push b2).push b3

def readUInt32LEAt (bytes : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  if pos + 4 > bytes.size then
    throw "CompressedSNARK.ofBytes: unexpected end of input reading UInt32 length"
  let b0 := (bytes.get! pos).toNat
  let b1 := (bytes.get! (pos + 1)).toNat
  let b2 := (bytes.get! (pos + 2)).toNat
  let b3 := (bytes.get! (pos + 3)).toNat
  pure (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24), pos + 4)

def readLimbs4LEAt (bytes : ByteArray) (pos : Nat) : Except String (Limbs4 × Nat) := do
  if pos + 32 > bytes.size then
    throw "CompressedSNARK.ofBytes: unexpected end of input reading 32-byte scalar"
  let l0 := loadUInt64LE bytes pos
  let l1 := loadUInt64LE bytes (pos + 8)
  let l2 := loadUInt64LE bytes (pos + 16)
  let l3 := loadUInt64LE bytes (pos + 24)
  pure (⟨l0, l1, l2, l3⟩, pos + 32)

def pushVestaFp32 (out : ByteArray) (x : VestaFp) : ByteArray :=
  Lurk.MSM.pushLimbs4LE out x.toLimbs4

def pushPallasFp32 (out : ByteArray) (x : PallasFp) : ByteArray :=
  Lurk.MSM.pushLimbs4LE out x.toLimbs4

def decodeFp32With {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (label : String) (bytes : ByteArray) (pos : Nat) : Except String (F × Nat) := do
  let (limbs, nextPos) ← readLimbs4LEAt bytes pos
  if !Limbs4.lt limbs modLimbs then
    throw s!"CompressedSNARK.ofBytes: non-canonical {label} scalar (>= modulus)"
  pure (ofCanonical limbs, nextPos)

def pushAffine33With {F : Type} (toLimbs : F → Limbs4) (isEven : F → Bool)
    (out : ByteArray) (isInf : Bool) (x y : F) : ByteArray :=
  if isInf then
    Lurk.MSM.pushLimbs4LE (out.push 0x80) Limbs4.zero
  else
    let flag : UInt8 := if isEven y then 0x00 else 0x01
    Lurk.MSM.pushLimbs4LE (out.push flag) (toLimbs x)

def decodeAffine33With {F Point : Type} [BEq F] [Zero F] [Neg F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (rhs : F → F) (sqrtCanon : F → Option F)
    (mkInf : Point) (mkFin : F → F → Point) (isOnCurve : Point → Bool)
    (label : String) (bytes : ByteArray) (pos : Nat) : Except String (Point × Nat) := do
  if pos + 33 > bytes.size then
    throw s!"CompressedSNARK.ofBytes: unexpected end of input reading 33-byte {label} point"
  let flag := bytes.get! pos
  if flag != 0x00 && flag != 0x01 && flag != 0x80 then
    throw s!"CompressedSNARK.ofBytes: invalid {label} point flag 0x{String.ofList (Nat.toDigits 16 flag.toNat)}"
  let (xLimbs, nextPos) ← readLimbs4LEAt bytes (pos + 1)
  if !Limbs4.lt xLimbs modLimbs then
    throw s!"CompressedSNARK.ofBytes: non-canonical {label} x coordinate (>= modulus)"
  if flag == 0x80 then
    if xLimbs.l0 != 0 || xLimbs.l1 != 0 || xLimbs.l2 != 0 || xLimbs.l3 != 0 then
      throw s!"CompressedSNARK.ofBytes: non-canonical {label} infinity point (non-zero payload)"
    pure (mkInf, nextPos)
  else
    let x := ofCanonical xLimbs
    let some yEven := sqrtCanon (rhs x)
      | throw s!"CompressedSNARK.ofBytes: {label} x coordinate has no curve point"
    if flag == 0x01 && yEven == 0 then
      throw s!"CompressedSNARK.ofBytes: non-canonical {label} odd flag with y = 0"
    let y := if flag == 0x01 then -yEven else yEven
    let pt := mkFin x y
    if !isOnCurve pt then
      throw s!"CompressedSNARK.ofBytes: decoded {label} point is not on curve"
    pure (pt, nextPos)

def pushPallasAffine33 (out : ByteArray) (p : Lurk.Pallas.Affine) : ByteArray :=
  pushAffine33With PallasFp.toLimbs4 PallasFp.isEven out p.isInf p.x p.y

def pushVestaAffine33 (out : ByteArray) (p : Lurk.Vesta.Affine) : ByteArray :=
  pushAffine33With VestaFp.toLimbs4 VestaFp.isEven out p.isInf p.x p.y

end CompressedCodec

/-- Encode a `VestaFp` scalar as 32 canonical little-endian bytes. -/
def encodeVestaFp32 (x : VestaFp) : ByteArray :=
  CompressedCodec.pushVestaFp32 (ByteArray.emptyWithCapacity 32) x

/-- Decode a canonical 32-byte little-endian `VestaFp` starting at `pos`, returning `(val, pos+32)`. -/
def decodeVestaFp32At (bytes : ByteArray) (pos : Nat) : Except String (VestaFp × Nat) :=
  CompressedCodec.decodeFp32With Pasta.qLimbs vestaOfCanonicalLimbs4 "VestaFp" bytes pos

/-- Decode an exact 32-byte canonical little-endian `VestaFp`. -/
def decodeVestaFp32 (bytes : ByteArray) : Except String VestaFp := do
  if bytes.size != 32 then
    throw s!"decodeVestaFp32: expected 32 bytes, got {bytes.size}"
  let (x, _) ← decodeVestaFp32At bytes 0
  pure x

/-- Encode a `PallasFp` scalar as 32 canonical little-endian bytes. -/
def encodePallasFp32 (x : PallasFp) : ByteArray :=
  CompressedCodec.pushPallasFp32 (ByteArray.emptyWithCapacity 32) x

/-- Decode a canonical 32-byte little-endian `PallasFp` starting at `pos`, returning `(val, pos+32)`. -/
def decodePallasFp32At (bytes : ByteArray) (pos : Nat) : Except String (PallasFp × Nat) :=
  CompressedCodec.decodeFp32With Pasta.pLimbs pallasOfCanonicalLimbs4 "PallasFp" bytes pos

/-- Decode an exact 32-byte canonical little-endian `PallasFp`. -/
def decodePallasFp32 (bytes : ByteArray) : Except String PallasFp := do
  if bytes.size != 32 then
    throw s!"decodePallasFp32: expected 32 bytes, got {bytes.size}"
  let (x, _) ← decodePallasFp32At bytes 0
  pure x

/-- Encode a `Lurk.Pallas.Affine` point using the canonical 33-byte compressed format
(`0x80 || 0^32` for infinity; `0x00/0x01 || x_LE` for even/odd `y`). -/
def encodePallasAffine33 (p : Lurk.Pallas.Affine) : ByteArray :=
  CompressedCodec.pushPallasAffine33 (ByteArray.emptyWithCapacity 33) p

/-- Decode a canonical 33-byte compressed `Lurk.Pallas.Affine` starting at `pos`. -/
def decodePallasAffine33At (bytes : ByteArray) (pos : Nat) :
    Except String (Lurk.Pallas.Affine × Nat) :=
  CompressedCodec.decodeAffine33With Pasta.pLimbs pallasOfCanonicalLimbs4
    (fun x => x.sqr * x + Lurk.Pallas.b) PallasFp.sqrtCanonical
    Lurk.Pallas.Affine.inf (fun x y => ⟨x, y, false⟩) Lurk.Pallas.Affine.isOnCurve
    "Pallas" bytes pos

/-- Decode an exact 33-byte canonical compressed `Lurk.Pallas.Affine`. -/
def decodePallasAffine33 (bytes : ByteArray) : Except String Lurk.Pallas.Affine := do
  if bytes.size != 33 then
    throw s!"decodePallasAffine33: expected 33 bytes, got {bytes.size}"
  let (pt, _) ← decodePallasAffine33At bytes 0
  pure pt

/-- Encode a `Lurk.Vesta.Affine` point using the canonical 33-byte compressed format
(`0x80 || 0^32` for infinity; `0x00/0x01 || x_LE` for even/odd `y`). -/
def encodeVestaAffine33 (p : Lurk.Vesta.Affine) : ByteArray :=
  CompressedCodec.pushVestaAffine33 (ByteArray.emptyWithCapacity 33) p

/-- Decode a canonical 33-byte compressed `Lurk.Vesta.Affine` starting at `pos`. -/
def decodeVestaAffine33At (bytes : ByteArray) (pos : Nat) :
    Except String (Lurk.Vesta.Affine × Nat) :=
  CompressedCodec.decodeAffine33With Pasta.qLimbs vestaOfCanonicalLimbs4
    (fun x => x.sqr * x + Lurk.Vesta.b) VestaFp.sqrtCanonical
    Lurk.Vesta.Affine.inf (fun x y => ⟨x, y, false⟩) Lurk.Vesta.Affine.isOnCurve
    "Vesta" bytes pos

/-- Decode an exact 33-byte canonical compressed `Lurk.Vesta.Affine`. -/
def decodeVestaAffine33 (bytes : ByteArray) : Except String Lurk.Vesta.Affine := do
  if bytes.size != 33 then
    throw s!"decodeVestaAffine33: expected 33 bytes, got {bytes.size}"
  let (pt, _) ← decodeVestaAffine33At bytes 0
  pure pt

namespace CompressedCodec

def pushArrayWith {α : Type} (pushElem : ByteArray → α → ByteArray)
    (out : ByteArray) (arr : Array α) : ByteArray := Id.run do
  let mut acc := pushUInt32LE out arr.size.toUInt32
  for x in arr do
    acc := pushElem acc x
  return acc

def decodeArrayWith {α : Type} (maxLen : Nat) (label : String)
    (decElem : ByteArray → Nat → Except String (α × Nat))
    (bytes : ByteArray) (pos : Nat) : Except String (Array α × Nat) := do
  let (len, cur0) ← readUInt32LEAt bytes pos
  if len > maxLen then
    throw s!"CompressedSNARK.ofBytes: {label} array length {len} exceeds bound {maxLen}"
  let mut cur := cur0
  let mut out := Array.emptyWithCapacity len
  for _ in [0:len] do
    let (v, nextCur) ← decElem bytes cur
    out := out.push v
    cur := nextCur
  pure (out, cur)

def pushUniPolyDeg2 {F : Type} (pushF : ByteArray → F → ByteArray)
    (out : ByteArray) (p : UniPolyDeg2 F) : ByteArray :=
  pushF (pushF out p.c0) p.c2

def decodeUniPolyDeg2 {F : Type} (decF : ByteArray → Nat → Except String (F × Nat))
    (bytes : ByteArray) (pos : Nat) : Except String (UniPolyDeg2 F × Nat) := do
  let (c0, pos1) ← decF bytes pos
  let (c2, pos2) ← decF bytes pos1
  pure ({ c0, c2 }, pos2)

def pushUniPolyDeg3 {F : Type} (pushF : ByteArray → F → ByteArray)
    (out : ByteArray) (p : UniPolyDeg3 F) : ByteArray :=
  pushF (pushF (pushF out p.c0) p.c2) p.c3

def decodeUniPolyDeg3 {F : Type} (decF : ByteArray → Nat → Except String (F × Nat))
    (bytes : ByteArray) (pos : Nat) : Except String (UniPolyDeg3 F × Nat) := do
  let (c0, pos1) ← decF bytes pos
  let (c2, pos2) ← decF bytes pos1
  let (c3, pos3) ← decF bytes pos2
  pure ({ c0, c2, c3 }, pos3)

def pushIPAProof {Point F : Type}
    (pushPt : ByteArray → Point → ByteArray) (pushF : ByteArray → F → ByteArray)
    (out : ByteArray) (p : IPAProof Point F) : ByteArray :=
  let out := pushArrayWith pushPt out p.L
  let out := pushArrayWith pushPt out p.R
  let out := pushPt out p.rSchnorr
  let out := pushF out p.z1
  pushF out p.z2

def decodeIPAProof {Point F : Type}
    (decPt : ByteArray → Nat → Except String (Point × Nat))
    (decF : ByteArray → Nat → Except String (F × Nat))
    (bytes : ByteArray) (pos : Nat) : Except String (IPAProof Point F × Nat) := do
  let (L, pos1) ← decodeArrayWith maxRoundArrayLen "IPA.L" decPt bytes pos
  let (R, pos2) ← decodeArrayWith maxRoundArrayLen "IPA.R" decPt bytes pos1
  let (rSchnorr, pos3) ← decPt bytes pos2
  let (z1, pos4) ← decF bytes pos3
  let (z2, pos5) ← decF bytes pos4
  pure ({ L, R, rSchnorr, z1, z2 }, pos5)

def pushRelaxedR1CSSNARK {Point F : Type}
    (pushPt : ByteArray → Point → ByteArray) (pushF : ByteArray → F → ByteArray)
    (out : ByteArray) (s : RelaxedR1CSSNARK Point F) : ByteArray :=
  let out := pushArrayWith (pushUniPolyDeg3 pushF) out s.outerProof.polys
  let out := pushF (pushF (pushF (pushF out s.vA) s.vB) s.vC) s.vE
  let out := pushArrayWith (pushUniPolyDeg2 pushF) out s.innerProof.polys
  let out := pushF out s.vW
  let out := pushArrayWith (pushUniPolyDeg2 pushF) out s.batchProof.polys
  let out := pushF (pushF out s.wU) s.eU
  pushIPAProof pushPt pushF out s.ipaProof

def decodeRelaxedR1CSSNARK {Point F : Type}
    (decPt : ByteArray → Nat → Except String (Point × Nat))
    (decF : ByteArray → Nat → Except String (F × Nat))
    (bytes : ByteArray) (pos : Nat) : Except String (RelaxedR1CSSNARK Point F × Nat) := do
  let (outerPolys, pos1) ←
    decodeArrayWith maxRoundArrayLen "outerProof.polys" (decodeUniPolyDeg3 decF) bytes pos
  let (vA, pos2) ← decF bytes pos1
  let (vB, pos3) ← decF bytes pos2
  let (vC, pos4) ← decF bytes pos3
  let (vE, pos5) ← decF bytes pos4
  let (innerPolys, pos6) ←
    decodeArrayWith maxRoundArrayLen "innerProof.polys" (decodeUniPolyDeg2 decF) bytes pos5
  let (vW, pos7) ← decF bytes pos6
  let (batchPolys, pos8) ←
    decodeArrayWith maxRoundArrayLen "batchProof.polys" (decodeUniPolyDeg2 decF) bytes pos7
  let (wU, pos9) ← decF bytes pos8
  let (eU, pos10) ← decF bytes pos9
  let (ipaProof, pos11) ← decodeIPAProof decPt decF bytes pos10
  pure ({
    outerProof := ⟨outerPolys⟩
    vA, vB, vC, vE
    innerProof := ⟨innerPolys⟩
    vW
    batchProof := ⟨batchPolys⟩
    wU, eU
    ipaProof
  }, pos11)

def pushPallasRelaxedInst (out : ByteArray) (u : Pallas.RelaxedR1CSInstance) : ByteArray :=
  let out := pushPallasAffine33 out u.commW
  let out := pushPallasAffine33 out u.commE
  let out := pushVestaFp32 out u.u
  pushArrayWith pushVestaFp32 out u.x

def decodePallasRelaxedInst (bytes : ByteArray) (pos : Nat) :
    Except String (Pallas.RelaxedR1CSInstance × Nat) := do
  let (commW, pos1) ← decodePallasAffine33At bytes pos
  let (commE, pos2) ← decodePallasAffine33At bytes pos1
  let (u, pos3) ← decodeVestaFp32At bytes pos2
  let (x, pos4) ← decodeArrayWith maxPublicIOLen "Pallas.RelaxedR1CSInstance.x" decodeVestaFp32At bytes pos3
  pure ({ commW, commE, u, x }, pos4)

def pushVestaRelaxedInst (out : ByteArray) (u : Vesta.RelaxedR1CSInstance) : ByteArray :=
  let out := pushVestaAffine33 out u.commW
  let out := pushVestaAffine33 out u.commE
  let out := pushPallasFp32 out u.u
  pushArrayWith pushPallasFp32 out u.x

def decodeVestaRelaxedInst (bytes : ByteArray) (pos : Nat) :
    Except String (Vesta.RelaxedR1CSInstance × Nat) := do
  let (commW, pos1) ← decodeVestaAffine33At bytes pos
  let (commE, pos2) ← decodeVestaAffine33At bytes pos1
  let (u, pos3) ← decodePallasFp32At bytes pos2
  let (x, pos4) ← decodeArrayWith maxPublicIOLen "Vesta.RelaxedR1CSInstance.x" decodePallasFp32At bytes pos3
  pure ({ commW, commE, u, x }, pos4)

def pushVestaFreshInst (out : ByteArray) (u : Vesta.R1CSInstance) : ByteArray :=
  let out := pushVestaAffine33 out u.commW
  pushArrayWith pushPallasFp32 out u.x

def decodeVestaFreshInst (bytes : ByteArray) (pos : Nat) :
    Except String (Vesta.R1CSInstance × Nat) := do
  let (commW, pos1) ← decodeVestaAffine33At bytes pos
  let (x, pos2) ← decodeArrayWith maxPublicIOLen "Vesta.R1CSInstance.x" decodePallasFp32At bytes pos1
  pure ({ commW, x }, pos2)

def decodeVestaVectorAt (arity : Nat) (bytes : ByteArray) (pos : Nat) :
    Except String (Vector VestaFp arity × Nat) := do
  if pos + arity * 32 > bytes.size then
    throw s!"CompressedSNARK.ofBytes: truncated zi vector (expected {arity} VestaFp scalars)"
  let mut cur := pos
  let mut out := Array.emptyWithCapacity arity
  for _ in [0:arity] do
    let (v, nextCur) ← decodeVestaFp32At bytes cur
    out := out.push v
    cur := nextCur
  if h : out.size = arity then
    pure (⟨out, h⟩, cur)
  else
    throw "CompressedSNARK.ofBytes: internal zi vector size mismatch"

end CompressedCodec

/-! ## CompressedSNARK Structure, Prover, Verifier & Wire Format -/

/-- Witness-free compressed IVC SNARK across the Pallas/Vesta Nova cycle (§9.1, `D83`).
Contains the public IVC boundary instances (`rU1`, `rU2`, `l_u2`), final Secondary folding proof
(`nifsU2`), random-instance ZK folds (`zkFoldPrimary`, `zkFoldSecondary`), Relaxed-R1CS Spartan
+ ZK-IPA proofs (`snarkPrimary`, `snarkSecondary`), final state `zi`, and non-zero IVC hash blindings
`(ri1, ri2)`. -/
structure CompressedSNARK (arity : Nat) where
  rU1 : Pallas.RelaxedR1CSInstance
  rU2 : Vesta.RelaxedR1CSInstance
  l_u2 : Vesta.R1CSInstance
  nifsU2 : Vesta.NIFSProof
  zkFoldPrimary : RelaxedNIFSProof Pallas.RelaxedR1CSInstance Lurk.Pallas.Affine
  zkFoldSecondary : RelaxedNIFSProof Vesta.RelaxedR1CSInstance Lurk.Vesta.Affine
  snarkPrimary : RelaxedR1CSSNARK Lurk.Pallas.Affine VestaFp
  snarkSecondary : RelaxedR1CSSNARK Lurk.Vesta.Affine PallasFp
  zi : Vector VestaFp arity
  ri1 : VestaFp
  ri2 : PallasFp
  deriving BEq, DecidableEq

namespace CompressedSNARK

/-- Initialize the shared `ByteTranscript` for `CompressedSNARK` (`"lurk2/nova/compressed_snark/v1"`),
binding `ppDigest`, `numSteps`, `z0`, `zi`, `rU1`, `rU2`, `l_u2`, `nifsU2.commT`, `ri1`, and `ri2`.
Callers fork Primary and Secondary sub-transcripts via `absorbU64 "curve_branch" 0` and `1` (`I37`). -/
def initTranscript {arity : Nat} (ppDigest : PPDigest) (numSteps : Nat)
    (z0 zi : Vector VestaFp arity)
    (rU1 : Pallas.RelaxedR1CSInstance) (rU2 : Vesta.RelaxedR1CSInstance)
    (l_u2 : Vesta.R1CSInstance) (nifsU2 : Vesta.NIFSProof)
    (ri1 : VestaFp) (ri2 : PallasFp) : ByteTranscript :=
  ByteTranscript.init "lurk2/nova/compressed_snark/v1"
    |>.absorbVesta "pp_primary" ppDigest.primary
    |>.absorbPallas "pp_secondary" ppDigest.secondary
    |>.absorbVesta "num_steps" (VestaFp.ofNat numSteps)
    |>.absorbVestaArray "z0" z0.toArray
    |>.absorbVestaArray "zi" zi.toArray
    |>.absorbPallasPoint "rU1_commW" rU1.commW
    |>.absorbPallasPoint "rU1_commE" rU1.commE
    |>.absorbVesta "rU1_u" rU1.u
    |>.absorbVestaArray "rU1_x" rU1.x
    |>.absorbVestaPoint "rU2_commW" rU2.commW
    |>.absorbVestaPoint "rU2_commE" rU2.commE
    |>.absorbPallas "rU2_u" rU2.u
    |>.absorbPallasArray "rU2_x" rU2.x
    |>.absorbVestaPoint "l_u2_commW" l_u2.commW
    |>.absorbPallasArray "l_u2_x" l_u2.x
    |>.absorbVestaPoint "nifsU2_commT" nifsU2.commT
    |>.absorbVesta "ri1" ri1
    |>.absorbPallas "ri2" ri2

/-- Validate common IVC step bounds, instance arities, `D39` no-wrap bounds, curve membership,
and both IVC state hashes (`RecursiveSNARK.verify` parity). -/
def validateIVCHeader {arity : Nat}
    (ppDigest : PPDigest) (numSteps : Nat)
    (z0 zi : Vector VestaFp arity)
    (rU1 : Pallas.RelaxedR1CSInstance) (rU2 : Vesta.RelaxedR1CSInstance)
    (l_u2 : Vesta.R1CSInstance) (ri1 : VestaFp) (ri2 : PallasFp) :
    Except String Unit := do
  if numSteps == 0 then
    throw "CompressedSNARK: numSteps must be > 0"
  if numSteps * (2 ^ nifsChallBits) >= min Pasta.p Pasta.q then
    throw "CompressedSNARK: numSteps exceeds cycle no-wrap bound (D39)"
  if l_u2.x.size != 2 then
    throw s!"CompressedSNARK: invalid Secondary public IO arity ({l_u2.x.size})"
  if rU1.x.size != 2 || rU2.x.size != 2 then
    throw "CompressedSNARK: invalid relaxed instance public IO arity"
  if rU1.u.toNat >= Pasta.p then
    throw "CompressedSNARK: Primary running scalar u violates cycle no-wrap bound"
  if rU2.u.toNat + 2 ^ nifsChallBits >= min Pasta.p Pasta.q then
    throw "CompressedSNARK: Secondary running scalar u violates cycle no-wrap bound"
  if !rU1.commW.isOnCurve then
    throw "CompressedSNARK: rU1.commW is not a valid Pallas curve point"
  if !rU1.commE.isOnCurve then
    throw "CompressedSNARK: rU1.commE is not a valid Pallas curve point"
  if !rU2.commW.isOnCurve then
    throw "CompressedSNARK: rU2.commW is not a valid Vesta curve point"
  if !rU2.commE.isOnCurve then
    throw "CompressedSNARK: rU2.commE is not a valid Vesta curve point"
  if !l_u2.commW.isOnCurve then
    throw "CompressedSNARK: l_u2.commW is not a valid Vesta curve point"
  let expectedH1 := ivcHashPrimary ppDigest.primary numSteps z0 zi rU2.toCycleInstance ri1
  let expectedH2 := ivcHashSecondary ppDigest.secondary numSteps rU1.toCycleInstance ri2
  if l_u2.x[0]!.toNat != expectedH1.toNat then
    throw "CompressedSNARK: Primary IVC state hash mismatch"
  if l_u2.x[1]! != expectedH2 then
    throw "CompressedSNARK: Secondary IVC state hash mismatch"

/-- Compress a Nova `RecursiveSNARK` into a witness-free `CompressedSNARK` using explicit
randomness `rand` (defaults to `CompressRandomness.zero` for deterministic unit tests). Accepts
arbitrary IVC blinding schedules; use `proveIO` with per-step `BlindingSchedule.sampleIO` for
zero-knowledge proofs. -/
def prove {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (recSnark : RecursiveSNARK arity)
    (rand : CompressRandomness := CompressRandomness.zero) :
    Except String (CompressedSNARK arity) := do
  if !pp.isValidForCompression then
    throw "CompressedSNARK.prove: PublicParams failed compression validity check (isValidForCompression = false)"
  validateIVCHeader pp.digest recSnark.i recSnark.z0 recSnark.zi
    recSnark.rU1 recSnark.rU2 recSnark.l_u2 recSnark.ri1 recSnark.ri2
  let (nifsU2, rU2', rW2') ←
    Vesta.NIFS.proveChecked pp.digest.primary pp.shapeSecondary pp.ckSecondary
      recSnark.rU2 recSnark.rW2 recSnark.l_u2 recSnark.l_w2 rand.rTnifsU2
  let trBase := initTranscript pp.digest recSnark.i recSnark.z0 recSnark.zi
    recSnark.rU1 recSnark.rU2 recSnark.l_u2 nifsU2 recSnark.ri1 recSnark.ri2
  let trPrim := trBase.absorbU64 "curve_branch" 0
  let trSec := trBase.absorbU64 "curve_branch" 1
  let primTask : Task (Except String (
      RelaxedNIFSProof Pallas.RelaxedR1CSInstance Lurk.Pallas.Affine ×
      RelaxedR1CSSNARK Lurk.Pallas.Affine VestaFp)) :=
    Task.spawn fun _ => do
      let (uRand1, wRand1) ←
        Pallas.sampleRandomSatisfyingRelaxed pp.shapePrimary pp.ckPrimary rand.randPrim
      let (zkFoldPrimary, u1Star, w1Star, trP1) ←
        Pallas.RelaxedNIFS.prove pp.shapePrimary pp.ckPrimary trPrim
          recSnark.rU1 recSnark.rW1 uRand1 wRand1 rand.randPrim.rT
      let (snarkPrimary, _) ←
        Pallas.RelaxedR1CSSNARK.prove pp.shapePrimary pp.ckPrimary trP1
          u1Star w1Star rand.ipaPrim
      pure (zkFoldPrimary, snarkPrimary)
  let secRes : Except String (
      RelaxedNIFSProof Vesta.RelaxedR1CSInstance Lurk.Vesta.Affine ×
      RelaxedR1CSSNARK Lurk.Vesta.Affine PallasFp) := do
    let (uRand2, wRand2) ←
      Vesta.sampleRandomSatisfyingRelaxed pp.shapeSecondary pp.ckSecondary rand.randSec
    let (zkFoldSecondary, u2Star, w2Star, trS1) ←
      Vesta.RelaxedNIFS.prove pp.shapeSecondary pp.ckSecondary trSec
        rU2' rW2' uRand2 wRand2 rand.randSec.rT
    let (snarkSecondary, _) ←
      Vesta.RelaxedR1CSSNARK.prove pp.shapeSecondary pp.ckSecondary trS1
        u2Star w2Star rand.ipaSec
    pure (zkFoldSecondary, snarkSecondary)
  let primRes := primTask.get
  let (zkFoldPrimary, snarkPrimary) ← primRes
  let (zkFoldSecondary, snarkSecondary) ← secRes
  pure {
    rU1 := recSnark.rU1
    rU2 := recSnark.rU2
    l_u2 := recSnark.l_u2
    nifsU2
    zkFoldPrimary
    zkFoldSecondary
    snarkPrimary
    snarkSecondary
    zi := recSnark.zi
    ri1 := recSnark.ri1
    ri2 := recSnark.ri2
  }

/-- Sample fresh OS compression randomness (`CompressRandomness.sampleIO`) and compress a blinded
`recSnark` into a zero-knowledge `CompressedSNARK`. Rejects unblinded IVC inputs (`ri1 = 0`,
`ri2 = 0`, `rW1.rW = 0`, or `l_w2.rW = 0`; `AUD-41`); callers must build `recSnark` with non-zero
per-step `BlindingSchedule`s (e.g., `BlindingSchedule.sample` / `BlindingSchedule.sampleIO` or
`Lurk.VM.proveCompressedIO`), or use pure `CompressedSNARK.prove` for deterministic tests. -/
def proveIO {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (recSnark : RecursiveSNARK arity) :
    IO (Except String (CompressedSNARK arity)) := do
  if recSnark.ri1 == 0 || recSnark.ri2 == 0 ||
      recSnark.rW1.rW == 0 || recSnark.l_w2.rW == 0 then
    return .error "CompressedSNARK.proveIO: refusing to compress unblinded RecursiveSNARK (ri1, ri2, rW1.rW, and l_w2.rW must be non-zero for zero-knowledge; sample per-step blindings via BlindingSchedule.sample / BlindingSchedule.sampleIO or use proveCompressedIO)"
  let rand ← CompressRandomness.sampleIO pp.shapePrimary pp.shapeSecondary
  pure (prove pp recSnark rand)

/-- Verify a `CompressedSNARK` assuming `pp` was produced by trusted `PublicParams` setup
(`pp.isValidForCompression = true`). Use `verifyChecked` for untrusted `PublicParams`. -/
def verify {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) :
    Except String (Vector VestaFp arity) := do
  validateIVCHeader pp.digest numSteps z0 proof.zi
    proof.rU1 proof.rU2 proof.l_u2 proof.ri1 proof.ri2
  if !proof.nifsU2.commT.isOnCurve then
    throw "CompressedSNARK.verify: nifsU2.commT is not a valid Vesta curve point"
  let rU2' ← Vesta.NIFS.verify pp.digest.primary proof.rU2 proof.l_u2 proof.nifsU2
  let trBase := initTranscript pp.digest numSteps z0 proof.zi
    proof.rU1 proof.rU2 proof.l_u2 proof.nifsU2 proof.ri1 proof.ri2
  let trPrim := trBase.absorbU64 "curve_branch" 0
  let trSec := trBase.absorbU64 "curve_branch" 1
  let primTask : Task (Except String Unit) := Task.spawn fun _ => do
    let (u1Star, trP1) ← Pallas.RelaxedNIFS.verify trPrim proof.rU1 proof.zkFoldPrimary
    let _ ← Pallas.RelaxedR1CSSNARK.verify pp.shapePrimary pp.ckPrimary trP1 u1Star proof.snarkPrimary
    pure ()
  let secRes : Except String Unit := do
    let (u2Star, trS1) ← Vesta.RelaxedNIFS.verify trSec rU2' proof.zkFoldSecondary
    let _ ← Vesta.RelaxedR1CSSNARK.verify pp.shapeSecondary pp.ckSecondary trS1 u2Star proof.snarkSecondary
    pure ()
  let primRes := primTask.get
  let _ ← primRes
  let _ ← secRes
  pure proof.zi

/-- Re-validate `pp.isValidForCompression` before running `CompressedSNARK.verify`. -/
def verifyChecked {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (proof : CompressedSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) :
    Except String (Vector VestaFp arity) := do
  if !pp.isValidForCompression then
    throw "CompressedSNARK.verifyChecked: PublicParams failed compression validity check (isValidForCompression = false)"
  verify pp proof numSteps z0

/-- Serialize `proof` into the canonical non-malleable 33-byte point-compressed binary wire
format (`"LRK2CS01"` + `arity : UInt32 LE`, §8). -/
def toBytes {arity : Nat} (proof : CompressedSNARK arity) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 12288
  out := out.append CompressedCodec.compressedMagic
  out := CompressedCodec.pushUInt32LE out arity.toUInt32
  out := CompressedCodec.pushPallasRelaxedInst out proof.rU1
  out := CompressedCodec.pushVestaRelaxedInst out proof.rU2
  out := CompressedCodec.pushVestaFreshInst out proof.l_u2
  out := CompressedCodec.pushVestaAffine33 out proof.nifsU2.commT
  out := CompressedCodec.pushPallasRelaxedInst out proof.zkFoldPrimary.U2
  out := CompressedCodec.pushPallasAffine33 out proof.zkFoldPrimary.commT
  out := CompressedCodec.pushVestaRelaxedInst out proof.zkFoldSecondary.U2
  out := CompressedCodec.pushVestaAffine33 out proof.zkFoldSecondary.commT
  out := CompressedCodec.pushRelaxedR1CSSNARK
    CompressedCodec.pushPallasAffine33 CompressedCodec.pushVestaFp32 out proof.snarkPrimary
  out := CompressedCodec.pushRelaxedR1CSSNARK
    CompressedCodec.pushVestaAffine33 CompressedCodec.pushPallasFp32 out proof.snarkSecondary
  for v in proof.zi.toArray do
    out := CompressedCodec.pushVestaFp32 out v
  out := CompressedCodec.pushVestaFp32 out proof.ri1
  out := CompressedCodec.pushPallasFp32 out proof.ri2
  return out

/-- Deserialize a `CompressedSNARK arity` from `bytes`, strictly enforcing canonical header magic,
`arity`, `< modulus` scalars/x-coordinates, canonical point compression flags, bounded array lengths
prior to allocation, and exact byte consumption (zero trailing bytes). -/
def ofBytes (arity : Nat) (bytes : ByteArray) : Except String (CompressedSNARK arity) := do
  if bytes.size < 12 then
    throw s!"CompressedSNARK.ofBytes: input too short ({bytes.size} < 12)"
  for idx in [0:8] do
    if bytes.get! idx != CompressedCodec.compressedMagic.get! idx then
      throw "CompressedSNARK.ofBytes: invalid magic header (expected LRK2CS01)"
  let (decodedArity, pos0) ← CompressedCodec.readUInt32LEAt bytes 8
  if decodedArity != arity then
    throw s!"CompressedSNARK.ofBytes: arity mismatch (header has {decodedArity}, expected {arity})"
  let (rU1, pos1) ← CompressedCodec.decodePallasRelaxedInst bytes pos0
  let (rU2, pos2) ← CompressedCodec.decodeVestaRelaxedInst bytes pos1
  let (l_u2, pos3) ← CompressedCodec.decodeVestaFreshInst bytes pos2
  let (nifsCommT, pos4) ← decodeVestaAffine33At bytes pos3
  let (zkPrimU2, pos5) ← CompressedCodec.decodePallasRelaxedInst bytes pos4
  let (zkPrimCommT, pos6) ← decodePallasAffine33At bytes pos5
  let (zkSecU2, pos7) ← CompressedCodec.decodeVestaRelaxedInst bytes pos6
  let (zkSecCommT, pos8) ← decodeVestaAffine33At bytes pos7
  let (snarkPrimary, pos9) ←
    CompressedCodec.decodeRelaxedR1CSSNARK decodePallasAffine33At decodeVestaFp32At bytes pos8
  let (snarkSecondary, pos10) ←
    CompressedCodec.decodeRelaxedR1CSSNARK decodeVestaAffine33At decodePallasFp32At bytes pos9
  let (zi, pos11) ← CompressedCodec.decodeVestaVectorAt arity bytes pos10
  let (ri1, pos12) ← decodeVestaFp32At bytes pos11
  let (ri2, pos13) ← decodePallasFp32At bytes pos12
  if pos13 != bytes.size then
    throw s!"CompressedSNARK.ofBytes: {bytes.size - pos13} trailing unparsed byte(s)"
  pure {
    rU1
    rU2
    l_u2
    nifsU2 := ⟨nifsCommT⟩
    zkFoldPrimary := ⟨zkPrimU2, zkPrimCommT⟩
    zkFoldSecondary := ⟨zkSecU2, zkSecCommT⟩
    snarkPrimary
    snarkSecondary
    zi
    ri1
    ri2
  }

end CompressedSNARK

end Lurk.Nova
