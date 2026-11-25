module

public import Lurk.Nova.Digest
public import Lurk.Curve.Pasta

/-!
# Domain-Separated SHA-256 Fiat-Shamir `ByteTranscript`, `TranscriptField`, and `SeededRNG`

Implements the off-circuit Fiat-Shamir transcript, algebraic field interface, and fast seeded
CSPRNG for Nova `CompressedSNARK` (`docs/compressed-snark-design.md` §4, `docs/decisions.md` D81):

- **`ByteTranscript`**: type-tagged, length-framed, forward-ratcheting SHA-256 transcript wrapping
  `Lurk.Nova.Sha256` (`Lurk/Nova/Digest.lean`) with zero external dependencies (D4) and zero new
  `@[extern]` primitives (D2/D40):
  - `init domainSep` writes `0x00 || len(domainSep) || domainSep`.
  - Typed absorbs write `typeTag || len(label) || label || payload`:
    - `0x01`: `UInt64` (8B LE)
    - `0x02`: `VestaFp` (`toLimbs4`, 32B LE)
    - `0x03`: `PallasFp` (`toLimbs4`, 32B LE)
    - `0x04`: `Pallas.Affine` (`1B` `isInf`, `64B` LE `(0, 0)` if `isInf` else `(x, y)`)
    - `0x05`: `Vesta.Affine` (same canonical 65B layout)
    - `0x10 ||| elemTag`: typed arrays (`arr.size : UInt64 LE` followed by raw element payloads).
  - `ratchet label` writes `0xFE || len(label) || label`, finalizes `seed` (32B), and resets state
    to `SHA-256("lurk2/nova/tr_ratchet/v1" || seed)`.
  - `squeeze{,NonZero}{Vesta,Pallas}` and `squeeze{Vesta,Pallas}Array` ratchet, expand via
    `"lurk2/nova/tr_expand/v01" || seed || ctr (8B LE)`, mask byte 31 (`&&& 0x7f`), rejection-sample
    `< modulus` (and `≠ 0` for `NonZero`), and enter Montgomery form via `Limbs4.montMul`.
- **`TranscriptField`**: typeclass unifying `PrimeField` with `ByteTranscript` absorption/squeezing
  and precomputed `inv2` / `inv6` constants (`VestaFp` and `PallasFp` instances), with kernel-checked
  `decide` proofs (`vesta_two_mul_inv2`, `vesta_six_mul_inv6`, `pallas_two_mul_inv2`,
  `pallas_six_mul_inv6`).
- **`SeededRNG`**: fast counter-mode SHA-256 CSPRNG seeded once from `IO.getRandomBytes 32`
  (or deterministically via `ofSeed`), avoiding ~25k OS syscalls when sampling random witnesses.
-/

@[expose] public section

namespace Lurk.Nova

/-! ## Domain tags and low-level encoding helpers -/

def transcriptTagInit : UInt8 := 0x00
def transcriptTagU64 : UInt8 := 0x01
def transcriptTagVesta : UInt8 := 0x02
def transcriptTagPallas : UInt8 := 0x03
def transcriptTagPallasPoint : UInt8 := 0x04
def transcriptTagVestaPoint : UInt8 := 0x05
def transcriptTagArrayMask : UInt8 := 0x10
def transcriptTagRatchet : UInt8 := 0xFE

def transcriptRatchetDomainTag : String := "lurk2/nova/tr_ratchet/v1"
def transcriptExpandDomainTag : String := "lurk2/nova/tr_expand/v01"
def seededRngSeedDomainTag : String := "lurk2/nova/seeded_rng/v1"
def seededRngExpandDomainTag : String := "lurk2/nova/rng_expand/v1"
def transcriptSqueezeMaxAttempts : Nat := 1024

/-- Read 8 little-endian bytes from `d` starting at byte offset `off` into a `UInt64`. -/
@[inline] def loadUInt64LE (d : ByteArray) (off : Nat) : UInt64 :=
  (d.get! off).toUInt64 |||
  ((d.get! (off + 1)).toUInt64 <<< 8) |||
  ((d.get! (off + 2)).toUInt64 <<< 16) |||
  ((d.get! (off + 3)).toUInt64 <<< 24) |||
  ((d.get! (off + 4)).toUInt64 <<< 32) |||
  ((d.get! (off + 5)).toUInt64 <<< 40) |||
  ((d.get! (off + 6)).toUInt64 <<< 48) |||
  ((d.get! (off + 7)).toUInt64 <<< 56)

/-- Interpret a 32-byte digest as a 255-bit little-endian `Limbs4` (`byte[31] &&& 0x7f`). -/
@[inline] def bytesTo255BitLimbs4 (d : ByteArray) : Limbs4 :=
  let l0 := loadUInt64LE d 0
  let l1 := loadUInt64LE d 8
  let l2 := loadUInt64LE d 16
  let l3 := loadUInt64LE d 24 &&& 0x7fffffffffffffff
  ⟨l0, l1, l2, l3⟩

/-- Convert a canonical 255-bit `Limbs4` (`< Pasta.q`) into Montgomery-form `VestaFp`. -/
@[inline] def vestaOfCanonicalLimbs4 (l : Limbs4) : VestaFp :=
  ⟨Limbs4.montMul Pasta.qLimbs Pasta.qNegInv l Pasta.qR2Mod,
    Pasta.qLimbs_toNat ▸ Limbs4.montMul_toNat_lt Pasta.qLimbs_lt Pasta.qR2Mod_lt⟩

/-- Convert a canonical 255-bit `Limbs4` (`< Pasta.p`) into Montgomery-form `PallasFp`. -/
@[inline] def pallasOfCanonicalLimbs4 (l : Limbs4) : PallasFp :=
  ⟨Limbs4.montMul Pasta.pLimbs Pasta.pNegInv l Pasta.pR2Mod,
    Pasta.pLimbs_toNat ▸ Limbs4.montMul_toNat_lt Pasta.pLimbs_lt Pasta.pR2Mod_lt⟩

/-- Write `tag : UInt8`, `label.utf8ByteSize : UInt64 LE`, and `label.toUTF8` into `st`. -/
@[inline] def absorbFramedHeader (st : Sha256.State) (tag : UInt8) (label : String) :
    Sha256.State :=
  let labelBytes := label.toUTF8
  let st := Sha256.updateByte st tag
  let st := Sha256.updateUInt64LE st labelBytes.size.toUInt64
  Sha256.updateBytes st labelBytes

/-- Write a canonical 65-byte affine point (`1B` `isInf`, `64B` LE `(0, 0)` or `(x, y)`). -/
@[inline] def updateCanonicalPointRaw {F : Type} (toLimbs : F → Limbs4)
    (st : Sha256.State) (isInf : Bool) (x y : F) : Sha256.State :=
  if isInf then
    let st := Sha256.updateByte st 1
    let st := Sha256.updateLimbs4LE st Limbs4.zero
    Sha256.updateLimbs4LE st Limbs4.zero
  else
    let st := Sha256.updateByte st 0
    let st := Sha256.updateLimbs4LE st (toLimbs x)
    Sha256.updateLimbs4LE st (toLimbs y)

/-- Pre-absorb a 24-byte domain tag and 32-byte seed into a `Sha256.State` for counter expansion. -/
@[inline] def expandSeedBase (domainTag : String) (seed : ByteArray) : Sha256.State :=
  Sha256.updateBytes (Sha256.updateString Sha256.init domainTag) seed

/-- Counter-mode SHA-256 expansion with `< modLimbs` (and optional `≠ 0`) rejection sampling.
Falls back to `fallback` after `rem` attempts (unreachable under random-oracle SHA-256). -/
@[specialize] def sampleFromBase {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (nonZero : Bool) (baseSt : Sha256.State) (ctr : UInt64) : Nat → F × UInt64
  | 0 => (fallback, ctr)
  | rem + 1 =>
    let d := Sha256.finalize (Sha256.updateUInt64LE baseSt ctr)
    let l := bytesTo255BitLimbs4 d
    if Limbs4.lt l modLimbs && (!nonZero || !limbs4IsZero l) then
      (ofCanonical l, ctr + 1)
    else
      sampleFromBase modLimbs ofCanonical fallback nonZero baseSt (ctr + 1) rem

/-- Sample `n` elements sequentially via `sampleFromBase`, threading the counter. -/
@[inline] def sampleArrayFromBase {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (baseSt : Sha256.State) (initCtr : UInt64) (n : Nat) : Array F × UInt64 := Id.run do
  let mut out := Array.mkEmpty n
  let mut ctr := initCtr
  for _ in [:n] do
    let (x, nextCtr) :=
      sampleFromBase modLimbs ofCanonical fallback false baseSt ctr transcriptSqueezeMaxAttempts
    out := out.push x
    ctr := nextCtr
  return (out, ctr)

/-! ## Domain-Separated SHA-256 `ByteTranscript` -/

/-- Stateful, domain-separated, forward-ratcheting SHA-256 Fiat-Shamir transcript (`D81`). -/
structure ByteTranscript where
  state : Sha256.State

instance : Inhabited ByteTranscript := ⟨⟨Sha256.init⟩⟩

namespace ByteTranscript

/-- Initialize a `ByteTranscript` with `0x00 || len(domainSep) || domainSep`. -/
def init (domainSep : String) : ByteTranscript :=
  ⟨absorbFramedHeader Sha256.init transcriptTagInit domainSep⟩

/-- Absorb a `UInt64` in little-endian byte order (`tag = 0x01`). -/
def absorbU64 (tr : ByteTranscript) (label : String) (x : UInt64) : ByteTranscript :=
  let st := absorbFramedHeader tr.state transcriptTagU64 label
  ⟨Sha256.updateUInt64LE st x⟩

/-- Absorb a canonical `VestaFp` scalar (`tag = 0x02`, `x.toLimbs4`, 32B LE). -/
def absorbVesta (tr : ByteTranscript) (label : String) (x : VestaFp) : ByteTranscript :=
  let st := absorbFramedHeader tr.state transcriptTagVesta label
  ⟨Sha256.updateLimbs4LE st x.toLimbs4⟩

/-- Absorb a canonical `PallasFp` scalar (`tag = 0x03`, `x.toLimbs4`, 32B LE). -/
def absorbPallas (tr : ByteTranscript) (label : String) (x : PallasFp) : ByteTranscript :=
  let st := absorbFramedHeader tr.state transcriptTagPallas label
  ⟨Sha256.updateLimbs4LE st x.toLimbs4⟩

/-- Absorb a Pallas affine point (`tag = 0x04`, canonical 65B encoding with `(0, 0)` for `isInf`). -/
def absorbPallasPoint (tr : ByteTranscript) (label : String) (p : Lurk.Pallas.Affine) :
    ByteTranscript :=
  let st := absorbFramedHeader tr.state transcriptTagPallasPoint label
  ⟨updateCanonicalPointRaw PallasFp.toLimbs4 st p.isInf p.x p.y⟩

/-- Absorb a Vesta affine point (`tag = 0x05`, canonical 65B encoding with `(0, 0)` for `isInf`). -/
def absorbVestaPoint (tr : ByteTranscript) (label : String) (p : Lurk.Vesta.Affine) :
    ByteTranscript :=
  let st := absorbFramedHeader tr.state transcriptTagVestaPoint label
  ⟨updateCanonicalPointRaw VestaFp.toLimbs4 st p.isInf p.x p.y⟩

/-- Absorb a framed array of elements given `elemTag` and a raw serializer `writeElem`. -/
@[inline] def absorbArrayWith {α : Type} (elemTag : UInt8)
    (writeElem : Sha256.State → α → Sha256.State)
    (tr : ByteTranscript) (label : String) (arr : Array α) : ByteTranscript := Id.run do
  let mut st := absorbFramedHeader tr.state (transcriptTagArrayMask ||| elemTag) label
  st := Sha256.updateUInt64LE st arr.size.toUInt64
  for x in arr do
    st := writeElem st x
  return ⟨st⟩

/-- Forward-ratchet the transcript under `label` (`tag = 0xFE`): finalizes a 32-byte `seed` and
resets `state` to `SHA-256("lurk2/nova/tr_ratchet/v1" || seed)`. -/
def ratchet (tr : ByteTranscript) (label : String) : ByteArray × ByteTranscript :=
  let st := absorbFramedHeader tr.state transcriptTagRatchet label
  let seed := Sha256.finalize st
  let nextSt := expandSeedBase transcriptRatchetDomainTag seed
  (seed, ⟨nextSt⟩)

/-- Squeeze one field challenge by ratcheting `tr` under `label` and rejection-sampling. -/
@[inline] def squeezeWith {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (nonZero : Bool) (tr : ByteTranscript) (label : String) :
    F × ByteTranscript :=
  let (seed, tr') := tr.ratchet label
  let baseSt := expandSeedBase transcriptExpandDomainTag seed
  let (x, _) := sampleFromBase modLimbs ofCanonical fallback nonZero baseSt 0
    transcriptSqueezeMaxAttempts
  (x, tr')

/-- Squeeze `n` field challenges by ratcheting `tr` once under `label` and counter-expanding. -/
@[inline] def squeezeArrayWith {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (tr : ByteTranscript) (label : String) (n : Nat) :
    Array F × ByteTranscript :=
  let (seed, tr') := tr.ratchet label
  let baseSt := expandSeedBase transcriptExpandDomainTag seed
  let (xs, _) := sampleArrayFromBase modLimbs ofCanonical fallback baseSt 0 n
  (xs, tr')

/-- Absorb an array of `VestaFp` scalars (`tag = 0x12`, `arr.size` 8B LE, raw 32B elements). -/
def absorbVestaArray (tr : ByteTranscript) (label : String) (arr : Array VestaFp) :
    ByteTranscript :=
  absorbArrayWith transcriptTagVesta (fun st x => Sha256.updateLimbs4LE st x.toLimbs4) tr label arr

/-- Absorb an array of `PallasFp` scalars (`tag = 0x13`, `arr.size` 8B LE, raw 32B elements). -/
def absorbPallasArray (tr : ByteTranscript) (label : String) (arr : Array PallasFp) :
    ByteTranscript :=
  absorbArrayWith transcriptTagPallas (fun st x => Sha256.updateLimbs4LE st x.toLimbs4) tr label arr

/-- Absorb an array of Pallas affine points (`tag = 0x14`, `arr.size` 8B LE, raw 65B points). -/
def absorbPallasPointArray (tr : ByteTranscript) (label : String)
    (arr : Array Lurk.Pallas.Affine) : ByteTranscript :=
  absorbArrayWith transcriptTagPallasPoint
    (fun st p => updateCanonicalPointRaw PallasFp.toLimbs4 st p.isInf p.x p.y) tr label arr

/-- Absorb an array of Vesta affine points (`tag = 0x15`, `arr.size` 8B LE, raw 65B points). -/
def absorbVestaPointArray (tr : ByteTranscript) (label : String)
    (arr : Array Lurk.Vesta.Affine) : ByteTranscript :=
  absorbArrayWith transcriptTagVestaPoint
    (fun st p => updateCanonicalPointRaw VestaFp.toLimbs4 st p.isInf p.x p.y) tr label arr

/-- Squeeze an unbiased `VestaFp` challenge via ratchet + counter-mode rejection sampling. -/
def squeezeVesta (tr : ByteTranscript) (label : String) : VestaFp × ByteTranscript :=
  squeezeWith Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero false tr label

/-- Squeeze an unbiased `PallasFp` challenge via ratchet + counter-mode rejection sampling. -/
def squeezePallas (tr : ByteTranscript) (label : String) : PallasFp × ByteTranscript :=
  squeezeWith Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero false tr label

/-- Squeeze an unbiased non-zero `VestaFp` challenge (`≠ 0`, fallback maps `0 ↦ 1`). -/
def squeezeNonZeroVesta (tr : ByteTranscript) (label : String) : VestaFp × ByteTranscript :=
  squeezeWith Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one true tr label

/-- Squeeze an unbiased non-zero `PallasFp` challenge (`≠ 0`, fallback maps `0 ↦ 1`). -/
def squeezeNonZeroPallas (tr : ByteTranscript) (label : String) : PallasFp × ByteTranscript :=
  squeezeWith Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one true tr label

/-- Squeeze an array of `n` unbiased `VestaFp` challenges from one ratchet + counter expansion. -/
def squeezeVestaArray (tr : ByteTranscript) (label : String) (n : Nat) :
    Array VestaFp × ByteTranscript :=
  squeezeArrayWith Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero tr label n

/-- Squeeze an array of `n` unbiased `PallasFp` challenges from one ratchet + counter expansion. -/
def squeezePallasArray (tr : ByteTranscript) (label : String) (n : Nat) :
    Array PallasFp × ByteTranscript :=
  squeezeArrayWith Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero tr label n

end ByteTranscript

/-! ## Precomputed small-denominator inverses and `TranscriptField` -/

/-- Multiplicative inverse `2⁻¹` in `VestaFp` (`(Pasta.q + 1) / 2` in Montgomery form). -/
def vestaInv2 : VestaFp :=
  ⟨Limbs4.ofNat ((2 ^ 256 * ((Pasta.q + 1) / 2)) % Pasta.q), by decide⟩

/-- Multiplicative inverse `6⁻¹` in `VestaFp` (`(5 * Pasta.q + 1) / 6` in Montgomery form). -/
def vestaInv6 : VestaFp :=
  ⟨Limbs4.ofNat ((2 ^ 256 * ((5 * Pasta.q + 1) / 6)) % Pasta.q), by decide⟩

/-- Multiplicative inverse `2⁻¹` in `PallasFp` (`(Pasta.p + 1) / 2` in Montgomery form). -/
def pallasInv2 : PallasFp :=
  ⟨Limbs4.ofNat ((2 ^ 256 * ((Pasta.p + 1) / 2)) % Pasta.p), by decide⟩

/-- Multiplicative inverse `6⁻¹` in `PallasFp` (`(5 * Pasta.p + 1) / 6` in Montgomery form). -/
def pallasInv6 : PallasFp :=
  ⟨Limbs4.ofNat ((2 ^ 256 * ((5 * Pasta.p + 1) / 6)) % Pasta.p), by decide⟩

theorem vesta_two_mul_inv2 : ((2 : Nat) : VestaFp) * vestaInv2 = 1 := by decide
theorem vesta_six_mul_inv6 : ((6 : Nat) : VestaFp) * vestaInv6 = 1 := by decide
theorem pallas_two_mul_inv2 : ((2 : Nat) : PallasFp) * pallasInv2 = 1 := by decide
theorem pallas_six_mul_inv6 : ((6 : Nat) : PallasFp) * pallasInv6 = 1 := by decide

/-- Operational typeclass pairing a `PrimeField` with `ByteTranscript` absorption/squeezing and
precomputed `2⁻¹`, `6⁻¹` constants for compressed Sumcheck round-polynomial interpolation. -/
class TranscriptField (F : Type) extends PrimeField F where
  absorb : ByteTranscript → String → F → ByteTranscript
  absorbArray : ByteTranscript → String → Array F → ByteTranscript
  squeeze : ByteTranscript → String → F × ByteTranscript
  squeezeNonZero : ByteTranscript → String → F × ByteTranscript
  inv2 : F
  inv6 : F

instance : TranscriptField VestaFp where
  absorb := ByteTranscript.absorbVesta
  absorbArray := ByteTranscript.absorbVestaArray
  squeeze := ByteTranscript.squeezeVesta
  squeezeNonZero := ByteTranscript.squeezeNonZeroVesta
  inv2 := vestaInv2
  inv6 := vestaInv6

instance : TranscriptField PallasFp where
  absorb := ByteTranscript.absorbPallas
  absorbArray := ByteTranscript.absorbPallasArray
  squeeze := ByteTranscript.squeezePallas
  squeezeNonZero := ByteTranscript.squeezeNonZeroPallas
  inv2 := pallasInv2
  inv6 := pallasInv6

/-! ## Fast Counter-Mode CSPRNG (`SeededRNG`) -/

/-- Counter-mode SHA-256 CSPRNG seeded from one `IO.getRandomBytes 32` call (or a deterministic
seed via `ofSeed`), avoiding per-scalar OS syscalls when sampling large witness vectors. -/
structure SeededRNG where
  seed : ByteArray
  counter : UInt64 := 0
  deriving Inhabited

namespace SeededRNG

/-- Construct a deterministic `SeededRNG` from an arbitrary `ByteArray` seed. -/
def ofSeed (seed : ByteArray) : SeededRNG :=
  let st := Sha256.updateBytes (Sha256.updateString Sha256.init seededRngSeedDomainTag) seed
  { seed := Sha256.finalize st, counter := 0 }

/-- Seed a `SeededRNG` from the OS CSPRNG via a single 32-byte `IO.getRandomBytes 32` call. -/
def fromOS : IO SeededRNG := do
  let bytes ← IO.getRandomBytes 32
  return ofSeed bytes

/-- Sample one unbiased scalar from `rng` using `modLimbs` and `ofCanonical`. -/
@[inline] def nextWith {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (rng : SeededRNG) : F × SeededRNG :=
  let baseSt := expandSeedBase seededRngExpandDomainTag rng.seed
  let (x, nextCtr) := sampleFromBase modLimbs ofCanonical fallback false
    baseSt rng.counter transcriptSqueezeMaxAttempts
  (x, { rng with counter := nextCtr })

/-- Sample `n` unbiased scalars from `rng` using `modLimbs` and `ofCanonical`. -/
@[inline] def nextArrayWith {F : Type} (modLimbs : Limbs4) (ofCanonical : Limbs4 → F)
    (fallback : F) (rng : SeededRNG) (n : Nat) : Array F × SeededRNG :=
  let baseSt := expandSeedBase seededRngExpandDomainTag rng.seed
  let (xs, nextCtr) := sampleArrayFromBase modLimbs ofCanonical fallback
    baseSt rng.counter n
  (xs, { rng with counter := nextCtr })

/-- Sample one unbiased `VestaFp` element and advance `rng.counter`. -/
def nextVesta (rng : SeededRNG) : VestaFp × SeededRNG :=
  nextWith Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero rng

/-- Sample one unbiased `PallasFp` element and advance `rng.counter`. -/
def nextPallas (rng : SeededRNG) : PallasFp × SeededRNG :=
  nextWith Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero rng

/-- Sample `n` unbiased `VestaFp` elements and advance `rng.counter`. -/
def nextVestaArray (rng : SeededRNG) (n : Nat) : Array VestaFp × SeededRNG :=
  nextArrayWith Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.zero rng n

/-- Sample `n` unbiased `PallasFp` elements and advance `rng.counter`. -/
def nextPallasArray (rng : SeededRNG) (n : Nat) : Array PallasFp × SeededRNG :=
  nextArrayWith Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.zero rng n

end SeededRNG

end Lurk.Nova
