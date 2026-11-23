module

public import Lurk.VM.Tag
public import Lurk.Gadgets.DomainTag
public import Lurk.Gadgets.Poseidon
public import Lurk.Gadgets.Bits
public import Lurk.Gadgets.Bool
public import Lurk.Nova.AugmentedGadgets

/-!
# Conditional Pointer-VM Circuit Gadgets (`Lurk.VM.CircuitGadgets`)

Relocatable (`AUD-22`), zero-gated, and conditionally asserted R1CS gadgets for the muxed Lurk CEK
step circuit (`docs/lurk-design.md` Section 7.2, decision D59):

- **Compacted width-5 Poseidon hashes**:
  - `poseidonHashPtrsCompact`: 4-to-1 pair hash (`DomainTag.merkleArity4` in lane 0, lane 1 output).
  - `poseidonCommHashCompact`: commitment hash (`DomainTag.lurkCommTag` in lane 0, lane 1 output).
- **Conditional advice-backed openings** (never fail constraints or query advice when `active = 0`):
  - `condUnconsPair`: conditionally opens a heap pair pointer `(a, b)` via `HasConsPreimage`,
    checking `p.tag = expectedTag` and `poseidonHashPtrsCompact params a b = p.hash` when
    `active = 1`.
  - `condOpenComm`: conditionally opens a commitment digest `(secret, payload)` via
    `HasCommPreimage`, checking `poseidonCommHashCompact params secret payload = digest` when
    `active = 1`.
- **Zero-gated `U64` arithmetic and truncation gadgets** (zero-gate operands by `active` before
  calling sub-modulus `toBits` so arbitrary 255-bit wires on inactive branches never fail
  reconstruction):
  - `u64Add`: `(a + b) mod 2^64` via `toBits 65`.
  - `u64SubLt`: `((a - b) mod 2^64, noBorrow)` via `toBits 65`, where `noBorrow = 1` iff `a ≥ b`.
  - `u64Mul`: `(a * b) mod 2^64` via `toBits 128`.
  - `u64DivRem`: `(a / b, a % b)` via `toBits 64` range checks on `q`, `r`, and `bSafe - 1 - r`
    plus `q * bSafe + r = aSafe`, with `bSafe = select active b 1`.
  - `u64Truncate`: canonical `fullBits`-bit decomposition (`toBitsCanonical`, default `255`)
    truncated to its low 64 bits.

All witness closures evaluate input `Lin F` wires exclusively through `Lin.eval env` and access
advice exclusively through `proj : H → UserH`, preserving Nova's relocatability contract (`AUD-22`).
-/

@[expose] public section

namespace Lurk.VM

open Lurk

variable {F H : Type} [PrimeField F]

/-! ## Compacted Poseidon Hash Gadgets -/

/-- Compacted 4-to-1 Poseidon hash of two tagged pointers `(a, b)` using `DomainTag.merkleArity4`
in capacity lane 0 and returning lane 1. Uses zero-extra-constraint `Lin.compact` in partial
rounds (`poseidonPermCompactGadget`). -/
def poseidonHashPtrsCompact (params : PoseidonParams F 5) (a b : Ptr (Lin F)) :
    Circuit F H (Lin F) :=
  scope "poseidonHashPtrsCompact" do
    let out ← poseidonPermCompactGadget params
      #v[.const ((DomainTag.merkleArity4 : Nat) : F), a.tag, a.hash, b.tag, b.hash]
    pure out[1]

/-- Compacted width-5 Poseidon commitment hash of `(secret, payload)` using `DomainTag.lurkCommTag`
in capacity lane 0, `[secret, payload.tag, payload.hash, 0]` in rate lanes 1..4, and returning
lane 1. Uses zero-extra-constraint `Lin.compact` in partial rounds (`poseidonPermCompactGadget`). -/
def poseidonCommHashCompact (params : PoseidonParams F 5)
    (secret : Lin F) (payload : Ptr (Lin F)) : Circuit F H (Lin F) :=
  scope "poseidonCommHashCompact" do
    let out ← poseidonPermCompactGadget params
      #v[.const ((DomainTag.lurkCommTag : Nat) : F), secret, payload.tag, payload.hash, 0]
    pure out[1]

/-! ## Conditional Advice-Backed Opening Gadgets -/

/-- Conditionally open a heap pair pointer `p` into `(a, b)` when `active = 1`.

Allocates 4 wires `(a.tag, a.hash, b.tag, b.hash)` gated on `active.eval env = 1` via
`HasConsPreimage.consPreimage (proj h) (p.hash.eval env)` (emitting `#v[0, 0, 0, 0]` when inactive
or missing), hashes `(a, b)` via `poseidonHashPtrsCompact`, and conditionally enforces
`p.tag = expectedTag` and `h = p.hash` via `condAssertEq`. -/
def condUnconsPair {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (active : Lin F) (expectedTag : F)
    (p : Ptr (Lin F)) : Circuit F H (Ptr (Lin F) × Ptr (Lin F)) :=
  scope "condUnconsPair" do
    let w ← allocN 4 fun h env =>
      if active.eval env = 1 then
        match HasConsPreimage.consPreimage (proj h) (p.hash.eval env) with
        | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
        | none => #v[0, 0, 0, 0]
      else
        #v[0, 0, 0, 0]
    let a : Ptr (Lin F) := ⟨w[0], w[1]⟩
    let b : Ptr (Lin F) := ⟨w[2], w[3]⟩
    let h ← poseidonHashPtrsCompact params a b
    condAssertEq active p.tag (.const expectedTag) "condUnconsPair tag"
    condAssertEq active h p.hash "condUnconsPair hash"
    pure (a, b)

/-- Conditionally open a commitment `digest` into `(secret, payload)` when `active = 1`.

Allocates 3 wires `(secret, payload.tag, payload.hash)` gated on `active.eval env = 1` via
`HasCommPreimage.commPreimage (proj h) (digest.eval env)` (emitting `#v[0, 0, 0]` when inactive or
missing), computes `h ← poseidonCommHashCompact params secret payload`, and conditionally enforces
`h = digest` via `condAssertEq`. -/
def condOpenComm {UserH : Type} [HasCommPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (active : Lin F) (digest : Lin F) :
    Circuit F H (Lin F × Ptr (Lin F)) :=
  scope "condOpenComm" do
    let w ← allocN 3 fun h env =>
      if active.eval env = 1 then
        match HasCommPreimage.commPreimage (proj h) (digest.eval env) with
        | some (secret, payload) => #v[secret, payload.tag, payload.hash]
        | none => #v[0, 0, 0]
      else
        #v[0, 0, 0]
    let secret : Lin F := w[0]
    let payload : Ptr (Lin F) := ⟨w[1], w[2]⟩
    let h ← poseidonCommHashCompact params secret payload
    condAssertEq active h digest "condOpenComm hash"
    pure (secret, payload)

/-! ## Zero-Gated `U64` Arithmetic and Truncation Gadgets -/

/-- Zero-gated wrapping `U64` addition: returns `(a + b) mod 2^64` when `active = 1` (assuming
`a, b < 2^64`) and `0` when `active = 0` (regardless of the values of `a` and `b`). -/
def u64Add (active a b : Lin F) : Circuit F H (Lin F) :=
  scope "u64Add" do
    let a' ← mul active a
    let b' ← mul active b
    let bits ← toBits 65 (a' + b')
    fromBits (bits.take 64)

/-- Zero-gated wrapping `U64` subtraction and unsigned comparison: returns
`((a - b) mod 2^64, noBorrow)` where `noBorrow = 1` iff `a ≥ b` (`0` iff `a < b`) when
`active = 1` (assuming `a, b < 2^64`), and `(0, 1)` when `active = 0`. -/
def u64SubLt (active a b : Lin F) : Circuit F H (Lin F × Lin F) :=
  scope "u64SubLt" do
    let a' ← mul active a
    let b' ← mul active b
    let bits ← toBits 65 (a' + .const (pow2 64) - b')
    let diff ← fromBits (bits.take 64)
    pure (diff, bits[64])

/-- Zero-gated wrapping `U64` multiplication: returns `(a * b) mod 2^64` when `active = 1`
(assuming `a, b < 2^64`) and `0` when `active = 0`. -/
def u64Mul (active a b : Lin F) : Circuit F H (Lin F) :=
  scope "u64Mul" do
    let a' ← mul active a
    let b' ← mul active b
    let prod ← mul a' b'
    let bits ← toBits 128 prod
    fromBits (bits.take 64)

/-- Zero-gated unsigned `U64` Euclidean division and remainder: returns `(a / b, a % b)` when
`active = 1` (assuming `a, b < 2^64` and `b ≠ 0`) and `(0, 0)` when `active = 0` (using
`bSafe = select active b 1` so the divisor is `1` on inactive branches).

Guards `2 ^ 129 ≤ PrimeField.modulus F` so `q * bSafe + r < 2^128` never wraps modulo `p`. -/
def u64DivRem (active a b : Lin F) : Circuit F H (Lin F × Lin F) :=
  scope "u64DivRem" do
    guard (2 ^ 129 ≤ PrimeField.modulus F)
      s!"u64DivRem: 2^129 exceeds field modulus {PrimeField.modulus F}"
    let aSafe ← mul active a
    let bSafe ← select active b 1
    let qr ← allocN 2 fun _ env =>
      let aNat := PrimeField.toNat (aSafe.eval env)
      let bNat := PrimeField.toNat (bSafe.eval env)
      if bNat = 0 then #v[0, 0]
      else #v[((aNat / bNat : Nat) : F), ((aNat % bNat : Nat) : F)]
    let q := qr[0]
    let r := qr[1]
    let _ ← toBits 64 q
    let _ ← toBits 64 r
    let _ ← toBits 64 (bSafe - 1 - r)
    let qb ← mul q bSafe
    assertEq (qb + r) aSafe "q * bSafe + r = aSafe"
    pure (q, r)

/-- Zero-gated canonical field-to-`U64` truncation: decomposes `active * x` into `fullBits`
canonical bits (`toBitsCanonical`, default `255` for Pasta fields) and returns the low 64 bits
(`(toNat x % 2^64 : F)` when `active = 1`, `0` when `active = 0`). -/
def u64Truncate (active x : Lin F) (fullBits : Nat := 255) : Circuit F H (Lin F) :=
  scope "u64Truncate" do
    guard (64 ≤ fullBits && 2 ^ 64 ≤ PrimeField.modulus F)
      s!"u64Truncate: invalid fullBits={fullBits} for modulus={PrimeField.modulus F}"
    let x' ← mul active x
    let bits ← toBitsCanonical fullBits x'
    fromBits (bits.take 64)

end Lurk.VM
