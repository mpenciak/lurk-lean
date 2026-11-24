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

/-- Conditionally open a heap pair hash `pHash` into `(a, b)` when `active = 1`, without
re-checking a tag (for callers that already dispatched on the pointer's tag).

Allocates 4 wires `(a.tag, a.hash, b.tag, b.hash)` gated on `active.eval env = 1` via
`HasConsPreimage.consPreimage (proj h) (pHash.eval env)` (emitting `#v[0, 0, 0, 0]` when inactive
or missing), hashes `(a, b)` via `poseidonHashPtrsCompact`, and conditionally enforces
`h = pHash` via `condAssertEq`. -/
def condUnconsHash {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (active : Lin F) (pHash : Lin F) :
    Circuit F H (Ptr (Lin F) × Ptr (Lin F)) :=
  scope "condUnconsHash" do
    let w ← allocN 4 fun h env =>
      if active.eval env = 1 then
        match HasConsPreimage.consPreimage (proj h) (pHash.eval env) with
        | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
        | none => #v[0, 0, 0, 0]
      else
        #v[0, 0, 0, 0]
    let a : Ptr (Lin F) := ⟨w[0], w[1]⟩
    let b : Ptr (Lin F) := ⟨w[2], w[3]⟩
    let h ← poseidonHashPtrsCompact params a b
    condAssertEq active h pHash "condUnconsHash hash"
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

/-! ## Pooled Poseidon & `U64` Gadgets (F2) -/

/-- Shared 1-permutation Poseidon pool for either conditionally opening a pair hash `pHash` into
`(x, y)` when `activeUncons = 1` or computing `poseidonHashPtrsCompact params a b` when
`activeUncons = 0`. -/
def condUnconsOrHash {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (activeUncons : Lin F) (pHash : Lin F)
    (a b : Ptr (Lin F)) : Circuit F H (Ptr (Lin F) × Ptr (Lin F) × Lin F) :=
  scope "condUnconsOrHash" do
    let w ← allocN 4 fun h env =>
      if activeUncons.eval env = 1 then
        match HasConsPreimage.consPreimage (proj h) (pHash.eval env) with
        | some (x, y) => #v[x.tag, x.hash, y.tag, y.hash]
        | none => #v[0, 0, 0, 0]
      else
        #v[0, 0, 0, 0]
    let x : Ptr (Lin F) := ⟨w[0], w[1]⟩
    let y : Ptr (Lin F) := ⟨w[2], w[3]⟩
    let in1 ← select activeUncons x.tag a.tag
    let in2 ← select activeUncons x.hash a.hash
    let in3 ← select activeUncons y.tag b.tag
    let in4 ← select activeUncons y.hash b.hash
    let h ← poseidonHashPtrsCompact params ⟨in1, in2⟩ ⟨in3, in4⟩
    condAssertEq activeUncons h pHash "condUnconsOrHash hash"
    pure (x, y, h)

/-- Shared 1-permutation Poseidon pool for `stepOp1`: handles `car`/`cdr` pair opening
(`isCarCdr = 1`, checked when `activeConsUnpack = 1`), `commit` hash (`opCommit = 1`), and
`open`/`secret` commitment opening (`isCarCdr = 0 ∧ opCommit = 0`, checked when
`activeOpenComm = 1`). Returns `(carPtr, cdrPtr, commitH, commSec, commPayload)`. -/
def condOp1Poseidon {UserH : Type} [HasConsPreimage UserH F] [HasCommPreimage UserH F]
    (proj : H → UserH) (params : PoseidonParams F 5)
    (isCarCdr opCommit activeConsUnpack activeOpenComm : Lin F) (v : Ptr (Lin F)) :
    Circuit F H (Ptr (Lin F) × Ptr (Lin F) × Lin F × Lin F × Ptr (Lin F)) :=
  scope "condOp1Poseidon" do
    let w ← allocN 4 fun h env =>
      if activeConsUnpack.eval env = 1 then
        match HasConsPreimage.consPreimage (proj h) (v.hash.eval env) with
        | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
        | none => #v[0, 0, 0, 0]
      else if activeOpenComm.eval env = 1 then
        match HasCommPreimage.commPreimage (proj h) (v.hash.eval env) with
        | some (sec, payload) => #v[sec, payload.tag, payload.hash, 0]
        | none => #v[0, 0, 0, 0]
      else
        #v[0, 0, 0, 0]
    let lane0 : Lin F :=
      .const ((DomainTag.lurkCommTag : Nat) : F) +
      .scale ((DomainTag.merkleArity4 : Nat) : F) isCarCdr -
      .scale ((DomainTag.lurkCommTag : Nat) : F) isCarCdr
    let lane1 ← select opCommit 0 w[0]
    let lane2 ← select opCommit v.tag w[1]
    let lane3 ← select opCommit v.hash w[2]
    let lane4 ← mul isCarCdr w[3]
    let out ← poseidonPermCompactGadget params #v[lane0, lane1, lane2, lane3, lane4]
    let h := out[1]
    condAssertEq (activeConsUnpack + activeOpenComm) h v.hash "condOp1Poseidon open hash"
    pure (⟨w[0], w[1]⟩, ⟨w[2], w[3]⟩, h, w[0], ⟨w[1], w[2]⟩)

/-- Shared 1-permutation Poseidon pool for `stepOp2`: computes `poseidonHashPtrs params v1 v2`
when `opCons = 1` and `poseidonCommHash params v1.hash v2` when `opCons = 0`. -/
def condOp2Poseidon (params : PoseidonParams F 5) (opCons : Lin F)
    (v1 v2 : Ptr (Lin F)) : Circuit F H (Lin F) :=
  scope "condOp2Poseidon" do
    let lane0 : Lin F :=
      .const ((DomainTag.lurkCommTag : Nat) : F) +
      .scale ((DomainTag.merkleArity4 : Nat) : F) opCons -
      .scale ((DomainTag.lurkCommTag : Nat) : F) opCons
    let lane1 ← select opCons v1.tag v1.hash
    let lane2 ← select opCons v1.hash v2.tag
    let lane3 ← select opCons v2.tag v2.hash
    let lane4 ← mul opCons v2.hash
    let out ← poseidonPermCompactGadget params #v[lane0, lane1, lane2, lane3, lane4]
    pure out[1]

/-- Shared 3×64-bit `U64` arithmetic pool for `stepOp2` (`add`, `sub`/`lt`/`le`/`gt`/`ge`, `mul`,
and `div`/`mod`), replacing 7 separate `toBits` decompositions (`456c`) with 3 shared `toBits 64`
calls + 1 boolean carry/borrow bit (`~208c`).

Expects mutually exclusive boolean selectors `(activeAdd, activeSubCmp, activeMul, activeDivMod)`.
Returns `(lo, hi, topBit)`:
- `activeAdd = 1`: `lo = (a + b) mod 2^64`.
- `activeSubCmp = 1`: `lo = (subA + 2^64 - subB) mod 2^64`, `topBit = 1` iff `subB ≤ subA`.
- `activeMul = 1`: `lo = (a * b) mod 2^64`.
- `activeDivMod = 1`: `lo = a / b`, `hi = a % b`. -/
def u64ArithPool (activeAdd activeSubCmp activeMul activeDivMod a b subA subB : Lin F) :
    Circuit F H (Lin F × Lin F × Lin F) :=
  scope "u64ArithPool" do
    guard (2 ^ 129 ≤ PrimeField.modulus F)
      s!"u64ArithPool: 2^129 exceeds field modulus {PrimeField.modulus F}"
    let activeAny := activeAdd + activeSubCmp + activeMul + activeDivMod
    let aSafe ← mul activeAny a
    let bSafe0 ← mul activeAny b
    let subASafe ← mul activeSubCmp subA
    let subBSafe ← mul activeSubCmp subB
    let bDivSafe ← select activeDivMod b 1
    let w ← allocN 3 fun _ env =>
      let aN := PrimeField.toNat (aSafe.eval env)
      let bN := PrimeField.toNat (bSafe0.eval env)
      if activeAdd.eval env = 1 then
        #v[(((aN + bN) % 2 ^ 64 : Nat) : F), 0, (((aN + bN) / 2 ^ 64 : Nat) : F)]
      else if activeSubCmp.eval env = 1 then
        let sA := PrimeField.toNat (subASafe.eval env)
        let sB := PrimeField.toNat (subBSafe.eval env)
        let d := sA + 2 ^ 64 - sB
        #v[((d % 2 ^ 64 : Nat) : F), 0, ((d / 2 ^ 64 : Nat) : F)]
      else if activeMul.eval env = 1 then
        let p := aN * bN
        #v[((p % 2 ^ 64 : Nat) : F), ((p / 2 ^ 64 : Nat) : F), 0]
      else if activeDivMod.eval env = 1 then
        let bD := PrimeField.toNat (bDivSafe.eval env)
        if bD = 0 then #v[0, 0, 0]
        else #v[((aN / bD : Nat) : F), ((aN % bD : Nat) : F), 0]
      else
        #v[0, 0, 0]
    let lo := w[0]
    let hi := w[1]
    let topBit := w[2]
    let _ ← toBits 64 lo
    let _ ← toBits 64 hi
    let diffDiv ← mul activeDivMod (bDivSafe - 1 - hi)
    let _ ← toBits 64 diffDiv
    assertBool topBit "u64ArithPool topBit"
    condAssertEq activeAdd (lo + .scale (pow2 64) topBit) (aSafe + bSafe0) "u64ArithPool add"
    condAssertEq activeSubCmp (lo + .scale (pow2 64) topBit)
      (subASafe + .const (pow2 64) - subBSafe) "u64ArithPool subCmp"
    let prod ← mul aSafe bSafe0
    condAssertEq activeMul (lo + .scale (pow2 64) hi) prod "u64ArithPool mul"
    let qb ← mul lo bDivSafe
    condAssertEq activeDivMod (qb + hi) aSafe "u64ArithPool divMod"
    pure (lo, hi, topBit)

/-! ## Conditional Value Well-Formedness Gadgets (`AUD-26`) -/

/-- Conditionally enforce that `tag` is a canonical `Val` tag (`0..7`, i.e., `tag.toNat < 8`)
when `active = 1`, via a 3-bit decomposition of `active * tag` (5 constraints). -/
def condAssertValTag (active tag : Lin F) : Circuit F H Unit :=
  scope "condAssertValTag" do
    guard (2 ^ 3 ≤ PrimeField.modulus F)
      s!"condAssertValTag: 2^3 exceeds field modulus {PrimeField.modulus F}"
    let gated ← mul active tag
    let _ ← toBits 3 gated
    pure ()

/-- Conditionally enforce canonical `Tag.nil` (`p.tag = 0 → p.hash = 0`) when `active = 1`
(4 constraints). -/
def condAssertNilCanon (active : Lin F) (p : Ptr (Lin F)) : Circuit F H Unit :=
  scope "condAssertNilCanon" do
    let isNil ← isZero p.tag
    let activeNil ← boolAnd active isNil
    condAssertEq activeNil p.hash 0 "condAssertNilCanon"

/-- Compute `if active = 1 ∧ p.tag = u64Tag then p.hash else 0` (4 constraints), to be pooled
into a single `toBits 64` range check across mutually exclusive step rules. -/
def condU64HashGate (active : Lin F) (u64Tag : F) (p : Ptr (Lin F)) : Circuit F H (Lin F) :=
  scope "condU64HashGate" do
    let isU64 ← isEqual p.tag (.const u64Tag)
    let activeU64 ← boolAnd active isU64
    mul activeU64 p.hash

end Lurk.VM
