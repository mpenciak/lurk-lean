module

public import Lurk.Gadgets.Bool

/-!
# Bit decomposition, constant comparison, strict full-width decomposition, and comparison

Provides:
- `pow2`: `2 ^ i` as a field element.
- `bitsPrefixNat` / `bitsToNat`: LSB-first natural number decoding of a `Vector F k`.
- `fromBitsLin` / `fromBits`: zero-constraint linear recomposition of a `k`-bit vector (LSB-first).
- `assertVecBool`: assert every wire in a `Vector (Lin F) k` is boolean (`k` constraints).
- `toBits`: `k`-bit decomposition (`k + 1` constraints, `k` allocations), guarded by `2 ^ k ≤ modulus`.
- `toBitsUnchecked`: unguarded internal `k`-bit decomposition (used by `toBitsStrict`).
- `lessThanConst` / `assertLessThanConst`: compares a `k`-bit boolean vector against a compile-time
  `Nat` constant `bound` in at most `k - 1` constraints (`≤ k` with the final equality check).
- `toBitsStrict`: full-width bit decomposition with `< bound` range check (B6), guarded by
  `bound ≤ modulus`.
- `toBitsCanonical`: canonical full-width decomposition modulo `PrimeField.modulus F`, guarded by
  `modulus ≤ 2 ^ k` (D16).
- `lessThanUnchecked`: compares two pre-range-checked `k`-bit field elements in `k + 2`
  constraints, guarded by `2 ^ (k + 1) ≤ modulus` (caller must enforce `toNat < 2 ^ k`).
- `lessThanChecked`: range-checked `k`-bit comparison (`toBits k x`, `toBits k y`, then
  `lessThanUnchecked k x y`) in `3 * k + 4` constraints (`3 * k + 1` allocations).
-/

@[expose] public section

namespace Lurk

section Native

variable {F : Type} [PrimeField F]

/-- `2 ^ i` as a field element. -/
def pow2 (i : Nat) : F := ((2 ^ i : Nat) : F)

/-- Natural number encoded by the first `m` entries of a bit vector (LSB-first). -/
def bitsPrefixNat {k : Nat} (bits : Vector F k) : Nat → Nat
  | 0 => 0
  | m + 1 => bitsPrefixNat bits m + (if bits.getD m 0 = 1 then 1 else 0) * 2 ^ m

/-- Natural number encoded by a `k`-bit vector (LSB-first). -/
def bitsToNat {k : Nat} (bits : Vector F k) : Nat :=
  bitsPrefixNat bits k

end Native

variable {F H : Type} [PrimeField F]

/-- Recompose the first `m` entries of `bits` (LSB-first) into `Σ_{i < m} 2^i · bits[i]`. -/
def fromBitsPrefix {k : Nat} (bits : Vector (Lin F) k) : Nat → Lin F
  | 0 => 0
  | m + 1 => fromBitsPrefix bits m + .scale (pow2 m) (bits.getD m 0)

/-- Recompose a `k`-bit vector (LSB-first) into a linear combination `Σᵢ 2ⁱ · bᵢ`.
Zero constraints, zero allocations. -/
def fromBitsLin {k : Nat} (bits : Vector (Lin F) k) : Lin F :=
  fromBitsPrefix bits k

/-- Recompose a `k`-bit vector (LSB-first) into a wire `Σᵢ 2ⁱ · bᵢ`.
Zero constraints, zero allocations. -/
@[specialize] def fromBits {k : Nat} (bits : Vector (Lin F) k) : Circuit F H (Lin F) :=
  pure (fromBitsLin bits)

/-- Assert that every wire in `bits` is boolean, in index order `0, 1, ..., k - 1`.
`k` constraints, 0 allocations. -/
@[specialize] def assertVecBool {k : Nat} (bits : Vector (Lin F) k) : Circuit F H Unit :=
  scope "assertVecBool" (Circuit.forVec bits fun b => assertBool b "bit is boolean")

/-- Internal `k`-bit decomposition without the `2 ^ k ≤ PrimeField.modulus F` guard.
Only use when the caller independently constrains the decomposed value below `PrimeField.modulus F`
(as `toBitsStrict` and `toBitsCanonical` do); otherwise use `toBits`. -/
@[specialize] def toBitsUnchecked (k : Nat) (x : Lin F) : Circuit F H (Vector (Lin F) k) := scope "toBits" do
  let bits ← allocN k fun _ env =>
    let n := PrimeField.toNat (x.eval env)
    Vector.ofFn fun i : Fin k => if n.testBit i then 1 else 0
  assertVecBool bits
  assertEq (fromBitsLin bits) x "bits recompose"
  pure bits

/-- The `k` low bits of `x`, least significant first. `k + 1` constraints, `k` allocations.

Guards `2 ^ k ≤ PrimeField.modulus F` so the decomposition uniquely determines `x`. For a
full-width canonical decomposition when `PrimeField.modulus F ≤ 2 ^ k` (e.g. `k = 255` on Pasta),
use `toBitsCanonical` or `toBitsStrict`. -/
@[specialize] def toBits (k : Nat) (x : Lin F) : Circuit F H (Vector (Lin F) k) := do
  guard (2 ^ k ≤ PrimeField.modulus F)
    s!"toBits: 2^{k} exceeds field modulus {PrimeField.modulus F}"
  toBitsUnchecked k x

/-- Recursive LSB-to-MSB helper for `lessThanConst`. Computes whether the low `m` bits of `bits`
encode an integer strictly below `bound % 2 ^ m`, returning `none` when statically known to be `0`
and `some w` for a boolean wire `w` otherwise. -/
@[specialize] def lessThanConstAux {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) :
    Nat → Circuit F H (Option (Lin F))
  | 0 => pure none
  | m + 1 => do
    let prev ← lessThanConstAux bound bits m
    let b := bits.getD m 0
    if bound.testBit m then
      match prev with
      | none => pure (some (1 - b))
      | some w => do
        let r ← boolOr (1 - b) w
        pure (some r)
    else
      match prev with
      | none => pure none
      | some w => do
        let r ← boolAnd (1 - b) w
        pure (some r)

/-- Compare a `k`-bit boolean vector (LSB-first) against a compile-time constant `bound`: returns
`1` if the encoded integer is strictly less than `bound`, and `0` otherwise.

Uses at most `k - 1` constraints when `0 < bound < 2 ^ k` (0 constraints if `bound = 0` or
`bound ≥ 2 ^ k`). Every intermediate wire is allocated freshly by `boolAnd`/`boolOr`, keeping
`linNodes` strictly linear in `k`. -/
@[specialize] def lessThanConst (k bound : Nat) (bits : Vector (Lin F) k) : Circuit F H (Lin F) :=
  scope "lessThanConst" do
    if 2 ^ k ≤ bound then
      pure 1
    else
      match ← lessThanConstAux bound bits k with
      | none => pure 0
      | some w => pure w

/-- Constrain a `k`-bit boolean vector (LSB-first) to encode an integer strictly below `bound`. -/
@[specialize] def assertLessThanConst (k bound : Nat) (bits : Vector (Lin F) k) : Circuit F H Unit :=
  scope "assertLessThanConst" do
    let lt ← lessThanConst k bound bits
    assertEq lt 1 "bits < bound"

/-- Full-width bit decomposition of `x` into `k` bits (LSB-first), additionally constraining the
encoded integer to lie strictly below `bound`. Guards `bound ≤ PrimeField.modulus F`.

When `bound = p` (the field modulus) and `p ≤ 2 ^ k` (e.g. `k = 255` for Pasta `p` and `q`), this
enforces unique canonical bit decomposition for every field element `x` (docs/TODO.md, B6). -/
@[specialize] def toBitsStrict (k bound : Nat) (x : Lin F) : Circuit F H (Vector (Lin F) k) :=
  scope "toBitsStrict" do
    guard (bound ≤ PrimeField.modulus F)
      s!"toBitsStrict: bound {bound} exceeds field modulus {PrimeField.modulus F}"
    let bits ← toBitsUnchecked k x
    assertLessThanConst k bound bits
    pure bits

/-- Canonical full-width bit decomposition of `x` into `k` bits (LSB-first) strictly below
`PrimeField.modulus F`. Guards `PrimeField.modulus F ≤ 2 ^ k` so every field element fits in `k`
bits (docs/decisions.md, D16). -/
@[specialize] def toBitsCanonical (k : Nat) (x : Lin F) : Circuit F H (Vector (Lin F) k) := do
  guard (PrimeField.modulus F ≤ 2 ^ k)
    s!"toBitsCanonical: field modulus {PrimeField.modulus F} exceeds 2^{k}"
  toBitsStrict k (PrimeField.modulus F) x

/-- Sum of `len` bits starting at index `start`: `∑_{j < len} bits[start + j]`. -/
def sumBitsRange {k : Nat} (bits : Vector (Lin F) k) (start : Nat) : Nat → Lin F
  | 0 => 0
  | j + 1 => sumBitsRange bits start j + bits.getD (start + j) 0

/-- Count how many consecutive bits of `bound` ending at `m - 1` (going down) equal `bit`. -/
def constBitRunLen (bound : Nat) (bit : Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => if bound.testBit m == bit then 1 + constBitRunLen bound bit m else 0

/-- Run-length-compressed LSB-to-MSB helper for `lessThanConstFast`. Collapses runs of `r ≥ 3`
consecutive equal bits of `bound` (when `r + 1 < PrimeField.modulus F`) into a single `isZero`
check (2 constraints instead of `r` boolean gates), drastically reducing constraints on structured
moduli like Pasta `p` and `q` (`2^254 + small`, with a 126-zero run and a 31-zero run). -/
@[specialize] def lessThanConstFastAux {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) :
    (m : Nat) → Circuit F H (Option (Lin F))
  | 0 => pure none
  | m + 1 =>
    let bit := bound.testBit m
    let r := constBitRunLen bound bit (m + 1)
    if h : 3 ≤ r ∧ r + 1 < PrimeField.modulus F then
      have _ : m + 1 - r < m + 1 := by omega
      do
        let prev ← lessThanConstFastAux bound bits (m + 1 - r)
        let s := Lin.compact (sumBitsRange bits (m + 1 - r) r)
        if bit then
          let sumInv := Lin.compact (.const (r : F) - s)
          match prev with
          | none => do
            let allOne ← isZero sumInv
            pure (some (1 - allOne))
          | some w => do
            let noneLt ← isZero (Lin.compact (sumInv + w))
            pure (some (1 - noneLt))
        else
          match prev with
          | none => pure none
          | some w => do
            let res ← isZero (Lin.compact (s + (1 - w)))
            pure (some res)
    else
      do
        let prev ← lessThanConstFastAux bound bits m
        let b := bits.getD m 0
        if bit then
          match prev with
          | none => pure (some (1 - b))
          | some w => do
            let res ← boolOr (1 - b) w
            pure (some res)
        else
          match prev with
          | none => pure none
          | some w => do
            let res ← boolAnd (1 - b) w
            pure (some res)

/-- Run-length-compressed constant comparison implementing the same `lessThanConstSpec k bound` as
`lessThanConst`. -/
@[specialize] def lessThanConstFast (k bound : Nat) (bits : Vector (Lin F) k) : Circuit F H (Lin F) :=
  scope "lessThanConstFast" do
    if 2 ^ k ≤ bound then
      pure 1
    else
      match ← lessThanConstFastAux bound bits k with
      | none => pure 0
      | some w => pure w

/-- Run-length-compressed assertion implementing the same `assertLessThanConstSpec k bound` as
`assertLessThanConst`. -/
@[specialize] def assertLessThanConstFast (k bound : Nat) (bits : Vector (Lin F) k) : Circuit F H Unit :=
  scope "assertLessThanConstFast" do
    let lt ← lessThanConstFast k bound bits
    assertEq lt 1 "bits < bound"

/-- Run-length-compressed full-width bit decomposition implementing `toBitsStrictSpec k bound`. -/
@[specialize] def toBitsStrictFast (k bound : Nat) (x : Lin F) : Circuit F H (Vector (Lin F) k) :=
  scope "toBitsStrictFast" do
    guard (bound ≤ PrimeField.modulus F)
      s!"toBitsStrictFast: bound {bound} exceeds field modulus {PrimeField.modulus F}"
    let bits ← toBitsUnchecked k x
    assertLessThanConstFast k bound bits
    pure bits

/-- Run-length-compressed canonical full-width bit decomposition implementing
`toBitsStrictModulusSpec k`. -/
@[specialize] def toBitsCanonicalFast (k : Nat) (x : Lin F) : Circuit F H (Vector (Lin F) k) := do
  guard (PrimeField.modulus F ≤ 2 ^ k)
    s!"toBitsCanonicalFast: field modulus {PrimeField.modulus F} exceeds 2^{k}"
  toBitsStrictFast k (PrimeField.modulus F) x

/-- Unchecked `k`-bit comparison returning `1` if `toNat x < toNat y` and `0` otherwise.
`k + 2` constraints, `k + 1` allocations.

WARNING: Requires the caller to independently constrain both `toNat x < 2 ^ k` and
`toNat y < 2 ^ k` (for example via `toBits` or `lessThanChecked`). Without those range checks,
an out-of-range witness such as `(x, y) = (10, 2^k)` can satisfy `x + 2^k - y < 2^(k+1)` even
though `y ≥ 2^k`.

Guards `2 ^ (k + 1) ≤ PrimeField.modulus F`. Computes `x + 2^k - y` (which lies in
`[1, 2^(k+1) - 1]` without wrapping modulo `p`) and returns `1 - bit_k`. -/
@[specialize] def lessThanUnchecked (k : Nat) (x y : Lin F) : Circuit F H (Lin F) := scope "lessThanUnchecked" do
  guard (2 ^ (k + 1) ≤ PrimeField.modulus F)
    s!"lessThanUnchecked: 2^{k + 1} exceeds field modulus {PrimeField.modulus F}"
  let bits ← toBits (k + 1) (x + .const (pow2 k) - y)
  pure (1 - bits[k])

/-- Range-checked `k`-bit unsigned comparison returning `1` if `toNat x < toNat y` and `0`
otherwise. Enforces `toNat x < 2 ^ k` and `toNat y < 2 ^ k` via `toBits k x` and `toBits k y`
before calling `lessThanUnchecked k x y`, so soundness holds unconditionally without trusting
caller range bounds (AUD-15). Guards `2 ^ (k + 1) ≤ PrimeField.modulus F`.
`3 * k + 4` constraints, `3 * k + 1` allocations. -/
@[specialize] def lessThanChecked (k : Nat) (x y : Lin F) : Circuit F H (Lin F) := scope "lessThanChecked" do
  guard (2 ^ (k + 1) ≤ PrimeField.modulus F)
    s!"lessThanChecked: 2^{k + 1} exceeds field modulus {PrimeField.modulus F}"
  let _ ← toBits k x
  let _ ← toBits k y
  lessThanUnchecked k x y

end Lurk
