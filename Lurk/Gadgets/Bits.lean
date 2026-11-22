module

public import Lurk.Gadgets.Bool

/-!
# Bit decomposition, constant comparison, strict full-width decomposition, and comparison

Provides:
- `pow2`: `2 ^ i` as a field element.
- `fromBitsLin` / `fromBits`: zero-constraint linear recomposition of a `k`-bit vector (LSB-first).
- `toBits`: `k`-bit decomposition (`k + 1` constraints, `k` allocations). Unique when `2 ^ k ≤ p`.
- `lessThanConst` / `assertLessThanConst`: compares a `k`-bit boolean vector against a compile-time
  `Nat` constant `bound` in at most `k - 1` constraints (`≤ k` with the final equality check).
- `toBitsStrict`: full-width bit decomposition with `< bound` range check (B6).
- `lessThan`: compares two `k`-bit field elements in `k + 2` constraints (`2 ^ (k + 1) ≤ p`).
-/

@[expose] public section

namespace Lurk

variable {F H : Type} [PrimeField F]

/-- `2 ^ i` as a field element. -/
def pow2 (i : Nat) : F := ((2 ^ i : Nat) : F)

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
def fromBits {k : Nat} (bits : Vector (Lin F) k) : Circuit F H (Lin F) :=
  pure (fromBitsLin bits)

/-- Assert that the first `m` entries of `bits` are boolean, in index order `0, 1, ..., m - 1`. -/
def assertBitsBoolPrefix {k : Nat} (bits : Vector (Lin F) k) : Nat → Circuit F H Unit
  | 0 => pure ()
  | m + 1 => do
    assertBitsBoolPrefix bits m
    assertBool (bits.getD m 0) "bit is boolean"

/-- The `k` low bits of `x`, least significant first. `k + 1` constraints, `k` allocations.

The constraints force `x = Σ bᵢ 2ⁱ` with every `bᵢ` zero or one. That determines the bits uniquely
only if `2 ^ k` is at most the field's modulus. For a full-width decomposition use `toBitsStrict`. -/
def toBits (k : Nat) (x : Lin F) : Circuit F H (Vector (Lin F) k) := scope "toBits" do
  let bits ← allocN k fun _ env =>
    let n := PrimeField.toNat (x.eval env)
    Vector.ofFn fun i : Fin k => if n.testBit i then 1 else 0
  assertBitsBoolPrefix bits k
  assertEq (fromBitsLin bits) x "bits recompose"
  pure bits

/-- Recursive LSB-to-MSB helper for `lessThanConst`. Computes whether the low `m` bits of `bits`
encode an integer strictly below `bound % 2 ^ m`, returning `none` when statically known to be `0`
and `some w` for a boolean wire `w` otherwise. -/
def lessThanConstAux {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) :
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
def lessThanConst (k bound : Nat) (bits : Vector (Lin F) k) : Circuit F H (Lin F) :=
  scope "lessThanConst" do
    if 2 ^ k ≤ bound then
      pure 1
    else
      match ← lessThanConstAux bound bits k with
      | none => pure 0
      | some w => pure w

/-- Constrain a `k`-bit boolean vector (LSB-first) to encode an integer strictly below `bound`. -/
def assertLessThanConst (k bound : Nat) (bits : Vector (Lin F) k) : Circuit F H Unit :=
  scope "assertLessThanConst" do
    let lt ← lessThanConst k bound bits
    assertEq lt 1 "bits < bound"

/-- Full-width bit decomposition of `x` into `k` bits (LSB-first), additionally constraining the
encoded integer to lie strictly below `bound`.

When `bound = p` (the field modulus) and `p ≤ 2 ^ k` (e.g. `k = 255` for Pasta `p` and `q`), this
enforces unique canonical bit decomposition for every field element `x` (docs/TODO.md, B6). -/
def toBitsStrict (k bound : Nat) (x : Lin F) : Circuit F H (Vector (Lin F) k) :=
  scope "toBitsStrict" do
    let bits ← toBits k x
    assertLessThanConst k bound bits
    pure bits

/-- Compare two `k`-bit field elements: returns `1` if `toNat x < toNat y` and `0` otherwise.
`k + 2` constraints, `k + 1` allocations.

Requires both `x` and `y` to satisfy `toNat < 2 ^ k` and `2 ^ (k + 1) ≤ p`. Computes
`x + 2^k - y` (which lies in `[1, 2^(k+1) - 1]` without wrapping modulo `p`) and returns
`1 - bit_k`. -/
def lessThan (k : Nat) (x y : Lin F) : Circuit F H (Lin F) := scope "lessThan" do
  let bits ← toBits (k + 1) (x + .const (pow2 k) - y)
  pure (1 - bits[k])

end Lurk
