module

public import Lurk.Gadgets.Basic

/-!
# Boolean and comparison gadgets

Boolean wires are field elements assumed (or constrained via `assertBool`) to lie in `{0, 1}`.
All binary boolean operations (`boolAnd`, `boolOr`, `boolXor`) allocate a fresh output wire in a
single constraint so that chaining them does not grow `Lin` expression trees. `boolNot` is a free
linear combination (`1 - b`).

`assertNotZero` enforces non-zeroness in one constraint via an inverse hint, `isNonZero` returns a
boolean indicator in two constraints by composing with `isZero`, and `condSwap` conditionally swaps
two wires in one constraint.
-/

@[expose] public section

namespace Lurk

variable {F H : Type} [PrimeField F]

/-- Logical negation of a boolean wire (`1 - b`). Zero constraints, zero allocations. -/
def boolNot (b : Lin F) : Circuit F H (Lin F) :=
  pure (1 - b)

/-- Logical conjunction of two boolean wires. One constraint, one allocation. -/
@[specialize] def boolAnd (a b : Lin F) : Circuit F H (Lin F) :=
  scope "boolAnd" (mul a b)

/-- Logical disjunction of two boolean wires. One constraint, one allocation.

Uses `(1 - a) * (1 - b) = 1 - r` so each input appears once in the constraint and the output `r`
is a fresh variable (preventing `Lin` tree blow-up when chaining disjunctions). -/
@[specialize] def boolOr (a b : Lin F) : Circuit F H (Lin F) := scope "boolOr" do
  let r ← alloc fun _ env =>
    let av := a.eval env
    let bv := b.eval env
    av + bv - av * bv
  enforce (1 - a) (1 - b) (1 - r) "(1 - a) * (1 - b) = 1 - r"
  pure r

/-- Logical exclusive-or of two boolean wires. One constraint, one allocation.

Uses `2 * a * b = a + b - r`, which holds in every field without a characteristic assumption and
allocates a fresh variable `r` for the output. -/
@[specialize] def boolXor (a b : Lin F) : Circuit F H (Lin F) := scope "boolXor" do
  let r ← alloc fun _ env =>
    let av := a.eval env
    let bv := b.eval env
    av + bv - ((2 : Nat) : F) * av * bv
  enforce (.scale ((2 : Nat) : F) a) b (a + b - r) "2 * a * b = a + b - r"
  pure r

/-- Constrain `x` to be non-zero by exhibiting its multiplicative inverse. One constraint, one
allocation. -/
@[specialize] def assertNotZero (x : Lin F) (label : String := "x * inv = 1") : Circuit F H Unit :=
  scope "assertNotZero" do
    let inv ← alloc fun _ env => (x.eval env)⁻¹
    enforce x inv 1 label

/-- Constrain two wires `x` and `y` to be unequal by asserting `x - y ≠ 0`. One constraint, one
allocation. -/
@[specialize] def assertNotEqual (x y : Lin F) (label : String := "(x - y) * inv = 1") : Circuit F H Unit :=
  scope "assertNotEqual" (assertNotZero (x - y) label)

/-- Unchecked field division `x / y` assuming `y` is already known to be non-zero. One constraint,
one allocation.

WARNING: Does **not** enforce `y ≠ 0`; when `y = 0` any `q` satisfies `0 * y = 0` when `x = 0`.
Prefer `divChecked` unless `y ≠ 0` has already been established.

Allocates `q = x * y⁻¹` (total under the `0⁻¹ = 0` convention) and enforces `q * y = x`. -/
@[specialize] def divUnchecked (x y : Lin F) : Circuit F H (Lin F) := scope "divUnchecked" do
  let q ← alloc fun _ env => x.eval env * (y.eval env)⁻¹
  enforce q y x "q * y = x"
  pure q

/-- Checked field division `x / y` that unconditionally enforces `y ≠ 0` before dividing.
Two constraints, two allocations. -/
@[specialize] def divChecked (x y : Lin F) : Circuit F H (Lin F) := scope "divChecked" do
  assertNotZero y "divisor is non-zero"
  divUnchecked x y

/-- `1` if `x` is non-zero and `0` if `x` is zero, given any implementation `isZero'` of the zero
test. Composes with `isZero'` using zero extra constraints. -/
@[specialize] def isNonZeroWith (isZero' : Lin F → Circuit F H (Lin F)) (x : Lin F) : Circuit F H (Lin F) :=
  scope "isNonZero" do
    let z ← isZero' x
    pure (1 - z)

/-- `1` if `x` is non-zero and `0` if `x` is zero. Two constraints. -/
@[specialize] def isNonZero (x : Lin F) : Circuit F H (Lin F) :=
  isNonZeroWith isZero x

/-- Conditionally swap two wires: returns `(b, a)` if `cond = 1` and `(a, b)` if `cond = 0`.
`cond` must already be known to be zero or one. One constraint, one allocation.

Computes `t = cond * (b - a)` and returns `(a + t, b - t)`. -/
@[specialize] def condSwap (cond a b : Lin F) : Circuit F H (Lin F × Lin F) := scope "condSwap" do
  let t ← alloc fun _ env => cond.eval env * (b.eval env - a.eval env)
  enforce cond (b - a) t "cond * (b - a) = t"
  pure (a + t, b - t)

end Lurk
