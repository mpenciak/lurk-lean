module

public import Lurk.Circuit.Basic

/-!
# Basic gadgets

The gadgets here show the two ways a gadget pairs constraints with witness generation
(docs/requirements.md, R2). `mul` and `select` are in tandem style: the generator is the obvious consequence
of the constraint. `isZero` is in by-hand style: the generator supplies a hint (an inverse) that the
constraints then check. `isEqualWith` only composes.
-/

@[expose] public section

namespace Lurk

variable {F H : Type} [PrimeField F]

/-- The wire of public input `i`.

This is a low-level internal helper kept for backwards compatibility; top-level circuits should
allocate public inputs through `PubCircuit` (`allocPub`, `allocPubVec`, `allocPubShape`) or compile
typed gadgets with `compileWithPubShape` from `Lurk.Circuit.PubInput` (docs/decisions.md, D36, D51). -/
def pubInput (i : Nat) : Lin F := .var (.pub i)

/-- Constrain two wires to be equal. -/
def assertEq (x y : Lin F) (label : String := "") : Circuit F H Unit :=
  enforce (x - y) 1 0 label

/-- Constrain a wire to be zero or one. -/
def assertBool (b : Lin F) (label : String := "") : Circuit F H Unit :=
  enforce b (1 - b) 0 label

/-- The product of two wires. One constraint. -/
@[specialize] def mul (x y : Lin F) : Circuit F H (Lin F) := do
  let z ← alloc fun _ env => x.eval env * y.eval env
  enforce x y z
  pure z

/-- The square of a wire. One constraint. Evaluates `x.eval env` once per witness step. -/
@[specialize] def square (x : Lin F) : Circuit F H (Lin F) := do
  let z ← alloc fun _ env => let v := x.eval env; v * v
  enforce x x z
  pure z

/-- `1` if `x` is zero and `0` otherwise. Two constraints.

The prover supplies an inverse of `x` as a hint. If `x` is non-zero, the first constraint forces
`b = 0` only when `inv` really is the inverse, and the second forces `b = 0` regardless. -/
@[specialize] def isZero (x : Lin F) : Circuit F H (Lin F) := scope "isZero" do
  let inv ← alloc fun _ env => (x.eval env)⁻¹
  let b ← alloc fun _ env => if x.eval env = 0 then 1 else 0
  enforce x inv (1 - b) "x * inv = 1 - b"
  enforce x b 0 "x * b = 0"
  pure b

/-- `1` if the two wires are equal and `0` otherwise, given any gadget `isZero'` that tests for
zero. The proof of this gadget uses only the spec of `isZero'`, so any implementation of that spec
can be passed in. -/
@[specialize] def isEqualWith (isZero' : Lin F → Circuit F H (Lin F)) (xy : Lin F × Lin F) :
    Circuit F H (Lin F) :=
  scope "isEqual" (isZero' (xy.1 - xy.2))

/-- `1` if the two wires are equal and `0` otherwise. -/
@[specialize] def isEqual (x y : Lin F) : Circuit F H (Lin F) := isEqualWith isZero (x, y)

/-- `a` if `cond` is one and `b` if `cond` is zero. One constraint. `cond` must already be known to
be zero or one. -/
@[specialize] def select (cond a b : Lin F) : Circuit F H (Lin F) := scope "select" do
  let r ← alloc fun _ env => if cond.eval env = 0 then b.eval env else a.eval env
  enforce cond (a - b) (r - b) "cond * (a - b) = r - b"
  pure r

end Lurk
