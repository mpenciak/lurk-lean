import Lurk.Gadgets.Basic
import Lurk.Circuit.Spec

/-!
# Tagged pointers and `car`

This is the gadget that needs advice (docs/decisions.md, D6). A Lurk pointer is a tag and a hash. To take
a cons cell apart, the circuit allocates the two component pointers and constrains their hash to
equal the cell's hash. The witness generator cannot compute the components from the hash. It gets
them from the prover's store, through the `HasConsPreimage` capability.

The hash here is a stand-in, not Poseidon. It is not collision resistant and must not be used for
anything but exercising the DSL.
-/

namespace Lurk

/-- A tagged pointer: a tag saying what kind of data it is, and the hash of that data. -/
structure Ptr (α : Type) where
  tag : α
  hash : α

instance : Shape Ptr := ⟨fun f p => ⟨f p.tag, f p.hash⟩⟩

variable {F H : Type} [PrimeField F]

/-- The tag of a cons cell. -/
def consTag : F := ((1 : Nat) : F)

/-- Advice that can produce the two components of a cons cell from the cell's hash. -/
class HasConsPreimage (H F : Type) where
  consPreimage : H → F → Option (Ptr F × Ptr F)

/-- The stand-in hash of two pointers, computed directly on values. -/
def toyHash (car cdr : Ptr F) : F :=
  let s := car.tag + ((2 : Nat) : F) * car.hash + ((3 : Nat) : F) * cdr.tag +
    ((5 : Nat) : F) * cdr.hash + ((7 : Nat) : F)
  let s2 := s * s
  s2 * s2 * s

/-- The stand-in hash of two pointers, in a circuit. Three constraints. -/
def toyHashGadget (car cdr : Ptr (Lin F)) : Circuit F H (Lin F) := scope "toyHash" do
  let s : Lin F := car.tag + .scale ((2 : Nat) : F) car.hash + .scale ((3 : Nat) : F) cdr.tag +
    .scale ((5 : Nat) : F) cdr.hash + .const ((7 : Nat) : F)
  let s2 ← square s
  let s4 ← square s2
  mul s4 s

/-- Take a cons cell apart: return pointers `car` and `cdr` whose hash is the cell's hash.

The components come from the advice. If the advice has no entry for the hash, the generator returns
zeros and the hash constraint fails. This gadget does not check the cell's tag. -/
def uncons [HasConsPreimage H F] (p : Ptr (Lin F)) : Circuit F H (Ptr (Lin F) × Ptr (Lin F)) :=
  scope "uncons" do
    let w ← allocN 4 fun h env =>
      match HasConsPreimage.consPreimage h (p.hash.eval env) with
      | some (car, cdr) => #v[car.tag, car.hash, cdr.tag, cdr.hash]
      | none => #v[0, 0, 0, 0]
    let car : Ptr (Lin F) := ⟨w[0], w[1]⟩
    let cdr : Ptr (Lin F) := ⟨w[2], w[3]⟩
    let hash ← toyHashGadget car cdr
    assertEq hash p.hash "hash of components = hash of cell"
    pure (car, cdr)

/-- The first component of a cons cell. -/
def car [HasConsPreimage H F] (p : Ptr (Lin F)) : Circuit F H (Ptr (Lin F)) :=
  return (← uncons p).1

end Lurk
