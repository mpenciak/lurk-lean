module

public import Lurk.Gadgets.Basic
public import Lurk.Gadgets.Bool
public import Lurk.Circuit.Spec

/-!
# Tagged pointers and cons-cell gadgets

This is the gadget that needs advice (docs/decisions.md, D6). A Lurk pointer is a tag and a hash.
To take a cons cell apart, the circuit allocates the two component pointers, checks `p.tag = consTag`,
and constrains their hash to equal the cell's hash. The witness generator cannot compute the
components from the hash. It gets them from the prover's store, through the `HasConsPreimage`
capability.

By default (`uncons`, `carChecked`), cons openings require a hash gadget parameter and enforce
`p.tag = consTag` (docs/decisions.md, D19). Single-opening `uncons` is strongly preferred over
standalone `car` / `cdr`, which open the cell twice and relate the halves only via hash collision
resistance. Variants that skip the tag check carry `Unchecked`, and test-only `toyHash` helpers
carry `Toy`; `toyHash` is not collision resistant and must not be used outside DSL tests.
-/

@[expose] public section

namespace Lurk

/-- A tagged pointer: a tag saying what kind of data it is, and the hash of that data. -/
@[ext]
structure Ptr (α : Type) where
  tag : α
  hash : α
  deriving DecidableEq, Repr

instance : Shape Ptr := ⟨fun f p => ⟨f p.tag, f p.hash⟩⟩

@[simp] theorem evalShape_ptr {F : Type} [PrimeField F] (env : Env F) (p : Ptr (Lin F)) :
    evalShape (In := Ptr) env p = ⟨p.tag.eval env, p.hash.eval env⟩ := rfl

variable {F H : Type} [PrimeField F]

/-- The tag of a cons cell. -/
def consTag : F := ((1 : Nat) : F)

/-- Advice that can produce the two components of a cons cell from the cell's hash. -/
class HasConsPreimage (H F : Type) where
  consPreimage : H → F → Option (Ptr F × Ptr F)

/-- Constrain a pointer's tag to equal `expectedTag`. One constraint, zero allocations. -/
def assertTag (p : Ptr (Lin F)) (expectedTag : F) (label : String := "pointer tag") :
    Circuit F H Unit :=
  scope "assertTag" do
    assertEq p.tag (.const expectedTag) label

/-- Constrain two pointers to have equal tags and equal hashes. Two constraints. -/
def assertPtrEq (p q : Ptr (Lin F)) (label : String := "") : Circuit F H Unit :=
  scope "assertPtrEq" do
    let tagLabel := if label.isEmpty then "tag eq" else s!"{label} (tag)"
    let hashLabel := if label.isEmpty then "hash eq" else s!"{label} (hash)"
    assertEq p.tag q.tag tagLabel
    assertEq p.hash q.hash hashLabel

/-- Return `1` if two pointers have equal tags and equal hashes, and `0` otherwise, given any
equality gadget `isEq` implementing `isEqualSpec` (docs/decisions.md, D12).
Five constraints when instantiated with `isEqual` (two per equality test plus one `boolAnd`). -/
def isPtrEqualWith (isEq : Lin F × Lin F → Circuit F H (Lin F))
    (pq : Ptr (Lin F) × Ptr (Lin F)) : Circuit F H (Lin F) :=
  scope "isPtrEqual" do
    let tagEq ← isEq (pq.1.tag, pq.2.tag)
    let hashEq ← isEq (pq.1.hash, pq.2.hash)
    boolAnd tagEq hashEq

/-- Return `1` if two pointers are equal and `0` otherwise. Five constraints. -/
def isPtrEqual (p q : Ptr (Lin F)) : Circuit F H (Lin F) :=
  isPtrEqualWith (fun xy => isEqual xy.1 xy.2) (p, q)

/-- Select pointer `a` if `cond = 1` and `b` if `cond = 0`. Two constraints.
`cond` must already be constrained to `{0, 1}`. -/
def selectPtr (cond : Lin F) (a b : Ptr (Lin F)) : Circuit F H (Ptr (Lin F)) :=
  scope "selectPtr" do
    let tag ← select cond a.tag b.tag
    let hash ← select cond a.hash b.hash
    pure ⟨tag, hash⟩

/-- Test-only stand-in hash of two pointers, computed directly on values.
Not collision resistant; do not use outside DSL tests. -/
def toyHash (car cdr : Ptr F) : F :=
  let s := car.tag + ((2 : Nat) : F) * car.hash + ((3 : Nat) : F) * cdr.tag +
    ((5 : Nat) : F) * cdr.hash + ((7 : Nat) : F)
  let s2 := s * s
  s2 * s2 * s

/-- Test-only stand-in hash of two pointers, in a circuit. Three constraints.
Not collision resistant; do not use outside DSL tests. -/
def toyHashGadget (car cdr : Ptr (Lin F)) : Circuit F H (Lin F) := scope "toyHash" do
  let s : Lin F := car.tag + .scale ((2 : Nat) : F) car.hash + .scale ((3 : Nat) : F) cdr.tag +
    .scale ((5 : Nat) : F) cdr.hash + .const ((7 : Nat) : F)
  let s2 ← square s
  let s4 ← square s2
  mul s4 s

/-- Construct a cons cell pointer from its two component pointers using any hash gadget
`hashPair`. No extra constraints beyond `hashPair`. -/
def consWith (hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F))
    (cd : Ptr (Lin F) × Ptr (Lin F)) : Circuit F H (Ptr (Lin F)) :=
  scope "cons" do
    let hash ← hashPair cd
    pure ⟨.const consTag, hash⟩

/-- Unchecked cons opening parameterized by `hashPair`: allocates `(car, cdr)` from advice and
constrains `hashPair (car, cdr) = p.hash`, **without** checking `p.tag = consTag`.

If the advice has no entry for the hash, the generator returns zeros and the hash constraint fails.
Prefer `uncons` unless the caller independently constrains `p.tag = consTag`. -/
def unconsUnchecked [HasConsPreimage H F]
    (hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F))
    (p : Ptr (Lin F)) : Circuit F H (Ptr (Lin F) × Ptr (Lin F)) :=
  scope "unconsUnchecked" do
    let w ← allocN 4 fun h env =>
      match HasConsPreimage.consPreimage h (p.hash.eval env) with
      | some (car, cdr) => #v[car.tag, car.hash, cdr.tag, cdr.hash]
      | none => #v[0, 0, 0, 0]
    let car : Ptr (Lin F) := ⟨w[0], w[1]⟩
    let cdr : Ptr (Lin F) := ⟨w[2], w[3]⟩
    let hash ← hashPair (car, cdr)
    assertEq hash p.hash "hash of components = hash of cell"
    pure (car, cdr)

/-- Take a cons cell apart safely using hash gadget `hashPair`: enforces `p.tag = consTag` and
opens `(car, cdr)` in one call so both halves share the same preimage. -/
def uncons [HasConsPreimage H F]
    (hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F))
    (p : Ptr (Lin F)) : Circuit F H (Ptr (Lin F) × Ptr (Lin F)) :=
  scope "uncons" do
    assertEq p.tag (.const consTag) "pointer tag = consTag"
    unconsUnchecked hashPair p

/-- Temporary Wave 1 compatibility alias for `Lurk/Gadgets/Poseidon.lean` (removed in Wave 3). -/
abbrev unconsWith := @unconsUnchecked

/-- Temporary Wave 1 compatibility alias for `Lurk/Gadgets/Poseidon.lean` (removed in Wave 3). -/
abbrev unconsCheckedWith := @uncons

/-- Unchecked first component of a cons cell, parameterized by `hashPair`.

WARNING: Does **not** check `p.tag = consTag`. Moreover, standalone `car`/`cdr` open the cell twice
and relate the two halves only through hash collision resistance; prefer single-opening `uncons`
whenever both components are needed, or `carChecked` when only `car` is needed. -/
def carUnchecked [HasConsPreimage H F]
    (hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F))
    (p : Ptr (Lin F)) : Circuit F H (Ptr (Lin F)) :=
  return (← unconsUnchecked hashPair p).1

/-- First component of a tag-checked cons cell, parameterized by `hashPair`.

Prefer single-opening `uncons` whenever both `car` and `cdr` are needed, since calling standalone
`car` and `cdr` separately opens the cell twice. -/
def carChecked [HasConsPreimage H F]
    (hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F))
    (p : Ptr (Lin F)) : Circuit F H (Ptr (Lin F)) :=
  return (← uncons hashPair p).1

/-- Test-only unchecked `uncons` using `toyHashGadget`. Does **not** check `p.tag`.
For real circuits, use `uncons` with a collision-resistant hash gadget (e.g. Poseidon). -/
def unconsUncheckedToy [HasConsPreimage H F] (p : Ptr (Lin F)) :
    Circuit F H (Ptr (Lin F) × Ptr (Lin F)) :=
  unconsUnchecked (fun cd => toyHashGadget cd.1 cd.2) p

/-- Test-only tag-checked `uncons` using `toyHashGadget`: enforces `p.tag = consTag`.
For real circuits, use `uncons` with a collision-resistant hash gadget (e.g. Poseidon). -/
def unconsCheckedToy [HasConsPreimage H F] (p : Ptr (Lin F)) :
    Circuit F H (Ptr (Lin F) × Ptr (Lin F)) :=
  uncons (fun cd => toyHashGadget cd.1 cd.2) p

/-- Test-only unchecked first component of a cons cell using `toyHashGadget`.
Prefer `uncons` over standalone `car`/`cdr` (which open the cell twice and skip `p.tag`). -/
def carUncheckedToy [HasConsPreimage H F] (p : Ptr (Lin F)) : Circuit F H (Ptr (Lin F)) :=
  return (← unconsUncheckedToy p).1

/-- Test-only unchecked second component of a cons cell using `toyHashGadget`.
Prefer `uncons` over standalone `car`/`cdr` (which open the cell twice and skip `p.tag`). -/
def cdrUncheckedToy [HasConsPreimage H F] (p : Ptr (Lin F)) : Circuit F H (Ptr (Lin F)) :=
  return (← unconsUncheckedToy p).2

end Lurk
