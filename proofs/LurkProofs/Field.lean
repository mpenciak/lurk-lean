import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Lurk.Field.Basic

/-!
# The lawful side of the field interface

The runtime's `PrimeField` lists operations and no laws (docs/decisions.md, D4). Proofs are stated over a
`FieldModel`: a Mathlib `Field` with the extra operations `PrimeField` asks for. Every `FieldModel`
is a `PrimeField` whose arithmetic is the field's own, so a gadget instantiated at a `FieldModel`
can be reasoned about with Mathlib's lemmas and tactics.

To apply a theorem proved here to a concrete runtime field, give that field a `FieldModel` instance
whose operations are the runtime ones.
-/

namespace Lurk

/-- A field with the extra operations the circuit runtime needs. -/
class FieldModel (F : Type) extends Field F where
  /-- The canonical representative of a field element. -/
  toNat : F → ℕ
  decEq : DecidableEq F

instance (F : Type) [FieldModel F] : PrimeField F where
  toNat := FieldModel.toNat
  decEq := FieldModel.decEq

end Lurk
