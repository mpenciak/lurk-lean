module

/-!
# The field interface that circuits are written against

`PrimeField` is the operational interface the runtime uses. It carries no laws: it lists the
operations a prover needs (plus the field's `modulus`) and nothing else, so that nothing here
depends on Mathlib (docs/decisions.md, D4, D16). The algebraic and `toNat`/modulus laws live in
`proofs/LurkProofs/Field.lean` (`FieldModel`), which builds a `PrimeField` instance out of a
Mathlib `Field`.
-/

@[expose] public section

namespace Lurk

/-- The operations a prime field must provide to the circuit runtime.

`Inv.inv` must send zero to zero. Witness generators rely on that convention. -/
class PrimeField (F : Type) extends Zero F, One F, Add F, Sub F, Neg F, Mul F, Inv F, NatCast F where
  /-- The prime modulus of the field (used for compile-time parameter checks, D16). -/
  modulus : Nat
  /-- The canonical representative of a field element, below the field's modulus. -/
  toNat : F → Nat
  /-- Equality of field elements is decidable. -/
  decEq : DecidableEq F

attribute [instance_reducible, instance] PrimeField.decEq

instance {F : Type} [PrimeField F] : Inhabited F := ⟨0⟩

end Lurk
