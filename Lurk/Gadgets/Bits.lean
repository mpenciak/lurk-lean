import Lurk.Gadgets.Basic

/-!
# Bit decomposition
-/

namespace Lurk

variable {F H : Type} [PrimeField F]

/-- `2 ^ i` as a field element. -/
def pow2 (i : Nat) : F := ((2 ^ i : Nat) : F)

/-- The `k` low bits of `x`, least significant first. `k + 1` constraints.

The constraints force `x = Σ bᵢ 2ⁱ` with every `bᵢ` zero or one. That determines the bits uniquely
only if `2 ^ k` is at most the field's modulus. For a full-width decomposition the caller must add a
check that the bits encode a value below the modulus. -/
def toBits (k : Nat) (x : Lin F) : Circuit F H (Vector (Lin F) k) := scope "toBits" do
  let bits ← allocN k fun _ env =>
    let n := PrimeField.toNat (x.eval env)
    Vector.ofFn fun i : Fin k => if n.testBit i then 1 else 0
  for b in bits do
    assertBool b "bit is boolean"
  let sum := (List.range k).foldl (init := (0 : Lin F)) fun acc i =>
    acc + .scale (pow2 i) (bits.getD i 0)
  assertEq sum x "bits recompose"
  pure bits

end Lurk
