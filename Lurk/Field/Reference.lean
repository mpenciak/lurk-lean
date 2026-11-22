module

public import Lurk.Field.Basic

/-!
# Reference prime fields

`Fp p` is arithmetic modulo `p` on `Nat`. It is slow and exists for tests only: it lets the circuit
DSL run before the fast field is written, and it will serve as a test oracle for the fast field
(docs/poc-results.md). The prover must not use it.
-/

@[expose] public section

namespace Lurk

/-- `b ^ e mod p` by repeated squaring. -/
def powMod (p b e : Nat) : Nat :=
  if e = 0 then 1 % p
  else
    let half := powMod p b (e / 2)
    let sq := half * half % p
    if e % 2 = 1 then sq * b % p else sq
termination_by e
decreasing_by omega

/-- An integer modulo `p`, stored as its canonical representative. -/
structure Fp (p : Nat) where
  val : Nat
  isLt : val < p
  deriving DecidableEq

namespace Fp

variable {p : Nat}

theorem pos (a : Fp p) : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt

/-- Reduce a natural number modulo `p`. -/
def ofNat (p : Nat) [NeZero p] (n : Nat) : Fp p :=
  ⟨n % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩

def add (a b : Fp p) : Fp p := ⟨(a.val + b.val) % p, Nat.mod_lt _ a.pos⟩
def sub (a b : Fp p) : Fp p := ⟨(a.val + (p - b.val)) % p, Nat.mod_lt _ a.pos⟩
def neg (a : Fp p) : Fp p := ⟨(p - a.val) % p, Nat.mod_lt _ a.pos⟩
def mul (a b : Fp p) : Fp p := ⟨a.val * b.val % p, Nat.mod_lt _ a.pos⟩

/-- Inverse by Fermat's little theorem, `a ^ (p - 2) mod p`. Sends zero to zero for odd primes.
Test-only: requires an odd prime `p` (`2 < p`); for `p = 2` (`0⁻¹ = 1 ≠ 0`) or composite `p`,
inverses are wrong. -/
def inv (a : Fp p) : Fp p := ⟨powMod p a.val (p - 2) % p, Nat.mod_lt _ a.pos⟩

/-- `PrimeField` instance for `Fp p`. Test-only: requires an odd prime `p` (`2 < p`) for `Fp.inv`
to compute true field inverses and satisfy `0⁻¹ = 0` (`p = 2` or composite `p` gives wrong
inverses). -/
instance [NeZero p] : PrimeField (Fp p) where
  zero := ofNat p 0
  one := ofNat p 1
  add := add
  sub := sub
  neg := neg
  mul := mul
  inv := inv
  natCast := ofNat p
  modulus := p
  toNat := val
  decEq := inferInstance

instance : ToString (Fp p) := ⟨fun a => toString a.val⟩

end Fp

/-! ## The Pasta fields -/

namespace Pasta

/-- The base field modulus of Pallas, which is also the scalar field modulus of Vesta. -/
def p : Nat := 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001

/-- The base field modulus of Vesta, which is also the scalar field modulus of Pallas. -/
def q : Nat := 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001

instance : NeZero p := ⟨by decide⟩
instance : NeZero q := ⟨by decide⟩

/-- Reference model of the Pallas scalar field. Circuits proved over the Pallas curve use it. -/
abbrev PallasScalar := Fp q

/-- Reference model of the Vesta scalar field. Circuits proved over the Vesta curve use it. -/
abbrev VestaScalar := Fp p

end Pasta

end Lurk
