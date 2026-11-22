module

public import Lurk.Field.Basic
public import Lurk.Field.Reference
public import Lurk.Field.Limbs4

/-!
# Fast 4-limb Montgomery Pasta fields (`PallasFp` and `VestaFp`)

Implements `PallasFp` (modulus `Pasta.p`, the Pallas base field / Vesta scalar field) and
`VestaFp` (modulus `Pasta.q`, the Vesta base field / Pallas scalar field) using 4-limb
little-endian `UInt64` Montgomery representation (`Limbs4`, decision D1).

Each element `x` stores its canonical Montgomery representative `x.val` (`x.val.toNat < modulus`),
representing `x.val * 2^(-256) mod modulus`. The `isLt` invariant is a `Prop` field erased at
runtime, so `PallasFp` and `VestaFp` compile to bare 4-limb structs with zero proof overhead.
-/

@[expose] public section

namespace Lurk

namespace Pasta

/-! ## Montgomery constants for Pallas (`Pasta.p`) and Vesta (`Pasta.q`) -/

/-- Pallas base / Vesta scalar modulus `Pasta.p` in 4 little-endian `UInt64` limbs. -/
def pLimbs : Limbs4 :=
  ⟨0x992d30ed00000001, 0x224698fc094cf91b, 0x0000000000000000, 0x4000000000000000⟩

/-- Montgomery `1` for `Pasta.p`: `2^256 mod Pasta.p`. -/
def pRMod : Limbs4 :=
  ⟨0x34786d38fffffffd, 0x992c350be41914ad, 0xffffffffffffffff, 0x3fffffffffffffff⟩

/-- Montgomery conversion factor for `Pasta.p`: `(2^256)^2 mod Pasta.p`. -/
def pR2Mod : Limbs4 :=
  ⟨0x8c78ecb30000000f, 0xd7d30dbd8b0de0e7, 0x7797a99bc3c95d18, 0x096d41af7b9cb714⟩

/-- `-Pasta.p⁻¹ mod 2^64`. -/
def pNegInv : UInt64 := 0x992d30ecffffffff

/-- Fermat inversion exponent `Pasta.p - 2` in 4 little-endian `UInt64` limbs. -/
def pMinus2Limbs : Limbs4 :=
  ⟨0x992d30ecffffffff, 0x224698fc094cf91b, 0x0000000000000000, 0x4000000000000000⟩

/-- Vesta base / Pallas scalar modulus `Pasta.q` in 4 little-endian `UInt64` limbs. -/
def qLimbs : Limbs4 :=
  ⟨0x8c46eb2100000001, 0x224698fc0994a8dd, 0x0000000000000000, 0x4000000000000000⟩

/-- Montgomery `1` for `Pasta.q`: `2^256 mod Pasta.q`. -/
def qRMod : Limbs4 :=
  ⟨0x5b2b3e9cfffffffd, 0x992c350be3420567, 0xffffffffffffffff, 0x3fffffffffffffff⟩

/-- Montgomery conversion factor for `Pasta.q`: `(2^256)^2 mod Pasta.q`. -/
def qR2Mod : Limbs4 :=
  ⟨0xfc9678ff0000000f, 0x67bb433d891a16e3, 0x7fae231004ccf590, 0x096d41af7ccfdaa9⟩

/-- `-Pasta.q⁻¹ mod 2^64`. -/
def qNegInv : UInt64 := 0x8c46eb20ffffffff

/-- Fermat inversion exponent `Pasta.q - 2` in 4 little-endian `UInt64` limbs. -/
def qMinus2Limbs : Limbs4 :=
  ⟨0x8c46eb20ffffffff, 0x224698fc0994a8dd, 0x0000000000000000, 0x4000000000000000⟩

theorem pLimbs_toNat : pLimbs.toNat = Pasta.p := by decide
theorem pLimbs_lt : pLimbs.toNat < 2 ^ 255 := by decide
theorem pRMod_toNat : pRMod.toNat = 2 ^ 256 % Pasta.p := by decide
theorem pRMod_lt : pRMod.toNat < pLimbs.toNat := by decide
theorem pR2Mod_toNat : pR2Mod.toNat = (2 ^ 256 * 2 ^ 256) % Pasta.p := by decide
theorem pR2Mod_lt : pR2Mod.toNat < pLimbs.toNat := by decide
theorem pNegInv_spec : (pLimbs.l0.toNat * pNegInv.toNat + 1) % 2 ^ 64 = 0 := by decide
theorem pMinus2Limbs_toNat : pMinus2Limbs.toNat = Pasta.p - 2 := by decide

theorem qLimbs_toNat : qLimbs.toNat = Pasta.q := by decide
theorem qLimbs_lt : qLimbs.toNat < 2 ^ 255 := by decide
theorem qRMod_toNat : qRMod.toNat = 2 ^ 256 % Pasta.q := by decide
theorem qRMod_lt : qRMod.toNat < qLimbs.toNat := by decide
theorem qR2Mod_toNat : qR2Mod.toNat = (2 ^ 256 * 2 ^ 256) % Pasta.q := by decide
theorem qR2Mod_lt : qR2Mod.toNat < qLimbs.toNat := by decide
theorem qNegInv_spec : (qLimbs.l0.toNat * qNegInv.toNat + 1) % 2 ^ 64 = 0 := by decide
theorem qMinus2Limbs_toNat : qMinus2Limbs.toNat = Pasta.q - 2 := by decide

end Pasta

/-! ## `PallasFp` (modulus `Pasta.p`: Pallas base field / Vesta scalar field) -/

/-- Element of the prime field `𝔽_p` (`Pasta.p`, Pallas base / Vesta scalar), stored in canonical
4-limb Montgomery form. -/
structure PallasFp where
  val : Limbs4
  isLt : val.toNat < Pasta.p
  deriving DecidableEq

namespace PallasFp

/-- Additive identity `0`. -/
@[inline] def zero : PallasFp :=
  ⟨Limbs4.zero, by decide⟩

/-- Multiplicative identity `1` (stored as `2^256 mod Pasta.p`). -/
@[inline] def one : PallasFp :=
  ⟨Pasta.pRMod, Pasta.pLimbs_toNat ▸ Pasta.pRMod_lt⟩

/-- Convert a `Nat` to `PallasFp` (reduces modulo `Pasta.p` and enters Montgomery form). -/
@[inline] def ofNat (n : Nat) : PallasFp :=
  ⟨Limbs4.montMul Pasta.pLimbs Pasta.pNegInv (Limbs4.ofNat (n % Pasta.p)) Pasta.pR2Mod,
    Pasta.pLimbs_toNat ▸ Limbs4.montMul_toNat_lt Pasta.pLimbs_lt Pasta.pR2Mod_lt⟩

/-- Canonical representative in `[0, Pasta.p)` (exits Montgomery form). -/
@[inline] def toNat (x : PallasFp) : Nat :=
  (Limbs4.montReduce Pasta.pLimbs Pasta.pNegInv x.val).toNat

theorem toNat_lt (x : PallasFp) : x.toNat < Pasta.p := by
  unfold toNat
  have hx : x.val.toNat < Pasta.pLimbs.toNat := Pasta.pLimbs_toNat.symm ▸ x.isLt
  exact Pasta.pLimbs_toNat ▸ Limbs4.montReduce_toNat_lt hx

/-- Field addition. -/
@[inline] def add (a b : PallasFp) : PallasFp :=
  ⟨Limbs4.addMod Pasta.pLimbs a.val b.val,
    Pasta.pLimbs_toNat ▸ Limbs4.addMod_toNat_lt Pasta.pLimbs_lt
      (Pasta.pLimbs_toNat.symm ▸ a.isLt) (Pasta.pLimbs_toNat.symm ▸ b.isLt)⟩

/-- Field subtraction. -/
@[inline] def sub (a b : PallasFp) : PallasFp :=
  ⟨Limbs4.subMod Pasta.pLimbs a.val b.val,
    Pasta.pLimbs_toNat ▸ Limbs4.subMod_toNat_lt
      (Pasta.pLimbs_toNat.symm ▸ a.isLt) (Pasta.pLimbs_toNat.symm ▸ b.isLt)⟩

/-- Field negation. -/
@[inline] def neg (a : PallasFp) : PallasFp :=
  ⟨Limbs4.negMod Pasta.pLimbs a.val,
    Pasta.pLimbs_toNat ▸ Limbs4.negMod_toNat_lt (Pasta.pLimbs_toNat.symm ▸ a.isLt)⟩

/-- Field multiplication (CIOS Montgomery). -/
@[inline] def mul (a b : PallasFp) : PallasFp :=
  ⟨Limbs4.montMul Pasta.pLimbs Pasta.pNegInv a.val b.val,
    Pasta.pLimbs_toNat ▸ Limbs4.montMul_toNat_lt Pasta.pLimbs_lt
      (Pasta.pLimbs_toNat.symm ▸ b.isLt)⟩

/-- Exponentiation `a ^ e` by repeated squaring in Montgomery form. -/
def pow (a : PallasFp) (e : Nat) : PallasFp :=
  ⟨Limbs4.montPow Pasta.pLimbs Pasta.pNegInv Pasta.pRMod a.val e,
    Pasta.pLimbs_toNat ▸ Limbs4.montPow_toNat_lt Pasta.pLimbs_lt Pasta.pRMod_lt
      (Pasta.pLimbs_toNat.symm ▸ a.isLt)⟩

/-- Multiplicative inverse via Fermat's little theorem `a ^ (Pasta.p - 2)`. Sends `0` to `0`. -/
def inv (a : PallasFp) : PallasFp :=
  ⟨Limbs4.montPowLimbs4 Pasta.pLimbs Pasta.pNegInv Pasta.pRMod a.val Pasta.pMinus2Limbs,
    Pasta.pLimbs_toNat ▸ Limbs4.montPowLimbs4_toNat_lt Pasta.pLimbs_lt Pasta.pRMod_lt
      (Pasta.pLimbs_toNat.symm ▸ a.isLt)⟩

/-- Convert from reference `Fp Pasta.p`. -/
@[inline] def ofFp (x : Fp Pasta.p) : PallasFp :=
  ⟨Limbs4.montMul Pasta.pLimbs Pasta.pNegInv (Limbs4.ofNat x.val) Pasta.pR2Mod,
    Nat.lt_of_lt_of_eq (Limbs4.montMul_toNat_lt Pasta.pLimbs_lt Pasta.pR2Mod_lt) Pasta.pLimbs_toNat⟩

/-- Convert to reference `Fp Pasta.p`. -/
@[inline] def toFp (x : PallasFp) : Fp Pasta.p :=
  ⟨x.toNat, x.toNat_lt⟩

instance : PrimeField PallasFp where
  zero := zero
  one := one
  add := add
  sub := sub
  neg := neg
  mul := mul
  inv := inv
  natCast := ofNat
  modulus := Pasta.p
  toNat := toNat
  decEq := inferInstance

instance : ToString PallasFp := ⟨fun a => toString a.toNat⟩

end PallasFp

/-! ## `VestaFp` (modulus `Pasta.q`: Vesta base field / Pallas scalar field) -/

/-- Element of the prime field `𝔽_q` (`Pasta.q`, Vesta base / Pallas scalar), stored in canonical
4-limb Montgomery form. -/
structure VestaFp where
  val : Limbs4
  isLt : val.toNat < Pasta.q
  deriving DecidableEq

namespace VestaFp

/-- Additive identity `0`. -/
@[inline] def zero : VestaFp :=
  ⟨Limbs4.zero, by decide⟩

/-- Multiplicative identity `1` (stored as `2^256 mod Pasta.q`). -/
@[inline] def one : VestaFp :=
  ⟨Pasta.qRMod, Pasta.qLimbs_toNat ▸ Pasta.qRMod_lt⟩

/-- Convert a `Nat` to `VestaFp` (reduces modulo `Pasta.q` and enters Montgomery form). -/
@[inline] def ofNat (n : Nat) : VestaFp :=
  ⟨Limbs4.montMul Pasta.qLimbs Pasta.qNegInv (Limbs4.ofNat (n % Pasta.q)) Pasta.qR2Mod,
    Pasta.qLimbs_toNat ▸ Limbs4.montMul_toNat_lt Pasta.qLimbs_lt Pasta.qR2Mod_lt⟩

/-- Canonical representative in `[0, Pasta.q)` (exits Montgomery form). -/
@[inline] def toNat (x : VestaFp) : Nat :=
  (Limbs4.montReduce Pasta.qLimbs Pasta.qNegInv x.val).toNat

theorem toNat_lt (x : VestaFp) : x.toNat < Pasta.q := by
  unfold toNat
  have hx : x.val.toNat < Pasta.qLimbs.toNat := Pasta.qLimbs_toNat.symm ▸ x.isLt
  exact Pasta.qLimbs_toNat ▸ Limbs4.montReduce_toNat_lt hx

/-- Field addition. -/
@[inline] def add (a b : VestaFp) : VestaFp :=
  ⟨Limbs4.addMod Pasta.qLimbs a.val b.val,
    Pasta.qLimbs_toNat ▸ Limbs4.addMod_toNat_lt Pasta.qLimbs_lt
      (Pasta.qLimbs_toNat.symm ▸ a.isLt) (Pasta.qLimbs_toNat.symm ▸ b.isLt)⟩

/-- Field subtraction. -/
@[inline] def sub (a b : VestaFp) : VestaFp :=
  ⟨Limbs4.subMod Pasta.qLimbs a.val b.val,
    Pasta.qLimbs_toNat ▸ Limbs4.subMod_toNat_lt
      (Pasta.qLimbs_toNat.symm ▸ a.isLt) (Pasta.qLimbs_toNat.symm ▸ b.isLt)⟩

/-- Field negation. -/
@[inline] def neg (a : VestaFp) : VestaFp :=
  ⟨Limbs4.negMod Pasta.qLimbs a.val,
    Pasta.qLimbs_toNat ▸ Limbs4.negMod_toNat_lt (Pasta.qLimbs_toNat.symm ▸ a.isLt)⟩

/-- Field multiplication (CIOS Montgomery). -/
@[inline] def mul (a b : VestaFp) : VestaFp :=
  ⟨Limbs4.montMul Pasta.qLimbs Pasta.qNegInv a.val b.val,
    Pasta.qLimbs_toNat ▸ Limbs4.montMul_toNat_lt Pasta.qLimbs_lt
      (Pasta.qLimbs_toNat.symm ▸ b.isLt)⟩

/-- Exponentiation `a ^ e` by repeated squaring in Montgomery form. -/
def pow (a : VestaFp) (e : Nat) : VestaFp :=
  ⟨Limbs4.montPow Pasta.qLimbs Pasta.qNegInv Pasta.qRMod a.val e,
    Pasta.qLimbs_toNat ▸ Limbs4.montPow_toNat_lt Pasta.qLimbs_lt Pasta.qRMod_lt
      (Pasta.qLimbs_toNat.symm ▸ a.isLt)⟩

/-- Multiplicative inverse via Fermat's little theorem `a ^ (Pasta.q - 2)`. Sends `0` to `0`. -/
def inv (a : VestaFp) : VestaFp :=
  ⟨Limbs4.montPowLimbs4 Pasta.qLimbs Pasta.qNegInv Pasta.qRMod a.val Pasta.qMinus2Limbs,
    Pasta.qLimbs_toNat ▸ Limbs4.montPowLimbs4_toNat_lt Pasta.qLimbs_lt Pasta.qRMod_lt
      (Pasta.qLimbs_toNat.symm ▸ a.isLt)⟩

/-- Convert from reference `Fp Pasta.q`. -/
@[inline] def ofFp (x : Fp Pasta.q) : VestaFp :=
  ⟨Limbs4.montMul Pasta.qLimbs Pasta.qNegInv (Limbs4.ofNat x.val) Pasta.qR2Mod,
    Nat.lt_of_lt_of_eq (Limbs4.montMul_toNat_lt Pasta.qLimbs_lt Pasta.qR2Mod_lt) Pasta.qLimbs_toNat⟩

/-- Convert to reference `Fp Pasta.q`. -/
@[inline] def toFp (x : VestaFp) : Fp Pasta.q :=
  ⟨x.toNat, x.toNat_lt⟩

instance : PrimeField VestaFp where
  zero := zero
  one := one
  add := add
  sub := sub
  neg := neg
  mul := mul
  inv := inv
  natCast := ofNat
  modulus := Pasta.q
  toNat := toNat
  decEq := inferInstance

instance : ToString VestaFp := ⟨fun a => toString a.toNat⟩

end VestaFp

end Lurk
