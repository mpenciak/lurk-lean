module

public import Mathlib.FieldTheory.Finite.Basic
public import LurkProofs.Field
public import Lurk.Field.Reference

/-!
# `FieldModel` instance for the runtime reference field `Fp p`

Connects the runtime reference field `Fp p` from `Lurk/Field/Reference.lean` (including its
repeated-squaring Fermat inversion `a ^ (p - 2) mod p`) directly to `FieldModel (Fp p)` for every
odd prime `p` (`[Fact (Nat.Prime p)] [Fact (2 < p)]`).

Crucially, the `FieldModel (Fp p)` instance uses the exact runtime operations (`Fp.add`, `Fp.sub`,
`Fp.neg`, `Fp.mul`, `Fp.inv`, `Fp.ofNat`, `Fp.val`) rather than transporting operations from
`ZMod p`, so the induced `PrimeField (Fp p)` instance is **definitionally equal** (`rfl`) to the
runtime `PrimeField (Fp p)` instance from `Lurk/Field/Reference.lean` (verified by `Fp.primeField_eq`).

Note on `2 < p`: when `p = 2`, `p - 2 = 0`, so `powMod 2 0 (2 - 2) = 1 % 2 = 1`, meaning
`Fp.inv (0 : Fp 2) = 1 ≠ 0`, which violates `PrimeField`'s `0⁻¹ = 0` convention. For all odd
primes `p > 2` (including both Pasta moduli `Pasta.p` and `Pasta.q`), `p - 2 ≥ 1`, so
`0 ^ (p - 2) = 0` and `Fp.inv 0 = 0` holds unconditionally.
-/

@[expose] public section

namespace Lurk

/-! ## Correctness of `powMod` -/

/-- `powMod p b e` computes `b ^ e % p` for all natural numbers `p`, `b`, `e`. -/
theorem powMod_eq (p b e : Nat) : powMod p b e = b ^ e % p := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    unfold powMod
    by_cases he : e = 0
    · simp [he]
    · simp only [he, ↓reduceIte]
      have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by omega)
      rw [ih (e / 2) hlt]
      have hsq : b ^ (e / 2) % p * (b ^ (e / 2) % p) % p = b ^ (e / 2 + e / 2) % p := by
        rw [← Nat.mul_mod, ← Nat.pow_add]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [Nat.mul_mod, hsq, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ]
        have hdecomp : (e / 2 + e / 2).succ = e := by omega
        rw [hdecomp]
      · simp only [hodd, ↓reduceIte]
        rw [hsq]
        have hdecomp : e / 2 + e / 2 = e := by omega
        rw [hdecomp]

namespace Fp

/-! ## Equivalence with `ZMod p` -/

theorem ext {p : Nat} {a b : Fp p} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

/-- Embed `Fp p` into Mathlib's `ZMod p`. -/
def toZMod {p : Nat} (a : Fp p) : ZMod p := (a.val : ZMod p)

theorem toZMod_val {p : Nat} [NeZero p] (a : Fp p) : (a.toZMod).val = a.val := by
  unfold toZMod
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]

theorem toZMod_injective {p : Nat} [NeZero p] : Function.Injective (toZMod (p := p)) := by
  intro a b h
  apply Fp.ext
  have hval := congrArg ZMod.val h
  rwa [toZMod_val, toZMod_val] at hval

theorem toZMod_ofNat {p : Nat} [NeZero p] (n : Nat) :
    (Fp.ofNat p n).toZMod = (n : ZMod p) := by
  unfold toZMod Fp.ofNat
  exact ZMod.natCast_mod n p

theorem toZMod_zero {p : Nat} [NeZero p] : ((0 : Fp p)).toZMod = 0 := by
  change (Fp.ofNat p 0).toZMod = 0
  simp [toZMod_ofNat]

theorem toZMod_one {p : Nat} [NeZero p] : ((1 : Fp p)).toZMod = 1 := by
  change (Fp.ofNat p 1).toZMod = 1
  simp [toZMod_ofNat]

theorem toZMod_add {p : Nat} [NeZero p] (a b : Fp p) :
    (a + b).toZMod = a.toZMod + b.toZMod := by
  change ((a.val + b.val) % p : ZMod p) = a.toZMod + b.toZMod
  rw [ZMod.natCast_mod, Nat.cast_add]
  rfl

theorem toZMod_mul {p : Nat} [NeZero p] (a b : Fp p) :
    (a * b).toZMod = a.toZMod * b.toZMod := by
  change ((a.val * b.val) % p : ZMod p) = a.toZMod * b.toZMod
  rw [ZMod.natCast_mod, Nat.cast_mul]
  rfl

theorem toZMod_neg {p : Nat} [NeZero p] (a : Fp p) :
    (Fp.neg a).toZMod = -a.toZMod := by
  change ((p - a.val) % p : ZMod p) = -a.toZMod
  rw [ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt a.isLt), ZMod.natCast_self, zero_sub]
  rfl

theorem toZMod_sub {p : Nat} [NeZero p] (a b : Fp p) :
    (a - b).toZMod = a.toZMod - b.toZMod := by
  change ((a.val + (p - b.val)) % p : ZMod p) = a.toZMod - b.toZMod
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (Nat.le_of_lt b.isLt),
    ZMod.natCast_self, zero_sub, sub_eq_add_neg]
  rfl

theorem toZMod_inv {p : Nat} [Fact (Nat.Prime p)] [hp2 : Fact (2 < p)] (a : Fp p) :
    (Fp.inv a).toZMod = (a.toZMod)⁻¹ := by
  change ((powMod p a.val (p - 2) % p : Nat) : ZMod p) = (a.toZMod)⁻¹
  rw [powMod_eq, Nat.mod_mod, ZMod.natCast_mod, Nat.cast_pow]
  change (a.toZMod) ^ (p - 2) = (a.toZMod)⁻¹
  have hp2' : 2 < p := hp2.out
  by_cases ha : a.toZMod = 0
  · rw [ha, inv_zero]
    exact zero_pow (by omega)
  · have hfermat : (a.toZMod) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
    have hexp : p - 1 = (p - 2) + 1 := by omega
    rw [hexp, pow_succ] at hfermat
    exact mul_right_cancel₀ ha (by rw [hfermat, inv_mul_cancel₀ ha])

/-! ## `FieldModel (Fp p)` instance for odd primes -/

/-- `FieldModel` instance for the runtime reference field `Fp p` for every odd prime `p`.
All `PrimeField` operations are definitionally identical to the runtime `PrimeField (Fp p)`
instance in `Lurk/Field/Reference.lean`. -/
instance instFieldModel (p : Nat) [Fact (Nat.Prime p)] [Fact (2 < p)] : FieldModel (Fp p) where
  zero := Fp.ofNat p 0
  one := Fp.ofNat p 1
  add := Fp.add
  sub := Fp.sub
  neg := Fp.neg
  mul := Fp.mul
  inv := Fp.inv
  natCast := Fp.ofNat p
  toNat := Fp.val
  modulus := p
  decEq := inferInstance
  add_assoc a b c := toZMod_injective (by simp [toZMod_add, add_assoc])
  zero_add a := toZMod_injective (by simp [toZMod_add, toZMod_zero])
  add_zero a := toZMod_injective (by simp [toZMod_add, toZMod_zero])
  add_comm a b := toZMod_injective (by simp [toZMod_add, add_comm])
  neg_add_cancel a := toZMod_injective (by simp [toZMod_add, toZMod_neg, toZMod_zero])
  sub_eq_add_neg a b := toZMod_injective (by simp [toZMod_sub, toZMod_add, toZMod_neg, sub_eq_add_neg])
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := toZMod_injective (by simp [toZMod_mul, mul_assoc])
  one_mul a := toZMod_injective (by simp [toZMod_mul, toZMod_one])
  mul_one a := toZMod_injective (by simp [toZMod_mul, toZMod_one])
  mul_comm a b := toZMod_injective (by simp [toZMod_mul, mul_comm])
  left_distrib a b c := toZMod_injective (by simp [toZMod_mul, toZMod_add, left_distrib])
  right_distrib a b c := toZMod_injective (by simp [toZMod_mul, toZMod_add, right_distrib])
  zero_mul a := toZMod_injective (by simp [toZMod_mul, toZMod_zero])
  mul_zero a := toZMod_injective (by simp [toZMod_mul, toZMod_zero])
  natCast_zero := rfl
  natCast_succ n := toZMod_injective (by simp [toZMod_add, toZMod_ofNat, toZMod_one])
  exists_pair_ne := ⟨Fp.ofNat p 0, Fp.ofNat p 1, fun h => by
    have h' := congrArg toZMod h
    simp [toZMod_ofNat] at h'⟩
  mul_inv_cancel a ha := toZMod_injective (by
    rw [toZMod_mul, toZMod_inv, toZMod_one]
    apply mul_inv_cancel₀
    intro hz
    apply ha
    exact toZMod_injective (by rw [hz, toZMod_zero]))
  inv_zero := toZMod_injective (by
    change (Fp.inv (0 : Fp p)).toZMod = (0 : Fp p).toZMod
    rw [toZMod_inv, toZMod_zero, inv_zero])
  nnqsmul := _
  qsmul := _
  toNat_lt a := a.isLt
  cast_toNat a := Fp.ext (Nat.mod_eq_of_lt a.isLt)
  toNat_natCast n := rfl

/-- Helper extracting the `PrimeField` instance induced purely by `FieldModel`. -/
abbrev fieldModelToPrimeField (F : Type) [FieldModel F] : PrimeField F := inferInstance

/-- Both the runtime `PrimeField (Fp p)` instance and the `FieldModel (Fp p)`-induced
`PrimeField (Fp p)` instance are definitionally equal (`rfl`) to the runtime `Fp` operations,
guaranteeing zero typeclass diamond between runtime circuits and proofs. -/
theorem primeField_eq (p : Nat) [Fact (Nat.Prime p)] [Fact (2 < p)] :
    fieldModelToPrimeField (Fp p) =
      ({ zero := Fp.ofNat p 0
         one := Fp.ofNat p 1
         add := Fp.add
         sub := Fp.sub
         neg := Fp.neg
         mul := Fp.mul
         inv := Fp.inv
         natCast := Fp.ofNat p
         modulus := p
         toNat := Fp.val
         decEq := inferInstance } : PrimeField (Fp p)) := rfl

theorem primeField_from_fieldModel_eq_runtime (p : Nat) [Fact (Nat.Prime p)] [Fact (2 < p)] :
    fieldModelToPrimeField (Fp p) = (inferInstance : PrimeField (Fp p)) := rfl

end Fp

end Lurk
