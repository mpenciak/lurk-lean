module

public meta import Lean.Meta.Tactic.Simp
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Lurk.Field.Basic

public meta section

/-- Dedicated simp set for unfolding and simplifying Lurk circuit operations, constraints,
honest witness predicates, linear combinations, and wire shapes. Populated in
`LurkProofs.Tactics` (declared here so `Tactics.lean` can populate it in the same package). -/
register_simp_attr lurk_circuit

end

/-!
# The lawful side of the field interface

The runtime's `PrimeField` lists operations and no laws (docs/decisions.md, D4). Proofs are stated
over a `FieldModel`: a Mathlib `Field` with the canonical `toNat : F → ℕ` representative below a
prime `modulus` and decidable equality. Every `FieldModel` is a `PrimeField` whose arithmetic is
the field's own, so a gadget instantiated at a `FieldModel` can be reasoned about with Mathlib's
lemmas and tactics.

From just the three `toNat` laws (`toNat_lt`, `cast_toNat`, `toNat_natCast`) together with `Field F`,
we derive `1 < modulus`, `CharP F modulus`, `Nat.Prime modulus`, injectivity of `toNat`, and the
modular arithmetic equations for `toNat` on `0`, `1`, `+`, `*`, `^`, `-`, and subtraction.

To apply a theorem proved here to a concrete runtime field, give that field a `FieldModel` instance
whose operations are the runtime ones. `ZMod p` (for prime `p`) is provided as a reference instance.
-/

@[expose] public section

namespace Lurk

/-- A prime field with the extra operations and canonical `toNat` laws that circuit proofs need. -/
class FieldModel (F : Type) extends Field F where
  /-- The canonical representative of a field element, strictly below `modulus`. -/
  toNat : F → ℕ
  /-- The prime modulus (characteristic) of the field. -/
  modulus : ℕ
  /-- Every canonical representative is strictly below `modulus`. -/
  toNat_lt : ∀ x : F, toNat x < modulus
  /-- Casting a canonical representative back recovers the field element. -/
  cast_toNat : ∀ x : F, ((toNat x : ℕ) : F) = x
  /-- The canonical representative of a natural number cast is its remainder modulo `modulus`. -/
  toNat_natCast : ∀ n : ℕ, toNat (n : F) = n % modulus
  decEq : DecidableEq F

instance (F : Type) [FieldModel F] : PrimeField F where
  modulus := FieldModel.modulus F
  toNat := FieldModel.toNat
  decEq := FieldModel.decEq

namespace FieldModel

variable {F : Type} [FieldModel F]

attribute [grind hom_pred] FieldModel.toNat_lt

/-- Bridge lemma rewriting the runtime projection `PrimeField.modulus` to `FieldModel.modulus`. -/
@[simp] theorem primeField_modulus : PrimeField.modulus F = FieldModel.modulus F := rfl

/-- Bridge lemma rewriting the runtime projection `PrimeField.toNat` to `FieldModel.toNat`. -/
@[simp] theorem primeField_toNat (x : F) : PrimeField.toNat x = FieldModel.toNat x := rfl

theorem modulus_pos : 0 < modulus F :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (toNat_lt (0 : F))

theorem modulus_ne_zero : modulus F ≠ 0 :=
  Nat.ne_of_gt (modulus_pos (F := F))

instance neZero_modulus : NeZero (modulus F) :=
  ⟨modulus_ne_zero (F := F)⟩

theorem toNat_injective : Function.Injective (toNat (F := F)) := by
  intro x y h
  rw [← cast_toNat x, ← cast_toNat y, h]

@[simp] theorem toNat_eq_iff {x y : F} : toNat x = toNat y ↔ x = y :=
  toNat_injective.eq_iff

theorem one_lt_modulus : 1 < modulus F := by
  have hpos := modulus_pos (F := F)
  by_contra h
  have h1 : modulus F = 1 := by omega
  have h0 : toNat (0 : F) < 1 := h1 ▸ toNat_lt (0 : F)
  have h1' : toNat (1 : F) < 1 := h1 ▸ toNat_lt (1 : F)
  have heq : toNat (0 : F) = toNat (1 : F) := by omega
  exact zero_ne_one (toNat_injective heq)

@[simp, grind =] theorem toNat_zero : toNat (0 : F) = 0 := by
  simpa using toNat_natCast (F := F) 0

@[simp, grind =] theorem toNat_one : toNat (1 : F) = 1 := by
  have h := toNat_natCast (F := F) 1
  simp only [Nat.cast_one] at h
  rw [h, Nat.mod_eq_of_lt (one_lt_modulus (F := F))]

@[simp] theorem toNat_eq_zero {x : F} : toNat x = 0 ↔ x = 0 := by
  rw [← toNat_zero (F := F), toNat_eq_iff]

@[grind =] theorem toNat_natCast_of_lt {n : ℕ} (hn : n < modulus F) : toNat (n : F) = n := by
  rw [toNat_natCast, Nat.mod_eq_of_lt hn]

theorem natCast_eq_iff {a b : ℕ} : (a : F) = (b : F) ↔ a % modulus F = b % modulus F := by
  rw [← toNat_eq_iff, toNat_natCast, toNat_natCast]

theorem natCast_eq_zero_iff {n : ℕ} : (n : F) = 0 ↔ modulus F ∣ n := by
  have h := natCast_eq_iff (F := F) (a := n) (b := 0)
  simp only [Nat.cast_zero, Nat.zero_mod] at h
  rw [h, Nat.dvd_iff_mod_eq_zero]

@[grind →] theorem natCast_injective_of_lt {a b : ℕ} (ha : a < modulus F) (hb : b < modulus F)
    (h : (a : F) = (b : F)) : a = b := by
  have hmod := (natCast_eq_iff (F := F)).mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod

theorem natCast_ne_zero_of_lt {n : ℕ} (h0 : 0 < n) (hn : n < modulus F) : (n : F) ≠ 0 := by
  intro h
  have hdvd := (natCast_eq_zero_iff (F := F)).mp h
  have hle := Nat.le_of_dvd h0 hdvd
  omega

theorem two_ne_zero (h : 2 < modulus F) : (2 : F) ≠ 0 := by
  simpa using natCast_ne_zero_of_lt (F := F) (n := 2) (by omega) h

theorem three_ne_zero (h : 3 < modulus F) : (3 : F) ≠ 0 := by
  simpa using natCast_ne_zero_of_lt (F := F) (n := 3) (by omega) h

theorem charP : CharP F (modulus F) :=
  ⟨fun _ => natCast_eq_zero_iff (F := F)⟩

instance instCharP : CharP F (modulus F) := charP

theorem modulus_prime : Nat.Prime (modulus F) :=
  (CharP.char_is_prime_of_pos F (modulus F)).out

theorem toNat_add (x y : F) : toNat (x + y) = (toNat x + toNat y) % modulus F := by
  conv_lhs => rw [← cast_toNat x, ← cast_toNat y, ← Nat.cast_add]
  exact toNat_natCast _

theorem toNat_mul (x y : F) : toNat (x * y) = (toNat x * toNat y) % modulus F := by
  conv_lhs => rw [← cast_toNat x, ← cast_toNat y, ← Nat.cast_mul]
  exact toNat_natCast _

theorem toNat_pow (x : F) (k : ℕ) : toNat (x ^ k) = (toNat x ^ k) % modulus F := by
  conv_lhs => rw [← cast_toNat x, ← Nat.cast_pow]
  exact toNat_natCast _

@[grind =] theorem toNat_add_of_lt {x y : F} (h : toNat x + toNat y < modulus F) :
    toNat (x + y) = toNat x + toNat y := by
  rw [toNat_add, Nat.mod_eq_of_lt h]

@[grind =] theorem toNat_mul_of_lt {x y : F} (h : toNat x * toNat y < modulus F) :
    toNat (x * y) = toNat x * toNat y := by
  rw [toNat_mul, Nat.mod_eq_of_lt h]

theorem toNat_neg (x : F) : toNat (-x) = (modulus F - toNat x) % modulus F := by
  have hx : toNat x < modulus F := toNat_lt x
  have hcast : ((modulus F - toNat x : ℕ) : F) = -x := by
    have hsum : ((modulus F - toNat x + toNat x : ℕ) : F) = 0 := by
      rw [Nat.sub_add_cancel (Nat.le_of_lt hx)]
      exact (natCast_eq_zero_iff (F := F)).mpr (dvd_refl _)
    rw [Nat.cast_add, cast_toNat] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  rw [← hcast, toNat_natCast]

theorem toNat_sub (x y : F) :
    toNat (x - y) = (toNat x + (modulus F - toNat y)) % modulus F := by
  rw [sub_eq_add_neg, toNat_add, toNat_neg, Nat.add_mod_mod]

end FieldModel

/-- Reference `FieldModel` instance for `ZMod p` when `p` is prime. -/
instance (p : ℕ) [Fact (Nat.Prime p)] : FieldModel (ZMod p) where
  toNat := ZMod.val
  modulus := p
  toNat_lt := ZMod.val_lt
  cast_toNat := ZMod.natCast_zmod_val
  toNat_natCast := fun n => ZMod.val_natCast p n
  decEq := inferInstance

end Lurk
