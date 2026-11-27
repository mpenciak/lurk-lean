module

public import Mathlib.FieldTheory.Finite.Basic
public import Lurk.Field.Pasta
public import LurkProofs.PastaPrime
public import LurkProofs.Gadgets.PoseidonPasta

/-!
# `FieldModel` instances for the fast 4-limb Montgomery Pasta fields (`PallasFp`, `VestaFp`)

Connects the production 4-limb CIOS Montgomery fields `PallasFp` (modulus `Pasta.p`) and `VestaFp`
(modulus `Pasta.q`) from `Lurk/Field/Pasta.lean` to `FieldModel` (decisions D4, D41):

1. Generic `Limbs4` Montgomery-to-`ZMod` bridge (`r_ne_zero`, `condSub_toZMod`, `addMod_toZMod`,
   `subMod_toZMod`, `negMod_toZMod`, `montMul_toZMod`, `montReduce_toZMod`, `montPow_toZMod`).
2. `PallasFp.instFieldModel` and `VestaFp.instFieldModel`, using the exact runtime operations so
   that `Fp.fieldModelToPrimeField PallasFp = (inferInstance : PrimeField PallasFp)` and
   `Fp.fieldModelToPrimeField VestaFp = (inferInstance : PrimeField VestaFp)` hold by `rfl`.
3. Concrete Neptune Poseidon validity and bijectivity theorems on `PallasFp` and `VestaFp` for
   both production widths (`t = 3` and `t = 5`).
-/

@[expose] public section

namespace Lurk

namespace Limbs4

/-! ## Generic `Limbs4` Montgomery-to-`ZMod` bridge -/

/-- `Limbs4.toNat` is injective: two 4-limb words with equal natural-number values are identical. -/
theorem toNat_injective : Function.Injective Limbs4.toNat := by
  intro a b h
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  unfold toNat at h
  dsimp only at h
  have ha0 := a0.toNat_lt_size; have ha1 := a1.toNat_lt_size
  have ha2 := a2.toNat_lt_size; have ha3 := a3.toNat_lt_size
  have hb0 := b0.toNat_lt_size; have hb1 := b1.toNat_lt_size
  have hb2 := b2.toNat_lt_size; have hb3 := b3.toNat_lt_size
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [hsz] at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
  have h0 : a0 = b0 := UInt64.toNat_inj.mp (by omega)
  have h1 : a1 = b1 := UInt64.toNat_inj.mp (by omega)
  have h2 : a2 = b2 := UInt64.toNat_inj.mp (by omega)
  have h3 : a3 = b3 := UInt64.toNat_inj.mp (by omega)
  subst h0; subst h1; subst h2; subst h3; rfl

/-! ### `ZMod n` arithmetic helpers (parameterized by an opaque `n : ℕ` to avoid reducing `2^192`) -/

private theorem zmod_r_ne_zero {n : ℕ} [Fact (Nat.Prime n)] (h2n : 2 < n) :
    ((2 ^ 256 : ℕ) : ZMod n) ≠ 0 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  apply pow_ne_zero
  intro h2
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h2)
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private theorem zmod_r_pow_ne_zero {n : ℕ} [Fact (Nat.Prime n)] (h2n : 2 < n) :
    (2 ^ 256 : ZMod n) ≠ 0 := by
  have h := zmod_r_ne_zero h2n
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

private theorem zmod_natCast_sub_self {n a : ℕ} (h : n ≤ a) :
    ((a - n : ℕ) : ZMod n) = (a : ZMod n) := by
  rw [Nat.cast_sub h, ZMod.natCast_self, sub_zero]

private theorem zmod_natCast_subMod {n a b : ℕ} (hb : b < n) :
    (((a + (n - b)) % n : ℕ) : ZMod n) = (a : ZMod n) - (b : ZMod n) := by
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (Nat.le_of_lt hb),
    ZMod.natCast_self, zero_sub, sub_eq_add_neg]

private theorem zmod_natCast_negMod {n a : ℕ} (ha : a < n) :
    (((n - a) % n : ℕ) : ZMod n) = -(a : ZMod n) := by
  rw [ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt ha), ZMod.natCast_self, zero_sub]

private theorem zmod_step_mul {n t ai b k res : ℕ}
    (h : t + ai * b + k * n = res * 2 ^ 64) :
    (res : ZMod n) * (2 ^ 64 : ZMod n) = (t : ZMod n) + (ai : ZMod n) * (b : ZMod n) := by
  have hcast := congrArg (fun x : ℕ => (x : ZMod n)) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ZMod.natCast_self, mul_zero, add_zero] at hcast
  exact hcast.symm

private theorem zmod_step_reduce {n t k res : ℕ}
    (h : t + k * n = res * 2 ^ 64) :
    (res : ZMod n) * (2 ^ 64 : ZMod n) = (t : ZMod n) := by
  have hcast := congrArg (fun x : ℕ => (x : ZMod n)) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ZMod.natCast_self, mul_zero, add_zero] at hcast
  exact hcast.symm

private theorem zmod_montMul_chain {n a0 a1 a2 a3 b t1 t2 t3 t4 : ℕ}
    (hs1 : (t1 : ZMod n) * (2 ^ 64 : ZMod n) = (0 : ℕ) + (a0 : ZMod n) * (b : ZMod n))
    (hs2 : (t2 : ZMod n) * (2 ^ 64 : ZMod n) = (t1 : ZMod n) + (a1 : ZMod n) * (b : ZMod n))
    (hs3 : (t3 : ZMod n) * (2 ^ 64 : ZMod n) = (t2 : ZMod n) + (a2 : ZMod n) * (b : ZMod n))
    (hs4 : (t4 : ZMod n) * (2 ^ 64 : ZMod n) = (t3 : ZMod n) + (a3 : ZMod n) * (b : ZMod n)) :
    (t4 : ZMod n) * (2 ^ 256 : ZMod n) =
      (((a0 + a1 * 2 ^ 64 + a2 * 2 ^ 128 + a3 * 2 ^ 192 : ℕ) : ZMod n)) * (b : ZMod n) := by
  simp only [Nat.cast_zero, zero_add] at hs1
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    (t4 : ZMod n) * (2 ^ 256 : ZMod n)
        = ((t4 : ZMod n) * (2 ^ 64 : ZMod n)) * (2 ^ 192 : ZMod n) := by ring
    _ = ((t3 : ZMod n) + (a3 : ZMod n) * (b : ZMod n)) * (2 ^ 192 : ZMod n) := by rw [hs4]
    _ = ((t3 : ZMod n) * (2 ^ 64 : ZMod n)) * (2 ^ 128 : ZMod n) +
          (a3 : ZMod n) * (2 ^ 192 : ZMod n) * (b : ZMod n) := by ring
    _ = ((t2 : ZMod n) + (a2 : ZMod n) * (b : ZMod n)) * (2 ^ 128 : ZMod n) +
          (a3 : ZMod n) * (2 ^ 192 : ZMod n) * (b : ZMod n) := by rw [hs3]
    _ = ((t2 : ZMod n) * (2 ^ 64 : ZMod n)) * (2 ^ 64 : ZMod n) +
          (a2 : ZMod n) * (2 ^ 128 : ZMod n) * (b : ZMod n) +
          (a3 : ZMod n) * (2 ^ 192 : ZMod n) * (b : ZMod n) := by ring
    _ = ((t1 : ZMod n) + (a1 : ZMod n) * (b : ZMod n)) * (2 ^ 64 : ZMod n) +
          (a2 : ZMod n) * (2 ^ 128 : ZMod n) * (b : ZMod n) +
          (a3 : ZMod n) * (2 ^ 192 : ZMod n) * (b : ZMod n) := by rw [hs2]
    _ = ((t1 : ZMod n) * (2 ^ 64 : ZMod n)) +
          (a1 : ZMod n) * (2 ^ 64 : ZMod n) * (b : ZMod n) +
          (a2 : ZMod n) * (2 ^ 128 : ZMod n) * (b : ZMod n) +
          (a3 : ZMod n) * (2 ^ 192 : ZMod n) * (b : ZMod n) := by ring
    _ = (a0 : ZMod n) * (b : ZMod n) +
          (a1 : ZMod n) * (2 ^ 64 : ZMod n) * (b : ZMod n) +
          (a2 : ZMod n) * (2 ^ 128 : ZMod n) * (b : ZMod n) +
          (a3 : ZMod n) * (2 ^ 192 : ZMod n) * (b : ZMod n) := by rw [hs1]
    _ = _ := by ring

private theorem zmod_montReduce_chain {n a t1 t2 t3 t4 : ℕ}
    (hs1 : (t1 : ZMod n) * (2 ^ 64 : ZMod n) = (a : ZMod n))
    (hs2 : (t2 : ZMod n) * (2 ^ 64 : ZMod n) = (t1 : ZMod n))
    (hs3 : (t3 : ZMod n) * (2 ^ 64 : ZMod n) = (t2 : ZMod n))
    (hs4 : (t4 : ZMod n) * (2 ^ 64 : ZMod n) = (t3 : ZMod n)) :
    (t4 : ZMod n) * (2 ^ 256 : ZMod n) = (a : ZMod n) := by
  calc
    (t4 : ZMod n) * (2 ^ 256 : ZMod n)
        = ((t4 : ZMod n) * (2 ^ 64 : ZMod n)) * (2 ^ 192 : ZMod n) := by ring
    _ = ((t3 : ZMod n) * (2 ^ 64 : ZMod n)) * (2 ^ 128 : ZMod n) := by rw [hs4]; ring
    _ = ((t2 : ZMod n) * (2 ^ 64 : ZMod n)) * (2 ^ 64 : ZMod n) := by rw [hs3]; ring
    _ = (t1 : ZMod n) * (2 ^ 64 : ZMod n) := by rw [hs2]
    _ = (a : ZMod n) := hs1

private theorem zmod_montMul_inv {n x y z : ℕ} [Fact (Nat.Prime n)] (h2n : 2 < n)
    (h : (z : ZMod n) * (2 ^ 256 : ZMod n) = (x : ZMod n) * (y : ZMod n)) :
    (z : ZMod n) * (2 ^ 256 : ZMod n)⁻¹ =
      ((x : ZMod n) * (2 ^ 256 : ZMod n)⁻¹) * ((y : ZMod n) * (2 ^ 256 : ZMod n)⁻¹) := by
  have hR := zmod_r_pow_ne_zero h2n
  calc
    (z : ZMod n) * (2 ^ 256 : ZMod n)⁻¹
        = ((z : ZMod n) * (2 ^ 256 : ZMod n)) *
            ((2 ^ 256 : ZMod n)⁻¹ * (2 ^ 256 : ZMod n)⁻¹) := by
          rw [mul_assoc, ← mul_assoc (2 ^ 256 : ZMod n), mul_inv_cancel₀ hR, one_mul]
    _ = ((x : ZMod n) * (y : ZMod n)) *
          ((2 ^ 256 : ZMod n)⁻¹ * (2 ^ 256 : ZMod n)⁻¹) := by rw [h]
    _ = ((x : ZMod n) * (2 ^ 256 : ZMod n)⁻¹) *
          ((y : ZMod n) * (2 ^ 256 : ZMod n)⁻¹) := by ring

private theorem zmod_oneMont_mul_inv {n oneNat : ℕ} [Fact (Nat.Prime n)] (h2n : 2 < n)
    (hone : oneNat = 2 ^ 256 % n) :
    (oneNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹ = 1 := by
  rw [hone, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (zmod_r_pow_ne_zero h2n)

/-! ### Public `Limbs4` Montgomery-to-`ZMod` bridge -/

/-- The Montgomery radix `R = 2^256` is nonzero in `ZMod m.toNat` for any odd prime `m.toNat`. -/
theorem r_ne_zero {m : Limbs4} [Fact (Nat.Prime m.toNat)] (h2m : 2 < m.toNat) :
    ((2 ^ 256 : ℕ) : ZMod m.toNat) ≠ 0 :=
  zmod_r_ne_zero h2m

/-- Conditional subtraction preserves residues modulo `m.toNat`. -/
theorem condSub_toZMod {m x : Limbs4} (_hx : x.toNat < 2 * m.toNat) :
    ((condSub m x).toNat : ZMod m.toNat) = (x.toNat : ZMod m.toNat) := by
  rw [condSub_toNat]
  split
  · rfl
  · rename_i hlt
    exact zmod_natCast_sub_self (Nat.le_of_not_lt hlt)

/-- Modular addition agrees with addition in `ZMod m.toNat`. -/
theorem addMod_toZMod {m a b : Limbs4} (hm : m.toNat < 2 ^ 255)
    (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    ((addMod m a b).toNat : ZMod m.toNat) =
      (a.toNat : ZMod m.toNat) + (b.toNat : ZMod m.toNat) := by
  rw [addMod_toNat hm ha hb, ZMod.natCast_mod, Nat.cast_add]

/-- Modular subtraction agrees with subtraction in `ZMod m.toNat`. -/
theorem subMod_toZMod {m a b : Limbs4} (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    ((subMod m a b).toNat : ZMod m.toNat) =
      (a.toNat : ZMod m.toNat) - (b.toNat : ZMod m.toNat) := by
  rw [subMod_toNat ha hb]
  exact zmod_natCast_subMod hb

/-- Modular negation agrees with negation in `ZMod m.toNat`. -/
theorem negMod_toZMod {m a : Limbs4} (ha : a.toNat < m.toNat) :
    ((negMod m a).toNat : ZMod m.toNat) = -(a.toNat : ZMod m.toNat) := by
  rw [negMod_toNat ha]
  exact zmod_natCast_negMod ha

/-- In a CIOS / Montgomery reduction step, choosing `k = u * negInv` makes the low 64-bit word of
`u + k * m.l0` vanish identically. -/
private theorem mac_low_zero {m : Limbs4} {negInv : UInt64}
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1) (u : UInt64) :
    (mac u (u * negInv) m.l0 0).1.toNat = 0 := by
  have hspec := mac_spec u (u * negInv) m.l0 0
  have hz_lt : (mac u (u * negInv) m.l0 0).1.toNat < 2 ^ 64 :=
    (mac u (u * negInv) m.l0 0).1.toNat_lt_size
  have hzero : (0 : UInt64).toNat = 0 := rfl
  rw [hzero, Nat.add_zero] at hspec
  have hmod_rhs :
      ((mac u (u * negInv) m.l0 0).1.toNat +
        (mac u (u * negInv) m.l0 0).2.toNat * 2 ^ 64) % 2 ^ 64 =
      (mac u (u * negInv) m.l0 0).1.toNat := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz_lt]
  have hmod_lhs : (u.toNat + (u * negInv).toNat * m.l0.toNat) % 2 ^ 64 = 0 := by
    have hmul : (u * negInv).toNat = (u.toNat * negInv.toNat) % 2 ^ 64 := UInt64.toNat_mul u negInv
    rw [hmul]
    calc
      (u.toNat + u.toNat * negInv.toNat % 2 ^ 64 * m.l0.toNat) % 2 ^ 64
          = (u.toNat + u.toNat * negInv.toNat * m.l0.toNat) % 2 ^ 64 := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      _ = (u.toNat * (1 + negInv.toNat * m.l0.toNat)) % 2 ^ 64 := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      _ = (u.toNat * ((1 + negInv.toNat * m.l0.toNat) % 2 ^ 64)) % 2 ^ 64 := by
            rw [Nat.mul_mod_mod]
      _ = 0 := by
            have h1 : (1 + negInv.toNat * m.l0.toNat) % 2 ^ 64 = 0 := by omega
            rw [h1, Nat.mul_zero, Nat.zero_mod]
  rw [← hmod_rhs, ← hspec, hmod_lhs]

private theorem montMulStep_toZMod {m : Limbs4} {negInv : UInt64} {t b : Limbs4} {ai : UInt64}
    (hm : m.toNat < 2 ^ 255) (ht : t.toNat < 2 * m.toNat) (hb : b.toNat < m.toNat)
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1) :
    ((montMulStep m negInv t b ai).toNat : ZMod m.toNat) * (2 ^ 64 : ZMod m.toNat) =
      (t.toNat : ZMod m.toNat) + (ai.toNat : ZMod m.toNat) * (b.toNat : ZMod m.toNat) := by
  have hspec := (montMulStep_spec (negInv := negInv) (ai := ai) hm ht hb).1
  have hz0 : (mac (mac t.l0 ai b.l0 0).1 ((mac t.l0 ai b.l0 0).1 * negInv) m.l0 0).1.toNat = 0 :=
    mac_low_zero hneg (mac t.l0 ai b.l0 0).1
  rw [hz0, Nat.zero_add] at hspec
  exact zmod_step_mul hspec

private theorem montMul_def (m : Limbs4) (negInv : UInt64) (a b : Limbs4) :
    montMul m negInv a b =
      condSub m (montMulStep m negInv
        (montMulStep m negInv
          (montMulStep m negInv
            (montMulStep m negInv zero b a.l0) b a.l1) b a.l2) b a.l3) := by
  unfold montMul; dsimp only

/-- 4-limb CIOS Montgomery multiplication computes `a * b * 2^(-256)` in `ZMod m.toNat`. -/
theorem montMul_toZMod {m : Limbs4} {negInv : UInt64} {a b : Limbs4}
    (hm : m.toNat < 2 ^ 255) (hb : b.toNat < m.toNat)
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1) :
    ((montMul m negInv a b).toNat : ZMod m.toNat) * (2 ^ 256 : ZMod m.toNat) =
      (a.toNat : ZMod m.toNat) * (b.toNat : ZMod m.toNat) := by
  rw [montMul_def]
  have h0 : zero.toNat < 2 * m.toNat := by rw [toNat_zero]; omega
  have ht1 := (montMulStep_spec (negInv := negInv) (ai := a.l0) hm h0 hb).2
  have hs1 := montMulStep_toZMod hm h0 hb hneg (ai := a.l0)
  rw [toNat_zero] at hs1
  generalize montMulStep m negInv zero b a.l0 = t1 at ht1 hs1 ⊢
  have ht2 := (montMulStep_spec (negInv := negInv) (ai := a.l1) hm ht1 hb).2
  have hs2 := montMulStep_toZMod hm ht1 hb hneg (ai := a.l1)
  generalize montMulStep m negInv t1 b a.l1 = t2 at ht2 hs2 ⊢
  have ht3 := (montMulStep_spec (negInv := negInv) (ai := a.l2) hm ht2 hb).2
  have hs3 := montMulStep_toZMod hm ht2 hb hneg (ai := a.l2)
  generalize montMulStep m negInv t2 b a.l2 = t3 at ht3 hs3 ⊢
  have ht4 := (montMulStep_spec (negInv := negInv) (ai := a.l3) hm ht3 hb).2
  have hs4 := montMulStep_toZMod hm ht3 hb hneg (ai := a.l3)
  generalize montMulStep m negInv t3 b a.l3 = t4 at ht4 hs4 ⊢
  rw [condSub_toZMod ht4]
  have ha_eq : a.toNat =
      a.l0.toNat + a.l1.toNat * 2 ^ 64 + a.l2.toNat * 2 ^ 128 + a.l3.toNat * 2 ^ 192 := by
    unfold toNat; rfl
  rw [ha_eq]
  exact zmod_montMul_chain hs1 hs2 hs3 hs4

private theorem montMul_toZMod_of_eq {m : Limbs4} {negInv : UInt64} {a b : Limbs4} {p : ℕ}
    (hp : m.toNat = p) (hm : m.toNat < 2 ^ 255) (hb : b.toNat < p)
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1) :
    ((montMul m negInv a b).toNat : ZMod p) * (2 ^ 256 : ZMod p) =
      (a.toNat : ZMod p) * (b.toNat : ZMod p) := by
  subst hp
  exact montMul_toZMod hm hb hneg

private theorem zmod_montSqr_cast {n a k t : ℕ}
    (h : a * a + k * n = t * 2 ^ 256) :
    (t : ZMod n) * (2 ^ 256 : ZMod n) = (a : ZMod n) * (a : ZMod n) := by
  have hcast := congrArg (fun x : ℕ => (x : ZMod n)) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ZMod.natCast_self, mul_zero, add_zero] at hcast
  exact hcast.symm

private theorem wide_combine_4 {R m lo0 lo1 lo2 lo3 hi0 hi1 hi2 hi3
    t0 t1 t2 t3 c1 u0 u1 u2 u3 c2 v0 v1 v2 v3 c3 w0 w1 w2 w3 c4 k0 k1 k2 k3 : ℕ}
    (h1 : lo0 + lo1 * R + lo2 * R ^ 2 + lo3 * R ^ 3 + hi0 * R ^ 4 + k0 * m =
      (t0 + t1 * R + t2 * R ^ 2 + t3 * R ^ 3 + c1 * R ^ 4) * R)
    (h2 : t0 + t1 * R + t2 * R ^ 2 + t3 * R ^ 3 + (hi1 + c1) * R ^ 4 + k1 * m =
      (u0 + u1 * R + u2 * R ^ 2 + u3 * R ^ 3 + c2 * R ^ 4) * R)
    (h3 : u0 + u1 * R + u2 * R ^ 2 + u3 * R ^ 3 + (hi2 + c2) * R ^ 4 + k2 * m =
      (v0 + v1 * R + v2 * R ^ 2 + v3 * R ^ 3 + c3 * R ^ 4) * R)
    (h4 : v0 + v1 * R + v2 * R ^ 2 + v3 * R ^ 3 + (hi3 + c3) * R ^ 4 + k3 * m =
      (w0 + w1 * R + w2 * R ^ 2 + w3 * R ^ 3 + c4 * R ^ 4) * R) :
    (lo0 + lo1 * R + lo2 * R ^ 2 + lo3 * R ^ 3) +
      (hi0 + hi1 * R + hi2 * R ^ 2 + hi3 * R ^ 3) * R ^ 4 +
      (k0 + k1 * R + k2 * R ^ 2 + k3 * R ^ 3) * m =
      (w0 + w1 * R + w2 * R ^ 2 + w3 * R ^ 3 + c4 * R ^ 4) * R ^ 4 := by
  zify at h1 h2 h3 h4 ⊢
  linear_combination h1 + (R : ℤ) * h2 + (R : ℤ) ^ 2 * h3 + (R : ℤ) ^ 3 * h4

private theorem montReduceWide_eq (m : Limbs4) (negInv : UInt64) (lo hi : Limbs4)
    {t0 t1 t2 t3 c u0 u1 u2 u3 c2 v0 v1 v2 v3 c3 w0 w1 w2 w3 c4 : UInt64}
    (hs1 : montReduceWideStep m negInv lo.l0 lo.l1 lo.l2 lo.l3 hi.l0 0 = (t0, t1, t2, t3, c))
    (hs2 : montReduceWideStep m negInv t0 t1 t2 t3 hi.l1 c = (u0, u1, u2, u3, c2))
    (hs3 : montReduceWideStep m negInv u0 u1 u2 u3 hi.l2 c2 = (v0, v1, v2, v3, c3))
    (hs4 : montReduceWideStep m negInv v0 v1 v2 v3 hi.l3 c3 = (w0, w1, w2, w3, c4)) :
    montReduceWide m negInv lo hi = condSub m ⟨w0, w1, w2, w3⟩ := by
  unfold montReduceWide
  simp only [hs1, hs2, hs3, hs4]

private theorem montReduceWide_toZMod {m : Limbs4} {negInv : UInt64} {lo hi : Limbs4} {val : ℕ}
    (hm : m.toNat < 2 ^ 255) (hsq : lo.toNat + hi.toNat * 2 ^ 256 = val * val)
    (hval : val < m.toNat)
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1) :
    ((montReduceWide m negInv lo hi).toNat : ZMod m.toNat) * (2 ^ 256 : ZMod m.toNat) =
      (val : ZMod m.toNat) * (val : ZMod m.toNat) := by
  rcases hs1 : montReduceWideStep m negInv lo.l0 lo.l1 lo.l2 lo.l3 hi.l0 0 with ⟨t0, t1, t2, t3, c⟩
  rcases hs2 : montReduceWideStep m negInv t0 t1 t2 t3 hi.l1 c with ⟨u0, u1, u2, u3, c2⟩
  rcases hs3 : montReduceWideStep m negInv u0 u1 u2 u3 hi.l2 c2 with ⟨v0, v1, v2, v3, c3⟩
  rcases hs4 : montReduceWideStep m negInv v0 v1 v2 v3 hi.l3 c3 with ⟨w0, w1, w2, w3, c4⟩
  rw [montReduceWide_eq m negInv lo hi hs1 hs2 hs3 hs4]
  have h1 := montReduceWideStep_spec m negInv lo.l0 lo.l1 lo.l2 lo.l3 hi.l0 0
  have h2 := montReduceWideStep_spec m negInv t0 t1 t2 t3 hi.l1 c
  have h3 := montReduceWideStep_spec m negInv u0 u1 u2 u3 hi.l2 c2
  have h4 := montReduceWideStep_spec m negInv v0 v1 v2 v3 hi.l3 c3
  rw [hs1] at h1; rw [hs2] at h2; rw [hs3] at h3; rw [hs4] at h4
  dsimp only at h1 h2 h3 h4
  have hz0 : (mac lo.l0 (lo.l0 * negInv) m.l0 0).1.toNat = 0 := mac_low_zero hneg lo.l0
  have hz1 : (mac t0 (t0 * negInv) m.l0 0).1.toNat = 0 := mac_low_zero hneg t0
  have hz2 : (mac u0 (u0 * negInv) m.l0 0).1.toNat = 0 := mac_low_zero hneg u0
  have hz3 : (mac v0 (v0 * negInv) m.l0 0).1.toNat = 0 := mac_low_zero hneg v0
  rw [hz0] at h1; rw [hz1] at h2; rw [hz2] at h3; rw [hz3] at h4
  have hbound : lo.toNat + hi.toNat * 2 ^ 256 < m.toNat * 2 ^ 256 := by
    rw [hsq]
    exact Nat.mul_lt_mul'' hval (by omega)
  have hlo : lo.toNat = lo.l0.toNat + lo.l1.toNat * 2 ^ 64 + lo.l2.toNat * 2 ^ 128 + lo.l3.toNat * 2 ^ 192 := rfl
  have hhi : hi.toNat = hi.l0.toNat + hi.l1.toNat * 2 ^ 64 + hi.l2.toNat * 2 ^ 128 + hi.l3.toNat * 2 ^ 192 := rfl
  have hw : (⟨w0, w1, w2, w3⟩ : Limbs4).toNat =
      w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192 := rfl
  set K := (lo.l0 * negInv).toNat + (t0 * negInv).toNat * 2 ^ 64 +
      (u0 * negInv).toNat * 2 ^ 128 + (v0 * negInv).toNat * 2 ^ 192
  have heq : val * val + K * m.toNat =
      ((⟨w0, w1, w2, w3⟩ : Limbs4).toNat + c4.toNat * 2 ^ 256) * 2 ^ 256 := by
    rw [← hsq, hlo, hhi, hw]
    have h0' : (0 : UInt64).toNat = 0 := rfl
    rw [h0', Nat.add_zero] at h1
    rw [Nat.zero_add] at h1 h2 h3 h4
    have hp2 : (2 ^ 128 : ℕ) = (2 ^ 64) ^ 2 := by norm_num
    have hp3 : (2 ^ 192 : ℕ) = (2 ^ 64) ^ 3 := by norm_num
    have hp4 : (2 ^ 256 : ℕ) = (2 ^ 64) ^ 4 := by norm_num
    dsimp only [K]
    rw [hp2, hp3, hp4] at h1 h2 h3 h4 ⊢
    exact wide_combine_4 h1 h2 h3 h4
  clear h1 h2 h3 h4 hz0 hz1 hz2 hz3 hs1 hs2 hs3 hs4 hlo hhi hw
  have hKlt : K < 2 ^ 256 := by
    have := (lo.l0 * negInv).toNat_lt
    have := (t0 * negInv).toNat_lt
    have := (u0 * negInv).toNat_lt
    have := (v0 * negInv).toNat_lt
    have h64 : UInt64.size = 2 ^ 64 := rfl
    dsimp only [K]
    omega
  have ht_lt : (⟨w0, w1, w2, w3⟩ : Limbs4).toNat + c4.toNat * 2 ^ 256 < 2 * m.toNat := by
    have hKm : K * m.toNat < 2 ^ 256 * m.toNat :=
      Nat.mul_lt_mul_of_pos_right hKlt (by omega)
    have hsum : val * val + K * m.toNat < 2 * m.toNat * 2 ^ 256 := by
      rw [← hsq]; nlinarith
    rw [heq] at hsum
    exact Nat.lt_of_mul_lt_mul_right hsum
  have hc4 : c4.toNat = 0 := by
    by_contra hne
    have hge : 1 ≤ c4.toNat := Nat.pos_of_ne_zero hne
    have h2m : 2 * m.toNat < 2 ^ 256 := by omega
    nlinarith
  have hwt : (⟨w0, w1, w2, w3⟩ : Limbs4).toNat < 2 * m.toNat := by
    rw [hc4, Nat.zero_mul, Nat.add_zero] at ht_lt
    exact ht_lt
  have heq' : val * val + K * m.toNat = (⟨w0, w1, w2, w3⟩ : Limbs4).toNat * 2 ^ 256 := by
    rw [heq, hc4]; simp
  rw [condSub_toZMod hwt]
  exact zmod_montSqr_cast heq'

/-- 4-limb dedicated Montgomery squaring computes `a * a * 2^(-256)` in `ZMod m.toNat`. -/
theorem montSqr_toZMod {m : Limbs4} {negInv : UInt64} {a : Limbs4}
    (hm : m.toNat < 2 ^ 255) (ha : a.toNat < m.toNat)
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1) :
    ((montSqr m negInv a).toNat : ZMod m.toNat) * (2 ^ 256 : ZMod m.toNat) =
      (a.toNat : ZMod m.toNat) * (a.toNat : ZMod m.toNat) := by
  rw [montSqr_eq]
  exact montReduceWide_toZMod hm (sqrWide_spec a) ha hneg

private theorem montSqr_toZMod_of_eq {m : Limbs4} {negInv : UInt64} {a : Limbs4} {p : ℕ}
    (hp : m.toNat = p) (hm : m.toNat < 2 ^ 255) (ha : a.toNat < p)
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1) :
    ((montSqr m negInv a).toNat : ZMod p) * (2 ^ 256 : ZMod p) =
      (a.toNat : ZMod p) * (a.toNat : ZMod p) := by
  subst hp
  exact montSqr_toZMod hm ha hneg

private theorem montReduceStep_toZMod {m : Limbs4} {negInv : UInt64} (t : Limbs4)
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1) :
    ((montReduceStep m negInv t).toNat : ZMod m.toNat) * (2 ^ 64 : ZMod m.toNat) =
      (t.toNat : ZMod m.toNat) := by
  have hspec := montReduceStep_spec m negInv t
  dsimp only at hspec
  have hz0 : (mac t.l0 (t.l0 * negInv) m.l0 0).1.toNat = 0 := mac_low_zero hneg t.l0
  rw [hz0, Nat.zero_add] at hspec
  exact zmod_step_reduce hspec

private theorem montReduce_def (m : Limbs4) (negInv : UInt64) (a : Limbs4) :
    montReduce m negInv a =
      condSub m (montReduceStep m negInv
        (montReduceStep m negInv
          (montReduceStep m negInv
            (montReduceStep m negInv a)))) := by
  unfold montReduce; dsimp only

/-- 4-limb Montgomery reduction computes `a * 2^(-256)` in `ZMod m.toNat`. -/
theorem montReduce_toZMod {m : Limbs4} {negInv : UInt64} {a : Limbs4}
    (ha : a.toNat < m.toNat)
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1) :
    ((montReduce m negInv a).toNat : ZMod m.toNat) * (2 ^ 256 : ZMod m.toNat) =
      (a.toNat : ZMod m.toNat) := by
  rw [montReduce_def]
  have ht1 := montReduceStep_toNat_lt (negInv := negInv) ha
  have hs1 := montReduceStep_toZMod a hneg
  generalize montReduceStep m negInv a = t1 at ht1 hs1 ⊢
  have ht2 := montReduceStep_toNat_lt (negInv := negInv) ht1
  have hs2 := montReduceStep_toZMod t1 hneg
  generalize montReduceStep m negInv t1 = t2 at ht2 hs2 ⊢
  have ht3 := montReduceStep_toNat_lt (negInv := negInv) ht2
  have hs3 := montReduceStep_toZMod t2 hneg
  generalize montReduceStep m negInv t2 = t3 at ht3 hs3 ⊢
  have ht4 := montReduceStep_toNat_lt (negInv := negInv) ht3
  have hs4 := montReduceStep_toZMod t3 hneg
  generalize montReduceStep m negInv t3 = t4 at ht4 hs4 ⊢
  rw [condSub_toZMod (by omega : t4.toNat < 2 * m.toNat)]
  exact zmod_montReduce_chain hs1 hs2 hs3 hs4

private theorem montPowAux_toZMod_aux {m : Limbs4} {negInv : UInt64} {n : ℕ}
    [Fact (Nat.Prime n)] (hn : m.toNat = n) (hm : m.toNat < 2 ^ 255) (h2n : 2 < n)
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1)
    (exp : ℕ) :
    ∀ {acc base : Limbs4}, acc.toNat < n → base.toNat < n →
      ((montPowAux m negInv acc base exp).toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹ =
        ((acc.toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹) *
          ((base.toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹) ^ exp := by
  induction exp using Nat.strongRecOn with
  | ind exp ih =>
    intro acc base hacc hbase
    rw [montPowAux.eq_1]
    dsimp only
    by_cases hexp : exp = 0
    · simp [hexp]
    · simp only [hexp, ↓reduceIte]
      have hlt : exp / 2 < exp := Nat.div_lt_self (Nat.pos_of_ne_zero hexp) (by omega)
      have hbase' : (montMul m negInv base base).toNat < n := by
        rw [← hn]; exact montMul_toNat_lt hm (hn.symm ▸ hbase)
      have hbase_eq :
          ((montMul m negInv base base).toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹ =
            ((base.toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹) ^ 2 := by
        rw [zmod_montMul_inv h2n (montMul_toZMod_of_eq hn hm hbase hneg), sq]
      generalize montMul m negInv base base = base' at hbase' hbase_eq ⊢
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hacc' : (montMul m negInv acc base).toNat < n := by
          rw [← hn]; exact montMul_toNat_lt hm (hn.symm ▸ hbase)
        have hacc_eq :
            ((montMul m negInv acc base).toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹ =
              ((acc.toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹) *
                ((base.toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹) :=
          zmod_montMul_inv h2n (montMul_toZMod_of_eq hn hm hbase hneg)
        generalize montMul m negInv acc base = acc' at hacc' hacc_eq ⊢
        rw [ih (exp / 2) hlt hacc' hbase', hbase_eq, hacc_eq,
          ← pow_mul, mul_assoc, ← pow_succ']
        have hdecomp : 2 * (exp / 2) + 1 = exp := by omega
        rw [hdecomp]
      · simp only [hodd, ↓reduceIte]
        rw [ih (exp / 2) hlt hacc hbase', hbase_eq, ← pow_mul]
        have hdecomp : 2 * (exp / 2) = exp := by omega
        rw [hdecomp]

private theorem montPow_toZMod_of_eq {m : Limbs4} {negInv : UInt64} {oneMont base : Limbs4}
    {exp p : ℕ} [Fact (Nat.Prime p)] (hp : m.toNat = p) (hm : m.toNat < 2 ^ 255) (h2p : 2 < p)
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1)
    (hone : oneMont.toNat = 2 ^ 256 % p) (hbase : base.toNat < p) :
    ((montPow m negInv oneMont base exp).toNat : ZMod p) * (2 ^ 256 : ZMod p)⁻¹ =
      ((base.toNat : ZMod p) * (2 ^ 256 : ZMod p)⁻¹) ^ exp := by
  unfold montPow
  have hone_lt : oneMont.toNat < p := by
    rw [hone]
    exact Nat.mod_lt _ (by omega)
  rw [montPowAux_toZMod_aux hp hm h2p hneg exp hone_lt hbase, zmod_oneMont_mul_inv h2p hone, one_mul]

/-- Montgomery binary exponentiation computes `((base * R⁻¹) ^ exp)` in `ZMod m.toNat`. -/
theorem montPow_toZMod {m : Limbs4} {negInv : UInt64} {oneMont base : Limbs4} {exp : ℕ}
    [Fact (Nat.Prime m.toNat)] (hm : m.toNat < 2 ^ 255) (h2m : 2 < m.toNat)
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1)
    (hone : oneMont.toNat = 2 ^ 256 % m.toNat) (hbase : base.toNat < m.toNat) :
    ((montPow m negInv oneMont base exp).toNat : ZMod m.toNat) * (2 ^ 256 : ZMod m.toNat)⁻¹ =
      ((base.toNat : ZMod m.toNat) * (2 ^ 256 : ZMod m.toNat)⁻¹) ^ exp :=
  montPow_toZMod_of_eq rfl hm h2m hneg hone hbase

private theorem uint64_and_one_toNat (w : UInt64) : (w &&& 1).toNat = w.toNat % 2 := by
  rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]

private theorem uint64_shr_one_toNat (w : UInt64) : (w >>> 1).toNat = w.toNat / 2 := by
  rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 from rfl,
    Nat.shiftRight_eq_div_pow, pow_one]

private theorem montPowWord_toZMod_aux {m : Limbs4} {negInv : UInt64} {n : ℕ}
    [Fact (Nat.Prime n)] (hn : m.toNat = n) (hm : m.toNat < 2 ^ 255) (h2n : 2 < n)
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1)
    (bits : ℕ) :
    ∀ {acc base : Limbs4} (w : UInt64), acc.toNat < n → base.toNat < n →
      let res := montPowWord m negInv acc base w bits
      ((res.1.toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹ =
        ((acc.toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹) *
          ((base.toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹) ^ (w.toNat % 2 ^ bits)) ∧
      ((res.2.toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹ =
        ((base.toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹) ^ (2 ^ bits)) := by
  induction bits with
  | zero =>
    intro acc base w _ _
    simp [montPowWord, Nat.mod_one]
  | succ bits ih =>
    intro acc base w hacc hbase
    unfold montPowWord
    dsimp only
    have hbase' : (montMulNoInline m negInv base base).toNat < n := by
      rw [← hn]; exact montMul_toNat_lt hm (hn.symm ▸ hbase)
    have hbase_eq :
        ((montMulNoInline m negInv base base).toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹ =
          ((base.toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹) ^ 2 := by
      unfold montMulNoInline
      rw [zmod_montMul_inv h2n (montMul_toZMod_of_eq hn hm hbase hneg), sq]
    generalize montMulNoInline m negInv base base = base' at hbase' hbase_eq ⊢
    have hmod_decomp :
        w.toNat % 2 + 2 * ((w >>> 1).toNat % 2 ^ bits) = w.toNat % 2 ^ (bits + 1) := by
      rw [uint64_shr_one_toNat, pow_succ', Nat.mod_mul]
    by_cases hbit : ((w &&& 1) == 1) = true
    · simp only [hbit, ↓reduceIte]
      have hodd : w.toNat % 2 = 1 := by
        have h := beq_iff_eq.mp hbit
        have h' := congrArg UInt64.toNat h
        rw [uint64_and_one_toNat] at h'
        exact h'
      have hacc' : (montMulNoInline m negInv acc base).toNat < n := by
        rw [← hn]; exact montMul_toNat_lt hm (hn.symm ▸ hbase)
      have hacc_eq :
          ((montMulNoInline m negInv acc base).toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹ =
            ((acc.toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹) *
              ((base.toNat : ZMod n) * (2 ^ 256 : ZMod n)⁻¹) := by
        unfold montMulNoInline
        exact zmod_montMul_inv h2n (montMul_toZMod_of_eq hn hm hbase hneg)
      generalize montMulNoInline m negInv acc base = acc' at hacc' hacc_eq ⊢
      obtain ⟨ih1, ih2⟩ := ih (w >>> 1) hacc' hbase'
      refine ⟨?_, ?_⟩
      · rw [ih1, hacc_eq, hbase_eq, ← pow_mul, mul_assoc, ← pow_succ']
        have hexp : 2 * ((w >>> 1).toNat % 2 ^ bits) + 1 = w.toNat % 2 ^ (bits + 1) := by omega
        rw [hexp]
      · rw [ih2, hbase_eq, ← pow_mul, ← pow_succ']
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      have heven : w.toNat % 2 = 0 := by
        have hne : (w &&& 1) ≠ 1 := fun heq => hbit (beq_iff_eq.mpr heq)
        have hne' : (w &&& 1).toNat ≠ 1 := fun heq => hne (UInt64.toNat_inj.mp heq)
        rw [uint64_and_one_toNat] at hne'
        omega
      obtain ⟨ih1, ih2⟩ := ih (w >>> 1) hacc hbase'
      refine ⟨?_, ?_⟩
      · rw [ih1, hbase_eq, ← pow_mul]
        have hexp : 2 * ((w >>> 1).toNat % 2 ^ bits) = w.toNat % 2 ^ (bits + 1) := by omega
        rw [hexp]
      · rw [ih2, hbase_eq, ← pow_mul, ← pow_succ']

/-- `montPowWord` processes `bits` LSBs of `w` in Montgomery form. -/
theorem montPowWord_toZMod {m : Limbs4} {negInv : UInt64} {acc base : Limbs4} {w : UInt64}
    {bits : ℕ} [Fact (Nat.Prime m.toNat)] (hm : m.toNat < 2 ^ 255) (h2m : 2 < m.toNat)
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1)
    (hacc : acc.toNat < m.toNat) (hbase : base.toNat < m.toNat) :
    let res := montPowWord m negInv acc base w bits
    ((res.1.toNat : ZMod m.toNat) * (2 ^ 256 : ZMod m.toNat)⁻¹ =
      ((acc.toNat : ZMod m.toNat) * (2 ^ 256 : ZMod m.toNat)⁻¹) *
        ((base.toNat : ZMod m.toNat) * (2 ^ 256 : ZMod m.toNat)⁻¹) ^ (w.toNat % 2 ^ bits)) ∧
    ((res.2.toNat : ZMod m.toNat) * (2 ^ 256 : ZMod m.toNat)⁻¹ =
      ((base.toNat : ZMod m.toNat) * (2 ^ 256 : ZMod m.toNat)⁻¹) ^ (2 ^ bits)) :=
  montPowWord_toZMod_aux rfl hm h2m hneg bits w hacc hbase

private theorem montPowLimbs4_toZMod_of_eq {m : Limbs4} {negInv : UInt64}
    {oneMont base exp : Limbs4} {p : ℕ}
    [Fact (Nat.Prime p)] (hp : m.toNat = p) (hm : m.toNat < 2 ^ 255) (h2p : 2 < p)
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1)
    (hone : oneMont.toNat = 2 ^ 256 % p) (hbase : base.toNat < p) :
    ((montPowLimbs4 m negInv oneMont base exp).toNat : ZMod p) * (2 ^ 256 : ZMod p)⁻¹ =
      ((base.toNat : ZMod p) * (2 ^ 256 : ZMod p)⁻¹) ^ exp.toNat := by
  unfold montPowLimbs4
  generalize hk : (64 : ℕ) = k
  dsimp only
  have hone_lt : oneMont.toNat < p := by
    rw [hone]; exact Nat.mod_lt _ (by omega)
  have hlt1 := montPowWord_toNat_lt (negInv := negInv) (w := exp.l0) (bits := k) hm
    (hp.symm ▸ hone_lt) (hp.symm ▸ hbase)
  have hz1 := montPowWord_toZMod_aux hp hm h2p hneg k exp.l0 hone_lt hbase
  rw [hp] at hlt1
  generalize montPowWord m negInv oneMont base exp.l0 k = r1 at hlt1 hz1 ⊢
  have hlt2 := montPowWord_toNat_lt (negInv := negInv) (w := exp.l1) (bits := k) hm
    (hp.symm ▸ hlt1.1) (hp.symm ▸ hlt1.2)
  have hz2 := montPowWord_toZMod_aux hp hm h2p hneg k exp.l1 hlt1.1 hlt1.2
  rw [hp] at hlt2
  generalize montPowWord m negInv r1.1 r1.2 exp.l1 k = r2 at hlt2 hz2 ⊢
  have hlt3 := montPowWord_toNat_lt (negInv := negInv) (w := exp.l2) (bits := k) hm
    (hp.symm ▸ hlt2.1) (hp.symm ▸ hlt2.2)
  have hz3 := montPowWord_toZMod_aux hp hm h2p hneg k exp.l2 hlt2.1 hlt2.2
  rw [hp] at hlt3
  generalize montPowWord m negInv r2.1 r2.2 exp.l2 k = r3 at hlt3 hz3 ⊢
  have hz4 := montPowWord_toZMod_aux hp hm h2p hneg k exp.l3 hlt3.1 hlt3.2
  generalize montPowWord m negInv r3.1 r3.2 exp.l3 k = r4 at hz4 ⊢
  subst hk
  have hl0 : exp.l0.toNat % 2 ^ 64 = exp.l0.toNat := Nat.mod_eq_of_lt exp.l0.toNat_lt_size
  have hl1 : exp.l1.toNat % 2 ^ 64 = exp.l1.toNat := Nat.mod_eq_of_lt exp.l1.toNat_lt_size
  have hl2 : exp.l2.toNat % 2 ^ 64 = exp.l2.toNat := Nat.mod_eq_of_lt exp.l2.toNat_lt_size
  have hl3 : exp.l3.toNat % 2 ^ 64 = exp.l3.toNat := Nat.mod_eq_of_lt exp.l3.toNat_lt_size
  rw [hz4.1, hz3.1, hz3.2, hz2.1, hz2.2, hz1.1, hz1.2,
    zmod_oneMont_mul_inv h2p hone, one_mul, hl0, hl1, hl2, hl3]
  simp only [← pow_mul, ← pow_add]
  congr 1
  unfold toNat
  omega

/-- Fixed-width 4-limb Montgomery exponentiation computes `((base * R⁻¹) ^ exp.toNat)`. -/
theorem montPowLimbs4_toZMod {m : Limbs4} {negInv : UInt64} {oneMont base exp : Limbs4}
    [Fact (Nat.Prime m.toNat)] (hm : m.toNat < 2 ^ 255) (h2m : 2 < m.toNat)
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1)
    (hone : oneMont.toNat = 2 ^ 256 % m.toNat) (hbase : base.toNat < m.toNat) :
    ((montPowLimbs4 m negInv oneMont base exp).toNat : ZMod m.toNat) * (2 ^ 256 : ZMod m.toNat)⁻¹ =
      ((base.toNat : ZMod m.toNat) * (2 ^ 256 : ZMod m.toNat)⁻¹) ^ exp.toNat :=
  montPowLimbs4_toZMod_of_eq rfl hm h2m hneg hone hbase

/-! ### Modulus-transported wrappers (avoids `ZMod m.toNat` on concrete `Limbs4` constants) -/

private theorem addMod_toZMod_of_eq {m a b : Limbs4} {p : ℕ} (hp : m.toNat = p)
    (hm : m.toNat < 2 ^ 255) (ha : a.toNat < p) (hb : b.toNat < p) :
    ((addMod m a b).toNat : ZMod p) = (a.toNat : ZMod p) + (b.toNat : ZMod p) := by
  subst hp
  exact addMod_toZMod hm ha hb

private theorem subMod_toZMod_of_eq {m a b : Limbs4} {p : ℕ} (hp : m.toNat = p)
    (ha : a.toNat < p) (hb : b.toNat < p) :
    ((subMod m a b).toNat : ZMod p) = (a.toNat : ZMod p) - (b.toNat : ZMod p) := by
  subst hp
  exact subMod_toZMod ha hb

private theorem negMod_toZMod_of_eq {m a : Limbs4} {p : ℕ} (hp : m.toNat = p)
    (ha : a.toNat < p) :
    ((negMod m a).toNat : ZMod p) = -(a.toNat : ZMod p) := by
  subst hp
  exact negMod_toZMod ha

private theorem montReduce_toZMod_of_eq {m : Limbs4} {negInv : UInt64} {a : Limbs4} {p : ℕ}
    (hp : m.toNat = p) (ha : a.toNat < p)
    (hneg : (negInv.toNat * m.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1) :
    ((montReduce m negInv a).toNat : ZMod p) * (2 ^ 256 : ZMod p) = (a.toNat : ZMod p) := by
  subst hp
  exact montReduce_toZMod ha hneg

end Limbs4

/-! ## Shared 4-limb CIOS Montgomery proof model (`MontLimbs4Model`) -/

/-- Proof-side abstraction of a 4-limb CIOS Montgomery prime field (`PallasFp`, `VestaFp`) over its
existing runtime `[PrimeField F]` operations, factoring all `toZMod`, `FieldModel`, and Fermat
inversion proofs once over an opaque modulus `PrimeField.modulus F` while keeping the concrete
runtime structs and operations in `Lurk/Field/Pasta.lean` untouched (`D4`, `D40`, `D75`, `D87`). -/
structure MontLimbs4Model (F : Type) [PrimeField F] where
  primeP : Fact (Nat.Prime (PrimeField.modulus F))
  two_lt_p : 2 < PrimeField.modulus F
  mLimbs : Limbs4
  rMod : Limbs4
  r2Mod : Limbs4
  negInv : UInt64
  mLimbs_toNat : mLimbs.toNat = PrimeField.modulus F
  mLimbs_lt : mLimbs.toNat < 2 ^ 255
  rMod_toNat : rMod.toNat = 2 ^ 256 % PrimeField.modulus F
  r2Mod_toNat : r2Mod.toNat = (2 ^ 256 * 2 ^ 256) % PrimeField.modulus F
  r2Mod_lt : r2Mod.toNat < mLimbs.toNat
  negInv_spec : (mLimbs.l0.toNat * negInv.toNat + 1) % 2 ^ 64 = 0
  val : F → Limbs4
  isLt : ∀ x : F, (val x).toNat < PrimeField.modulus F
  ext : ∀ {a b : F}, val a = val b → a = b
  sqr : F → F
  sqrN : F → ℕ → F
  pow : F → ℕ → F
  val_zero : val 0 = Limbs4.zero
  val_one : val 1 = rMod
  val_natCast : ∀ n : ℕ, val (n : F) =
    Limbs4.montMul mLimbs negInv (Limbs4.ofNat (n % PrimeField.modulus F)) r2Mod
  toNat_eq : ∀ x : F, PrimeField.toNat x = (Limbs4.montReduce mLimbs negInv (val x)).toNat
  toNat_lt : ∀ x : F, PrimeField.toNat x < PrimeField.modulus F
  val_add : ∀ a b : F, val (a + b) = Limbs4.addMod mLimbs (val a) (val b)
  val_sub : ∀ a b : F, val (a - b) = Limbs4.subMod mLimbs (val a) (val b)
  val_neg : ∀ a : F, val (-a) = Limbs4.negMod mLimbs (val a)
  val_mul : ∀ a b : F, val (a * b) = Limbs4.montMul mLimbs negInv (val a) (val b)
  val_sqr : ∀ a : F, val (sqr a) = Limbs4.montSqr mLimbs negInv (val a)
  sqrN_zero : ∀ a : F, sqrN a 0 = a
  sqrN_succ : ∀ a k, sqrN a (k + 1) = sqrN (sqr a) k
  val_pow : ∀ a e, val (pow a e) = Limbs4.montPow mLimbs negInv rMod (val a) e

namespace MontLimbs4Model

variable {F : Type} [pf : PrimeField F]

/-- Embed `F` into `ZMod (PrimeField.modulus F)` via its canonical representative `PrimeField.toNat`. -/
def toZMod (_M : MontLimbs4Model F) (x : F) : ZMod (PrimeField.modulus F) :=
  (PrimeField.toNat x : ZMod (PrimeField.modulus F))

private theorem negInv_mod (M : MontLimbs4Model F) :
    (M.negInv.toNat * M.mLimbs.l0.toNat) % 2 ^ 64 = 2 ^ 64 - 1 := by
  have h := M.negInv_spec
  rw [Nat.mul_comm] at h
  omega

private theorem r_ne_zero (M : MontLimbs4Model F) : (2 ^ 256 : ZMod (PrimeField.modulus F)) ≠ 0 := by
  have : Fact (Nat.Prime (PrimeField.modulus F)) := M.primeP
  apply pow_ne_zero
  intro h2
  have hdvd : PrimeField.modulus F ∣ 2 :=
    (ZMod.natCast_eq_zero_iff 2 (PrimeField.modulus F)).mp (by simpa using h2)
  have hle : PrimeField.modulus F ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 2 < PrimeField.modulus F := M.two_lt_p
  omega

theorem toZMod_eq (M : MontLimbs4Model F) (x : F) :
    M.toZMod x = ((M.val x).toNat : ZMod (PrimeField.modulus F)) *
      (2 ^ 256 : ZMod (PrimeField.modulus F))⁻¹ := by
  have : Fact (Nat.Prime (PrimeField.modulus F)) := M.primeP
  unfold toZMod
  rw [M.toNat_eq]
  have hred := Limbs4.montReduce_toZMod_of_eq M.mLimbs_toNat (M.isLt x) M.negInv_mod
  have hR := M.r_ne_zero
  calc
    ((Limbs4.montReduce M.mLimbs M.negInv (M.val x)).toNat : ZMod (PrimeField.modulus F))
        = (((Limbs4.montReduce M.mLimbs M.negInv (M.val x)).toNat : ZMod (PrimeField.modulus F)) *
            (2 ^ 256 : ZMod (PrimeField.modulus F))) *
            (2 ^ 256 : ZMod (PrimeField.modulus F))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hR, mul_one]
    _ = ((M.val x).toNat : ZMod (PrimeField.modulus F)) *
          (2 ^ 256 : ZMod (PrimeField.modulus F))⁻¹ := by rw [hred]

theorem toZMod_injective (M : MontLimbs4Model F) : Function.Injective M.toZMod := by
  have : Fact (Nat.Prime (PrimeField.modulus F)) := M.primeP
  intro a b h
  rw [M.toZMod_eq, M.toZMod_eq] at h
  have hRinv : (2 ^ 256 : ZMod (PrimeField.modulus F))⁻¹ ≠ 0 := inv_ne_zero M.r_ne_zero
  have hcast : ((M.val a).toNat : ZMod (PrimeField.modulus F)) =
      ((M.val b).toNat : ZMod (PrimeField.modulus F)) :=
    mul_right_cancel₀ hRinv h
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (M.isLt a),
    Nat.mod_eq_of_lt (M.isLt b)] at hval
  exact M.ext (Limbs4.toNat_injective hval)

theorem toZMod_zero (M : MontLimbs4Model F) : M.toZMod 0 = 0 := by
  rw [M.toZMod_eq, M.val_zero, Limbs4.toNat_zero, Nat.cast_zero, zero_mul]

theorem toZMod_one (M : MontLimbs4Model F) : M.toZMod 1 = 1 := by
  have : Fact (Nat.Prime (PrimeField.modulus F)) := M.primeP
  rw [M.toZMod_eq, M.val_one, M.rMod_toNat, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ M.r_ne_zero

theorem toZMod_natCast (M : MontLimbs4Model F) (n : ℕ) :
    M.toZMod (n : F) = (n : ZMod (PrimeField.modulus F)) := by
  have : Fact (Nat.Prime (PrimeField.modulus F)) := M.primeP
  rw [M.toZMod_eq, M.val_natCast]
  have hmul := Limbs4.montMul_toZMod_of_eq M.mLimbs_toNat M.mLimbs_lt
    (M.mLimbs_toNat ▸ M.r2Mod_lt) M.negInv_mod (a := Limbs4.ofNat (n % PrimeField.modulus F))
  have hR := M.r_ne_zero
  have hp_pos : 0 < PrimeField.modulus F := by have := M.two_lt_p; omega
  have hp_lt : PrimeField.modulus F < 2 ^ 256 := by
    have h1 := M.mLimbs_toNat
    have h2 := M.mLimbs_lt
    omega
  have hmod_lt : n % PrimeField.modulus F < 2 ^ 256 := lt_trans (Nat.mod_lt n hp_pos) hp_lt
  have ha_nat : (Limbs4.ofNat (n % PrimeField.modulus F)).toNat = n % PrimeField.modulus F :=
    Limbs4.toNat_ofNat_of_lt hmod_lt
  have hr2_cast : (M.r2Mod.toNat : ZMod (PrimeField.modulus F)) =
      (2 ^ 256 : ZMod (PrimeField.modulus F)) * (2 ^ 256 : ZMod (PrimeField.modulus F)) := by
    rw [M.r2Mod_toNat, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    ((Limbs4.montMul M.mLimbs M.negInv (Limbs4.ofNat (n % PrimeField.modulus F)) M.r2Mod).toNat :
      ZMod (PrimeField.modulus F)) * (2 ^ 256 : ZMod (PrimeField.modulus F))⁻¹
        = (((Limbs4.montMul M.mLimbs M.negInv (Limbs4.ofNat (n % PrimeField.modulus F)) M.r2Mod).toNat :
            ZMod (PrimeField.modulus F)) * (2 ^ 256 : ZMod (PrimeField.modulus F))) *
            ((2 ^ 256 : ZMod (PrimeField.modulus F))⁻¹ * (2 ^ 256 : ZMod (PrimeField.modulus F))⁻¹) := by
          rw [mul_assoc, ← mul_assoc (2 ^ 256 : ZMod (PrimeField.modulus F)), mul_inv_cancel₀ hR, one_mul]
    _ = ((Limbs4.ofNat (n % PrimeField.modulus F)).toNat : ZMod (PrimeField.modulus F)) *
          (M.r2Mod.toNat : ZMod (PrimeField.modulus F)) *
          ((2 ^ 256 : ZMod (PrimeField.modulus F))⁻¹ * (2 ^ 256 : ZMod (PrimeField.modulus F))⁻¹) := by
          rw [hmul]
    _ = (n : ZMod (PrimeField.modulus F)) *
          ((2 ^ 256 : ZMod (PrimeField.modulus F)) * (2 ^ 256 : ZMod (PrimeField.modulus F))) *
          ((2 ^ 256 : ZMod (PrimeField.modulus F))⁻¹ * (2 ^ 256 : ZMod (PrimeField.modulus F))⁻¹) := by
          rw [ha_nat, ZMod.natCast_mod, hr2_cast]
    _ = (n : ZMod (PrimeField.modulus F)) *
          (((2 ^ 256 : ZMod (PrimeField.modulus F)) * (2 ^ 256 : ZMod (PrimeField.modulus F))⁻¹) *
            ((2 ^ 256 : ZMod (PrimeField.modulus F)) * (2 ^ 256 : ZMod (PrimeField.modulus F))⁻¹)) := by
          ring
    _ = (n : ZMod (PrimeField.modulus F)) := by rw [mul_inv_cancel₀ hR, one_mul, mul_one]

theorem toZMod_add (M : MontLimbs4Model F) (a b : F) :
    M.toZMod (a + b) = M.toZMod a + M.toZMod b := by
  rw [M.toZMod_eq, M.toZMod_eq, M.toZMod_eq, M.val_add,
    Limbs4.addMod_toZMod_of_eq M.mLimbs_toNat M.mLimbs_lt (M.isLt a) (M.isLt b), add_mul]

theorem toZMod_sub (M : MontLimbs4Model F) (a b : F) :
    M.toZMod (a - b) = M.toZMod a - M.toZMod b := by
  rw [M.toZMod_eq, M.toZMod_eq, M.toZMod_eq, M.val_sub,
    Limbs4.subMod_toZMod_of_eq M.mLimbs_toNat (M.isLt a) (M.isLt b), sub_mul]

theorem toZMod_neg (M : MontLimbs4Model F) (a : F) : M.toZMod (-a) = -M.toZMod a := by
  rw [M.toZMod_eq, M.toZMod_eq, M.val_neg,
    Limbs4.negMod_toZMod_of_eq M.mLimbs_toNat (M.isLt a), neg_mul]

theorem toZMod_mul (M : MontLimbs4Model F) (a b : F) :
    M.toZMod (a * b) = M.toZMod a * M.toZMod b := by
  have : Fact (Nat.Prime (PrimeField.modulus F)) := M.primeP
  rw [M.toZMod_eq, M.toZMod_eq, M.toZMod_eq, M.val_mul]
  have h := Limbs4.montMul_toZMod_of_eq M.mLimbs_toNat M.mLimbs_lt (M.isLt b) M.negInv_mod
    (a := M.val a)
  exact Limbs4.zmod_montMul_inv M.two_lt_p h

theorem toZMod_sqr (M : MontLimbs4Model F) (a : F) : M.toZMod (M.sqr a) = M.toZMod a ^ 2 := by
  have : Fact (Nat.Prime (PrimeField.modulus F)) := M.primeP
  rw [M.toZMod_eq, M.toZMod_eq, sq, M.val_sqr]
  have h := Limbs4.montSqr_toZMod_of_eq M.mLimbs_toNat M.mLimbs_lt (M.isLt a) M.negInv_mod
  exact Limbs4.zmod_montMul_inv M.two_lt_p h

theorem toZMod_sqrN (M : MontLimbs4Model F) (a : F) (n : ℕ) :
    M.toZMod (M.sqrN a n) = M.toZMod a ^ (2 ^ n) := by
  induction n generalizing a with
  | zero => rw [M.sqrN_zero, pow_zero, pow_one]
  | succ k ih => rw [M.sqrN_succ, ih, M.toZMod_sqr, ← pow_mul, ← pow_succ']

theorem toZMod_pow (M : MontLimbs4Model F) (a : F) (e : ℕ) :
    M.toZMod (M.pow a e) = M.toZMod a ^ e := by
  have : Fact (Nat.Prime (PrimeField.modulus F)) := M.primeP
  rw [M.toZMod_eq, M.toZMod_eq, M.val_pow]
  exact Limbs4.montPow_toZMod_of_eq M.mLimbs_toNat M.mLimbs_lt M.two_lt_p
    M.negInv_mod M.rMod_toNat (M.isLt a)

theorem toZMod_inv (M : MontLimbs4Model F) (hinv0 : (0 : F)⁻¹ = 0)
    (hinvPow : ∀ a : F, a ≠ 0 → M.toZMod a⁻¹ = M.toZMod a ^ (PrimeField.modulus F - 2)) (a : F) :
    M.toZMod a⁻¹ = (M.toZMod a)⁻¹ := by
  have : Fact (Nat.Prime (PrimeField.modulus F)) := M.primeP
  let : DecidableEq F := pf.decEq
  by_cases ha : a = 0
  · subst ha
    rw [hinv0, M.toZMod_zero, _root_.inv_zero]
  · rw [hinvPow a ha]
    have ha_ne : M.toZMod a ≠ 0 := fun hz =>
      ha (M.toZMod_injective (by rw [hz, M.toZMod_zero]))
    have hfermat : M.toZMod a ^ (PrimeField.modulus F - 1) = 1 :=
      ZMod.pow_card_sub_one_eq_one ha_ne
    have hp2 : 2 < PrimeField.modulus F := M.two_lt_p
    have hexp : PrimeField.modulus F - 1 = (PrimeField.modulus F - 2) + 1 := by omega
    rw [hexp, pow_succ] at hfermat
    exact mul_right_cancel₀ ha_ne (by rw [hfermat, inv_mul_cancel₀ ha_ne])

theorem cast_toNat (M : MontLimbs4Model F) (x : F) : ((PrimeField.toNat x : ℕ) : F) = x := by
  apply M.toZMod_injective
  rw [M.toZMod_natCast]
  rfl

theorem toNat_natCast (M : MontLimbs4Model F) (n : ℕ) :
    PrimeField.toNat (n : F) = n % PrimeField.modulus F := by
  have : Fact (Nat.Prime (PrimeField.modulus F)) := M.primeP
  have h := congrArg ZMod.val (M.toZMod_natCast n)
  unfold toZMod at h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (M.toNat_lt _)] at h
  exact h

theorem mul_inv_cancel_aux (M : MontLimbs4Model F) (hinv : ∀ a : F, M.toZMod a⁻¹ = (M.toZMod a)⁻¹)
    (a : F) (ha : a ≠ 0) :
    a * a⁻¹ = 1 := by
  have : Fact (Nat.Prime (PrimeField.modulus F)) := M.primeP
  exact M.toZMod_injective (by
    rw [M.toZMod_mul, hinv, M.toZMod_one]
    exact mul_inv_cancel₀ fun hz => ha (M.toZMod_injective (by rw [hz, M.toZMod_zero])))

/-- Build a `FieldModel F` instance using `pf`'s exact concrete runtime operations so that the
induced `PrimeField F` is definitionally equal (`rfl`) to `pf`. -/
@[instance_reducible] def toFieldModel (M : MontLimbs4Model F) (hinv0 : (0 : F)⁻¹ = 0)
    (hinv : ∀ a : F, M.toZMod a⁻¹ = (M.toZMod a)⁻¹) : FieldModel F where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  natCast := Nat.cast
  toNat := PrimeField.toNat
  modulus := PrimeField.modulus F
  decEq := pf.decEq
  add_assoc a b c := M.toZMod_injective (by simp [M.toZMod_add, add_assoc])
  zero_add a := M.toZMod_injective (by simp [M.toZMod_add, M.toZMod_zero])
  add_zero a := M.toZMod_injective (by simp [M.toZMod_add, M.toZMod_zero])
  add_comm a b := M.toZMod_injective (by simp [M.toZMod_add, add_comm])
  neg_add_cancel a := M.toZMod_injective (by simp [M.toZMod_add, M.toZMod_neg, M.toZMod_zero])
  sub_eq_add_neg a b := M.toZMod_injective (by simp [M.toZMod_sub, M.toZMod_add, M.toZMod_neg, sub_eq_add_neg])
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := M.toZMod_injective (by simp [M.toZMod_mul, mul_assoc])
  one_mul a := M.toZMod_injective (by simp [M.toZMod_mul, M.toZMod_one])
  mul_one a := M.toZMod_injective (by simp [M.toZMod_mul, M.toZMod_one])
  mul_comm a b := M.toZMod_injective (by simp [M.toZMod_mul, mul_comm])
  left_distrib a b c := M.toZMod_injective (by simp [M.toZMod_mul, M.toZMod_add, left_distrib])
  right_distrib a b c := M.toZMod_injective (by simp [M.toZMod_mul, M.toZMod_add, right_distrib])
  zero_mul a := M.toZMod_injective (by simp [M.toZMod_mul, M.toZMod_zero])
  mul_zero a := M.toZMod_injective (by simp [M.toZMod_mul, M.toZMod_zero])
  natCast_zero := M.toZMod_injective (by simp [M.toZMod_natCast, M.toZMod_zero])
  natCast_succ n := M.toZMod_injective (by simp [M.toZMod_add, M.toZMod_natCast, M.toZMod_one])
  exists_pair_ne := ⟨0, 1, fun h => by
    have : Fact (Nat.Prime (PrimeField.modulus F)) := M.primeP
    have h' := congrArg M.toZMod h
    simp [M.toZMod_zero, M.toZMod_one] at h'⟩
  mul_inv_cancel := M.mul_inv_cancel_aux hinv
  inv_zero := hinv0
  nnqsmul := _
  qsmul := _
  toNat_lt := M.toNat_lt
  cast_toNat := M.cast_toNat
  toNat_natCast := M.toNat_natCast

end MontLimbs4Model

/-! ## `FieldModel PallasFp` (modulus `Pasta.p`) -/

namespace PallasFp

theorem ext {a b : PallasFp} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

/-- `MontLimbs4Model` instance for `PallasFp` (modulus `Pasta.p`). -/
def montModel : MontLimbs4Model PallasFp where
  primeP := Pasta.p_prime_fact
  two_lt_p := Pasta.two_lt_p_fact.out
  mLimbs := Pasta.pLimbs
  rMod := Pasta.pRMod
  r2Mod := Pasta.pR2Mod
  negInv := Pasta.pNegInv
  mLimbs_toNat := Pasta.pLimbs_toNat
  mLimbs_lt := Pasta.pLimbs_lt
  rMod_toNat := Pasta.pRMod_toNat
  r2Mod_toNat := Pasta.pR2Mod_toNat
  r2Mod_lt := Pasta.pR2Mod_lt
  negInv_spec := Pasta.pNegInv_spec
  val := PallasFp.val
  isLt := PallasFp.isLt
  ext := PallasFp.ext
  sqr := PallasFp.sqr
  sqrN := PallasFp.sqrN
  pow := PallasFp.pow
  val_zero := rfl
  val_one := rfl
  val_natCast _ := by change (PallasFp.ofNat _).val = _; unfold PallasFp.ofNat; dsimp only; congr 2
  toNat_eq _ := rfl
  toNat_lt := PallasFp.toNat_lt
  val_add _ _ := rfl
  val_sub _ _ := rfl
  val_neg _ := rfl
  val_mul _ _ := by change (PallasFp.mul _ _).val = _; unfold PallasFp.mul; dsimp only
  val_sqr _ := by unfold PallasFp.sqr; dsimp only
  sqrN_zero _ := rfl
  sqrN_succ _ _ := rfl
  val_pow _ _ := by unfold PallasFp.pow; dsimp only

/-- Embed `PallasFp` into `ZMod Pasta.p` via its canonical representative `toNat`. -/
def toZMod (x : PallasFp) : ZMod Pasta.p := (x.toNat : ZMod Pasta.p)

theorem toZMod_eq (x : PallasFp) :
    x.toZMod = (x.val.toNat : ZMod Pasta.p) * (2 ^ 256 : ZMod Pasta.p)⁻¹ :=
  montModel.toZMod_eq x

theorem toZMod_injective : Function.Injective PallasFp.toZMod :=
  montModel.toZMod_injective

theorem toZMod_zero : ((0 : PallasFp)).toZMod = 0 :=
  montModel.toZMod_zero

theorem toZMod_one : ((1 : PallasFp)).toZMod = 1 :=
  montModel.toZMod_one

theorem toZMod_ofNat (n : ℕ) : (PallasFp.ofNat n).toZMod = (n : ZMod Pasta.p) :=
  montModel.toZMod_natCast n

theorem toZMod_add (a b : PallasFp) : (a + b).toZMod = a.toZMod + b.toZMod :=
  montModel.toZMod_add a b

theorem toZMod_sub (a b : PallasFp) : (a - b).toZMod = a.toZMod - b.toZMod :=
  montModel.toZMod_sub a b

theorem toZMod_neg (a : PallasFp) : (PallasFp.neg a).toZMod = -a.toZMod :=
  montModel.toZMod_neg a

theorem toZMod_mul (a b : PallasFp) : (a * b).toZMod = a.toZMod * b.toZMod :=
  montModel.toZMod_mul a b

theorem toZMod_sqr (a : PallasFp) : (PallasFp.sqr a).toZMod = a.toZMod ^ 2 :=
  montModel.toZMod_sqr a

theorem toZMod_sqrN (a : PallasFp) (n : ℕ) : (PallasFp.sqrN a n).toZMod = a.toZMod ^ (2 ^ n) :=
  montModel.toZMod_sqrN a n

theorem toZMod_pow (a : PallasFp) (e : ℕ) : (PallasFp.pow a e).toZMod = a.toZMod ^ e :=
  montModel.toZMod_pow a e

theorem toZMod_inv (a : PallasFp) : (PallasFp.inv a).toZMod = a.toZMod⁻¹ :=
  montModel.toZMod_inv PallasFp.inv_zero (fun x hx => by
    change (PallasFp.inv x).toZMod = x.toZMod ^ (Pasta.p - 2)
    have hxf : (x == PallasFp.zero) = false := beq_false_of_ne hx
    rw [PallasFp.inv_of_ne_zero hxf]
    have hmul : ∀ u v : PallasFp, (PallasFp.mulChain u v).toZMod = u.toZMod * v.toZMod := toZMod_mul
    simp only [hmul, toZMod_sqrN]
    have h1 : ∀ (z : ZMod Pasta.p) (k : ℕ), z ^ k * z = z ^ (k + 1) := fun z k => (pow_succ z k).symm
    simp only [← pow_mul, ← pow_add, h1]
    rfl) a

theorem cast_toNat (x : PallasFp) : PallasFp.ofNat x.toNat = x :=
  montModel.cast_toNat x

theorem toNat_natCast (n : ℕ) : (PallasFp.ofNat n).toNat = n % Pasta.p :=
  montModel.toNat_natCast n

theorem mul_inv_cancel_aux (a : PallasFp) (ha : a ≠ PallasFp.zero) :
    PallasFp.mul a (PallasFp.inv a) = PallasFp.one :=
  montModel.mul_inv_cancel_aux toZMod_inv a ha

theorem inv_zero_aux : PallasFp.inv PallasFp.zero = PallasFp.zero :=
  PallasFp.inv_zero

/-- `FieldModel` instance for `PallasFp` using the exact runtime 4-limb Montgomery operations.
The data fields are listed directly at the constructor head so `whnf` reduces every projection
in one step without unfolding `montModel`; all ring/field axiom proofs are delegated to
`MontLimbs4Model.toFieldModel`. -/
instance instFieldModel : FieldModel PallasFp where
  zero := PallasFp.zero
  one := PallasFp.one
  add := PallasFp.add
  sub := PallasFp.sub
  neg := PallasFp.neg
  mul := PallasFp.mul
  inv := PallasFp.inv
  natCast := PallasFp.ofNat
  toNat := PallasFp.toNat
  modulus := Pasta.p
  decEq := inferInstance
  nsmul := nsmulRec
  zsmul := zsmulRec
  nnqsmul := _
  qsmul := _
  add_assoc := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).add_assoc
  zero_add := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).zero_add
  add_zero := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).add_zero
  add_comm := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).add_comm
  neg_add_cancel := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).neg_add_cancel
  sub_eq_add_neg := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).sub_eq_add_neg
  mul_assoc := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).mul_assoc
  one_mul := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).one_mul
  mul_one := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).mul_one
  mul_comm := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).mul_comm
  left_distrib := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).left_distrib
  right_distrib := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).right_distrib
  zero_mul := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).zero_mul
  mul_zero := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).mul_zero
  natCast_zero := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).natCast_zero
  natCast_succ := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).natCast_succ
  exists_pair_ne := (montModel.toFieldModel PallasFp.inv_zero toZMod_inv).exists_pair_ne
  mul_inv_cancel := mul_inv_cancel_aux
  inv_zero := inv_zero_aux
  toNat_lt := PallasFp.toNat_lt
  cast_toNat := PallasFp.cast_toNat
  toNat_natCast := PallasFp.toNat_natCast

/-- The `PrimeField PallasFp` instance induced by `FieldModel PallasFp` is definitionally equal
(`rfl`) to the runtime `PrimeField PallasFp` instance in `Lurk/Field/Pasta.lean`. -/
theorem primeField_from_fieldModel_eq_runtime :
    Fp.fieldModelToPrimeField PallasFp = (inferInstance : PrimeField PallasFp) := rfl

end PallasFp

/-! ## `FieldModel VestaFp` (modulus `Pasta.q`) -/

namespace VestaFp

theorem ext {a b : VestaFp} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

/-- `MontLimbs4Model` instance for `VestaFp` (modulus `Pasta.q`). -/
def montModel : MontLimbs4Model VestaFp where
  primeP := Pasta.q_prime_fact
  two_lt_p := Pasta.two_lt_q_fact.out
  mLimbs := Pasta.qLimbs
  rMod := Pasta.qRMod
  r2Mod := Pasta.qR2Mod
  negInv := Pasta.qNegInv
  mLimbs_toNat := Pasta.qLimbs_toNat
  mLimbs_lt := Pasta.qLimbs_lt
  rMod_toNat := Pasta.qRMod_toNat
  r2Mod_toNat := Pasta.qR2Mod_toNat
  r2Mod_lt := Pasta.qR2Mod_lt
  negInv_spec := Pasta.qNegInv_spec
  val := VestaFp.val
  isLt := VestaFp.isLt
  ext := VestaFp.ext
  sqr := VestaFp.sqr
  sqrN := VestaFp.sqrN
  pow := VestaFp.pow
  val_zero := rfl
  val_one := rfl
  val_natCast _ := by change (VestaFp.ofNat _).val = _; unfold VestaFp.ofNat; dsimp only; congr 2
  toNat_eq _ := rfl
  toNat_lt := VestaFp.toNat_lt
  val_add _ _ := rfl
  val_sub _ _ := rfl
  val_neg _ := rfl
  val_mul _ _ := by change (VestaFp.mul _ _).val = _; unfold VestaFp.mul; dsimp only
  val_sqr _ := by unfold VestaFp.sqr; dsimp only
  sqrN_zero _ := rfl
  sqrN_succ _ _ := rfl
  val_pow _ _ := by unfold VestaFp.pow; dsimp only

/-- Embed `VestaFp` into `ZMod Pasta.q` via its canonical representative `toNat`. -/
def toZMod (x : VestaFp) : ZMod Pasta.q := (x.toNat : ZMod Pasta.q)

theorem toZMod_eq (x : VestaFp) :
    x.toZMod = (x.val.toNat : ZMod Pasta.q) * (2 ^ 256 : ZMod Pasta.q)⁻¹ :=
  montModel.toZMod_eq x

theorem toZMod_injective : Function.Injective VestaFp.toZMod :=
  montModel.toZMod_injective

theorem toZMod_zero : ((0 : VestaFp)).toZMod = 0 :=
  montModel.toZMod_zero

theorem toZMod_one : ((1 : VestaFp)).toZMod = 1 :=
  montModel.toZMod_one

theorem toZMod_ofNat (n : ℕ) : (VestaFp.ofNat n).toZMod = (n : ZMod Pasta.q) :=
  montModel.toZMod_natCast n

theorem toZMod_add (a b : VestaFp) : (a + b).toZMod = a.toZMod + b.toZMod :=
  montModel.toZMod_add a b

theorem toZMod_sub (a b : VestaFp) : (a - b).toZMod = a.toZMod - b.toZMod :=
  montModel.toZMod_sub a b

theorem toZMod_neg (a : VestaFp) : (VestaFp.neg a).toZMod = -a.toZMod :=
  montModel.toZMod_neg a

theorem toZMod_mul (a b : VestaFp) : (a * b).toZMod = a.toZMod * b.toZMod :=
  montModel.toZMod_mul a b

theorem toZMod_sqr (a : VestaFp) : (VestaFp.sqr a).toZMod = a.toZMod ^ 2 :=
  montModel.toZMod_sqr a

theorem toZMod_sqrN (a : VestaFp) (n : ℕ) : (VestaFp.sqrN a n).toZMod = a.toZMod ^ (2 ^ n) :=
  montModel.toZMod_sqrN a n

theorem toZMod_pow (a : VestaFp) (e : ℕ) : (VestaFp.pow a e).toZMod = a.toZMod ^ e :=
  montModel.toZMod_pow a e

theorem toZMod_inv (a : VestaFp) : (VestaFp.inv a).toZMod = a.toZMod⁻¹ :=
  montModel.toZMod_inv VestaFp.inv_zero (fun x hx => by
    change (VestaFp.inv x).toZMod = x.toZMod ^ (Pasta.q - 2)
    have hxf : (x == VestaFp.zero) = false := beq_false_of_ne hx
    rw [VestaFp.inv_of_ne_zero hxf]
    have hmul : ∀ u v : VestaFp, (VestaFp.mulChain u v).toZMod = u.toZMod * v.toZMod := toZMod_mul
    simp only [hmul, toZMod_sqrN]
    have h1 : ∀ (z : ZMod Pasta.q) (k : ℕ), z ^ k * z = z ^ (k + 1) := fun z k => (pow_succ z k).symm
    simp only [← pow_mul, ← pow_add, h1]
    rfl) a

theorem cast_toNat (x : VestaFp) : VestaFp.ofNat x.toNat = x :=
  montModel.cast_toNat x

theorem toNat_natCast (n : ℕ) : (VestaFp.ofNat n).toNat = n % Pasta.q :=
  montModel.toNat_natCast n

theorem mul_inv_cancel_aux (a : VestaFp) (ha : a ≠ VestaFp.zero) :
    VestaFp.mul a (VestaFp.inv a) = VestaFp.one :=
  montModel.mul_inv_cancel_aux toZMod_inv a ha

theorem inv_zero_aux : VestaFp.inv VestaFp.zero = VestaFp.zero :=
  VestaFp.inv_zero

/-- `FieldModel` instance for `VestaFp` using the exact runtime 4-limb Montgomery operations.
The data fields are listed directly at the constructor head so `whnf` reduces every projection
in one step without unfolding `montModel`; all ring/field axiom proofs are delegated to
`MontLimbs4Model.toFieldModel`. -/
instance instFieldModel : FieldModel VestaFp where
  zero := VestaFp.zero
  one := VestaFp.one
  add := VestaFp.add
  sub := VestaFp.sub
  neg := VestaFp.neg
  mul := VestaFp.mul
  inv := VestaFp.inv
  natCast := VestaFp.ofNat
  toNat := VestaFp.toNat
  modulus := Pasta.q
  decEq := inferInstance
  nsmul := nsmulRec
  zsmul := zsmulRec
  nnqsmul := _
  qsmul := _
  add_assoc := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).add_assoc
  zero_add := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).zero_add
  add_zero := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).add_zero
  add_comm := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).add_comm
  neg_add_cancel := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).neg_add_cancel
  sub_eq_add_neg := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).sub_eq_add_neg
  mul_assoc := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).mul_assoc
  one_mul := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).one_mul
  mul_one := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).mul_one
  mul_comm := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).mul_comm
  left_distrib := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).left_distrib
  right_distrib := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).right_distrib
  zero_mul := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).zero_mul
  mul_zero := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).mul_zero
  natCast_zero := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).natCast_zero
  natCast_succ := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).natCast_succ
  exists_pair_ne := (montModel.toFieldModel VestaFp.inv_zero toZMod_inv).exists_pair_ne
  mul_inv_cancel := mul_inv_cancel_aux
  inv_zero := inv_zero_aux
  toNat_lt := VestaFp.toNat_lt
  cast_toNat := VestaFp.cast_toNat
  toNat_natCast := VestaFp.toNat_natCast

/-- The `PrimeField VestaFp` instance induced by `FieldModel VestaFp` is definitionally equal
(`rfl`) to the runtime `PrimeField VestaFp` instance in `Lurk/Field/Pasta.lean`. -/
theorem primeField_from_fieldModel_eq_runtime :
    Fp.fieldModelToPrimeField VestaFp = (inferInstance : PrimeField VestaFp) := rfl

end VestaFp

/-! ## Concrete Neptune Poseidon validity & bijectivity on `PallasFp` and `VestaFp` -/

/-- Neptune width-3 Poseidon parameters (`R_F = 8, R_P = 55, α = 5`) are valid over `PallasFp`. -/
theorem neptunePallasFpT3_valid :
    (PoseidonParams.mkNeptuneParams (F := PallasFp) 3 4 55).Valid :=
  PoseidonParams.mkNeptuneParams_valid_t3 4 55 255 (by decide) (by decide) (by decide)

/-- Neptune width-3 Poseidon permutation is a bijection on `Vector PallasFp 3`. -/
theorem neptunePallasFpT3_bijective :
    Function.Bijective (poseidonPerm (PoseidonParams.mkNeptuneParams (F := PallasFp) 3 4 55)) :=
  poseidonPerm_bijective neptunePallasFpT3_valid

/-- Neptune width-5 Poseidon parameters (`R_F = 8, R_P = 56, α = 5`) are valid over `PallasFp`. -/
theorem neptunePallasFpT5_valid :
    (PoseidonParams.mkNeptuneParams (F := PallasFp) 5 4 56).Valid :=
  PoseidonParams.mkNeptuneParams_valid_t5 4 56 255 (by decide) (by decide) (by decide)

/-- Neptune width-5 Poseidon permutation is a bijection on `Vector PallasFp 5`. -/
theorem neptunePallasFpT5_bijective :
    Function.Bijective (poseidonPerm (PoseidonParams.mkNeptuneParams (F := PallasFp) 5 4 56)) :=
  poseidonPerm_bijective neptunePallasFpT5_valid

/-- Neptune width-3 Poseidon parameters (`R_F = 8, R_P = 55, α = 5`) are valid over `VestaFp`. -/
theorem neptuneVestaFpT3_valid :
    (PoseidonParams.mkNeptuneParams (F := VestaFp) 3 4 55).Valid :=
  PoseidonParams.mkNeptuneParams_valid_t3 4 55 255 (by decide) (by decide) (by decide)

/-- Neptune width-3 Poseidon permutation is a bijection on `Vector VestaFp 3`. -/
theorem neptuneVestaFpT3_bijective :
    Function.Bijective (poseidonPerm (PoseidonParams.mkNeptuneParams (F := VestaFp) 3 4 55)) :=
  poseidonPerm_bijective neptuneVestaFpT3_valid

/-- Neptune width-5 Poseidon parameters (`R_F = 8, R_P = 56, α = 5`) are valid over `VestaFp`. -/
theorem neptuneVestaFpT5_valid :
    (PoseidonParams.mkNeptuneParams (F := VestaFp) 5 4 56).Valid :=
  PoseidonParams.mkNeptuneParams_valid_t5 4 56 255 (by decide) (by decide) (by decide)

/-- Neptune width-5 Poseidon permutation is a bijection on `Vector VestaFp 5`. -/
theorem neptuneVestaFpT5_bijective :
    Function.Bijective (poseidonPerm (PoseidonParams.mkNeptuneParams (F := VestaFp) 5 4 56)) :=
  poseidonPerm_bijective neptuneVestaFpT5_valid

end Lurk
