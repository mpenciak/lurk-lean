module

public import Mathlib.Tactic.ReduceModChar
public import LurkProofs.PastaField

/-!
# Formal verification of `sqrt`, `sqrtCanonical`, `isSquare`, and Tonelli-Shanks on Pasta fields

Proves full soundness, completeness, and uniqueness of the square-root family in
`Lurk/Field/Pasta.lean` (`powTMinus1Div2`, `rootTable`, `mulRootPow`, `tonelliDlog`, `sqrt`,
`sqrtCanonical`, `isSquare`) for both `PallasFp` (modulus `Pasta.p`) and `VestaFp` (modulus
`Pasta.q`), closing the `sqrt` verification gap in AUD-31.

For each Pasta field `F ∈ {PallasFp, VestaFp}` with prime modulus `m`:
1. **Addition chain**: `powTMinus1Div2 a = a ^ (((m - 1) / 2^32 - 1) / 2)`.
2. **Root of unity & table**: `rootOfUnity.toZMod ^ (2^31) = -1` (hence primitive `2^32`-th root),
   `rootTable.size = 32`, and `(rootTable.getD i 1).toZMod = rootOfUnity.toZMod ^ (2^i)`.
3. **Tonelli-Shanks discrete log**: `mulRootPow` multiplies by `(ω ^ (2^startIdx)) ^ (e % 2^nBits)`,
   and `tonelliDlog b k` finds `e < 2^k` with `b * (ω ^ (2^(32 - k))) ^ e = 1` whenever
   `b ^ (2^k) = 1` and `k ≤ 32`.
4. **Soundness, completeness, Euler's criterion, and canonical uniqueness**:
   - `sqrt_sound`: `sqrt a = some r → r * r = a` (and `sqrt 0 = some 0`).
   - `sqrt_isSome_iff` / `isSquare_iff`: `(sqrt a).isSome = true ↔ ∃ y, y * y = a` and
     `isSquare a = true ↔ ∃ y, y * y = a`.
   - `exists_sq_iff_euler`: `(∃ y, y * y = a) ↔ a = 0 ∨ a ^ ((m - 1) / 2) = 1`.
   - `sqrtCanonical_eq_some_iff`: `sqrtCanonical a = some r ↔ r * r = a ∧ r.toNat % 2 = 0` (D46).
-/

public section

namespace Lurk

/-! ## Generic loop, arithmetic, bit-twiddling, and `ZMod` helpers -/

private def iterStep {α : Type} (f : α → ForInStep α) : ℕ → α → α
  | 0, s => s
  | n + 1, s =>
    match f s with
    | .done s' => s'
    | .yield s' => iterStep f n s'

private theorem forIn_list_const {α β : Type} (l : List β) (init : α) (f : α → ForInStep α) :
    (forIn l init (fun _ s => (pure (f s) : Id (ForInStep α)))).run = iterStep f l.length init := by
  induction l generalizing init with
  | nil => rfl
  | cons _ xs ih =>
    simp only [List.forIn_cons, List.length_cons, iterStep]
    cases hf : f init with
    | done s' => rfl
    | yield s' => exact ih s'

private theorem forIn_range_const {α : Type} (n : ℕ) (init : α) (f : α → ForInStep α) :
    (forIn [:n] init (fun _ s => (pure (f s) : Id (ForInStep α)))).run = iterStep f n init := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one]
  rw [forIn_list_const, List.length_range']

private theorem limbs4_toNat_mod_two (l : Limbs4) : l.toNat % 2 = l.l0.toNat % 2 := by
  unfold Limbs4.toNat
  omega

private theorem uint64_and_one_toNat (w : UInt64) : (w &&& 1).toNat = w.toNat % 2 := by
  rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]

private theorem uint64_and_one_eq_zero_iff (w : UInt64) :
    ((w &&& 1) == 0) = true ↔ w.toNat % 2 = 0 := by
  rw [beq_iff_eq, ← UInt64.toNat_inj, uint64_and_one_toNat]
  rfl

private theorem uint64_and_one_ne_zero_iff (w : UInt64) :
    ((w &&& 1) != 0) = true ↔ w.toNat % 2 = 1 := by
  simp only [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, uint64_and_one_toNat]
  change w.toNat % 2 ≠ 0 ↔ w.toNat % 2 = 1
  omega

private theorem uint32_and_one_toNat (w : UInt32) : (w &&& 1).toNat = w.toNat % 2 := by
  rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]

private theorem uint32_shr_one_toNat (w : UInt32) : (w >>> 1).toNat = w.toNat / 2 := by
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat % 32 = 1 from rfl,
    Nat.shiftRight_eq_div_pow, pow_one]

private theorem uint32_or_shl_toNat {eLo eHi : UInt32} {m r : ℕ}
    (hmr : m + r ≤ 32) (hLo : eLo.toNat < 2 ^ m) (hHi : eHi.toNat < 2 ^ r) :
    (eLo ||| (eHi <<< m.toUInt32)).toNat = eLo.toNat + eHi.toNat * 2 ^ m := by
  have hm32 : m ≤ 32 := by omega
  by_cases hm_eq : m = 32
  · subst hm_eq
    have hr0 : r = 0 := by omega
    subst hr0
    have hHi0 : eHi = 0 := UInt32.toNat_inj.mp (by change eHi.toNat = 0; omega)
    subst hHi0
    simp
  · have hm_lt : m < 32 := by omega
    have hshl_toNat : (eHi <<< m.toUInt32).toNat = eHi.toNat * 2 ^ m := by
      rw [UInt32.toNat_shiftLeft]
      have hm_mod : m.toUInt32.toNat % 32 = m := by
        simp [Nat.toUInt32]; omega
      rw [hm_mod, Nat.shiftLeft_eq]
      have hprod_lt : eHi.toNat * 2 ^ m < 2 ^ 32 := by
        calc
          eHi.toNat * 2 ^ m < 2 ^ r * 2 ^ m :=
            Nat.mul_lt_mul_of_pos_right hHi (Nat.two_pow_pos m)
          _ = 2 ^ (r + m) := (Nat.pow_add 2 r m).symm
          _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.mod_eq_of_lt hprod_lt
    rw [UInt32.toNat_or, hshl_toNat]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    have hadd : (eLo.toNat + eHi.toNat * 2 ^ m).testBit i =
        (eLo.toNat.testBit i || (eHi.toNat * 2 ^ m).testBit i) := by
      by_cases hi : i < m
      · have hhi_bit : (eHi.toNat * 2 ^ m).testBit i = false := by
          rw [mul_comm, Nat.testBit_two_pow_mul]
          simp [Nat.not_le.mpr hi]
        rw [hhi_bit, Bool.or_false]
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hdiv : (eLo.toNat + eHi.toNat * 2 ^ m) / 2 ^ i =
            eLo.toNat / 2 ^ i + eHi.toNat * 2 ^ (m - i) := by
          have hpow : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
          rw [hpow, ← Nat.mul_assoc, Nat.mul_comm eHi.toNat (2 ^ i), Nat.mul_assoc,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
        rw [hdiv]
        have hge1 : 1 ≤ m - i := by omega
        have heven : 2 ∣ 2 ^ (m - i) := dvd_pow_self 2 (by omega)
        obtain ⟨k, hk⟩ := heven
        rw [hk, ← Nat.mul_assoc, Nat.mul_comm eHi.toNat 2, Nat.mul_assoc]
        simp
      · have hle : m ≤ i := Nat.le_of_not_lt hi
        have hlo_bit : eLo.toNat.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          exact lt_of_lt_of_le hLo (Nat.pow_le_pow_right (by omega) hle)
        rw [hlo_bit, Bool.false_or]
        rw [mul_comm eHi.toNat (2 ^ m), Nat.testBit_two_pow_mul, decide_eq_true hle, Bool.true_and]
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ i = 2 ^ m * 2 ^ (i - m) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le hle]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
          Nat.div_eq_of_lt hLo, Nat.zero_add]
    exact hadd.symm

private theorem zmod_sq_eq_one_iff {p : ℕ} [Fact (Nat.Prime p)] {x : ZMod p} :
    x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    have hmul : (x - 1) * (x + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl) <;> ring

private theorem zmod_sq_eq_sq_iff {p : ℕ} [Fact (Nat.Prime p)] {x y : ZMod p} :
    x * x = y * y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have hmul : (x - y) * (x + y) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl) <;> ring

/-! ## `PallasFp` square root verification -/

namespace PallasFp

theorem sqr_eq_mul_self (a : PallasFp) : PallasFp.sqr a = a * a :=
  toZMod_injective (by rw [toZMod_sqr, toZMod_mul, sq])

theorem toZMod_pow_nat (a : PallasFp) (n : ℕ) : (a ^ n).toZMod = a.toZMod ^ n := by
  induction n with
  | zero => exact toZMod_one
  | succ k ih => rw [pow_succ, pow_succ, toZMod_mul, ih]

theorem isEven_iff (x : PallasFp) : x.isEven = true ↔ x.toNat % 2 = 0 := by
  unfold isEven
  rw [uint64_and_one_eq_zero_iff, ← limbs4_toNat_mod_two]
  rfl

theorem isOdd_iff (x : PallasFp) : x.isOdd = true ↔ x.toNat % 2 = 1 := by
  unfold isOdd
  rw [uint64_and_one_ne_zero_iff, ← limbs4_toNat_mod_two]
  rfl

theorem isOdd_eq_not_isEven (x : PallasFp) : x.isOdd = !x.isEven := by
  cases he : x.isEven
  · simp only [Bool.not_false]
    have hne : x.toNat % 2 ≠ 0 := fun h => by
      have := (isEven_iff x).mpr h
      rw [he] at this; cases this
    exact (isOdd_iff x).mpr (by omega)
  · simp only [Bool.not_true]
    have h0 := (isEven_iff x).mp he
    cases ho : x.isOdd
    · rfl
    · have h1 := (isOdd_iff x).mp ho
      omega

theorem toNat_neg_of_ne_zero {x : PallasFp} (hx : x ≠ 0) :
    (PallasFp.neg x).toNat = Pasta.p - x.toNat := by
  have hx_pos : 0 < x.toNat := by
    by_contra h0
    have hz : x.toNat = 0 := by omega
    apply hx
    apply toZMod_injective
    rw [toZMod_zero]
    unfold toZMod
    rw [hz, Nat.cast_zero]
  have hx_lt : x.toNat < Pasta.p := x.toNat_lt
  have hcast : (PallasFp.neg x).toZMod = ((Pasta.p - x.toNat : ℕ) : ZMod Pasta.p) := by
    rw [toZMod_neg, Nat.cast_sub (Nat.le_of_lt hx_lt), ZMod.natCast_self, zero_sub]
    rfl
  have hval := congrArg ZMod.val hcast
  unfold toZMod at hval
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (PallasFp.toNat_lt _),
    Nat.mod_eq_of_lt (by omega : Pasta.p - x.toNat < Pasta.p)] at hval
  exact hval

theorem toNat_neg_mod_two_of_ne_zero {x : PallasFp} (hx : x ≠ 0) :
    (PallasFp.neg x).toNat % 2 = 1 - x.toNat % 2 := by
  rw [toNat_neg_of_ne_zero hx]
  have hp_odd : Pasta.p % 2 = 1 := by decide
  have hx_lt : x.toNat < Pasta.p := x.toNat_lt
  omega

theorem isEven_neg_of_isEven_false {x : PallasFp} (hx : x.isEven = false) :
    (PallasFp.neg x).isEven = true := by
  have hodd : x.toNat % 2 = 1 := by
    have hne : x.toNat % 2 ≠ 0 := fun h0 => by
      have := (isEven_iff x).mpr h0
      rw [hx] at this; cases this
    omega
  have hx_ne : x ≠ 0 := by
    intro h0
    subst h0
    have : (0 : PallasFp).toNat = 0 := by
      have h := congrArg ZMod.val toZMod_zero
      unfold toZMod at h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (PallasFp.toNat_lt _), ZMod.val_zero] at h
      exact h
    omega
  rw [isEven_iff, toNat_neg_mod_two_of_ne_zero hx_ne, hodd]

theorem toZMod_rootOfUnity :
    PallasFp.rootOfUnity.toZMod =
      (19814229590243028906643993866117402072516588566294623396325693409366934201135 : ZMod Pasta.p) := by
  rw [toZMod_eq]
  change (Pasta.pRootOfUnityMont.toNat : ZMod Pasta.p) * (2 ^ 256 : ZMod Pasta.p)⁻¹ = _
  have hmod :
      (19814229590243028906643993866117402072516588566294623396325693409366934201135 * 2 ^ 256) %
        Pasta.p = Pasta.pRootOfUnityMont.toNat := by decide
  have hcast := congrArg (fun n : ℕ => (n : ZMod Pasta.p)) hmod
  simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
  rw [← hcast, mul_assoc]
  have hR : (2 ^ 256 : ZMod Pasta.p) ≠ 0 := by
    apply pow_ne_zero
    intro h2
    have hdvd : Pasta.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Pasta.p).mp (by simpa using h2)
    have hle : Pasta.p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hgt : 2 < Pasta.p := Pasta.two_lt_p_fact.out
    omega
  rw [mul_inv_cancel₀ hR, mul_one]

theorem rootOfUnity_pow_2_31 : PallasFp.rootOfUnity.toZMod ^ (2 ^ 31) = -1 := by
  rw [toZMod_rootOfUnity]
  unfold Pasta.p
  reduce_mod_char

theorem rootOfUnity_pow_2_32 : PallasFp.rootOfUnity.toZMod ^ (2 ^ 32) = 1 := by
  have h : (2 ^ 32 : ℕ) = 2 ^ 31 * 2 := by norm_num
  rw [h, pow_mul, rootOfUnity_pow_2_31]
  ring

/-- The addition chain `PallasFp.powTMinus1Div2 a` computes `a ^ ((t_p - 1) / 2)` in `ZMod Pasta.p`. -/
theorem toZMod_powTMinus1Div2 (a : PallasFp) :
    (PallasFp.powTMinus1Div2 a).toZMod = a.toZMod ^ (((Pasta.p - 1) / 2 ^ 32 - 1) / 2) := by
  unfold PallasFp.powTMinus1Div2
  have hmul : ∀ x y : PallasFp, (PallasFp.mulChain x y).toZMod = x.toZMod * y.toZMod := toZMod_mul
  simp only [hmul, toZMod_sqrN]
  have h1 : ∀ (z : ZMod Pasta.p) (k : ℕ), z ^ k * z = z ^ (k + 1) := fun z k => (pow_succ z k).symm
  simp only [← pow_mul, ← pow_add, h1]
  congr 1

/-- `PallasFp.powTMinus1Div2 a` equals `a ^ ((t_p - 1) / 2)` where `t_p = (Pasta.p - 1) / 2^32`. -/
theorem powTMinus1Div2_eq_pow (a : PallasFp) :
    PallasFp.powTMinus1Div2 a = a ^ (((Pasta.p - 1) / 2 ^ 32 - 1) / 2) := by
  apply toZMod_injective
  rw [toZMod_powTMinus1Div2, toZMod_pow_nat]

/-- `PallasFp.powTMinus1Div2 a` equals `a ^ Pasta.pTMinus1Div2Limbs.toNat`. -/
theorem powTMinus1Div2_eq_pow_limbs (a : PallasFp) :
    PallasFp.powTMinus1Div2 a = a ^ Pasta.pTMinus1Div2Limbs.toNat := by
  rw [Pasta.pTMinus1Div2Limbs_toNat, powTMinus1Div2_eq_pow]

private theorem rootTable_iter_spec (n : ℕ) (arr : Array PallasFp) (cur : PallasFp) :
    let res := iterStep (fun s : Array PallasFp × PallasFp => .yield (s.1.push s.2, s.2.sqr)) n (arr, cur)
    res.1.size = arr.size + n ∧
      (∀ i < arr.size, res.1.getD i PallasFp.one = arr.getD i PallasFp.one) ∧
      (∀ j < n, (res.1.getD (arr.size + j) PallasFp.one).toZMod = cur.toZMod ^ (2 ^ j)) := by
  induction n generalizing arr cur with
  | zero =>
    refine ⟨by simp [iterStep], fun i _ => rfl, fun j hj => by omega⟩
  | succ k ih =>
    simp only [iterStep]
    obtain ⟨hsize, hpres, hnew⟩ := ih (arr.push cur) cur.sqr
    refine ⟨?_, ?_, ?_⟩
    · rw [hsize, Array.size_push]; omega
    · intro i hi
      rw [hpres i (by rw [Array.size_push]; omega)]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hi, hi]
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, pow_zero, pow_one,
          hpres arr.size (by rw [Array.size_push]; omega)]
        simp [Array.getD_eq_getD_getElem?]
      | succ j' =>
        have hidx : arr.size + (j' + 1) = (arr.push cur).size + j' := by
          rw [Array.size_push]; omega
        rw [hidx, hnew j' (by omega), toZMod_sqr, ← pow_mul, ← pow_succ']

theorem rootTable_spec :
    PallasFp.rootTable.size = 32 ∧
      ∀ i < 32, (PallasFp.rootTable.getD i PallasFp.one).toZMod =
        PallasFp.rootOfUnity.toZMod ^ (2 ^ i) := by
  unfold PallasFp.rootTable
  simp only [Id.run_pure, Id.run_bind]
  rw [forIn_range_const]
  obtain ⟨hsize, _, hnew⟩ := rootTable_iter_spec 32 (Array.mkEmpty 32) PallasFp.rootOfUnity
  have hemp : (Array.mkEmpty (α := PallasFp) 32).size = 0 := Array.size_empty
  refine ⟨by rw [hsize, hemp, Nat.zero_add], fun i hi => ?_⟩
  have h := hnew i hi
  rw [hemp, Nat.zero_add] at h
  exact h

theorem rootTable_size : PallasFp.rootTable.size = 32 :=
  rootTable_spec.1

theorem toZMod_rootTable_getD {i : ℕ} (hi : i < 32) :
    (PallasFp.rootTable.getD i PallasFp.one).toZMod = PallasFp.rootOfUnity.toZMod ^ (2 ^ i) :=
  rootTable_spec.2 i hi

private theorem mulRootPow_iter_spec (nBits : ℕ) :
    ∀ (res : PallasFp) (bits : UInt32) (idx : ℕ), idx + nBits ≤ 32 →
      (iterStep (fun s : PallasFp × UInt32 × ℕ =>
        if (s.2.1 == 0) = true then ForInStep.done s
        else
          let res' := if (s.2.1 &&& 1 != 0) = true then
            s.1.mul (PallasFp.rootTable.getD s.2.2 PallasFp.one) else s.1
          ForInStep.yield (res', s.2.1 >>> 1, s.2.2 + 1)) nBits (res, bits, idx)).1.toZMod =
      res.toZMod * (PallasFp.rootOfUnity.toZMod ^ (2 ^ idx)) ^ (bits.toNat % 2 ^ nBits) := by
  induction nBits with
  | zero =>
    intro res bits idx _
    simp [iterStep, Nat.mod_one]
  | succ k ih =>
    intro res bits idx hbound
    simp only [iterStep]
    by_cases hzero : (bits == 0) = true
    · simp only [hzero, ↓reduceIte]
      have hb0 : bits.toNat = 0 := by
        have := beq_iff_eq.mp hzero
        subst this; rfl
      rw [hb0, Nat.zero_mod, pow_zero, mul_one]
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      have hidx_lt : idx < 32 := by omega
      have hmod_decomp :
          bits.toNat % 2 + 2 * ((bits >>> 1).toNat % 2 ^ k) = bits.toNat % 2 ^ (k + 1) := by
        rw [uint32_shr_one_toNat, pow_succ', Nat.mod_mul]
      by_cases hbit : (bits &&& 1 != 0) = true
      · simp only [hbit, ↓reduceIte]
        have hodd : bits.toNat % 2 = 1 := by
          have hne : (bits &&& 1).toNat ≠ 0 := by
            intro hz
            have heq : (bits &&& 1) = 0 := UInt32.toNat_inj.mp (by exact hz)
            simp [heq] at hbit
          rw [uint32_and_one_toNat] at hne
          omega
        rw [ih (res.mul (PallasFp.rootTable.getD idx PallasFp.one)) (bits >>> 1) (idx + 1) (by omega)]
        change (res * PallasFp.rootTable.getD idx PallasFp.one).toZMod * _ = _
        rw [toZMod_mul, toZMod_rootTable_getD hidx_lt]
        have hpow_succ : PallasFp.rootOfUnity.toZMod ^ (2 ^ (idx + 1)) =
            (PallasFp.rootOfUnity.toZMod ^ (2 ^ idx)) ^ 2 := by
          rw [← pow_mul, ← pow_succ]
        rw [hpow_succ, ← pow_mul, mul_assoc, ← pow_succ']
        have hexp : 2 * ((bits >>> 1).toNat % 2 ^ k) + 1 = bits.toNat % 2 ^ (k + 1) := by omega
        rw [hexp]
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
        have heven : bits.toNat % 2 = 0 := by
          have h0 : (bits &&& 1) = 0 := by
            by_contra hne
            exact hbit (bne_iff_ne.mpr hne)
          have h' := congrArg UInt32.toNat h0
          rw [uint32_and_one_toNat] at h'
          exact h'
        rw [ih res (bits >>> 1) (idx + 1) (by omega)]
        have hpow_succ : PallasFp.rootOfUnity.toZMod ^ (2 ^ (idx + 1)) =
            (PallasFp.rootOfUnity.toZMod ^ (2 ^ idx)) ^ 2 := by
          rw [← pow_mul, ← pow_succ]
        rw [hpow_succ, ← pow_mul]
        have hexp : 2 * ((bits >>> 1).toNat % 2 ^ k) = bits.toNat % 2 ^ (k + 1) := by omega
        rw [hexp]

theorem toZMod_mulRootPow (acc : PallasFp) (startIdx : ℕ) (e : UInt32) (nBits : ℕ)
    (h : startIdx + nBits ≤ 32) :
    (PallasFp.mulRootPow acc startIdx e nBits).toZMod =
      acc.toZMod * (PallasFp.rootOfUnity.toZMod ^ (2 ^ startIdx)) ^ (e.toNat % 2 ^ nBits) := by
  unfold PallasFp.mulRootPow
  simp only [Id.run_pure, Id.run_bind]
  have hfor := forIn_range_const nBits (acc, e, startIdx) (fun s : PallasFp × UInt32 × ℕ =>
    if (s.2.1 == 0) = true then ForInStep.done s
    else
      let res' := if (s.2.1 &&& 1 != 0) = true then
        s.1.mul (PallasFp.rootTable.getD s.2.2 PallasFp.one) else s.1
      ForInStep.yield (res', s.2.1 >>> 1, s.2.2 + 1))
  have hfun :
      (fun (_ : ℕ) (__s : PallasFp × UInt32 × ℕ) =>
        (have res := __s.1
         have __s := __s.2
         have bits := __s.1
         have idx := __s.2
         if (bits == 0) = true then pure (ForInStep.done (res, bits, idx))
         else
           have __do_jp := fun (_ : Unit) res =>
             have bits := bits >>> 1
             have idx := idx + 1
             pure (ForInStep.yield (res, bits, idx))
           if (bits &&& 1 != 0) = true then
             have res := res.mul (PallasFp.rootTable.getD idx PallasFp.one)
             __do_jp () res
           else __do_jp () res : Id (ForInStep (PallasFp × UInt32 × ℕ)))) =
      (fun _ (s : PallasFp × UInt32 × ℕ) =>
        pure (if (s.2.1 == 0) = true then ForInStep.done s
          else
            let res' := if (s.2.1 &&& 1 != 0) = true then
              s.1.mul (PallasFp.rootTable.getD s.2.2 PallasFp.one) else s.1
            ForInStep.yield (res', s.2.1 >>> 1, s.2.2 + 1))) := by
    funext _ ⟨res, bits, idx⟩
    by_cases h0 : (bits == 0) = true <;> by_cases h1 : (bits &&& 1 != 0) = true <;> simp [h0, h1]
  rw [hfun, hfor]
  exact mulRootPow_iter_spec nBits acc e startIdx h

/-- Correctness of divide-and-conquer `PallasFp.tonelliDlog`: for any `k ≤ 32` and `b` with
`b^(2^k) = 1`, `tonelliDlog b k` returns `e < 2^k` such that `b * (ω ^ (2^(32 - k))) ^ e = 1`. -/
theorem tonelliDlog_spec (b : PallasFp) (k : ℕ) (hk : k ≤ 32) (hb : b.toZMod ^ (2 ^ k) = 1) :
    (PallasFp.tonelliDlog b k).toNat < 2 ^ k ∧
      b.toZMod * (PallasFp.rootOfUnity.toZMod ^ (2 ^ (32 - k))) ^ (PallasFp.tonelliDlog b k).toNat = 1 := by
  induction k using Nat.strongRecOn generalizing b with
  | ind k ih =>
    rw [PallasFp.tonelliDlog.eq_1]
    dsimp only
    by_cases hk1 : k ≤ 1
    · simp only [hk1, ↓reduceDIte]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
        rw [pow_zero, pow_one] at hb
        refine ⟨by decide, ?_⟩
        change b.toZMod * _ ^ 0 = 1
        rw [pow_zero, mul_one, hb]
      · have hk_eq : k = 1 := by omega
        subst hk_eq
        simp only [show (1 == 0) = false by decide, Bool.false_or]
        by_cases hb1 : (b == PallasFp.one) = true
        · simp only [hb1, ↓reduceIte]
          have hbe : b = 1 := beq_iff_eq.mp hb1
          subst hbe
          refine ⟨by decide, ?_⟩
          change (1 : PallasFp).toZMod * _ ^ 0 = 1
          rw [toZMod_one, pow_zero, mul_one]
        · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
          have hbne : b.toZMod ≠ 1 := by
            intro heq
            apply hb1
            exact beq_iff_eq.mpr (toZMod_injective (by rw [heq]; exact toZMod_one.symm))
          rw [pow_one] at hb
          rcases zmod_sq_eq_one_iff.mp hb with h1 | hm1
          · exact absurd h1 hbne
          · refine ⟨by decide, ?_⟩
            change b.toZMod * (PallasFp.rootOfUnity.toZMod ^ (2 ^ 31)) ^ 1 = 1
            rw [pow_one, rootOfUnity_pow_2_31, hm1]
            ring
    · simp only [hk1, ↓reduceDIte]
      by_cases hb1 : (b == PallasFp.one) = true
      · simp only [hb1, ↓reduceIte]
        have hbe : b = 1 := beq_iff_eq.mp hb1
        subst hbe
        refine ⟨Nat.two_pow_pos k, ?_⟩
        change (1 : PallasFp).toZMod * _ ^ 0 = 1
        rw [toZMod_one, pow_zero, mul_one]
      · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
        set m := k / 2
        set r := k - m
        have hm_lt : m < k := by omega
        have hr_lt : r < k := by omega
        have hmr : m + r = k := by omega
        set bHi := PallasFp.sqrN b r
        have hbHi_pow : bHi.toZMod ^ (2 ^ m) = 1 := by
          dsimp only [bHi]
          rw [toZMod_sqrN, ← pow_mul, ← pow_add, show r + m = k by omega, hb]
        obtain ⟨heLo_lt, heLo_eq⟩ := ih m hm_lt bHi (by omega) hbHi_pow
        set eLo := PallasFp.tonelliDlog bHi m
        set b' := if eLo == 0 then b else PallasFp.mulRootPow b (32 - k) eLo m
        have hb'_eq : b'.toZMod =
            b.toZMod * (PallasFp.rootOfUnity.toZMod ^ (2 ^ (32 - k))) ^ eLo.toNat := by
          dsimp only [b']
          by_cases h0 : (eLo == 0) = true
          · simp only [h0, ↓reduceIte]
            have he0 : eLo.toNat = 0 := by
              have := beq_iff_eq.mp h0; rw [this]; rfl
            rw [he0, pow_zero, mul_one]
          · simp only [h0, Bool.false_eq_true, ↓reduceIte]
            rw [toZMod_mulRootPow b (32 - k) eLo m (by omega), Nat.mod_eq_of_lt heLo_lt]
        have hb'_pow : b'.toZMod ^ (2 ^ r) = 1 := by
          rw [hb'_eq, mul_pow, ← pow_mul, ← pow_mul,
            show 2 ^ (32 - k) * (eLo.toNat * 2 ^ r) = 2 ^ (32 - m) * eLo.toNat by
              calc
                2 ^ (32 - k) * (eLo.toNat * 2 ^ r) = (2 ^ (32 - k) * 2 ^ r) * eLo.toNat := by ring
                _ = 2 ^ (32 - k + r) * eLo.toNat := by rw [← pow_add]
                _ = 2 ^ (32 - m) * eLo.toNat := by congr 2; omega,
            pow_mul]
          have hbHi_val : b.toZMod ^ (2 ^ r) = bHi.toZMod := (toZMod_sqrN b r).symm
          rw [hbHi_val]
          exact heLo_eq
        obtain ⟨heHi_lt, heHi_eq⟩ := ih r hr_lt b' (by omega) hb'_pow
        set eHi := PallasFp.tonelliDlog b' r
        have hcomb : (eLo ||| (eHi <<< m.toUInt32)).toNat = eLo.toNat + eHi.toNat * 2 ^ m :=
          uint32_or_shl_toNat (by omega) heLo_lt heHi_lt
        refine ⟨?_, ?_⟩
        · rw [hcomb]
          calc
            eLo.toNat + eHi.toNat * 2 ^ m
                < 2 ^ m + eHi.toNat * 2 ^ m := Nat.add_lt_add_right heLo_lt _
            _ = (1 + eHi.toNat) * 2 ^ m := by ring
            _ ≤ 2 ^ r * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
            _ = 2 ^ (r + m) := (pow_add 2 r m).symm
            _ = 2 ^ k := by rw [show r + m = k by omega]
        · rw [hcomb, pow_add, ← mul_assoc, ← hb'_eq, ← pow_mul,
            show 2 ^ (32 - k) * (eHi.toNat * 2 ^ m) = 2 ^ (32 - r) * eHi.toNat by
              calc
                2 ^ (32 - k) * (eHi.toNat * 2 ^ m) = (2 ^ (32 - k) * 2 ^ m) * eHi.toNat := by ring
                _ = 2 ^ (32 - k + m) * eHi.toNat := by rw [← pow_add]
                _ = 2 ^ (32 - r) * eHi.toNat := by congr 2; omega,
            pow_mul]
          exact heHi_eq

theorem sqrt_zero : PallasFp.sqrt 0 = some 0 := by
  unfold PallasFp.sqrt
  change (if (PallasFp.zero == PallasFp.zero) = true then some PallasFp.zero else _) = some PallasFp.zero
  simp only [beq_self_eq_true, ↓reduceIte]

theorem sqrt_sound {a r : PallasFp} (h : PallasFp.sqrt a = some r) : r * r = a := by
  unfold PallasFp.sqrt at h
  by_cases ha : (a == PallasFp.zero) = true
  · simp only [ha, ↓reduceIte, Option.some.injEq] at h
    have ha0 : a = 0 := beq_iff_eq.mp ha
    subst h ha0
    exact mul_zero 0
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    generalize PallasFp.powTMinus1Div2 a = w at h
    generalize PallasFp.mul a w = x at h
    generalize PallasFp.mul x w = b at h
    by_cases hb1 : (b == PallasFp.one) = true
    · simp only [hb1, ↓reduceIte] at h
      by_cases hsq : (PallasFp.sqr x == a) = true
      · simp only [hsq, ↓reduceIte, Option.some.injEq] at h
        subst h
        rw [← sqr_eq_mul_self]
        exact beq_iff_eq.mp hsq
      · simp only [hsq, Bool.false_eq_true, ↓reduceIte] at h
        cases h
    · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h
      generalize PallasFp.tonelliDlog b 31 = e at h
      generalize PallasFp.mulRootPow x 0 e 31 = y at h
      by_cases hsq : (PallasFp.sqr y == a) = true
      · simp only [hsq, ↓reduceIte, Option.some.injEq] at h
        subst h
        rw [← sqr_eq_mul_self]
        exact beq_iff_eq.mp hsq
      · simp only [hsq, Bool.false_eq_true, ↓reduceIte] at h
        cases h

theorem sqrt_complete_of_euler {a : PallasFp}
    (ha : a = 0 ∨ a ^ ((Pasta.p - 1) / 2) = 1) : (PallasFp.sqrt a).isSome = true := by
  rcases ha with rfl | heuler
  · rw [sqrt_zero]; rfl
  · by_cases ha0 : (a == PallasFp.zero) = true
    · unfold PallasFp.sqrt
      simp only [ha0, ↓reduceIte, Option.isSome_some]
    · unfold PallasFp.sqrt
      simp only [ha0, Bool.false_eq_true, ↓reduceIte]
      set w := PallasFp.powTMinus1Div2 a
      set x := PallasFp.mul a w
      set b := PallasFp.mul x w
      have hw : w.toZMod = a.toZMod ^ (((Pasta.p - 1) / 2 ^ 32 - 1) / 2) :=
        toZMod_powTMinus1Div2 a
      have hx : x.toZMod = a.toZMod * w.toZMod := toZMod_mul a w
      have hb : b.toZMod = x.toZMod * w.toZMod := toZMod_mul x w
      have hx_sq : x.toZMod ^ 2 = a.toZMod * b.toZMod := by
        rw [hb, hx]; ring
      have hb_pow_t : b.toZMod = a.toZMod ^ ((Pasta.p - 1) / 2 ^ 32) := by
        rw [hb, hx, hw]
        have hdecomp : 1 + ((Pasta.p - 1) / 2 ^ 32 - 1) / 2 + ((Pasta.p - 1) / 2 ^ 32 - 1) / 2 =
            (Pasta.p - 1) / 2 ^ 32 := by decide
        calc
          a.toZMod * a.toZMod ^ (((Pasta.p - 1) / 2 ^ 32 - 1) / 2) *
              a.toZMod ^ (((Pasta.p - 1) / 2 ^ 32 - 1) / 2)
              = a.toZMod ^ (1 + ((Pasta.p - 1) / 2 ^ 32 - 1) / 2 + ((Pasta.p - 1) / 2 ^ 32 - 1) / 2) := by
                rw [pow_add, pow_add, pow_one]
          _ = a.toZMod ^ ((Pasta.p - 1) / 2 ^ 32) := by rw [hdecomp]
      have hb_order : b.toZMod ^ (2 ^ 31) = 1 := by
        rw [hb_pow_t, ← pow_mul]
        have hexp : (Pasta.p - 1) / 2 ^ 32 * 2 ^ 31 = (Pasta.p - 1) / 2 := by decide
        rw [hexp, ← toZMod_pow_nat, heuler, toZMod_one]
      by_cases hb1 : (b == PallasFp.one) = true
      · simp only [hb1, ↓reduceIte]
        have hb_eq : b.toZMod = 1 := by
          have := beq_iff_eq.mp hb1
          rw [this]; exact toZMod_one
        have hsqr : PallasFp.sqr x = a :=
          toZMod_injective (by rw [toZMod_sqr, hx_sq, hb_eq, mul_one])
        simp [hsqr]
      · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨he_lt, he_eq⟩ := tonelliDlog_spec b 31 (by omega) hb_order
        set e := PallasFp.tonelliDlog b 31
        set y := PallasFp.mulRootPow x 0 e 31
        have hy : y.toZMod = x.toZMod * PallasFp.rootOfUnity.toZMod ^ e.toNat := by
          dsimp only [y]
          rw [toZMod_mulRootPow x 0 e 31 (by omega), pow_zero, pow_one, Nat.mod_eq_of_lt he_lt]
        have hy_sq : y.toZMod ^ 2 = a.toZMod := by
          rw [hy, mul_pow, hx_sq, mul_assoc, ← pow_mul, mul_comm e.toNat 2, pow_mul]
          have h32 : (2 ^ (32 - 31) : ℕ) = 2 := by norm_num
          rw [h32] at he_eq
          rw [he_eq, mul_one]
        have hsqr : PallasFp.sqr y = a :=
          toZMod_injective (by rw [toZMod_sqr, hy_sq])
        simp [hsqr]

theorem exists_sq_iff_euler (a : PallasFp) :
    (∃ y : PallasFp, y * y = a) ↔ a = 0 ∨ a ^ ((Pasta.p - 1) / 2) = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    by_cases hy : y = 0
    · left; subst hy; exact mul_zero 0
    · right
      apply toZMod_injective
      rw [toZMod_pow_nat, toZMod_mul, ← sq, ← pow_mul, toZMod_one]
      have hexp : 2 * ((Pasta.p - 1) / 2) = Pasta.p - 1 := by decide
      rw [hexp]
      have hy_ne : y.toZMod ≠ 0 := fun hz =>
        hy (toZMod_injective (by rw [hz]; exact toZMod_zero.symm))
      exact ZMod.pow_card_sub_one_eq_one hy_ne
  · intro heuler
    have hsome := sqrt_complete_of_euler heuler
    cases hs : PallasFp.sqrt a with
    | none => rw [hs] at hsome; cases hsome
    | some r => exact ⟨r, sqrt_sound hs⟩

theorem sqrt_isSome_iff (a : PallasFp) :
    (PallasFp.sqrt a).isSome = true ↔ ∃ y : PallasFp, y * y = a := by
  constructor
  · intro h
    cases hs : PallasFp.sqrt a with
    | none => rw [hs] at h; cases h
    | some r => exact ⟨r, sqrt_sound hs⟩
  · intro hex
    exact sqrt_complete_of_euler ((exists_sq_iff_euler a).mp hex)

theorem isSquare_iff (a : PallasFp) :
    PallasFp.isSquare a = true ↔ ∃ y : PallasFp, y * y = a :=
  sqrt_isSome_iff a

theorem sqrt_eq_none_iff (a : PallasFp) :
    PallasFp.sqrt a = none ↔ ∀ y : PallasFp, y * y ≠ a := by
  cases hs : PallasFp.sqrt a with
  | none =>
    simp only [true_iff]
    intro y hy
    have hsome := (sqrt_isSome_iff a).mpr ⟨y, hy⟩
    rw [hs] at hsome
    cases hsome
  | some r =>
    simp only [Option.some_ne_none, false_iff, not_forall, not_not]
    exact ⟨r, sqrt_sound hs⟩

theorem sqrtCanonical_zero : PallasFp.sqrtCanonical 0 = some 0 := by
  unfold PallasFp.sqrtCanonical
  rw [sqrt_zero]
  have h0 : (0 : PallasFp).isEven = true := by
    rw [isEven_iff]
    have h := congrArg ZMod.val toZMod_zero
    unfold toZMod at h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (PallasFp.toNat_lt _), ZMod.val_zero] at h
    rw [h]
  simp [h0]

theorem sqrtCanonical_sound {a r : PallasFp} (h : PallasFp.sqrtCanonical a = some r) :
    r * r = a ∧ r.toNat % 2 = 0 := by
  unfold PallasFp.sqrtCanonical at h
  cases hs : PallasFp.sqrt a with
  | none => rw [hs] at h; cases h
  | some y =>
    rw [hs] at h
    injection h with hr
    subst hr
    have hy : y * y = a := sqrt_sound hs
    cases he : y.isEven
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, (isEven_iff _).mp (isEven_neg_of_isEven_false he)⟩
      apply toZMod_injective
      rw [toZMod_mul, toZMod_neg, neg_mul_neg, ← toZMod_mul, hy]
    · simp only [↓reduceIte]
      exact ⟨hy, (isEven_iff y).mp he⟩

theorem sqrtCanonical_isSome_iff (a : PallasFp) :
    (PallasFp.sqrtCanonical a).isSome = true ↔ ∃ y : PallasFp, y * y = a := by
  unfold PallasFp.sqrtCanonical
  cases hs : PallasFp.sqrt a with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    exact (sqrt_eq_none_iff a).mp hs
  | some y =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨y, sqrt_sound hs⟩

theorem sqrtCanonical_eq_some_of_sq {a r : PallasFp} (hsq : r * r = a) (heven : r.toNat % 2 = 0) :
    PallasFp.sqrtCanonical a = some r := by
  have hsome := (sqrtCanonical_isSome_iff a).mpr ⟨r, hsq⟩
  cases hc : PallasFp.sqrtCanonical a with
  | none => rw [hc] at hsome; cases hsome
  | some y =>
    obtain ⟨hy_sq, hy_even⟩ := sqrtCanonical_sound hc
    have hzm : y.toZMod * y.toZMod = r.toZMod * r.toZMod := by
      rw [← toZMod_mul, ← toZMod_mul, hy_sq, hsq]
    rcases zmod_sq_eq_sq_iff.mp hzm with heq | hneg
    · have hyr : y = r := toZMod_injective heq
      subst hyr; rfl
    · by_cases hr0 : r = 0
      · subst hr0
        have hy0 : y = 0 := toZMod_injective (by rw [hneg, toZMod_zero, neg_zero])
        subst hy0; rfl
      · have hy_neg : y = PallasFp.neg r := toZMod_injective (by rw [hneg, toZMod_neg])
        have hodd := toNat_neg_mod_two_of_ne_zero hr0
        rw [← hy_neg, hy_even, heven] at hodd
        omega

theorem sqrtCanonical_eq_some_iff (a r : PallasFp) :
    PallasFp.sqrtCanonical a = some r ↔ r * r = a ∧ r.toNat % 2 = 0 :=
  ⟨sqrtCanonical_sound, fun ⟨hsq, heven⟩ => sqrtCanonical_eq_some_of_sq hsq heven⟩

theorem sqrtCanonical_eq_none_iff (a : PallasFp) :
    PallasFp.sqrtCanonical a = none ↔ ∀ y : PallasFp, y * y ≠ a := by
  unfold PallasFp.sqrtCanonical
  cases hs : PallasFp.sqrt a with
  | none =>
    simp only [true_iff]
    exact (sqrt_eq_none_iff a).mp hs
  | some y =>
    simp only [Option.some_ne_none, false_iff, not_forall, not_not]
    exact ⟨y, sqrt_sound hs⟩

end PallasFp

/-! ## `VestaFp` square root verification -/

namespace VestaFp

theorem sqr_eq_mul_self (a : VestaFp) : VestaFp.sqr a = a * a :=
  toZMod_injective (by rw [toZMod_sqr, toZMod_mul, sq])

theorem toZMod_pow_nat (a : VestaFp) (n : ℕ) : (a ^ n).toZMod = a.toZMod ^ n := by
  induction n with
  | zero => exact toZMod_one
  | succ k ih => rw [pow_succ, pow_succ, toZMod_mul, ih]

theorem isEven_iff (x : VestaFp) : x.isEven = true ↔ x.toNat % 2 = 0 := by
  unfold isEven
  rw [uint64_and_one_eq_zero_iff, ← limbs4_toNat_mod_two]
  rfl

theorem isOdd_iff (x : VestaFp) : x.isOdd = true ↔ x.toNat % 2 = 1 := by
  unfold isOdd
  rw [uint64_and_one_ne_zero_iff, ← limbs4_toNat_mod_two]
  rfl

theorem isOdd_eq_not_isEven (x : VestaFp) : x.isOdd = !x.isEven := by
  cases he : x.isEven
  · simp only [Bool.not_false]
    have hne : x.toNat % 2 ≠ 0 := fun h => by
      have := (isEven_iff x).mpr h
      rw [he] at this; cases this
    exact (isOdd_iff x).mpr (by omega)
  · simp only [Bool.not_true]
    have h0 := (isEven_iff x).mp he
    cases ho : x.isOdd
    · rfl
    · have h1 := (isOdd_iff x).mp ho
      omega

theorem toNat_neg_of_ne_zero {x : VestaFp} (hx : x ≠ 0) :
    (VestaFp.neg x).toNat = Pasta.q - x.toNat := by
  have hx_pos : 0 < x.toNat := by
    by_contra h0
    have hz : x.toNat = 0 := by omega
    apply hx
    apply toZMod_injective
    rw [toZMod_zero]
    unfold toZMod
    rw [hz, Nat.cast_zero]
  have hx_lt : x.toNat < Pasta.q := x.toNat_lt
  have hcast : (VestaFp.neg x).toZMod = ((Pasta.q - x.toNat : ℕ) : ZMod Pasta.q) := by
    rw [toZMod_neg, Nat.cast_sub (Nat.le_of_lt hx_lt), ZMod.natCast_self, zero_sub]
    rfl
  have hval := congrArg ZMod.val hcast
  unfold toZMod at hval
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (VestaFp.toNat_lt _),
    Nat.mod_eq_of_lt (by omega : Pasta.q - x.toNat < Pasta.q)] at hval
  exact hval

theorem toNat_neg_mod_two_of_ne_zero {x : VestaFp} (hx : x ≠ 0) :
    (VestaFp.neg x).toNat % 2 = 1 - x.toNat % 2 := by
  rw [toNat_neg_of_ne_zero hx]
  have hq_odd : Pasta.q % 2 = 1 := by decide
  have hx_lt : x.toNat < Pasta.q := x.toNat_lt
  omega

theorem isEven_neg_of_isEven_false {x : VestaFp} (hx : x.isEven = false) :
    (VestaFp.neg x).isEven = true := by
  have hodd : x.toNat % 2 = 1 := by
    have hne : x.toNat % 2 ≠ 0 := fun h0 => by
      have := (isEven_iff x).mpr h0
      rw [hx] at this; cases this
    omega
  have hx_ne : x ≠ 0 := by
    intro h0
    subst h0
    have : (0 : VestaFp).toNat = 0 := by
      have h := congrArg ZMod.val toZMod_zero
      unfold toZMod at h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (VestaFp.toNat_lt _), ZMod.val_zero] at h
      exact h
    omega
  rw [isEven_iff, toNat_neg_mod_two_of_ne_zero hx_ne, hodd]

theorem toZMod_rootOfUnity :
    VestaFp.rootOfUnity.toZMod =
      (20761624379169977859705911634190121761503565370703356079647768903521299517535 : ZMod Pasta.q) := by
  rw [toZMod_eq]
  change (Pasta.qRootOfUnityMont.toNat : ZMod Pasta.q) * (2 ^ 256 : ZMod Pasta.q)⁻¹ = _
  have hmod :
      (20761624379169977859705911634190121761503565370703356079647768903521299517535 * 2 ^ 256) %
        Pasta.q = Pasta.qRootOfUnityMont.toNat := by decide
  have hcast := congrArg (fun n : ℕ => (n : ZMod Pasta.q)) hmod
  simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
  rw [← hcast, mul_assoc]
  have hR : (2 ^ 256 : ZMod Pasta.q) ≠ 0 := by
    apply pow_ne_zero
    intro h2
    have hdvd : Pasta.q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Pasta.q).mp (by simpa using h2)
    have hle : Pasta.q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hgt : 2 < Pasta.q := Pasta.two_lt_q_fact.out
    omega
  rw [mul_inv_cancel₀ hR, mul_one]

theorem rootOfUnity_pow_2_31 : VestaFp.rootOfUnity.toZMod ^ (2 ^ 31) = -1 := by
  rw [toZMod_rootOfUnity]
  unfold Pasta.q
  reduce_mod_char

theorem rootOfUnity_pow_2_32 : VestaFp.rootOfUnity.toZMod ^ (2 ^ 32) = 1 := by
  have h : (2 ^ 32 : ℕ) = 2 ^ 31 * 2 := by norm_num
  rw [h, pow_mul, rootOfUnity_pow_2_31]
  ring

/-- The addition chain `VestaFp.powTMinus1Div2 a` computes `a ^ ((t_q - 1) / 2)` in `ZMod Pasta.q`. -/
theorem toZMod_powTMinus1Div2 (a : VestaFp) :
    (VestaFp.powTMinus1Div2 a).toZMod = a.toZMod ^ (((Pasta.q - 1) / 2 ^ 32 - 1) / 2) := by
  unfold VestaFp.powTMinus1Div2
  have hmul : ∀ x y : VestaFp, (VestaFp.mulChain x y).toZMod = x.toZMod * y.toZMod := toZMod_mul
  simp only [hmul, toZMod_sqrN]
  have h1 : ∀ (z : ZMod Pasta.q) (k : ℕ), z ^ k * z = z ^ (k + 1) := fun z k => (pow_succ z k).symm
  simp only [← pow_mul, ← pow_add, h1]
  congr 1

/-- `VestaFp.powTMinus1Div2 a` equals `a ^ ((t_q - 1) / 2)` where `t_q = (Pasta.q - 1) / 2^32`. -/
theorem powTMinus1Div2_eq_pow (a : VestaFp) :
    VestaFp.powTMinus1Div2 a = a ^ (((Pasta.q - 1) / 2 ^ 32 - 1) / 2) := by
  apply toZMod_injective
  rw [toZMod_powTMinus1Div2, toZMod_pow_nat]

/-- `VestaFp.powTMinus1Div2 a` equals `a ^ Pasta.qTMinus1Div2Limbs.toNat`. -/
theorem powTMinus1Div2_eq_pow_limbs (a : VestaFp) :
    VestaFp.powTMinus1Div2 a = a ^ Pasta.qTMinus1Div2Limbs.toNat := by
  rw [Pasta.qTMinus1Div2Limbs_toNat, powTMinus1Div2_eq_pow]

private theorem rootTable_iter_spec (n : ℕ) (arr : Array VestaFp) (cur : VestaFp) :
    let res := iterStep (fun s : Array VestaFp × VestaFp => .yield (s.1.push s.2, s.2.sqr)) n (arr, cur)
    res.1.size = arr.size + n ∧
      (∀ i < arr.size, res.1.getD i VestaFp.one = arr.getD i VestaFp.one) ∧
      (∀ j < n, (res.1.getD (arr.size + j) VestaFp.one).toZMod = cur.toZMod ^ (2 ^ j)) := by
  induction n generalizing arr cur with
  | zero =>
    refine ⟨by simp [iterStep], fun i _ => rfl, fun j hj => by omega⟩
  | succ k ih =>
    simp only [iterStep]
    obtain ⟨hsize, hpres, hnew⟩ := ih (arr.push cur) cur.sqr
    refine ⟨?_, ?_, ?_⟩
    · rw [hsize, Array.size_push]; omega
    · intro i hi
      rw [hpres i (by rw [Array.size_push]; omega)]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hi, hi]
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, pow_zero, pow_one,
          hpres arr.size (by rw [Array.size_push]; omega)]
        simp [Array.getD_eq_getD_getElem?]
      | succ j' =>
        have hidx : arr.size + (j' + 1) = (arr.push cur).size + j' := by
          rw [Array.size_push]; omega
        rw [hidx, hnew j' (by omega), toZMod_sqr, ← pow_mul, ← pow_succ']

theorem rootTable_spec :
    VestaFp.rootTable.size = 32 ∧
      ∀ i < 32, (VestaFp.rootTable.getD i VestaFp.one).toZMod =
        VestaFp.rootOfUnity.toZMod ^ (2 ^ i) := by
  unfold VestaFp.rootTable
  simp only [Id.run_pure, Id.run_bind]
  rw [forIn_range_const]
  obtain ⟨hsize, _, hnew⟩ := rootTable_iter_spec 32 (Array.mkEmpty 32) VestaFp.rootOfUnity
  have hemp : (Array.mkEmpty (α := VestaFp) 32).size = 0 := Array.size_empty
  refine ⟨by rw [hsize, hemp, Nat.zero_add], fun i hi => ?_⟩
  have h := hnew i hi
  rw [hemp, Nat.zero_add] at h
  exact h

theorem rootTable_size : VestaFp.rootTable.size = 32 :=
  rootTable_spec.1

theorem toZMod_rootTable_getD {i : ℕ} (hi : i < 32) :
    (VestaFp.rootTable.getD i VestaFp.one).toZMod = VestaFp.rootOfUnity.toZMod ^ (2 ^ i) :=
  rootTable_spec.2 i hi

private theorem mulRootPow_iter_spec (nBits : ℕ) :
    ∀ (res : VestaFp) (bits : UInt32) (idx : ℕ), idx + nBits ≤ 32 →
      (iterStep (fun s : VestaFp × UInt32 × ℕ =>
        if (s.2.1 == 0) = true then ForInStep.done s
        else
          let res' := if (s.2.1 &&& 1 != 0) = true then
            s.1.mul (VestaFp.rootTable.getD s.2.2 VestaFp.one) else s.1
          ForInStep.yield (res', s.2.1 >>> 1, s.2.2 + 1)) nBits (res, bits, idx)).1.toZMod =
      res.toZMod * (VestaFp.rootOfUnity.toZMod ^ (2 ^ idx)) ^ (bits.toNat % 2 ^ nBits) := by
  induction nBits with
  | zero =>
    intro res bits idx _
    simp [iterStep, Nat.mod_one]
  | succ k ih =>
    intro res bits idx hbound
    simp only [iterStep]
    by_cases hzero : (bits == 0) = true
    · simp only [hzero, ↓reduceIte]
      have hb0 : bits.toNat = 0 := by
        have := beq_iff_eq.mp hzero
        subst this; rfl
      rw [hb0, Nat.zero_mod, pow_zero, mul_one]
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      have hidx_lt : idx < 32 := by omega
      have hmod_decomp :
          bits.toNat % 2 + 2 * ((bits >>> 1).toNat % 2 ^ k) = bits.toNat % 2 ^ (k + 1) := by
        rw [uint32_shr_one_toNat, pow_succ', Nat.mod_mul]
      by_cases hbit : (bits &&& 1 != 0) = true
      · simp only [hbit, ↓reduceIte]
        have hodd : bits.toNat % 2 = 1 := by
          have hne : (bits &&& 1).toNat ≠ 0 := by
            intro hz
            have heq : (bits &&& 1) = 0 := UInt32.toNat_inj.mp (by exact hz)
            simp [heq] at hbit
          rw [uint32_and_one_toNat] at hne
          omega
        rw [ih (res.mul (VestaFp.rootTable.getD idx VestaFp.one)) (bits >>> 1) (idx + 1) (by omega)]
        change (res * VestaFp.rootTable.getD idx VestaFp.one).toZMod * _ = _
        rw [toZMod_mul, toZMod_rootTable_getD hidx_lt]
        have hpow_succ : VestaFp.rootOfUnity.toZMod ^ (2 ^ (idx + 1)) =
            (VestaFp.rootOfUnity.toZMod ^ (2 ^ idx)) ^ 2 := by
          rw [← pow_mul, ← pow_succ]
        rw [hpow_succ, ← pow_mul, mul_assoc, ← pow_succ']
        have hexp : 2 * ((bits >>> 1).toNat % 2 ^ k) + 1 = bits.toNat % 2 ^ (k + 1) := by omega
        rw [hexp]
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
        have heven : bits.toNat % 2 = 0 := by
          have h0 : (bits &&& 1) = 0 := by
            by_contra hne
            exact hbit (bne_iff_ne.mpr hne)
          have h' := congrArg UInt32.toNat h0
          rw [uint32_and_one_toNat] at h'
          exact h'
        rw [ih res (bits >>> 1) (idx + 1) (by omega)]
        have hpow_succ : VestaFp.rootOfUnity.toZMod ^ (2 ^ (idx + 1)) =
            (VestaFp.rootOfUnity.toZMod ^ (2 ^ idx)) ^ 2 := by
          rw [← pow_mul, ← pow_succ]
        rw [hpow_succ, ← pow_mul]
        have hexp : 2 * ((bits >>> 1).toNat % 2 ^ k) = bits.toNat % 2 ^ (k + 1) := by omega
        rw [hexp]

theorem toZMod_mulRootPow (acc : VestaFp) (startIdx : ℕ) (e : UInt32) (nBits : ℕ)
    (h : startIdx + nBits ≤ 32) :
    (VestaFp.mulRootPow acc startIdx e nBits).toZMod =
      acc.toZMod * (VestaFp.rootOfUnity.toZMod ^ (2 ^ startIdx)) ^ (e.toNat % 2 ^ nBits) := by
  unfold VestaFp.mulRootPow
  simp only [Id.run_pure, Id.run_bind]
  have hfor := forIn_range_const nBits (acc, e, startIdx) (fun s : VestaFp × UInt32 × ℕ =>
    if (s.2.1 == 0) = true then ForInStep.done s
    else
      let res' := if (s.2.1 &&& 1 != 0) = true then
        s.1.mul (VestaFp.rootTable.getD s.2.2 VestaFp.one) else s.1
      ForInStep.yield (res', s.2.1 >>> 1, s.2.2 + 1))
  have hfun :
      (fun (_ : ℕ) (__s : VestaFp × UInt32 × ℕ) =>
        (have res := __s.1
         have __s := __s.2
         have bits := __s.1
         have idx := __s.2
         if (bits == 0) = true then pure (ForInStep.done (res, bits, idx))
         else
           have __do_jp := fun (_ : Unit) res =>
             have bits := bits >>> 1
             have idx := idx + 1
             pure (ForInStep.yield (res, bits, idx))
           if (bits &&& 1 != 0) = true then
             have res := res.mul (VestaFp.rootTable.getD idx VestaFp.one)
             __do_jp () res
           else __do_jp () res : Id (ForInStep (VestaFp × UInt32 × ℕ)))) =
      (fun _ (s : VestaFp × UInt32 × ℕ) =>
        pure (if (s.2.1 == 0) = true then ForInStep.done s
          else
            let res' := if (s.2.1 &&& 1 != 0) = true then
              s.1.mul (VestaFp.rootTable.getD s.2.2 VestaFp.one) else s.1
            ForInStep.yield (res', s.2.1 >>> 1, s.2.2 + 1))) := by
    funext _ ⟨res, bits, idx⟩
    by_cases h0 : (bits == 0) = true <;> by_cases h1 : (bits &&& 1 != 0) = true <;> simp [h0, h1]
  rw [hfun, hfor]
  exact mulRootPow_iter_spec nBits acc e startIdx h

/-- Correctness of divide-and-conquer `VestaFp.tonelliDlog`: for any `k ≤ 32` and `b` with
`b^(2^k) = 1`, `tonelliDlog b k` returns `e < 2^k` such that `b * (ω ^ (2^(32 - k))) ^ e = 1`. -/
theorem tonelliDlog_spec (b : VestaFp) (k : ℕ) (hk : k ≤ 32) (hb : b.toZMod ^ (2 ^ k) = 1) :
    (VestaFp.tonelliDlog b k).toNat < 2 ^ k ∧
      b.toZMod * (VestaFp.rootOfUnity.toZMod ^ (2 ^ (32 - k))) ^ (VestaFp.tonelliDlog b k).toNat = 1 := by
  induction k using Nat.strongRecOn generalizing b with
  | ind k ih =>
    rw [VestaFp.tonelliDlog.eq_1]
    dsimp only
    by_cases hk1 : k ≤ 1
    · simp only [hk1, ↓reduceDIte]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
        rw [pow_zero, pow_one] at hb
        refine ⟨by decide, ?_⟩
        change b.toZMod * _ ^ 0 = 1
        rw [pow_zero, mul_one, hb]
      · have hk_eq : k = 1 := by omega
        subst hk_eq
        simp only [show (1 == 0) = false by decide, Bool.false_or]
        by_cases hb1 : (b == VestaFp.one) = true
        · simp only [hb1, ↓reduceIte]
          have hbe : b = 1 := beq_iff_eq.mp hb1
          subst hbe
          refine ⟨by decide, ?_⟩
          change (1 : VestaFp).toZMod * _ ^ 0 = 1
          rw [toZMod_one, pow_zero, mul_one]
        · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
          have hbne : b.toZMod ≠ 1 := by
            intro heq
            apply hb1
            exact beq_iff_eq.mpr (toZMod_injective (by rw [heq]; exact toZMod_one.symm))
          rw [pow_one] at hb
          rcases zmod_sq_eq_one_iff.mp hb with h1 | hm1
          · exact absurd h1 hbne
          · refine ⟨by decide, ?_⟩
            change b.toZMod * (VestaFp.rootOfUnity.toZMod ^ (2 ^ 31)) ^ 1 = 1
            rw [pow_one, rootOfUnity_pow_2_31, hm1]
            ring
    · simp only [hk1, ↓reduceDIte]
      by_cases hb1 : (b == VestaFp.one) = true
      · simp only [hb1, ↓reduceIte]
        have hbe : b = 1 := beq_iff_eq.mp hb1
        subst hbe
        refine ⟨Nat.two_pow_pos k, ?_⟩
        change (1 : VestaFp).toZMod * _ ^ 0 = 1
        rw [toZMod_one, pow_zero, mul_one]
      · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
        set m := k / 2
        set r := k - m
        have hm_lt : m < k := by omega
        have hr_lt : r < k := by omega
        have hmr : m + r = k := by omega
        set bHi := VestaFp.sqrN b r
        have hbHi_pow : bHi.toZMod ^ (2 ^ m) = 1 := by
          dsimp only [bHi]
          rw [toZMod_sqrN, ← pow_mul, ← pow_add, show r + m = k by omega, hb]
        obtain ⟨heLo_lt, heLo_eq⟩ := ih m hm_lt bHi (by omega) hbHi_pow
        set eLo := VestaFp.tonelliDlog bHi m
        set b' := if eLo == 0 then b else VestaFp.mulRootPow b (32 - k) eLo m
        have hb'_eq : b'.toZMod =
            b.toZMod * (VestaFp.rootOfUnity.toZMod ^ (2 ^ (32 - k))) ^ eLo.toNat := by
          dsimp only [b']
          by_cases h0 : (eLo == 0) = true
          · simp only [h0, ↓reduceIte]
            have he0 : eLo.toNat = 0 := by
              have := beq_iff_eq.mp h0; rw [this]; rfl
            rw [he0, pow_zero, mul_one]
          · simp only [h0, Bool.false_eq_true, ↓reduceIte]
            rw [toZMod_mulRootPow b (32 - k) eLo m (by omega), Nat.mod_eq_of_lt heLo_lt]
        have hb'_pow : b'.toZMod ^ (2 ^ r) = 1 := by
          rw [hb'_eq, mul_pow, ← pow_mul, ← pow_mul,
            show 2 ^ (32 - k) * (eLo.toNat * 2 ^ r) = 2 ^ (32 - m) * eLo.toNat by
              calc
                2 ^ (32 - k) * (eLo.toNat * 2 ^ r) = (2 ^ (32 - k) * 2 ^ r) * eLo.toNat := by ring
                _ = 2 ^ (32 - k + r) * eLo.toNat := by rw [← pow_add]
                _ = 2 ^ (32 - m) * eLo.toNat := by congr 2; omega,
            pow_mul]
          have hbHi_val : b.toZMod ^ (2 ^ r) = bHi.toZMod := (toZMod_sqrN b r).symm
          rw [hbHi_val]
          exact heLo_eq
        obtain ⟨heHi_lt, heHi_eq⟩ := ih r hr_lt b' (by omega) hb'_pow
        set eHi := VestaFp.tonelliDlog b' r
        have hcomb : (eLo ||| (eHi <<< m.toUInt32)).toNat = eLo.toNat + eHi.toNat * 2 ^ m :=
          uint32_or_shl_toNat (by omega) heLo_lt heHi_lt
        refine ⟨?_, ?_⟩
        · rw [hcomb]
          calc
            eLo.toNat + eHi.toNat * 2 ^ m
                < 2 ^ m + eHi.toNat * 2 ^ m := Nat.add_lt_add_right heLo_lt _
            _ = (1 + eHi.toNat) * 2 ^ m := by ring
            _ ≤ 2 ^ r * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
            _ = 2 ^ (r + m) := (pow_add 2 r m).symm
            _ = 2 ^ k := by rw [show r + m = k by omega]
        · rw [hcomb, pow_add, ← mul_assoc, ← hb'_eq, ← pow_mul,
            show 2 ^ (32 - k) * (eHi.toNat * 2 ^ m) = 2 ^ (32 - r) * eHi.toNat by
              calc
                2 ^ (32 - k) * (eHi.toNat * 2 ^ m) = (2 ^ (32 - k) * 2 ^ m) * eHi.toNat := by ring
                _ = 2 ^ (32 - k + m) * eHi.toNat := by rw [← pow_add]
                _ = 2 ^ (32 - r) * eHi.toNat := by congr 2; omega,
            pow_mul]
          exact heHi_eq

theorem sqrt_zero : VestaFp.sqrt 0 = some 0 := by
  unfold VestaFp.sqrt
  change (if (VestaFp.zero == VestaFp.zero) = true then some VestaFp.zero else _) = some VestaFp.zero
  simp only [beq_self_eq_true, ↓reduceIte]

theorem sqrt_sound {a r : VestaFp} (h : VestaFp.sqrt a = some r) : r * r = a := by
  unfold VestaFp.sqrt at h
  by_cases ha : (a == VestaFp.zero) = true
  · simp only [ha, ↓reduceIte, Option.some.injEq] at h
    have ha0 : a = 0 := beq_iff_eq.mp ha
    subst h ha0
    exact mul_zero 0
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    generalize VestaFp.powTMinus1Div2 a = w at h
    generalize VestaFp.mul a w = x at h
    generalize VestaFp.mul x w = b at h
    by_cases hb1 : (b == VestaFp.one) = true
    · simp only [hb1, ↓reduceIte] at h
      by_cases hsq : (VestaFp.sqr x == a) = true
      · simp only [hsq, ↓reduceIte, Option.some.injEq] at h
        subst h
        rw [← sqr_eq_mul_self]
        exact beq_iff_eq.mp hsq
      · simp only [hsq, Bool.false_eq_true, ↓reduceIte] at h
        cases h
    · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h
      generalize VestaFp.tonelliDlog b 31 = e at h
      generalize VestaFp.mulRootPow x 0 e 31 = y at h
      by_cases hsq : (VestaFp.sqr y == a) = true
      · simp only [hsq, ↓reduceIte, Option.some.injEq] at h
        subst h
        rw [← sqr_eq_mul_self]
        exact beq_iff_eq.mp hsq
      · simp only [hsq, Bool.false_eq_true, ↓reduceIte] at h
        cases h

theorem sqrt_complete_of_euler {a : VestaFp}
    (ha : a = 0 ∨ a ^ ((Pasta.q - 1) / 2) = 1) : (VestaFp.sqrt a).isSome = true := by
  rcases ha with rfl | heuler
  · rw [sqrt_zero]; rfl
  · by_cases ha0 : (a == VestaFp.zero) = true
    · unfold VestaFp.sqrt
      simp only [ha0, ↓reduceIte, Option.isSome_some]
    · unfold VestaFp.sqrt
      simp only [ha0, Bool.false_eq_true, ↓reduceIte]
      set w := VestaFp.powTMinus1Div2 a
      set x := VestaFp.mul a w
      set b := VestaFp.mul x w
      have hw : w.toZMod = a.toZMod ^ (((Pasta.q - 1) / 2 ^ 32 - 1) / 2) :=
        toZMod_powTMinus1Div2 a
      have hx : x.toZMod = a.toZMod * w.toZMod := toZMod_mul a w
      have hb : b.toZMod = x.toZMod * w.toZMod := toZMod_mul x w
      have hx_sq : x.toZMod ^ 2 = a.toZMod * b.toZMod := by
        rw [hb, hx]; ring
      have hb_pow_t : b.toZMod = a.toZMod ^ ((Pasta.q - 1) / 2 ^ 32) := by
        rw [hb, hx, hw]
        have hdecomp : 1 + ((Pasta.q - 1) / 2 ^ 32 - 1) / 2 + ((Pasta.q - 1) / 2 ^ 32 - 1) / 2 =
            (Pasta.q - 1) / 2 ^ 32 := by decide
        calc
          a.toZMod * a.toZMod ^ (((Pasta.q - 1) / 2 ^ 32 - 1) / 2) *
              a.toZMod ^ (((Pasta.q - 1) / 2 ^ 32 - 1) / 2)
              = a.toZMod ^ (1 + ((Pasta.q - 1) / 2 ^ 32 - 1) / 2 + ((Pasta.q - 1) / 2 ^ 32 - 1) / 2) := by
                rw [pow_add, pow_add, pow_one]
          _ = a.toZMod ^ ((Pasta.q - 1) / 2 ^ 32) := by rw [hdecomp]
      have hb_order : b.toZMod ^ (2 ^ 31) = 1 := by
        rw [hb_pow_t, ← pow_mul]
        have hexp : (Pasta.q - 1) / 2 ^ 32 * 2 ^ 31 = (Pasta.q - 1) / 2 := by decide
        rw [hexp, ← toZMod_pow_nat, heuler, toZMod_one]
      by_cases hb1 : (b == VestaFp.one) = true
      · simp only [hb1, ↓reduceIte]
        have hb_eq : b.toZMod = 1 := by
          have := beq_iff_eq.mp hb1
          rw [this]; exact toZMod_one
        have hsqr : VestaFp.sqr x = a :=
          toZMod_injective (by rw [toZMod_sqr, hx_sq, hb_eq, mul_one])
        simp [hsqr]
      · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨he_lt, he_eq⟩ := tonelliDlog_spec b 31 (by omega) hb_order
        set e := VestaFp.tonelliDlog b 31
        set y := VestaFp.mulRootPow x 0 e 31
        have hy : y.toZMod = x.toZMod * VestaFp.rootOfUnity.toZMod ^ e.toNat := by
          dsimp only [y]
          rw [toZMod_mulRootPow x 0 e 31 (by omega), pow_zero, pow_one, Nat.mod_eq_of_lt he_lt]
        have hy_sq : y.toZMod ^ 2 = a.toZMod := by
          rw [hy, mul_pow, hx_sq, mul_assoc, ← pow_mul, mul_comm e.toNat 2, pow_mul]
          have h32 : (2 ^ (32 - 31) : ℕ) = 2 := by norm_num
          rw [h32] at he_eq
          rw [he_eq, mul_one]
        have hsqr : VestaFp.sqr y = a :=
          toZMod_injective (by rw [toZMod_sqr, hy_sq])
        simp [hsqr]

theorem exists_sq_iff_euler (a : VestaFp) :
    (∃ y : VestaFp, y * y = a) ↔ a = 0 ∨ a ^ ((Pasta.q - 1) / 2) = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    by_cases hy : y = 0
    · left; subst hy; exact mul_zero 0
    · right
      apply toZMod_injective
      rw [toZMod_pow_nat, toZMod_mul, ← sq, ← pow_mul, toZMod_one]
      have hexp : 2 * ((Pasta.q - 1) / 2) = Pasta.q - 1 := by decide
      rw [hexp]
      have hy_ne : y.toZMod ≠ 0 := fun hz =>
        hy (toZMod_injective (by rw [hz]; exact toZMod_zero.symm))
      exact ZMod.pow_card_sub_one_eq_one hy_ne
  · intro heuler
    have hsome := sqrt_complete_of_euler heuler
    cases hs : VestaFp.sqrt a with
    | none => rw [hs] at hsome; cases hsome
    | some r => exact ⟨r, sqrt_sound hs⟩

theorem sqrt_isSome_iff (a : VestaFp) :
    (VestaFp.sqrt a).isSome = true ↔ ∃ y : VestaFp, y * y = a := by
  constructor
  · intro h
    cases hs : VestaFp.sqrt a with
    | none => rw [hs] at h; cases h
    | some r => exact ⟨r, sqrt_sound hs⟩
  · intro hex
    exact sqrt_complete_of_euler ((exists_sq_iff_euler a).mp hex)

theorem isSquare_iff (a : VestaFp) :
    VestaFp.isSquare a = true ↔ ∃ y : VestaFp, y * y = a :=
  sqrt_isSome_iff a

theorem sqrt_eq_none_iff (a : VestaFp) :
    VestaFp.sqrt a = none ↔ ∀ y : VestaFp, y * y ≠ a := by
  cases hs : VestaFp.sqrt a with
  | none =>
    simp only [true_iff]
    intro y hy
    have hsome := (sqrt_isSome_iff a).mpr ⟨y, hy⟩
    rw [hs] at hsome
    cases hsome
  | some r =>
    simp only [Option.some_ne_none, false_iff, not_forall, not_not]
    exact ⟨r, sqrt_sound hs⟩

theorem sqrtCanonical_zero : VestaFp.sqrtCanonical 0 = some 0 := by
  unfold VestaFp.sqrtCanonical
  rw [sqrt_zero]
  have h0 : (0 : VestaFp).isEven = true := by
    rw [isEven_iff]
    have h := congrArg ZMod.val toZMod_zero
    unfold toZMod at h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (VestaFp.toNat_lt _), ZMod.val_zero] at h
    rw [h]
  simp [h0]

theorem sqrtCanonical_sound {a r : VestaFp} (h : VestaFp.sqrtCanonical a = some r) :
    r * r = a ∧ r.toNat % 2 = 0 := by
  unfold VestaFp.sqrtCanonical at h
  cases hs : VestaFp.sqrt a with
  | none => rw [hs] at h; cases h
  | some y =>
    rw [hs] at h
    injection h with hr
    subst hr
    have hy : y * y = a := sqrt_sound hs
    cases he : y.isEven
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, (isEven_iff _).mp (isEven_neg_of_isEven_false he)⟩
      apply toZMod_injective
      rw [toZMod_mul, toZMod_neg, neg_mul_neg, ← toZMod_mul, hy]
    · simp only [↓reduceIte]
      exact ⟨hy, (isEven_iff y).mp he⟩

theorem sqrtCanonical_isSome_iff (a : VestaFp) :
    (VestaFp.sqrtCanonical a).isSome = true ↔ ∃ y : VestaFp, y * y = a := by
  unfold VestaFp.sqrtCanonical
  cases hs : VestaFp.sqrt a with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    exact (sqrt_eq_none_iff a).mp hs
  | some y =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨y, sqrt_sound hs⟩

theorem sqrtCanonical_eq_some_of_sq {a r : VestaFp} (hsq : r * r = a) (heven : r.toNat % 2 = 0) :
    VestaFp.sqrtCanonical a = some r := by
  have hsome := (sqrtCanonical_isSome_iff a).mpr ⟨r, hsq⟩
  cases hc : VestaFp.sqrtCanonical a with
  | none => rw [hc] at hsome; cases hsome
  | some y =>
    obtain ⟨hy_sq, hy_even⟩ := sqrtCanonical_sound hc
    have hzm : y.toZMod * y.toZMod = r.toZMod * r.toZMod := by
      rw [← toZMod_mul, ← toZMod_mul, hy_sq, hsq]
    rcases zmod_sq_eq_sq_iff.mp hzm with heq | hneg
    · have hyr : y = r := toZMod_injective heq
      subst hyr; rfl
    · by_cases hr0 : r = 0
      · subst hr0
        have hy0 : y = 0 := toZMod_injective (by rw [hneg, toZMod_zero, neg_zero])
        subst hy0; rfl
      · have hy_neg : y = VestaFp.neg r := toZMod_injective (by rw [hneg, toZMod_neg])
        have hodd := toNat_neg_mod_two_of_ne_zero hr0
        rw [← hy_neg, hy_even, heven] at hodd
        omega

theorem sqrtCanonical_eq_some_iff (a r : VestaFp) :
    VestaFp.sqrtCanonical a = some r ↔ r * r = a ∧ r.toNat % 2 = 0 :=
  ⟨sqrtCanonical_sound, fun ⟨hsq, heven⟩ => sqrtCanonical_eq_some_of_sq hsq heven⟩

theorem sqrtCanonical_eq_none_iff (a : VestaFp) :
    VestaFp.sqrtCanonical a = none ↔ ∀ y : VestaFp, y * y ≠ a := by
  unfold VestaFp.sqrtCanonical
  cases hs : VestaFp.sqrt a with
  | none =>
    simp only [true_iff]
    exact (sqrt_eq_none_iff a).mp hs
  | some y =>
    simp only [Option.some_ne_none, false_iff, not_forall, not_not]
    exact ⟨y, sqrt_sound hs⟩

end VestaFp

end Lurk
