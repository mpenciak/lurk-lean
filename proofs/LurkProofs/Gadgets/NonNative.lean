module

public import LurkProofs.Field
public import LurkProofs.Compiler
public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Bits
public import LurkProofs.Gadgets.IsEqual
public import Lurk.Gadgets.NonNative
import Mathlib.Tactic.Linarith

/-!
# Verification of non-native multi-limb integer and modular arithmetic

Proves:
1. Native `Limbs` / `Nat` arithmetic laws: `limbsToNat_lt`, `limbsBounded_natToLimbs`,
   `limbsToNat_natToLimbs`, `limbsToNat_zeroExtend`, and the schoolbook convolution identity
   `schoolbookWeightedSum_eq_mul`.
2. `AssertSpec.Implements` for `assertRangeBits`, `assertLimbsRange`, `assertLimbsEq`, and
   `assertLimbsLessThanConst` under `2 ^ w ≤ FieldModel.modulus F`.
3. `Implements` for `limbsAdd` under `2 ^ (w + 1) ≤ modulus F`: exact `Nat` addition
   `limbsToNat w out.sum + toNat out.carry * (2^w)^k = limbsToNat w a + limbsToNat w b`.
4. `Implements` for `limbsMul` under `1 ≤ w`, `k * 2^w ≤ 2^cw`, `2 ^ (w + cw) ≤ modulus F`:
   exact `Nat` multiplication `limbsToNat w out = limbsToNat w a * limbsToNat w b`.
5. D12-compositional `Implements` for `limbsMulModLazyWith` / `limbsMulModLazy` (lazy Euclidean
   relation) and `limbsMulModWith` / `limbsMulMod` (canonical modular multiplication with
   functional `%` and `/` postconditions via `assertLimbsLessThanConst`).
6. Verification of non-native bit/field conversions (`limbsOfBits`, `limbsToField`,
   `fieldToLimbs`), modular reduction (`limbsReduceWith` / `limbsReduce`), modular addition
   (`limbsAddModWith` / `limbsAddMod`), and modular multiply-add (`limbsMulAddModWith` /
   `limbsMulAddMod`).
-/

@[expose] public section

namespace Lurk

section NativeNatLaws

variable {F : Type} [FieldModel F]

private theorem nat_mod_mul_decomp (n a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    n % a + (n / a) % b * a = n % (a * b) := by
  have hlt : n % a + (n / a) % b * a < a * b := by
    have h1 : n % a < a := Nat.mod_lt n ha
    have h2 : (n / a) % b + 1 ≤ b := Nat.mod_lt (n / a) hb
    have h3 : ((n / a) % b + 1) * a ≤ b * a := Nat.mul_le_mul_right a h2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm b a] at h3
    omega
  have heq : n = (a * b) * ((n / a) / b) + (n % a + (n / a) % b * a) := by
    have h1 := Nat.div_add_mod n a
    have h2 := Nat.div_add_mod (n / a) b
    calc n = a * (n / a) + n % a := h1.symm
      _ = a * (b * ((n / a) / b) + (n / a) % b) + n % a := by rw [h2]
      _ = (a * b) * ((n / a) / b) + (n % a + (n / a) % b * a) := by ring
  conv_rhs => rw [heq]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem limbsToNatAux_lt (w : Nat) {k : Nat} (xs : Vector F k) :
    ∀ (m : Nat) (hm : m ≤ k),
      (∀ i (hi : i < m), FieldModel.toNat xs[i] < 2 ^ w) →
      limbsToNatAux w xs m hm < (2 ^ w) ^ m
  | 0, _, _ => by simp [limbsToNatAux]
  | m + 1, hm, hbd => by
    simp only [limbsToNatAux, FieldModel.primeField_toNat]
    have hprev := limbsToNatAux_lt w xs m (Nat.le_of_succ_le hm)
      (fun i hi => hbd i (Nat.lt_succ_of_lt hi))
    have hm_lt : FieldModel.toNat xs[m] < 2 ^ w := hbd m (Nat.lt_succ_self m)
    have hmul : FieldModel.toNat xs[m] * (2 ^ w) ^ m + (2 ^ w) ^ m ≤ (2 ^ w) ^ (m + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm ((2 ^ w) ^ m) (2 ^ w)]
      have hle : FieldModel.toNat xs[m] + 1 ≤ 2 ^ w := hm_lt
      calc FieldModel.toNat xs[m] * (2 ^ w) ^ m + (2 ^ w) ^ m
          = (FieldModel.toNat xs[m] + 1) * (2 ^ w) ^ m := by ring
        _ ≤ 2 ^ w * (2 ^ w) ^ m := Nat.mul_le_mul_right _ hle
    omega

theorem limbsToNat_lt {w k : Nat} {x : Limbs k F} (hx : limbsBounded w x) :
    limbsToNat w x < (2 ^ w) ^ k :=
  limbsToNatAux_lt w x.limbs k (Nat.le_refl k) fun i hi => by
    simpa [limbsBounded, FieldModel.primeField_toNat] using hx i hi

theorem limbsBounded_natToLimbs {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) (n : Nat) :
    limbsBounded w (natToLimbs (F := F) k w n) := by
  intro i hi
  simp only [natToLimbs, Vector.getElem_ofFn, FieldModel.primeField_toNat]
  have hmod_lt : (n / (2 ^ w) ^ i) % 2 ^ w < 2 ^ w :=
    Nat.mod_lt _ (Nat.two_pow_pos w)
  rw [FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hmod_lt hw)]
  exact hmod_lt

theorem limbsToNatAux_natToLimbs {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) (n : Nat) :
    ∀ (m : Nat) (hm : m ≤ k),
      limbsToNatAux w (natToLimbs (F := F) k w n).limbs m hm = n % (2 ^ w) ^ m
  | 0, _ => by simp [limbsToNatAux, Nat.mod_one]
  | m + 1, hm => by
    simp only [limbsToNatAux, FieldModel.primeField_toNat]
    rw [limbsToNatAux_natToLimbs hw n m (Nat.le_of_succ_le hm)]
    simp only [natToLimbs, Vector.getElem_ofFn]
    have hmod_lt : (n / (2 ^ w) ^ m) % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    rw [FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hmod_lt hw)]
    rw [Nat.pow_succ]
    exact nat_mod_mul_decomp n ((2 ^ w) ^ m) (2 ^ w)
      (Nat.pow_pos (Nat.two_pow_pos w)) (Nat.two_pow_pos w)

theorem limbsToNat_natToLimbs {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F)
    {n : Nat} (hn : n < (2 ^ w) ^ k) :
    limbsToNat w (natToLimbs (F := F) k w n) = n := by
  unfold limbsToNat
  rw [limbsToNatAux_natToLimbs hw n k (Nat.le_refl k), Nat.mod_eq_of_lt hn]

theorem limbsBounded_zeroExtend {w k : Nat} {x : Limbs k F} (hx : limbsBounded w x) :
    limbsBounded w (limbsZeroExtend x) := by
  intro i hi
  simp only [limbsZeroExtend, Vector.getElem_ofFn, FieldModel.primeField_toNat]
  split_ifs with hik
  · simpa [limbsBounded, FieldModel.primeField_toNat] using hx i hik
  · simp [Nat.two_pow_pos w]

theorem limbsToNatAux_zeroExtend_le (w : Nat) {k : Nat} (x : Limbs k F) :
    ∀ (m : Nat) (hm : m ≤ k),
      limbsToNatAux w (limbsZeroExtend x).limbs m (by omega) = limbsToNatAux w x.limbs m hm
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [limbsToNatAux, FieldModel.primeField_toNat]
    rw [limbsToNatAux_zeroExtend_le w x m (Nat.le_of_succ_le hm)]
    have hmk : m < k := hm
    have hget : (limbsZeroExtend x).limbs[m] = x.limbs[m] := by
      simp [limbsZeroExtend, hmk]
    rw [hget]

theorem limbsToNatAux_zeroExtend_ge (w : Nat) {k : Nat} (x : Limbs k F) :
    ∀ (m : Nat) (_hge : k ≤ m) (hm : m ≤ 2 * k),
      limbsToNatAux w (limbsZeroExtend x).limbs m hm = limbsToNat w x
  | 0, hge, _ => by
    have hk : k = 0 := by omega
    subst hk
    rfl
  | m + 1, _hge, hm => by
    by_cases hkm : k ≤ m
    · simp only [limbsToNatAux, FieldModel.primeField_toNat]
      have hnot : ¬ (m < k) := by omega
      have hget : (limbsZeroExtend x).limbs[m] = 0 := by
        simp [limbsZeroExtend, hnot]
      rw [hget, FieldModel.toNat_zero, zero_mul, Nat.add_zero]
      exact limbsToNatAux_zeroExtend_ge w x m hkm (Nat.le_of_succ_le hm)
    · have heq : m + 1 = k := by omega
      subst heq
      exact limbsToNatAux_zeroExtend_le w x (m + 1) (Nat.le_refl _)

theorem limbsToNat_zeroExtend (w : Nat) {k : Nat} (x : Limbs k F) :
    limbsToNat w (limbsZeroExtend x) = limbsToNat w x :=
  limbsToNatAux_zeroExtend_ge w x (2 * k) (by omega) (Nat.le_refl _)

@[simp] theorem evalShape_limbsConst {k : Nat} (env : Env F) (x : Limbs k F) :
    evalShape (In := Limbs k) env (limbsConst x) = x := by
  cases x with
  | mk v =>
    simp only [evalShape_limbs, limbsConst]
    congr 1
    apply Vector.ext
    intro i hi
    simp

theorem limbsToNatAux_push (w : Nat) {m : Nat} (v : Vector F m) (s : F) :
    ∀ (j : Nat) (hj : j ≤ m),
      limbsToNatAux w (v.push s) j (Nat.le_succ_of_le hj) = limbsToNatAux w v j hj
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [limbsToNatAux, FieldModel.primeField_toNat]
    rw [limbsToNatAux_push w v s j (Nat.le_of_succ_le hj)]
    have hjm : j < m := hj
    simp [Vector.getElem_push_lt hjm]

theorem limbsToNat_push (w : Nat) {m : Nat} (v : Vector F m) (s : F) :
    limbsToNatAux w (v.push s) (m + 1) (Nat.le_refl _) =
      limbsToNatAux w v m (Nat.le_refl _) + FieldModel.toNat s * (2 ^ w) ^ m := by
  simp only [limbsToNatAux, FieldModel.primeField_toNat, Vector.getElem_push_eq]
  rw [limbsToNatAux_push w v s m (Nat.le_refl m)]

/-! ## Schoolbook convolution sum laws -/

/-- Weighted sum of the first `n` schoolbook columns (`∑_{t=0}^{n-1} col_t * (2^w)^t`). -/
def schoolbookWeightedSum (w : Nat) {k : Nat} (a b : Limbs k F) : Nat → Nat
  | 0 => 0
  | n + 1 => schoolbookWeightedSum w a b n + schoolbookColNat a b n * (2 ^ w) ^ n

/-- Weighted sum over `t < n` with column sum truncated to `i < m`. -/
private def schoolbookWeightedSumAux (w : Nat) {k : Nat} (a b : Vector F k) (m : Nat)
    (hm : m ≤ k) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    schoolbookWeightedSumAux w a b m hm n + schoolbookColNatAux a b n m hm * (2 ^ w) ^ n

private theorem schoolbookWeightedSumAux_full (w : Nat) {k : Nat} (a b : Limbs k F) :
    ∀ n, schoolbookWeightedSumAux w a.limbs b.limbs k (Nat.le_refl k) n =
      schoolbookWeightedSum w a b n
  | 0 => rfl
  | n + 1 => by
    simp only [schoolbookWeightedSumAux, schoolbookWeightedSum, schoolbookColNat]
    rw [schoolbookWeightedSumAux_full w a b n]

private theorem schoolbookWeightedSumAux_zero_m (w : Nat) {k : Nat} (a b : Vector F k) :
    ∀ n, schoolbookWeightedSumAux w a b 0 (Nat.zero_le k) n = 0
  | 0 => rfl
  | n + 1 => by
    simp only [schoolbookWeightedSumAux, schoolbookColNatAux, zero_mul, Nat.add_zero]
    exact schoolbookWeightedSumAux_zero_m w a b n

private theorem schoolbookRow_le (w : Nat) {k : Nat} (a b : Vector F k) (m : Nat) (hmk : m < k) :
    ∀ (n : Nat), n ≤ m →
      schoolbookWeightedSumAux w a b (m + 1) hmk n =
        schoolbookWeightedSumAux w a b m (Nat.le_of_succ_le hmk) n
  | 0, _ => rfl
  | n + 1, hnm => by
    simp only [schoolbookWeightedSumAux, schoolbookColNatAux]
    have hnot : ¬ (m ≤ n ∧ n - m < k) := by omega
    simp only [hnot, ↓reduceDIte]
    rw [schoolbookRow_le w a b m hmk n (by omega)]

private theorem schoolbookRow_mid (w : Nat) {k : Nat} (a b : Vector F k) (m : Nat) (hmk : m < k) :
    ∀ (j : Nat) (hj : j ≤ k),
      schoolbookWeightedSumAux w a b (m + 1) hmk (m + j) =
        schoolbookWeightedSumAux w a b m (Nat.le_of_succ_le hmk) (m + j) +
          FieldModel.toNat a[m] * (2 ^ w) ^ m * limbsToNatAux w b j hj
  | 0, _ => by
    simp only [Nat.add_zero, limbsToNatAux, mul_zero]
    exact schoolbookRow_le w a b m hmk m (Nat.le_refl m)
  | j + 1, hj => by
    have ih := schoolbookRow_mid w a b m hmk j (Nat.le_of_succ_le hj)
    have hstep : m + (j + 1) = (m + j) + 1 := by omega
    rw [hstep]
    simp only [schoolbookWeightedSumAux, schoolbookColNatAux, limbsToNatAux,
      FieldModel.primeField_toNat]
    have hcond : m ≤ m + j ∧ (m + j) - m < k := by omega
    simp only [hcond, and_self, ↓reduceDIte]
    have hbIdx : b[m + j - m]'(hcond.2) = b[j]'hj := by
      congr 1; omega
    rw [hbIdx, ih, Nat.pow_add]
    ring

private theorem schoolbookRow_ge (w : Nat) {k : Nat} (a b : Vector F k) (m : Nat) (hmk : m < k) :
    ∀ (n : Nat), m + k ≤ n →
      schoolbookWeightedSumAux w a b (m + 1) hmk n =
        schoolbookWeightedSumAux w a b m (Nat.le_of_succ_le hmk) n +
          FieldModel.toNat a[m] * (2 ^ w) ^ m * limbsToNatAux w b k (Nat.le_refl k)
  | 0, hge => by omega
  | n + 1, hge => by
    by_cases hmk_le : m + k ≤ n
    · simp only [schoolbookWeightedSumAux, schoolbookColNatAux]
      have hnot : ¬ (m ≤ n ∧ n - m < k) := by omega
      simp only [hnot, ↓reduceDIte]
      rw [schoolbookRow_ge w a b m hmk n hmk_le]
      ring
    · have heq : n + 1 = m + k := by omega
      rw [heq]
      exact schoolbookRow_mid w a b m hmk k (Nat.le_refl k)

private theorem schoolbookWeightedSumAux_eq_mul (w : Nat) {k : Nat} (a b : Vector F k) :
    ∀ (m : Nat) (hm : m ≤ k),
      schoolbookWeightedSumAux w a b m hm (2 * k) =
        limbsToNatAux w a m hm * limbsToNatAux w b k (Nat.le_refl k)
  | 0, _ => by
    simp only [limbsToNatAux, zero_mul]
    exact schoolbookWeightedSumAux_zero_m w a b (2 * k)
  | m + 1, hm => by
    have hmk : m < k := hm
    rw [schoolbookRow_ge w a b m hmk (2 * k) (by omega),
        schoolbookWeightedSumAux_eq_mul w a b m (Nat.le_of_succ_le hm)]
    simp only [limbsToNatAux, FieldModel.primeField_toNat]
    ring

theorem schoolbookWeightedSum_eq_mul (w : Nat) {k : Nat} (a b : Limbs k F) :
    schoolbookWeightedSum w a b (2 * k) = limbsToNat w a * limbsToNat w b := by
  rw [← schoolbookWeightedSumAux_full]
  exact schoolbookWeightedSumAux_eq_mul w a.limbs b.limbs k (Nat.le_refl k)

theorem schoolbookColNatAux_le {w k : Nat} {a b : Limbs k F}
    (ha : limbsBounded w a) (hb : limbsBounded w b) (t : Nat) :
    ∀ (m : Nat) (hm : m ≤ k),
      schoolbookColNatAux a.limbs b.limbs t m hm ≤ m * (2 ^ w - 1) ^ 2
  | 0, _ => by simp [schoolbookColNatAux]
  | m + 1, hm => by
    simp only [schoolbookColNatAux, FieldModel.primeField_toNat]
    have ih := schoolbookColNatAux_le ha hb t m (Nat.le_of_succ_le hm)
    split_ifs with hcond
    · have ha_le : FieldModel.toNat a.limbs[m] ≤ 2 ^ w - 1 := by
        have := ha m hm; simp only [FieldModel.primeField_toNat] at this; omega
      have hb_le : FieldModel.toNat b.limbs[t - m] ≤ 2 ^ w - 1 := by
        have := hb (t - m) hcond.2; simp only [FieldModel.primeField_toNat] at this; omega
      have hmul : FieldModel.toNat a.limbs[m] * FieldModel.toNat b.limbs[t - m] ≤ (2 ^ w - 1) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul ha_le hb_le
      calc schoolbookColNatAux a.limbs b.limbs t m (Nat.le_of_succ_le hm) +
            FieldModel.toNat a.limbs[m] * FieldModel.toNat b.limbs[t - m]
          ≤ m * (2 ^ w - 1) ^ 2 + (2 ^ w - 1) ^ 2 := Nat.add_le_add ih hmul
        _ = (m + 1) * (2 ^ w - 1) ^ 2 := by ring
    · exact Nat.le_trans ih (Nat.mul_le_mul_right _ (Nat.le_succ m))

theorem schoolbookColNat_le {w k : Nat} {a b : Limbs k F}
    (ha : limbsBounded w a) (hb : limbsBounded w b) (t : Nat) :
    schoolbookColNat a b t ≤ k * (2 ^ w - 1) ^ 2 :=
  schoolbookColNatAux_le ha hb t k (Nat.le_refl k)

/-- Combined column + carry upper bound: under `1 ≤ w` and `k * 2^w ≤ 2^cw`, any schoolbook column
plus a `cw`-bit carry is strictly less than `2^(w + cw)`. -/
theorem schoolbook_col_carry_lt {w cw k col c : Nat}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw)
    (hcol : col ≤ k * (2 ^ w - 1) ^ 2) (hc : c < 2 ^ cw) :
    col + c < 2 ^ (w + cw) := by
  have h2w : 2 ≤ 2 ^ w := by
    have h1 : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw1
    simpa using h1
  have hk_le : k ≤ 2 ^ cw := by
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * 2 ^ w := Nat.mul_le_mul_left k (by omega)
      _ ≤ 2 ^ cw := hcw
  have hsq : k * (2 ^ w - 1) ^ 2 + 2 ^ cw ≤ 2 ^ cw * 2 ^ w := by
    set B := 2 ^ w
    have hB : 2 ≤ B := h2w
    have hsub1 : B - 1 = (B - 2) + 1 := by omega
    have hsub2 : (B - 2) + 2 = B := by omega
    have h1 : (B - 1) ^ 2 = B * (B - 2) + 1 := by
      have htmp : ((B - 2) + 1) ^ 2 = ((B - 2) + 2) * (B - 2) + 1 := by ring
      rw [hsub1, htmp, hsub2]
    rw [h1, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    have h2 : k * B * (B - 2) ≤ 2 ^ cw * (B - 2) := Nat.mul_le_mul_right _ hcw
    have h3 : 2 ^ cw * (B - 2) + 2 ^ cw + 2 ^ cw = 2 ^ cw * B := by
      calc 2 ^ cw * (B - 2) + 2 ^ cw + 2 ^ cw
          = 2 ^ cw * ((B - 2) + 2) := by ring
        _ = 2 ^ cw * B := by rw [hsub2]
    omega
  rw [Nat.pow_add, Nat.mul_comm]
  omega

/-- Standard non-native quotient bound: if `a < m` and `b < (2^w)^k`, then `(a * b) / m < (2^w)^k`. -/
theorem mul_div_lt_of_lt_mod {w k a b m : Nat}
    (ha : a < m) (hb : b < (2 ^ w) ^ k) (hm : 0 < m) :
    (a * b) / m < (2 ^ w) ^ k := by
  rw [Nat.div_lt_iff_lt_mul hm, Nat.mul_comm ((2 ^ w) ^ k) m]
  have h1 : a * b ≤ a * (2 ^ w) ^ k := Nat.mul_le_mul_left a (Nat.le_of_lt hb)
  have h2 : a * (2 ^ w) ^ k < m * (2 ^ w) ^ k :=
    Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (Nat.two_pow_pos w))
  omega

end NativeNatLaws

section RangeAndEqProofs

variable {F H : Type} [FieldModel F]

/-! ## `assertRangeBits` -/

/-- `AssertSpec` for `assertRangeBits w`: enforces `toNat x < 2 ^ w`. -/
def assertRangeBitsSpec (w : Nat) : AssertSpec F H Single where
  prop x := FieldModel.toNat x < 2 ^ w

theorem assertRangeBits_sound {w : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertRangeBitsSpec (F := F) (H := H) w).Sound (assertRangeBits w) := by
  intro n env x _ hc
  circuit_simp [assertRangeBits] at hc
  have htb := toBits_sound_canonical (F := F) (H := H) w hw n env x trivial hc
  simpa [toBitsCanonicalSpec, assertRangeBitsSpec] using htb.2.1

theorem assertRangeBits_complete {w : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertRangeBitsSpec (F := F) (H := H) w).Complete (assertRangeBits w) := by
  intro n h env x _ hprop _ hh
  simp only [assertRangeBitsSpec, evalShape_single] at hprop
  circuit_simp [assertRangeBits] at hh ⊢
  exact toBits_complete (F := F) (H := H) w hw n h env x trivial
    (by simpa [toBitsSpec] using hprop) hh

theorem assertRangeBits_implements {w : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertRangeBitsSpec (F := F) (H := H) w).Implements (assertRangeBits w) :=
  ⟨assertRangeBits_sound hw, assertRangeBits_complete hw⟩

/-! ## `assertLimbsRange` -/

/-- `AssertSpec` for `assertLimbsRange w`: enforces `limbsBounded w x`. -/
def assertLimbsRangeSpec (w : Nat) {k : Nat} : AssertSpec F H (Limbs k) where
  prop x := limbsBounded w x

theorem assertLimbsRange_sound {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertLimbsRangeSpec (F := F) (H := H) (k := k) w).Sound (assertLimbsRange w) := by
  intro n env x _ hc
  circuit_simp [assertLimbsRange] at hc
  intro i hi
  obtain ⟨m, hm⟩ := Circuit.constraintsHold_forVec_get env n x.limbs (assertRangeBits w) hc i hi
  simpa [assertRangeBitsSpec, evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using
    assertRangeBits_sound (H := H) hw m env x.limbs[i] trivial hm

theorem assertLimbsRange_complete {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertLimbsRangeSpec (F := F) (H := H) (k := k) w).Complete (assertLimbsRange w) := by
  intro n h env x _ hprop _ hh
  simp only [assertLimbsRangeSpec, limbsBounded, evalShape_limbs, Vector.getElem_map,
    FieldModel.primeField_toNat] at hprop
  circuit_simp [assertLimbsRange] at hh ⊢
  refine Circuit.constraintsHold_forVec_of_honest h env n x.limbs (assertRangeBits w) hh
    fun i _ m hhm => ?_
  exact assertRangeBits_complete (H := H) hw m h env x.limbs[i] trivial (hprop i _) trivial hhm

theorem assertLimbsRange_implements {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertLimbsRangeSpec (F := F) (H := H) (k := k) w).Implements (assertLimbsRange w) :=
  ⟨assertLimbsRange_sound hw, assertLimbsRange_complete hw⟩

/-! ## `assertLimbsEq` -/

/-- `AssertSpec` for `assertLimbsEq`: enforces limb-wise equality `a = b`. -/
def assertLimbsEqSpec {k : Nat} : AssertSpec F H (Both (Limbs k) (Limbs k)) where
  prop ab := ab.1 = ab.2

theorem assertLimbsEq_sound {k : Nat} :
    (assertLimbsEqSpec (F := F) (H := H) (k := k)).Sound (fun ab => assertLimbsEq ab.1 ab.2) := by
  intro n env ab _ hc
  circuit_simp [assertLimbsEq] at hc
  simp only [assertLimbsEqSpec, evalShape_both, evalShape_limbs]
  congr 1
  apply Vector.ext
  intro i hi
  obtain ⟨_, hm⟩ := Circuit.constraintsHold_forVec_get env n
    (Vector.ofFn fun j : Fin k => (ab.1.limbs[j], ab.2.limbs[j])) _ hc i hi
  circuit_simp [assertEq, eq_constraint_iff] at hm
  simpa [Vector.getElem_map] using hm

theorem assertLimbsEq_complete {k : Nat} :
    (assertLimbsEqSpec (F := F) (H := H) (k := k)).Complete (fun ab => assertLimbsEq ab.1 ab.2) := by
  intro n h env ab _ hprop _ hh
  simp only [assertLimbsEqSpec, evalShape_both, evalShape_limbs] at hprop
  circuit_simp [assertLimbsEq] at hh ⊢
  refine Circuit.constraintsHold_forVec_of_honest h env n
    (Vector.ofFn fun j : Fin k => (ab.1.limbs[j], ab.2.limbs[j])) _ hh fun i hi _ _ => ?_
  have hv := congrArg (fun x : Limbs k F => x.limbs[i]) hprop
  simp only [Vector.getElem_map] at hv
  circuit_simp [assertEq, eq_constraint_iff]
  exact hv

theorem assertLimbsEq_implements {k : Nat} :
    (assertLimbsEqSpec (F := F) (H := H) (k := k)).Implements (fun ab => assertLimbsEq ab.1 ab.2) :=
  ⟨assertLimbsEq_sound, assertLimbsEq_complete⟩

/-! ## `assertLimbsLessThanConst` -/

theorem limbsBoundedBool_eq_true {w k : Nat} {x : Limbs k F} :
    limbsBoundedBool w x = true ↔ limbsBounded w x := by
  simp only [limbsBoundedBool, Vector.all_eq_true, decide_eq_true_eq, limbsBounded,
    FieldModel.primeField_toNat]

private theorem limbsToNatAux_step_lt_iff {B xLow mLow xm mm : Nat}
    (hxLow : xLow < B) (hmLow : mLow < B) :
    xLow + xm * B < mLow + mm * B ↔ xm < mm ∨ (xm = mm ∧ xLow < mLow) := by
  constructor
  · intro hlt
    by_cases hlt_m : xm < mm
    · exact Or.inl hlt_m
    · have hge : mm ≤ xm := Nat.le_of_not_lt hlt_m
      by_cases heq_m : xm = mm
      · subst heq_m
        exact Or.inr ⟨rfl, by omega⟩
      · exfalso
        have hgt : mm + 1 ≤ xm := by omega
        have h1 : mLow + mm * B < B + mm * B := by omega
        have h2 : B + mm * B = (mm + 1) * B := by ring
        have h3 : (mm + 1) * B ≤ xm * B := Nat.mul_le_mul_right B hgt
        omega
  · rintro (hlt_m | ⟨rfl, hlt_low⟩)
    · have hle : xm + 1 ≤ mm := hlt_m
      have h1 : xLow + xm * B < B + xm * B := by omega
      have h2 : B + xm * B = (xm + 1) * B := by ring
      have h3 : (xm + 1) * B ≤ mm * B := Nat.mul_le_mul_right B hle
      omega
    · omega

private theorem isEqual_sound :
    Sound (fun xy : Pair (Lin F) => isEqual (F := F) (H := H) xy.1 xy.2) isEqualSpec := by
  intro n env xy hpre hc
  exact isEqualWith_sound (isZero_sound (F := F) (H := H)) n env xy hpre hc

private theorem isEqual_complete :
    Complete (fun xy : Pair (Lin F) => isEqual (F := F) (H := H) xy.1 xy.2) isEqualSpec := by
  intro n h env xy hpre hadv hh
  exact isEqualWith_complete (isZero_complete (F := F) (H := H)) n h env xy hpre hadv hh

/-- `AssertSpec` for `assertLimbsLessThanConst w mLimbs`: assuming `limbsBounded w x`, enforces
`limbsToNat w x < limbsToNat w mLimbs`. -/
def assertLimbsLessThanConstSpec (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    AssertSpec F H (Limbs k) where
  pre x := limbsBounded w x
  prop x := limbsToNat w x < limbsToNat w mLimbs

private theorem assertLimbsLessThanConstAux_sound {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (env : Env F) (x : Limbs k (Lin F))
    (hx : limbsBounded w (evalShape (In := Limbs k) env x)) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat),
      ConstraintsHold env ((assertLimbsLessThanConstAux (H := H) w mLimbs x m hm).ops n) →
      match (assertLimbsLessThanConstAux (H := H) w mLimbs x m hm).output n with
      | none => ¬ (limbsToNatAux w (x.limbs.map (Lin.eval env)) m hm <
          limbsToNatAux w mLimbs.limbs m hm)
      | some lt =>
          lt.eval env =
            if limbsToNatAux w (x.limbs.map (Lin.eval env)) m hm <
                limbsToNatAux w mLimbs.limbs m hm
            then 1 else 0
  | 0, _, _, _ => by
    simp [assertLimbsLessThanConstAux, limbsToNatAux]
  | m + 1, hm, n, hc => by
    have hm_le : m ≤ k := Nat.le_of_succ_le hm
    have ih := assertLimbsLessThanConstAux_sound hw hmBd env x hx m hm_le n
    set xLow := limbsToNatAux w (x.limbs.map (Lin.eval env)) m hm_le
    set mLow := limbsToNatAux w mLimbs.limbs m hm_le
    have hxLow : xLow < (2 ^ w) ^ m := limbsToNatAux_lt w _ m hm_le fun i hi => by
      have := hx i (Nat.lt_of_lt_of_le hi hm_le)
      simpa [evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using this
    have hmLow : mLow < (2 ^ w) ^ m := limbsToNatAux_lt w mLimbs.limbs m hm_le fun i hi => by
      have := hmBd i (Nat.lt_of_lt_of_le hi hm_le)
      simpa [limbsBounded, FieldModel.primeField_toNat] using this
    set xm := FieldModel.toNat (x.limbs[m].eval env)
    have hstep_iff :
        limbsToNatAux w (x.limbs.map (Lin.eval env)) (m + 1) hm <
          limbsToNatAux w mLimbs.limbs (m + 1) hm ↔
        xm < FieldModel.toNat mLimbs.limbs[m] ∨
          (xm = FieldModel.toNat mLimbs.limbs[m] ∧ xLow < mLow) := by
      simpa [limbsToNatAux, FieldModel.primeField_toNat, Vector.getElem_map, xLow, mLow, xm]
        using limbsToNatAux_step_lt_iff (xm := xm) (mm := FieldModel.toNat mLimbs.limbs[m])
          hxLow hmLow
    simp only [assertLimbsLessThanConstAux] at hc ⊢
    circuit_simp at hc ⊢
    rcases hc with ⟨hc_prev, hc_step⟩
    specialize ih hc_prev
    cases hprev : (assertLimbsLessThanConstAux (H := H) w mLimbs x m hm_le).output n with
    | none =>
      rw [hprev] at ih hc_step
      dsimp only at ih hc_step ⊢
      by_cases hmm : FieldModel.toNat mLimbs.limbs[m] = 0
      · circuit_simp [hmm]
        rw [hstep_iff, hmm]
        rintro (hlt0 | ⟨_, hlow⟩)
        · omega
        · exact ih hlow
      · circuit_simp [hmm] at hc_step ⊢
        rcases hc_step with ⟨hc_bits, hc_lt⟩
        set n1 := n + (assertLimbsLessThanConstAux (H := H) w mLimbs x m hm_le).size n
        have hbits := toBits_sound_canonical (H := H) w hw n1 env x.limbs[m] trivial hc_bits
        simp only [toBitsCanonicalSpec, evalShape_single, evalShape_vec] at hbits
        set outBits := (toBits (H := H) w x.limbs[m]).output n1
        have hlt := lessThanConst_sound (H := H) w (FieldModel.toNat mLimbs.limbs[m])
          (n1 + (toBits (H := H) w x.limbs[m]).size n1) env outBits hbits.1 hc_lt
        simp only [lessThanConstSpec, evalShape_vec, evalShape_single] at hlt
        change ((lessThanConst (H := H) w (FieldModel.toNat mLimbs.limbs[m]) outBits).output
          (n1 + (toBits (H := H) w x.limbs[m]).size n1)).eval env = _
        rw [hlt, hbits.2.2.1]
        have hfalse : ¬ (xm = FieldModel.toNat mLimbs.limbs[m] ∧ xLow < mLow) :=
          fun ⟨_, h⟩ => ih h
        simp only [hstep_iff]
        simp [xm, ih]
    | some prevLt =>
      rw [hprev] at ih hc_step
      dsimp only at ih hc_step ⊢
      circuit_simp at hc_step
      rcases hc_step with ⟨hc_eq, hc_rest⟩
      set n1 := n + (assertLimbsLessThanConstAux (H := H) w mLimbs x m hm_le).size n
      have heq_spec := isEqual_sound (F := F) (H := H) n1 env
        (x.limbs[m], .const mLimbs.limbs[m]) trivial hc_eq
      simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at heq_spec
      set eqHere := (isEqual (H := H) x.limbs[m] (.const mLimbs.limbs[m])).output n1
      have heq_iff : x.limbs[m].eval env = mLimbs.limbs[m] ↔ xm = FieldModel.toNat mLimbs.limbs[m] :=
        FieldModel.toNat_eq_iff.symm
      have heq_bool : IsBool (eqHere.eval env) := by
        rw [heq_spec]; exact IsBool.ite _
      have hprev_bool : IsBool (prevLt.eval env) := by
        rw [ih]; exact IsBool.ite _
      by_cases hmm : FieldModel.toNat mLimbs.limbs[m] = 0
      · circuit_simp [hmm] at hc_rest ⊢
        have hand := boolAnd_sound (H := H) _ env (eqHere, prevLt) ⟨heq_bool, hprev_bool⟩ hc_rest
        simp only [boolAndSpec, evalShape_both, evalShape_single] at hand
        rw [hand, heq_spec, ih]
        simp only [hstep_iff, heq_iff, hmm]
        by_cases h1 : xm = 0 <;> by_cases h2 : xLow < mLow <;> simp [h1, h2]
      · circuit_simp [hmm] at hc_rest ⊢
        rcases hc_rest with ⟨hc_and, hc_bits, hc_lt, hc_or⟩
        have hand := boolAnd_sound (H := H) _ env (eqHere, prevLt) ⟨heq_bool, hprev_bool⟩ hc_and
        simp only [boolAndSpec, evalShape_both, evalShape_single] at hand
        set tieLt := (boolAnd (H := H) eqHere prevLt).output _
        have htie_bool : IsBool (tieLt.eval env) := by
          rw [hand]; exact IsBool.ite _
        have hbits := toBits_sound_canonical (H := H) w hw _ env x.limbs[m] trivial hc_bits
        simp only [toBitsCanonicalSpec, evalShape_single, evalShape_vec] at hbits
        set outBits := (toBits (H := H) w x.limbs[m]).output _
        have hlt := lessThanConst_sound (H := H) w (FieldModel.toNat mLimbs.limbs[m]) _ env
          outBits hbits.1 hc_lt
        simp only [lessThanConstSpec, evalShape_vec, evalShape_single] at hlt
        set ltHere := (lessThanConst (H := H) w (FieldModel.toNat mLimbs.limbs[m]) outBits).output _
        have hlt_bool : IsBool (ltHere.eval env) := by
          rw [hlt]; exact IsBool.ite _
        have hor := boolOr_sound (H := H) _ env (ltHere, tieLt) ⟨hlt_bool, htie_bool⟩ hc_or
        simp only [boolOrSpec, evalShape_both, evalShape_single] at hor
        rw [hor, hlt, hand, heq_spec, ih, hbits.2.2.1]
        simp only [hstep_iff, heq_iff]
        by_cases hltm : xm < FieldModel.toNat mLimbs.limbs[m] <;>
          by_cases heqm : xm = FieldModel.toNat mLimbs.limbs[m] <;>
          by_cases hlow : xLow < mLow <;>
          simp [xm, hltm, heqm, hlow]

private theorem assertLimbsLessThanConstAux_complete {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (h : H) (env : Env F) (x : Limbs k (Lin F))
    (hx : limbsBounded w (evalShape (In := Limbs k) env x)) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat),
      Honest h env n ((assertLimbsLessThanConstAux (H := H) w mLimbs x m hm).ops n) →
      ConstraintsHold env ((assertLimbsLessThanConstAux (H := H) w mLimbs x m hm).ops n)
  | 0, _, _, _ => by simp [assertLimbsLessThanConstAux]
  | m + 1, hm, n, hh => by
    have hm_le : m ≤ k := Nat.le_of_succ_le hm
    have hx_m : FieldModel.toNat (x.limbs[m].eval env) < 2 ^ w := by
      have := hx m hm
      simpa [evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using this
    simp only [assertLimbsLessThanConstAux] at hh ⊢
    circuit_simp at hh ⊢
    simp only [Circuit.allocCount_ops] at hh
    rcases hh with ⟨hh_prev, hh_step⟩
    have hc_prev := assertLimbsLessThanConstAux_complete hw hmBd h env x hx m hm_le n hh_prev
    have hsound_prev := assertLimbsLessThanConstAux_sound hw hmBd env x hx m hm_le n hc_prev
    refine ⟨hc_prev, ?_⟩
    cases hprev : (assertLimbsLessThanConstAux (H := H) w mLimbs x m hm_le).output n with
    | none =>
      rw [hprev] at hh_step
      by_cases hmm : FieldModel.toNat mLimbs.limbs[m] = 0
      · circuit_simp [hmm]
      · circuit_simp [hmm] at hh_step ⊢
        rcases hh_step with ⟨hh_bits, hh_lt⟩
        have hc_bits := toBits_complete (H := H) w hw _ h env x.limbs[m] trivial hx_m hh_bits
        have hbits := toBits_sound_canonical (H := H) w hw _ env x.limbs[m] trivial hc_bits
        simp only [toBitsCanonicalSpec, evalShape_single, evalShape_vec] at hbits
        have hc_lt := lessThanConst_complete (H := H) w (FieldModel.toNat mLimbs.limbs[m]) _ h env
          ((toBits (H := H) w x.limbs[m]).output _) hbits.1 trivial hh_lt
        exact ⟨hc_bits, hc_lt⟩
    | some prevLt =>
      rw [hprev] at hsound_prev hh_step
      dsimp only at hsound_prev
      circuit_simp at hh_step ⊢
      simp only [Circuit.allocCount_ops] at hh_step
      rcases hh_step with ⟨hh_eq, hh_rest⟩
      set n1 := n + (assertLimbsLessThanConstAux (H := H) w mLimbs x m hm_le).size n
      have hc_eq := isEqual_complete (F := F) (H := H) n1 h env
        (x.limbs[m], .const mLimbs.limbs[m]) trivial trivial hh_eq
      have heq_spec := isEqual_sound (F := F) (H := H) n1 env
        (x.limbs[m], .const mLimbs.limbs[m]) trivial hc_eq
      simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at heq_spec
      set eqHere := (isEqual (H := H) x.limbs[m] (.const mLimbs.limbs[m])).output n1
      have heq_bool : IsBool (eqHere.eval env) := by
        rw [heq_spec]; exact IsBool.ite _
      have hprev_bool : IsBool (prevLt.eval env) := by
        rw [hsound_prev]; exact IsBool.ite _
      by_cases hmm : FieldModel.toNat mLimbs.limbs[m] = 0
      · circuit_simp [hmm] at hh_rest ⊢
        exact ⟨hc_eq, boolAnd_complete (H := H) _ h env (eqHere, prevLt)
          ⟨heq_bool, hprev_bool⟩ trivial hh_rest⟩
      · circuit_simp [hmm] at hh_rest ⊢
        simp only [Circuit.allocCount_ops] at hh_rest
        rcases hh_rest with ⟨hh_and, hh_bits, hh_lt, hh_or⟩
        set n2 := n1 + (isEqual (H := H) x.limbs[m] (.const mLimbs.limbs[m])).size n1
        have hc_and := boolAnd_complete (H := H) n2 h env (eqHere, prevLt)
          ⟨heq_bool, hprev_bool⟩ trivial hh_and
        have hand := boolAnd_sound (H := H) n2 env (eqHere, prevLt)
          ⟨heq_bool, hprev_bool⟩ hc_and
        simp only [boolAndSpec, evalShape_both, evalShape_single] at hand
        set tieLt := (boolAnd (H := H) eqHere prevLt).output n2
        have htie_bool : IsBool (tieLt.eval env) := by
          rw [hand]; exact IsBool.ite _
        set n3 := n2 + (boolAnd (H := H) eqHere prevLt).size n2
        have hc_bits := toBits_complete (H := H) w hw n3 h env x.limbs[m] trivial hx_m hh_bits
        have hbits := toBits_sound_canonical (H := H) w hw n3 env x.limbs[m] trivial hc_bits
        simp only [toBitsCanonicalSpec, evalShape_single, evalShape_vec] at hbits
        set outBits := (toBits (H := H) w x.limbs[m]).output n3
        set n4 := n3 + (toBits (H := H) w x.limbs[m]).size n3
        have hc_lt := lessThanConst_complete (H := H) w (FieldModel.toNat mLimbs.limbs[m]) n4 h env
          outBits hbits.1 trivial hh_lt
        have hlt := lessThanConst_sound (H := H) w (FieldModel.toNat mLimbs.limbs[m]) n4 env
          outBits hbits.1 hc_lt
        simp only [lessThanConstSpec, evalShape_vec, evalShape_single] at hlt
        set ltHere := (lessThanConst (H := H) w (FieldModel.toNat mLimbs.limbs[m]) outBits).output n4
        have hlt_bool : IsBool (ltHere.eval env) := by
          rw [hlt]; exact IsBool.ite _
        set n5 := n4 + (lessThanConst (H := H) w (FieldModel.toNat mLimbs.limbs[m]) outBits).size n4
        have hc_or := boolOr_complete (H := H) n5 h env (ltHere, tieLt)
          ⟨hlt_bool, htie_bool⟩ trivial hh_or
        exact ⟨hc_eq, hc_and, hc_bits, hc_lt, hc_or⟩

theorem assertLimbsLessThanConst_sound {w k : Nat} {mLimbs : Limbs k F} :
    (assertLimbsLessThanConstSpec (F := F) (H := H) w mLimbs).Sound
      (assertLimbsLessThanConst w mLimbs) := by
  intro n env x hpre hc
  simp only [assertLimbsLessThanConstSpec, evalShape_limbs] at hpre ⊢
  by_cases hmBd : limbsBounded w mLimbs
  · by_cases hw : 2 ^ w ≤ FieldModel.modulus F
    · have hmAll : limbsBoundedBool w mLimbs = true := limbsBoundedBool_eq_true.mpr hmBd
      circuit_simp [assertLimbsLessThanConst, hmAll, decide_eq_true hw] at hc
      rcases hc with ⟨hc_aux, hc_eq⟩
      have haux := assertLimbsLessThanConstAux_sound (H := H) hw hmBd env x
        (by simpa [evalShape_limbs] using hpre) k (Nat.le_refl k) n hc_aux
      cases hout : (assertLimbsLessThanConstAux (H := H) w mLimbs x k (Nat.le_refl k)).output n with
      | none =>
        rw [hout] at hc_eq
        circuit_simp [assertEq, eq_constraint_iff] at hc_eq
        exact absurd hc_eq zero_ne_one
      | some lt =>
        rw [hout] at haux hc_eq
        dsimp only at haux
        circuit_simp [assertEq, eq_constraint_iff] at hc_eq
        rw [haux] at hc_eq
        by_contra hnot
        have hnot' : ¬ (limbsToNatAux w (x.limbs.map (Lin.eval env)) k (Nat.le_refl k) <
            limbsToNatAux w mLimbs.limbs k (Nat.le_refl k)) := by
          simpa [limbsToNat] using hnot
        simp only [hnot', ↓reduceIte] at hc_eq
        exact zero_ne_one hc_eq
    · circuit_simp [assertLimbsLessThanConst, decide_eq_false hw] at hc
  · have hmFalse : limbsBoundedBool w mLimbs = false := by
      rw [Bool.eq_false_iff]; exact fun h => hmBd (limbsBoundedBool_eq_true.mp h)
    circuit_simp [assertLimbsLessThanConst, hmFalse] at hc

theorem assertLimbsLessThanConst_complete {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) :
    (assertLimbsLessThanConstSpec (F := F) (H := H) w mLimbs).Complete
      (assertLimbsLessThanConst w mLimbs) := by
  intro n h env x hpre hprop _ hh
  simp only [assertLimbsLessThanConstSpec, evalShape_limbs] at hpre hprop
  have hmAll : limbsBoundedBool w mLimbs = true := limbsBoundedBool_eq_true.mpr hmBd
  circuit_simp [assertLimbsLessThanConst, hmAll, decide_eq_true hw] at hh ⊢
  have hc_aux := assertLimbsLessThanConstAux_complete (H := H) hw hmBd h env x
    (by simpa [evalShape_limbs] using hpre) k (Nat.le_refl k) n hh.1
  have haux := assertLimbsLessThanConstAux_sound (H := H) hw hmBd env x
    (by simpa [evalShape_limbs] using hpre) k (Nat.le_refl k) n hc_aux
  refine ⟨hc_aux, ?_⟩
  cases hout : (assertLimbsLessThanConstAux (H := H) w mLimbs x k (Nat.le_refl k)).output n with
  | none =>
    rw [hout] at haux
    dsimp only at haux
    exact absurd (by simpa [limbsToNat] using hprop) haux
  | some lt =>
    rw [hout] at haux
    dsimp only at haux
    have hlt' : limbsToNatAux w (x.limbs.map (Lin.eval env)) k (Nat.le_refl k) <
        limbsToNatAux w mLimbs.limbs k (Nat.le_refl k) := by
      simpa [limbsToNat] using hprop
    circuit_simp [assertEq, eq_constraint_iff, haux, hlt']

theorem assertLimbsLessThanConst_implements {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) :
    (assertLimbsLessThanConstSpec (F := F) (H := H) w mLimbs).Implements
      (assertLimbsLessThanConst w mLimbs) :=
  ⟨assertLimbsLessThanConst_sound, assertLimbsLessThanConst_complete hw hmBd⟩

/-! ## `assertLimbsCanonical` -/

/-- `AssertSpec` for `assertLimbsCanonical w mLimbs`: enforces that `x` is a canonical residue,
i.e. `limbsBounded w x ∧ limbsToNat w x < limbsToNat w mLimbs`. -/
def assertLimbsCanonicalSpec (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    AssertSpec F H (Limbs k) where
  prop x := limbsBounded w x ∧ limbsToNat w x < limbsToNat w mLimbs

theorem assertLimbsCanonical_sound {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).Sound (assertLimbsCanonical w mLimbs) := by
  intro n env x _ hc
  circuit_simp [assertLimbsCanonical] at hc
  obtain ⟨hcR, hcL⟩ := hc
  have hbd := assertLimbsRange_sound (H := H) hw n env x trivial hcR
  simp only [assertLimbsRangeSpec] at hbd
  exact ⟨hbd, assertLimbsLessThanConst_sound _ env x hbd hcL⟩

theorem assertLimbsCanonical_complete {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) :
    (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).Complete
      (assertLimbsCanonical w mLimbs) := by
  intro n h env x _ hprop _ hh
  simp only [assertLimbsCanonicalSpec] at hprop
  circuit_simp [assertLimbsCanonical] at hh ⊢
  obtain ⟨hhR, hhL⟩ := hh
  have hcR := assertLimbsRange_complete (H := H) hw n h env x trivial hprop.1 trivial hhR
  exact ⟨hcR, assertLimbsLessThanConst_complete hw hmBd _ h env x hprop.1 hprop.2 trivial hhL⟩

theorem assertLimbsCanonical_implements {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) :
    (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).Implements
      (assertLimbsCanonical w mLimbs) :=
  ⟨assertLimbsCanonical_sound hw, assertLimbsCanonical_complete hw hmBd⟩

end RangeAndEqProofs

section AddAndMulProofs

variable {F H : Type} [FieldModel F]

/-! ## `limbsAdd` -/

/-- Specification of `limbsAdd w`: under `limbsBounded w` inputs, outputs bounded `sum` and
boolean `carry` satisfying the exact `Nat` equation
`limbsToNat w sum + toNat carry * (2^w)^k = limbsToNat w a + limbsToNat w b`. -/
def limbsAddSpec (w : Nat) {k : Nat} :
    Spec F H (Both (Limbs k) (Limbs k)) (LimbsAddOut k) where
  pre ab := limbsBounded w ab.1 ∧ limbsBounded w ab.2
  post ab out :=
    limbsBounded w out.sum ∧
    IsBool out.carry ∧
    limbsToNat w out.sum + FieldModel.toNat out.carry * (2 ^ w) ^ k =
      limbsToNat w ab.1 + limbsToNat w ab.2

private theorem limbsAddAux_sound {w k : Nat} (hw : 2 ^ (w + 1) ≤ FieldModel.modulus F)
    (env : Env F) (a b : Limbs k (Lin F))
    (ha : limbsBounded w (evalShape (In := Limbs k) env a))
    (hb : limbsBounded w (evalShape (In := Limbs k) env b)) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat),
      ConstraintsHold env ((limbsAddAux (H := H) w a b m hm).ops n) →
      let out := (limbsAddAux (H := H) w a b m hm).output n
      (∀ i (hi : i < m), FieldModel.toNat (out.1[i].eval env) < 2 ^ w) ∧
      IsBool (out.2.eval env) ∧
      limbsToNatAux w (out.1.map (Lin.eval env)) m (Nat.le_refl m) +
        FieldModel.toNat (out.2.eval env) * (2 ^ w) ^ m =
        limbsToNatAux w (a.limbs.map (Lin.eval env)) m hm +
          limbsToNatAux w (b.limbs.map (Lin.eval env)) m hm
  | 0, _, _, _ => by
    simp [limbsAddAux, limbsToNatAux, IsBool]
  | m + 1, hm, n, hc => by
    have hw_le : 2 ^ w ≤ FieldModel.modulus F := by
      have : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ w)
      omega
    circuit_simp [limbsAddAux, assertEq, assertBool] at hc
    obtain ⟨hcPrev, hEq, hcRange, hCarryBool⟩ := hc
    have ih := limbsAddAux_sound hw env a b ha hb m (Nat.le_of_succ_le hm) n hcPrev
    obtain ⟨ihBd, ihCarryBool, ihSum⟩ := ih
    set prevOut := (limbsAddAux (H := H) w a b m (Nat.le_of_succ_le hm)).output n
    set n1 := n + (limbsAddAux (H := H) w a b m (Nat.le_of_succ_le hm)).size n
    have hsLt : FieldModel.toNat (env.aux n1) < 2 ^ w := by
      simpa [assertRangeBitsSpec] using
        assertRangeBits_sound hw_le (n1 + 1 + 1) env (.var (.aux n1)) trivial hcRange
    have hcBool : IsBool (env.aux (n1 + 1)) :=
      bool_constraint_iff.mp hCarryBool
    have haLt : FieldModel.toNat (a.limbs[m].eval env) < 2 ^ w := by
      simpa [limbsBounded, evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using
        ha m hm
    have hbLt : FieldModel.toNat (b.limbs[m].eval env) < 2 ^ w := by
      simpa [limbsBounded, evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using
        hb m hm
    have hcInLe : FieldModel.toNat (prevOut.2.eval env) ≤ 1 := by
      rcases ihCarryBool with h0 | h0 <;> simp [h0]
    have hFieldEq :
        a.limbs[m].eval env + b.limbs[m].eval env + prevOut.2.eval env =
          env.aux n1 + ((2 ^ w : Nat) : F) * env.aux (n1 + 1) :=
      eq_constraint_iff.mp hEq
    have hLhsLt :
        FieldModel.toNat (a.limbs[m].eval env) + FieldModel.toNat (b.limbs[m].eval env) +
          FieldModel.toNat (prevOut.2.eval env) < FieldModel.modulus F := by
      rw [Nat.pow_succ] at hw; omega
    have hRhsLt :
        FieldModel.toNat (env.aux n1) + 2 ^ w * FieldModel.toNat (env.aux (n1 + 1)) <
          FieldModel.modulus F := by
      rw [Nat.pow_succ] at hw
      have : 2 ^ w * FieldModel.toNat (env.aux (n1 + 1)) ≤ 2 ^ w := by
        rcases hcBool with h0 | h0 <;> simp [h0]
      omega
    have hNatEq :
        FieldModel.toNat (a.limbs[m].eval env) + FieldModel.toNat (b.limbs[m].eval env) +
          FieldModel.toNat (prevOut.2.eval env) =
        FieldModel.toNat (env.aux n1) + 2 ^ w * FieldModel.toNat (env.aux (n1 + 1)) := by
      apply FieldModel.natCast_injective_of_lt (F := F) hLhsLt hRhsLt
      simp only [Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat]
      exact hFieldEq
    circuit_simp [limbsAddAux, assertEq, assertBool]
    refine ⟨?_, hcBool, ?_⟩
    · intro i hi
      by_cases him : i < m
      · rw [Vector.getElem_push_lt him]
        exact ihBd i him
      · have hieq : i = m := by omega
        subst i
        simp only [Vector.getElem_push_eq, Lin.eval_var, Env.get_aux]
        exact hsLt
    · have hmapPush : (prevOut.1.push (Lin.var (Var.aux n1))).map (Lin.eval env) =
          (prevOut.1.map (Lin.eval env)).push (env.aux n1) := by
        apply Vector.ext
        intro i hi
        by_cases him : i < m
        · simp [Vector.getElem_map, Vector.getElem_push_lt him]
        · have hieq : i = m := by omega
          subst i
          simp [Vector.getElem_push_eq]
      rw [hmapPush, limbsToNat_push]
      simp only [limbsToNatAux, Vector.getElem_map, FieldModel.primeField_toNat, Nat.pow_succ]
      calc limbsToNatAux w (Vector.map (Lin.eval env) prevOut.1) m (Nat.le_refl m) +
            FieldModel.toNat (env.aux n1) * (2 ^ w) ^ m +
            FieldModel.toNat (env.aux (n1 + 1)) * ((2 ^ w) ^ m * 2 ^ w)
          = limbsToNatAux w (Vector.map (Lin.eval env) prevOut.1) m (Nat.le_refl m) +
            (FieldModel.toNat (env.aux n1) + 2 ^ w * FieldModel.toNat (env.aux (n1 + 1))) *
              (2 ^ w) ^ m := by ring
        _ = limbsToNatAux w (Vector.map (Lin.eval env) prevOut.1) m (Nat.le_refl m) +
            (FieldModel.toNat (a.limbs[m].eval env) + FieldModel.toNat (b.limbs[m].eval env) +
              FieldModel.toNat (prevOut.2.eval env)) * (2 ^ w) ^ m := by rw [← hNatEq]
        _ = (limbsToNatAux w (Vector.map (Lin.eval env) prevOut.1) m (Nat.le_refl m) +
              FieldModel.toNat (prevOut.2.eval env) * (2 ^ w) ^ m) +
            FieldModel.toNat (a.limbs[m].eval env) * (2 ^ w) ^ m +
            FieldModel.toNat (b.limbs[m].eval env) * (2 ^ w) ^ m := by ring
        _ = limbsToNatAux w (Vector.map (Lin.eval env) a.limbs) m (Nat.le_of_succ_le hm) +
              FieldModel.toNat (a.limbs[m].eval env) * (2 ^ w) ^ m +
            (limbsToNatAux w (Vector.map (Lin.eval env) b.limbs) m (Nat.le_of_succ_le hm) +
              FieldModel.toNat (b.limbs[m].eval env) * (2 ^ w) ^ m) := by rw [ihSum]; ring

private theorem limbsAddAux_complete {w k : Nat} (hw : 2 ^ (w + 1) ≤ FieldModel.modulus F)
    (h : H) (env : Env F) (a b : Limbs k (Lin F))
    (ha : limbsBounded w (evalShape (In := Limbs k) env a))
    (hb : limbsBounded w (evalShape (In := Limbs k) env b)) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat),
      Honest h env n ((limbsAddAux (H := H) w a b m hm).ops n) →
      ConstraintsHold env ((limbsAddAux (H := H) w a b m hm).ops n)
  | 0, _, _, _ => by simp [limbsAddAux]
  | m + 1, hm, n, hh => by
    have hw_le : 2 ^ w ≤ FieldModel.modulus F := by
      have : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ w)
      omega
    circuit_simp [limbsAddAux, assertEq, assertBool] at hh ⊢
    obtain ⟨hhPrev, hS, hCout, hhRange⟩ := hh
    have hcPrev := limbsAddAux_complete hw h env a b ha hb m (Nat.le_of_succ_le hm) n hhPrev
    have ih := limbsAddAux_sound hw env a b ha hb m (Nat.le_of_succ_le hm) n hcPrev
    obtain ⟨_, ihCarryBool, _⟩ := ih
    set prevOut := (limbsAddAux (H := H) w a b m (Nat.le_of_succ_le hm)).output n
    set n1 := n + (limbsAddAux (H := H) w a b m (Nat.le_of_succ_le hm)).size n
    have haLt : FieldModel.toNat (a.limbs[m].eval env) < 2 ^ w := by
      simpa [limbsBounded, evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using
        ha m hm
    have hbLt : FieldModel.toNat (b.limbs[m].eval env) < 2 ^ w := by
      simpa [limbsBounded, evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using
        hb m hm
    have hcInLe : FieldModel.toNat (prevOut.2.eval env) ≤ 1 := by
      rcases ihCarryBool with h0 | h0 <;> simp [h0]
    set tot : Nat := FieldModel.toNat (a.limbs[m].eval env) +
      FieldModel.toNat (b.limbs[m].eval env) + FieldModel.toNat (prevOut.2.eval env)
    have htotLt : tot < 2 ^ (w + 1) := by rw [Nat.pow_succ]; omega
    have hsModLt : tot % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    have hcDivLt : tot / 2 ^ w < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)]
      rw [Nat.pow_succ] at htotLt
      omega
    have hSEq : env.aux n1 = ((tot % 2 ^ w : Nat) : F) := hS
    have hCEq : env.aux (n1 + 1) = ((tot / 2 ^ w : Nat) : F) := hCout
    refine ⟨hcPrev, ?_, ?_, ?_⟩
    · rw [hSEq, hCEq, eq_constraint_iff]
      have hdivmod : tot % 2 ^ w + 2 ^ w * (tot / 2 ^ w) = tot := by
        rw [Nat.add_comm]; exact Nat.div_add_mod tot (2 ^ w)
      have hcast := congrArg (Nat.cast (R := F)) hdivmod
      simp only [Nat.cast_add, Nat.cast_mul] at hcast
      rw [hcast]
      simp only [tot, Nat.cast_add, FieldModel.cast_toNat]
    · apply assertRangeBits_complete hw_le (n1 + 1 + 1) h env (.var (.aux n1)) trivial _ trivial hhRange
      simp only [assertRangeBitsSpec, evalShape_single, Lin.eval_var, Env.get_aux, hSEq]
      rw [FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hsModLt hw_le)]
      exact hsModLt
    · rw [hCEq, bool_constraint_iff]
      have h01 : tot / 2 ^ w = 0 ∨ tot / 2 ^ w = 1 := by
        generalize tot / 2 ^ w = q at hcDivLt ⊢
        omega
      rcases h01 with h0 | h0 <;> simp [h0]

theorem limbsAdd_sound {w k : Nat} (hw : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    Sound (limbsAdd (F := F) (H := H) (k := k) w) (limbsAddSpec w) := by
  intro n env ab hpre hc
  circuit_simp [limbsAdd, decide_eq_true hw] at hc
  have hres := limbsAddAux_sound hw env ab.1 ab.2 hpre.1 hpre.2 k (Nat.le_refl k) n hc
  obtain ⟨hbd, hcarry, hsum⟩ := hres
  circuit_simp [limbsAddSpec, limbsAdd, decide_eq_true hw, evalShape_limbsAddOut,
    evalShape_both, evalShape_limbs]
  refine ⟨?_, hcarry, hsum⟩
  intro i hi
  simpa [Vector.getElem_map, FieldModel.primeField_toNat] using hbd i hi

theorem limbsAdd_complete {w k : Nat} (hw : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    Complete (limbsAdd (F := F) (H := H) (k := k) w) (limbsAddSpec w) := by
  intro n h env ab hpre _ hh
  circuit_simp [limbsAdd, decide_eq_true hw] at hh ⊢
  exact limbsAddAux_complete hw h env ab.1 ab.2 hpre.1 hpre.2 k (Nat.le_refl k) n hh

theorem limbsAdd_implements {w k : Nat} (hw : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    Implements (limbsAdd (F := F) (H := H) (k := k) w) (limbsAddSpec w) :=
  ⟨limbsAdd_sound hw, limbsAdd_complete hw⟩

/-! ## `limbsMul` -/

private theorem schoolbookColGadgetAux_sound {k : Nat} (env : Env F)
    (a b : Limbs k (Lin F)) (t : Nat) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat),
      ConstraintsHold env ((schoolbookColGadgetAux (H := H) a b t m hm).ops n) →
      ((schoolbookColGadgetAux (H := H) a b t m hm).output n).eval env =
        ((schoolbookColNatAux (a.limbs.map (Lin.eval env)) (b.limbs.map (Lin.eval env))
            t m hm : Nat) : F)
  | 0, _, _, _ => by simp [schoolbookColGadgetAux, schoolbookColNatAux]
  | m + 1, hm, n, hc => by
    simp only [schoolbookColGadgetAux] at hc ⊢
    simp only [schoolbookColNatAux]
    by_cases hcond : m ≤ t ∧ t - m < k
    · simp only [dite_eq_left hcond] at hc ⊢
      circuit_simp [mul] at hc ⊢
      obtain ⟨hcPrev, hMul⟩ := hc
      rw [schoolbookColGadgetAux_sound env a b t m (Nat.le_of_succ_le hm) n hcPrev, ← hMul]
      simp only [Nat.cast_add, Nat.cast_mul, Vector.getElem_map, FieldModel.cast_toNat]
    · simp only [dite_eq_right hcond] at hc ⊢
      circuit_simp at hc ⊢
      exact schoolbookColGadgetAux_sound env a b t m (Nat.le_of_succ_le hm) n hc

private theorem schoolbookColGadgetAux_complete {k : Nat} (h : H) (env : Env F)
    (a b : Limbs k (Lin F)) (t : Nat) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat),
      Honest h env n ((schoolbookColGadgetAux (H := H) a b t m hm).ops n) →
      ConstraintsHold env ((schoolbookColGadgetAux (H := H) a b t m hm).ops n)
  | 0, _, _, _ => by simp [schoolbookColGadgetAux]
  | m + 1, hm, n, hh => by
    simp only [schoolbookColGadgetAux] at hh ⊢
    by_cases hcond : m ≤ t ∧ t - m < k
    · simp only [dite_eq_left hcond] at hh ⊢
      circuit_simp [mul] at hh ⊢
      obtain ⟨hhPrev, hMul⟩ := hh
      exact ⟨schoolbookColGadgetAux_complete h env a b t m (Nat.le_of_succ_le hm) n hhPrev,
             hMul.symm⟩
    · simp only [dite_eq_right hcond] at hh ⊢
      circuit_simp at hh ⊢
      exact schoolbookColGadgetAux_complete h env a b t m (Nat.le_of_succ_le hm) n hh

/-- Specification of `limbsMul w cw`: under `limbsBounded w` inputs, outputs a `2k`-limb bounded
integer whose `Nat` value equals `limbsToNat w a * limbsToNat w b`. -/
def limbsMulSpec (w : Nat) {k : Nat} :
    Spec F H (Both (Limbs k) (Limbs k)) (Limbs (2 * k)) where
  pre ab := limbsBounded w ab.1 ∧ limbsBounded w ab.2
  post ab out :=
    limbsBounded w out ∧ limbsToNat w out = limbsToNat w ab.1 * limbsToNat w ab.2

private theorem limbsMulCarryAux_sound {w cw k : Nat}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (env : Env F) (a b : Limbs k (Lin F))
    (ha : limbsBounded w (evalShape (In := Limbs k) env a))
    (hb : limbsBounded w (evalShape (In := Limbs k) env b)) :
    ∀ (m : Nat) (hm : m ≤ 2 * k) (n : Nat),
      ConstraintsHold env ((limbsMulCarryAux (H := H) w cw a b m hm).ops n) →
      let out := (limbsMulCarryAux (H := H) w cw a b m hm).output n
      (∀ i (hi : i < m), FieldModel.toNat (out.1[i].eval env) < 2 ^ w) ∧
      FieldModel.toNat (out.2.eval env) < 2 ^ cw ∧
      limbsToNatAux w (out.1.map (Lin.eval env)) m (Nat.le_refl m) +
        FieldModel.toNat (out.2.eval env) * (2 ^ w) ^ m =
        schoolbookWeightedSum w (evalShape (In := Limbs k) env a)
          (evalShape (In := Limbs k) env b) m
  | 0, _, _, _ => by
    simp [limbsMulCarryAux, limbsToNatAux, schoolbookWeightedSum]
  | m + 1, hm, n, hc => by
    have hw_le : 2 ^ w ≤ FieldModel.modulus F := by
      have : 2 ^ w ≤ 2 ^ (w + cw) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right w cw)
      omega
    have hcw_le : 2 ^ cw ≤ FieldModel.modulus F := by
      have : 2 ^ cw ≤ 2 ^ (w + cw) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left cw w)
      omega
    circuit_simp [limbsMulCarryAux, schoolbookColGadget, assertEq] at hc
    obtain ⟨hcPrev, hcCol, hEq, hcRangeP, hcRangeC⟩ := hc
    have ih := limbsMulCarryAux_sound hw1 hcw hmod env a b ha hb m (Nat.le_of_succ_le hm) n hcPrev
    obtain ⟨ihBd, ihCarryLt, ihSum⟩ := ih
    set prevOut := (limbsMulCarryAux (H := H) w cw a b m (Nat.le_of_succ_le hm)).output n
    set n1 := n + (limbsMulCarryAux (H := H) w cw a b m (Nat.le_of_succ_le hm)).size n
    set col := (schoolbookColGadgetAux (H := H) a b m k (Nat.le_refl k)).output n1
    set n2 := n1 + (schoolbookColGadgetAux (H := H) a b m k (Nat.le_refl k)).size n1
    have hColEq : col.eval env =
        ((schoolbookColNat (evalShape (In := Limbs k) env a)
            (evalShape (In := Limbs k) env b) m : Nat) : F) :=
      schoolbookColGadgetAux_sound env a b m k (Nat.le_refl k) n1 hcCol
    have hpLt : FieldModel.toNat (env.aux n2) < 2 ^ w := by
      simpa [assertRangeBitsSpec] using
        assertRangeBits_sound hw_le (n2 + 1 + 1) env (.var (.aux n2)) trivial hcRangeP
    have hcOutLt : FieldModel.toNat (env.aux (n2 + 1)) < 2 ^ cw := by
      simpa [assertRangeBitsSpec] using
        assertRangeBits_sound hcw_le _ env (.var (.aux (n2 + 1))) trivial hcRangeC
    have hColLe : schoolbookColNat (evalShape (In := Limbs k) env a)
        (evalShape (In := Limbs k) env b) m ≤ k * (2 ^ w - 1) ^ 2 :=
      schoolbookColNat_le ha hb m
    have hLhsLt :
        schoolbookColNat (evalShape (In := Limbs k) env a)
          (evalShape (In := Limbs k) env b) m +
        FieldModel.toNat (prevOut.2.eval env) < FieldModel.modulus F :=
      Nat.lt_of_lt_of_le (schoolbook_col_carry_lt hw1 hcw hColLe ihCarryLt) hmod
    have hRhsLt :
        FieldModel.toNat (env.aux n2) + 2 ^ w * FieldModel.toNat (env.aux (n2 + 1)) <
          FieldModel.modulus F := by
      have hmul : 2 ^ w * (FieldModel.toNat (env.aux (n2 + 1)) + 1) ≤ 2 ^ w * 2 ^ cw :=
        Nat.mul_le_mul_left _ hcOutLt
      have hstep : FieldModel.toNat (env.aux n2) + 2 ^ w * FieldModel.toNat (env.aux (n2 + 1)) <
          2 ^ w * (FieldModel.toNat (env.aux (n2 + 1)) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [Nat.pow_add] at hmod
      omega
    have hFieldEq : col.eval env + prevOut.2.eval env =
        env.aux n2 + ((2 ^ w : Nat) : F) * env.aux (n2 + 1) :=
      eq_constraint_iff.mp hEq
    have hNatEq :
        schoolbookColNat (evalShape (In := Limbs k) env a)
          (evalShape (In := Limbs k) env b) m +
        FieldModel.toNat (prevOut.2.eval env) =
        FieldModel.toNat (env.aux n2) + 2 ^ w * FieldModel.toNat (env.aux (n2 + 1)) := by
      apply FieldModel.natCast_injective_of_lt (F := F) hLhsLt hRhsLt
      simp only [Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat]
      rw [← hColEq]
      exact hFieldEq
    circuit_simp [limbsMulCarryAux, schoolbookColGadget, assertEq]
    refine ⟨?_, hcOutLt, ?_⟩
    · intro i hi
      by_cases him : i < m
      · rw [Vector.getElem_push_lt him]
        exact ihBd i him
      · have hieq : i = m := by omega
        subst i
        simp only [Vector.getElem_push_eq, Lin.eval_var, Env.get_aux]
        exact hpLt
    · have hmapPush : (prevOut.1.push (Lin.var (Var.aux n2))).map (Lin.eval env) =
          (prevOut.1.map (Lin.eval env)).push (env.aux n2) := by
        apply Vector.ext
        intro i hi
        by_cases him : i < m
        · simp [Vector.getElem_map, Vector.getElem_push_lt him]
        · have hieq : i = m := by omega
          subst i
          simp [Vector.getElem_push_eq]
      rw [hmapPush, limbsToNat_push]
      simp only [schoolbookWeightedSum, Nat.pow_succ]
      calc limbsToNatAux w (Vector.map (Lin.eval env) prevOut.1) m (Nat.le_refl m) +
            FieldModel.toNat (env.aux n2) * (2 ^ w) ^ m +
            FieldModel.toNat (env.aux (n2 + 1)) * ((2 ^ w) ^ m * 2 ^ w)
          = limbsToNatAux w (Vector.map (Lin.eval env) prevOut.1) m (Nat.le_refl m) +
            (FieldModel.toNat (env.aux n2) + 2 ^ w * FieldModel.toNat (env.aux (n2 + 1))) *
              (2 ^ w) ^ m := by ring
        _ = limbsToNatAux w (Vector.map (Lin.eval env) prevOut.1) m (Nat.le_refl m) +
            (schoolbookColNat (evalShape (In := Limbs k) env a)
                (evalShape (In := Limbs k) env b) m +
              FieldModel.toNat (prevOut.2.eval env)) * (2 ^ w) ^ m := by rw [← hNatEq]
        _ = (limbsToNatAux w (Vector.map (Lin.eval env) prevOut.1) m (Nat.le_refl m) +
              FieldModel.toNat (prevOut.2.eval env) * (2 ^ w) ^ m) +
            schoolbookColNat (evalShape (In := Limbs k) env a)
              (evalShape (In := Limbs k) env b) m * (2 ^ w) ^ m := by ring
        _ = schoolbookWeightedSum w (evalShape (In := Limbs k) env a)
              (evalShape (In := Limbs k) env b) m +
            schoolbookColNat (evalShape (In := Limbs k) env a)
              (evalShape (In := Limbs k) env b) m * (2 ^ w) ^ m := by rw [ihSum]

private theorem limbsMulCarryAux_complete {w cw k : Nat}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (h : H) (env : Env F) (a b : Limbs k (Lin F))
    (ha : limbsBounded w (evalShape (In := Limbs k) env a))
    (hb : limbsBounded w (evalShape (In := Limbs k) env b)) :
    ∀ (m : Nat) (hm : m ≤ 2 * k) (n : Nat),
      Honest h env n ((limbsMulCarryAux (H := H) w cw a b m hm).ops n) →
      ConstraintsHold env ((limbsMulCarryAux (H := H) w cw a b m hm).ops n)
  | 0, _, _, _ => by simp [limbsMulCarryAux]
  | m + 1, hm, n, hh => by
    have hw_le : 2 ^ w ≤ FieldModel.modulus F := by
      have : 2 ^ w ≤ 2 ^ (w + cw) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right w cw)
      omega
    have hcw_le : 2 ^ cw ≤ FieldModel.modulus F := by
      have : 2 ^ cw ≤ 2 ^ (w + cw) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left cw w)
      omega
    circuit_simp [limbsMulCarryAux, schoolbookColGadget, assertEq] at hh ⊢
    obtain ⟨hhPrev, hhCol, hP, hCout, hhRangeP, hhRangeC⟩ := hh
    have hcPrev := limbsMulCarryAux_complete hw1 hcw hmod h env a b ha hb m
      (Nat.le_of_succ_le hm) n hhPrev
    have ih := limbsMulCarryAux_sound hw1 hcw hmod env a b ha hb m
      (Nat.le_of_succ_le hm) n hcPrev
    obtain ⟨_, ihCarryLt, _⟩ := ih
    set prevOut := (limbsMulCarryAux (H := H) w cw a b m (Nat.le_of_succ_le hm)).output n
    set n1 := n + (limbsMulCarryAux (H := H) w cw a b m (Nat.le_of_succ_le hm)).size n
    have hcCol := schoolbookColGadgetAux_complete h env a b m k (Nat.le_refl k) n1 hhCol
    set col := (schoolbookColGadgetAux (H := H) a b m k (Nat.le_refl k)).output n1
    set n2 := n1 + (schoolbookColGadgetAux (H := H) a b m k (Nat.le_refl k)).size n1
    have hColEq : col.eval env =
        ((schoolbookColNat (evalShape (In := Limbs k) env a)
            (evalShape (In := Limbs k) env b) m : Nat) : F) :=
      schoolbookColGadgetAux_sound env a b m k (Nat.le_refl k) n1 hcCol
    have hColLe : schoolbookColNat (evalShape (In := Limbs k) env a)
        (evalShape (In := Limbs k) env b) m ≤ k * (2 ^ w - 1) ^ 2 :=
      schoolbookColNat_le ha hb m
    have hColNatLt : schoolbookColNat (evalShape (In := Limbs k) env a)
        (evalShape (In := Limbs k) env b) m < FieldModel.modulus F := by
      have hlt := schoolbook_col_carry_lt hw1 hcw hColLe ihCarryLt
      omega
    have hColToNat : FieldModel.toNat (col.eval env) =
        schoolbookColNat (evalShape (In := Limbs k) env a)
          (evalShape (In := Limbs k) env b) m := by
      rw [hColEq, FieldModel.toNat_natCast_of_lt hColNatLt]
    set tot : Nat := FieldModel.toNat (col.eval env) + FieldModel.toNat (prevOut.2.eval env)
    have htotLt : tot < 2 ^ (w + cw) := by
      simp only [tot, hColToNat]
      exact schoolbook_col_carry_lt hw1 hcw hColLe ihCarryLt
    have hpModLt : tot % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    have hcDivLt : tot / 2 ^ w < 2 ^ cw := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)]
      rw [Nat.pow_add, Nat.mul_comm] at htotLt
      exact htotLt
    have hPEq : env.aux n2 = ((tot % 2 ^ w : Nat) : F) := hP
    have hCEq : env.aux (n2 + 1) = ((tot / 2 ^ w : Nat) : F) := hCout
    refine ⟨hcPrev, hcCol, ?_, ?_, ?_⟩
    · rw [hPEq, hCEq, eq_constraint_iff]
      have hdivmod : tot % 2 ^ w + 2 ^ w * (tot / 2 ^ w) = tot := by
        rw [Nat.add_comm]; exact Nat.div_add_mod tot (2 ^ w)
      have hcast := congrArg (Nat.cast (R := F)) hdivmod
      simp only [Nat.cast_add, Nat.cast_mul] at hcast
      rw [hcast]
      simp only [tot, Nat.cast_add, FieldModel.cast_toNat]
    · apply assertRangeBits_complete hw_le (n2 + 1 + 1) h env (.var (.aux n2)) trivial _ trivial hhRangeP
      simp only [assertRangeBitsSpec, evalShape_single, Lin.eval_var, Env.get_aux, hPEq]
      rw [FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hpModLt hw_le)]
      exact hpModLt
    · apply assertRangeBits_complete hcw_le _ h env (.var (.aux (n2 + 1))) trivial _ trivial hhRangeC
      simp only [assertRangeBitsSpec, evalShape_single, Lin.eval_var, Env.get_aux, hCEq]
      rw [FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hcDivLt hcw_le)]
      exact hcDivLt

theorem limbsMul_sound {w cw k : Nat}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F) :
    Sound (limbsMul (F := F) (H := H) (k := k) w cw) (limbsMulSpec w) := by
  intro n env ab hpre hc
  circuit_simp [limbsMul, decide_eq_true hw1, decide_eq_true hcw, decide_eq_true hmod, assertEq] at hc
  obtain ⟨hcCarry, hcFinal⟩ := hc
  have hres := limbsMulCarryAux_sound hw1 hcw hmod env ab.1 ab.2 hpre.1 hpre.2
    (2 * k) (Nat.le_refl (2 * k)) n hcCarry
  obtain ⟨hbd, _, hsum⟩ := hres
  have hFinal0 : ((limbsMulCarryAux (H := H) w cw ab.1 ab.2 (2 * k) (Nat.le_refl _)).output n).2.eval env = 0 :=
    eq_constraint_iff.mp hcFinal
  rw [hFinal0, FieldModel.toNat_zero, zero_mul, Nat.add_zero, schoolbookWeightedSum_eq_mul] at hsum
  circuit_simp [limbsMulSpec, limbsMul, decide_eq_true hw1, decide_eq_true hcw,
    decide_eq_true hmod, assertEq, evalShape_limbs, evalShape_both]
  refine ⟨?_, hsum⟩
  intro i hi
  simpa [Vector.getElem_map, FieldModel.primeField_toNat] using hbd i hi

theorem limbsMul_complete {w cw k : Nat}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F) :
    Complete (limbsMul (F := F) (H := H) (k := k) w cw) (limbsMulSpec w) := by
  intro n h env ab hpre _ hh
  circuit_simp [limbsMul, decide_eq_true hw1, decide_eq_true hcw, decide_eq_true hmod,
    assertEq] at hh ⊢
  have hcCarry := limbsMulCarryAux_complete hw1 hcw hmod h env ab.1 ab.2 hpre.1 hpre.2
    (2 * k) (Nat.le_refl (2 * k)) n hh
  have hres := limbsMulCarryAux_sound hw1 hcw hmod env ab.1 ab.2 hpre.1 hpre.2
    (2 * k) (Nat.le_refl (2 * k)) n hcCarry
  obtain ⟨_, _, hsum⟩ := hres
  rw [schoolbookWeightedSum_eq_mul] at hsum
  have haLt : limbsToNat w (evalShape (In := Limbs k) env ab.1) < (2 ^ w) ^ k :=
    limbsToNat_lt hpre.1
  have hbLt : limbsToNat w (evalShape (In := Limbs k) env ab.2) < (2 ^ w) ^ k :=
    limbsToNat_lt hpre.2
  have hprodLt : limbsToNat w (evalShape (In := Limbs k) env ab.1) *
      limbsToNat w (evalShape (In := Limbs k) env ab.2) < (2 ^ w) ^ (2 * k) := by
    have hpow : (2 ^ w) ^ (2 * k) = (2 ^ w) ^ k * (2 ^ w) ^ k := by
      rw [Nat.two_mul, Nat.pow_add]
    rw [hpow]
    exact Nat.mul_lt_mul_of_lt_of_lt haLt hbLt
  have hcarry0_nat : FieldModel.toNat
      (((limbsMulCarryAux (H := H) w cw ab.1 ab.2 (2 * k) (Nat.le_refl _)).output n).2.eval env) = 0 := by
    by_contra hne
    have hge1 : 1 ≤ FieldModel.toNat
        (((limbsMulCarryAux (H := H) w cw ab.1 ab.2 (2 * k) (Nat.le_refl _)).output n).2.eval env) := by
      omega
    have hbig : (2 ^ w) ^ (2 * k) ≤
        FieldModel.toNat
          (((limbsMulCarryAux (H := H) w cw ab.1 ab.2 (2 * k) (Nat.le_refl _)).output n).2.eval env) *
          (2 ^ w) ^ (2 * k) := by
      simpa using Nat.mul_le_mul_right ((2 ^ w) ^ (2 * k)) hge1
    omega
  have hcarry0 : ((limbsMulCarryAux (H := H) w cw ab.1 ab.2 (2 * k) (Nat.le_refl _)).output n).2.eval env = 0 :=
    FieldModel.toNat_eq_zero.mp hcarry0_nat
  exact ⟨hcCarry, by rw [hcarry0, sub_self, zero_mul]⟩

theorem limbsMul_implements {w cw k : Nat}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F) :
    Implements (limbsMul (F := F) (H := H) (k := k) w cw) (limbsMulSpec w) :=
  ⟨limbsMul_sound hw1 hcw hmod, limbsMul_complete hw1 hcw hmod⟩

/-! ## `limbsMulModLazyWith` / `limbsMulModLazy` and canonical `limbsMulModWith` / `limbsMulMod` -/

/-- Lazy specification of `limbsMulModLazyWith`:
- `pre`: inputs `a, b` have `w`-bit bounded limbs.
- `advice` (completeness-only, NOT assumed by `Sound`!): honest quotient `(val a * val b) / val m`
  fits in `k` limbs (`< (2^w)^k`, which holds automatically whenever `val a < val m` or `val b < val m`).
- `post`: outputs `q, r` are `w`-bit bounded and satisfy the exact `Nat` Euclidean relation
  `val a * val b = val q * val m + val r` (without enforcing `r < m`). -/
def limbsMulModLazySpec (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    Spec F H (Both (Limbs k) (Limbs k)) (LimbsMulModOut k) where
  pre ab := limbsBounded w ab.1 ∧ limbsBounded w ab.2
  advice _ ab :=
    (limbsToNat w ab.1 * limbsToNat w ab.2) / limbsToNat w mLimbs < (2 ^ w) ^ k
  post ab out :=
    limbsBounded w out.quot ∧
    limbsBounded w out.rem ∧
    limbsToNat w ab.1 * limbsToNat w ab.2 =
      limbsToNat w out.quot * limbsToNat w mLimbs + limbsToNat w out.rem

/-- Modular congruence corollary of `limbsMulModLazySpec.post`. -/
theorem limbsMulModLazy_mod_eq {w k : Nat} {mLimbs : Limbs k F}
    {ab : Both (Limbs k) (Limbs k) F} {out : LimbsMulModOut k F}
    (hpost : (limbsMulModLazySpec (H := H) w mLimbs).post ab out) :
    (limbsToNat w ab.1 * limbsToNat w ab.2) % limbsToNat w mLimbs =
      limbsToNat w out.rem % limbsToNat w mLimbs := by
  rw [hpost.2.2, Nat.mul_add_mod_self_right]

/-- Functional specification of canonical `limbsMulModWith` / `limbsMulMod`:
- `pre`: inputs `a, b` have `w`-bit bounded limbs.
- `advice` (completeness-only): honest quotient `(val a * val b) / val m` fits in `k` limbs.
- `post`: outputs `q, r` are `w`-bit bounded, `val r = (val a * val b) % val m`, and
  `val q = (val a * val b) / val m`. -/
def limbsMulModSpec (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    Spec F H (Both (Limbs k) (Limbs k)) (LimbsMulModOut k) where
  pre ab := limbsBounded w ab.1 ∧ limbsBounded w ab.2
  advice _ ab :=
    (limbsToNat w ab.1 * limbsToNat w ab.2) / limbsToNat w mLimbs < (2 ^ w) ^ k
  post ab out :=
    limbsBounded w out.quot ∧
    limbsBounded w out.rem ∧
    limbsToNat w out.rem = (limbsToNat w ab.1 * limbsToNat w ab.2) % limbsToNat w mLimbs ∧
    limbsToNat w out.quot = (limbsToNat w ab.1 * limbsToNat w ab.2) / limbsToNat w mLimbs

private theorem evalShape_limbsZeroExtend {k : Nat} (env : Env F) (x : Limbs k (Lin F)) :
    evalShape (In := Limbs (2 * k)) env (limbsZeroExtend x) =
      limbsZeroExtend (evalShape (In := Limbs k) env x) := by
  simp only [evalShape_limbs, limbsZeroExtend]
  congr 1; apply Vector.ext; intro i hi
  simp only [Vector.getElem_map, Vector.getElem_ofFn]
  split_ifs <;> simp

/-- Base-`2^w` limb representation uniqueness: any `w`-bit bounded `Limbs n F` is recovered by
`natToLimbs n w (limbsToNat w x)`. -/
theorem limbs_eq_natToLimbs {w n : Nat} {x : Limbs n F} (hx : limbsBounded w x) :
    x = natToLimbs n w (limbsToNat w x) := by
  cases x with
  | mk v =>
    simp only [natToLimbs]
    congr 1; apply Vector.ext; intro i hi
    simp only [Vector.getElem_ofFn]
    have hsplit : ∀ (m : Nat) (hm : m ≤ n), i < m →
        (limbsToNatAux w v m hm / (2 ^ w) ^ i) % 2 ^ w = FieldModel.toNat v[i] := by
      intro m
      induction m with
      | zero => intro _ hlt; omega
      | succ m ih =>
        intro hm hlt
        simp only [limbsToNatAux, FieldModel.primeField_toNat]
        by_cases him : i < m
        · have hdvd : (2 ^ w) ^ (i + 1) ∣ (2 ^ w) ^ m := Nat.pow_dvd_pow (2 ^ w) him
          obtain ⟨q', hq'⟩ := hdvd
          have hmul_div : FieldModel.toNat v[m] * (2 ^ w) ^ m =
              (FieldModel.toNat v[m] * q' * 2 ^ w) * (2 ^ w) ^ i := by
            rw [hq', Nat.pow_succ]; ring
          rw [hmul_div, Nat.add_mul_div_right _ _ (Nat.pow_pos (Nat.two_pow_pos w)),
              Nat.add_mul_mod_self_right]
          exact ih (Nat.le_of_succ_le hm) him
        · have hieq : i = m := by omega
          subst i
          have hlow : limbsToNatAux w v m (Nat.le_of_succ_le hm) < (2 ^ w) ^ m :=
            limbsToNatAux_lt w v m (Nat.le_of_succ_le hm) fun j hj => by
              simpa [limbsBounded, FieldModel.primeField_toNat] using hx j (by omega)
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (Nat.two_pow_pos w)),
              Nat.div_eq_of_lt hlow, Nat.zero_add]
          have hvm : FieldModel.toNat v[m] < 2 ^ w := by
            simpa [limbsBounded, FieldModel.primeField_toNat] using hx m hi
          exact Nat.mod_eq_of_lt hvm
    unfold limbsToNat
    rw [hsplit n (Nat.le_refl n) hi, FieldModel.cast_toNat]

private theorem limbsBounded_all_eq_true {w k : Nat} {mLimbs : Limbs k F}
    (hmBd : limbsBounded w mLimbs) :
    limbsBoundedBool w mLimbs = true :=
  limbsBoundedBool_eq_true.mpr hmBd

theorem limbsMulModLazyWith_sound {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : Sound mul' (limbsMulSpec w))
    (hadd : Sound add' (limbsAddSpec w)) :
    Sound (limbsMulModLazyWith w mLimbs mul' add') (limbsMulModLazySpec w mLimbs) := by
  intro n env ab hpre hc
  have hmAll := limbsBounded_all_eq_true hmBd
  by_cases hmPos : 0 < limbsToNat w mLimbs
  · have hmNe : (limbsToNat w mLimbs != 0) = true := by
      simp [bne_iff_ne, Nat.ne_of_gt hmPos]
    circuit_simp [limbsMulModLazyWith, hmAll, hmNe, assertEq] at hc
    obtain ⟨hcRq, hcRr, hcAb, hcQm, hcAdd, hCarry0, hcEq⟩ := hc
    set q : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => .var (.aux (n + i.val))⟩
    set r : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => .var (.aux (n + k + i.val))⟩
    set n1 := n + k + k
    set n2 := n1 + (assertLimbsRange (H := H) w q).size n1
    set n3 := n2 + (assertLimbsRange (H := H) w r).size n2
    set abProd := (mul' (ab.1, ab.2)).output n3
    set n4 := n3 + (mul' (ab.1, ab.2)).size n3
    set qmProd := (mul' (q, limbsConst mLimbs)).output n4
    set n5 := n4 + (mul' (q, limbsConst mLimbs)).size n4
    set rhs := (add' (qmProd, limbsZeroExtend r)).output n5
    set n6 := n5 + (add' (qmProd, limbsZeroExtend r)).size n5
    have hqBd : limbsBounded w (evalShape (In := Limbs k) env q) :=
      assertLimbsRange_sound hw n1 env q trivial hcRq
    have hrBd : limbsBounded w (evalShape (In := Limbs k) env r) :=
      assertLimbsRange_sound hw n2 env r trivial hcRr
    have hmConstBd : limbsBounded w (evalShape (In := Limbs k) env (limbsConst mLimbs)) := by
      rw [evalShape_limbsConst]; exact hmBd
    have hAbSpec := hmul n3 env (ab.1, ab.2) hpre hcAb
    have hQmSpec := hmul n4 env (q, limbsConst mLimbs) ⟨hqBd, hmConstBd⟩ hcQm
    simp only [limbsMulSpec, evalShape_both, evalShape_limbsConst] at hAbSpec hQmSpec
    have hrExtBd : limbsBounded w (evalShape (In := Limbs (2 * k)) env (limbsZeroExtend r)) := by
      rw [evalShape_limbsZeroExtend]; exact limbsBounded_zeroExtend hrBd
    have hAddSpec := hadd n5 env (qmProd, limbsZeroExtend r) ⟨hQmSpec.1, hrExtBd⟩ hcAdd
    simp only [limbsAddSpec, evalShape_both, evalShape_limbsAddOut] at hAddSpec
    have hEqSpec := assertLimbsEq_sound n6 env (abProd, rhs.sum) trivial hcEq
    simp only [assertLimbsEqSpec, evalShape_both] at hEqSpec
    have hCarryZero : rhs.carry.eval env = 0 := eq_constraint_iff.mp hCarry0
    circuit_simp [limbsMulModLazySpec, limbsMulModLazyWith, hmAll, hmNe, assertEq,
      evalShape_limbsMulModOut, evalShape_both]
    refine ⟨hqBd, hrBd, ?_⟩
    have hSum := hAddSpec.2.2
    rw [hCarryZero, FieldModel.toNat_zero, zero_mul, Nat.add_zero, evalShape_limbsZeroExtend,
        limbsToNat_zeroExtend] at hSum
    rw [← hAbSpec.2, hEqSpec, hSum, hQmSpec.2]
  · have hmZero : (limbsToNat w mLimbs != 0) = false := by
      simp
      omega
    circuit_simp [limbsMulModLazyWith, hmAll, hmZero] at hc

theorem limbsMulModLazyWith_complete {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : Implements mul' (limbsMulSpec w))
    (hadd : Implements add' (limbsAddSpec w)) :
    Complete (limbsMulModLazyWith w mLimbs mul' add') (limbsMulModLazySpec w mLimbs) := by
  intro n h env ab hpre hadv hh
  have hmAll := limbsBounded_all_eq_true hmBd
  have hmNe : (limbsToNat w mLimbs != 0) = true := by
    simp [bne_iff_ne, Nat.ne_of_gt hmPos]
  circuit_simp [limbsMulModLazyWith, hmAll, hmNe, assertEq] at hh ⊢
  obtain ⟨hhQ, hhR, hhRq, hhRr, hhAb, hhQm, hhAdd, hhEq⟩ := hh
  set q : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => .var (.aux (n + i.val))⟩
  set r : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => .var (.aux (n + k + i.val))⟩
  set n1 := n + k + k
  set n2 := n1 + (assertLimbsRange (H := H) w q).size n1
  set n3 := n2 + (assertLimbsRange (H := H) w r).size n2
  set abProd := (mul' (ab.1, ab.2)).output n3
  set n4 := n3 + (mul' (ab.1, ab.2)).size n3
  set qmProd := (mul' (q, limbsConst mLimbs)).output n4
  set n5 := n4 + (mul' (q, limbsConst mLimbs)).size n4
  set rhs := (add' (qmProd, limbsZeroExtend r)).output n5
  set n6 := n5 + (add' (qmProd, limbsZeroExtend r)).size n5
  set aVal := limbsToNat w (evalShape (In := Limbs k) env ab.1)
  set bVal := limbsToNat w (evalShape (In := Limbs k) env ab.2)
  set mVal := limbsToNat w mLimbs
  have hmNe : mVal ≠ 0 := Nat.ne_of_gt hmPos
  have hqEval : evalShape (In := Limbs k) env q = natToLimbs k w ((aVal * bVal) / mVal) := by
    simp only [evalShape_limbs, q]
    congr 1; apply Vector.ext; intro i hi
    simp only [Vector.getElem_map, Vector.getElem_ofFn, Lin.eval_var, Env.get_aux]
    have hgi := hhQ i hi
    simp only [hmNe, ↓reduceIte, natToLimbs, Vector.getElem_ofFn] at hgi ⊢
    exact hgi
  have hrEval : evalShape (In := Limbs k) env r = natToLimbs k w ((aVal * bVal) % mVal) := by
    simp only [evalShape_limbs, r]
    congr 1; apply Vector.ext; intro i hi
    simp only [Vector.getElem_map, Vector.getElem_ofFn, Lin.eval_var, Env.get_aux]
    have hgi := hhR i hi
    simp only [hmNe, ↓reduceIte, natToLimbs, Vector.getElem_ofFn] at hgi ⊢
    exact hgi
  have hqBd : limbsBounded w (evalShape (In := Limbs k) env q) := by
    rw [hqEval]; exact limbsBounded_natToLimbs hw _
  have hrBd : limbsBounded w (evalShape (In := Limbs k) env r) := by
    rw [hrEval]; exact limbsBounded_natToLimbs hw _
  have hqVal : limbsToNat w (evalShape (In := Limbs k) env q) = (aVal * bVal) / mVal := by
    rw [hqEval]
    exact limbsToNat_natToLimbs hw hadv
  have hrVal : limbsToNat w (evalShape (In := Limbs k) env r) = (aVal * bVal) % mVal := by
    rw [hrEval]
    have hremLt : (aVal * bVal) % mVal < (2 ^ w) ^ k :=
      Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd)
    exact limbsToNat_natToLimbs hw hremLt
  have hmConstBd : limbsBounded w (evalShape (In := Limbs k) env (limbsConst mLimbs)) := by
    rw [evalShape_limbsConst]; exact hmBd
  have hcRq := assertLimbsRange_complete hw n1 h env q trivial hqBd trivial hhRq
  have hcRr := assertLimbsRange_complete hw n2 h env r trivial hrBd trivial hhRr
  have hcAb := hmul.complete n3 h env (ab.1, ab.2) hpre trivial hhAb
  have hAbSpec := hmul.sound n3 env (ab.1, ab.2) hpre hcAb
  have hcQm := hmul.complete n4 h env (q, limbsConst mLimbs) ⟨hqBd, hmConstBd⟩ trivial hhQm
  have hQmSpec := hmul.sound n4 env (q, limbsConst mLimbs) ⟨hqBd, hmConstBd⟩ hcQm
  simp only [limbsMulSpec, evalShape_both, evalShape_limbsConst] at hAbSpec hQmSpec
  have hrExtBd : limbsBounded w (evalShape (In := Limbs (2 * k)) env (limbsZeroExtend r)) := by
    rw [evalShape_limbsZeroExtend]; exact limbsBounded_zeroExtend hrBd
  have hcAdd := hadd.complete n5 h env (qmProd, limbsZeroExtend r) ⟨hQmSpec.1, hrExtBd⟩ trivial hhAdd
  have hAddSpec := hadd.sound n5 env (qmProd, limbsZeroExtend r) ⟨hQmSpec.1, hrExtBd⟩ hcAdd
  simp only [limbsAddSpec, evalShape_both, evalShape_limbsAddOut] at hAddSpec
  have hSum := hAddSpec.2.2
  rw [evalShape_limbsZeroExtend, limbsToNat_zeroExtend] at hSum
  have hSumEq : limbsToNat w (evalShape (In := Limbs (2 * k)) env rhs.sum) +
      FieldModel.toNat (rhs.carry.eval env) * (2 ^ w) ^ (2 * k) = aVal * bVal := by
    rw [hSum, hQmSpec.2, hqVal, hrVal, Nat.mul_comm]
    exact Nat.div_add_mod (aVal * bVal) mVal
  have hProdLt : aVal * bVal < (2 ^ w) ^ (2 * k) := by
    have hpow : (2 ^ w) ^ (2 * k) = (2 ^ w) ^ k * (2 ^ w) ^ k := by
      rw [Nat.two_mul, Nat.pow_add]
    rw [hpow]
    exact Nat.mul_lt_mul_of_lt_of_lt (limbsToNat_lt hpre.1) (limbsToNat_lt hpre.2)
  have hCarry0Nat : FieldModel.toNat (rhs.carry.eval env) = 0 := by
    by_contra hne
    have hge1 : 1 ≤ FieldModel.toNat (rhs.carry.eval env) := by omega
    have hbig : (2 ^ w) ^ (2 * k) ≤
        FieldModel.toNat (rhs.carry.eval env) * (2 ^ w) ^ (2 * k) := by
      simpa using Nat.mul_le_mul_right ((2 ^ w) ^ (2 * k)) hge1
    omega
  have hCarry0 : rhs.carry.eval env = 0 := FieldModel.toNat_eq_zero.mp hCarry0Nat
  have hLimbsEq :
      evalShape (In := Limbs (2 * k)) env abProd =
      evalShape (In := Limbs (2 * k)) env rhs.sum := by
    rw [hCarry0Nat, zero_mul, Nat.add_zero] at hSumEq
    have hNatValEq : limbsToNat w (evalShape (In := Limbs (2 * k)) env abProd) =
        limbsToNat w (evalShape (In := Limbs (2 * k)) env rhs.sum) := by
      rw [hAbSpec.2, hSumEq]
    rw [limbs_eq_natToLimbs hAbSpec.1, limbs_eq_natToLimbs hAddSpec.1, hNatValEq]
  have hcEq := assertLimbsEq_complete n6 h env (abProd, rhs.sum) trivial hLimbsEq trivial hhEq
  exact ⟨hcRq, hcRr, hcAb, hcQm, hcAdd, by rw [hCarry0, sub_self, zero_mul], hcEq⟩

theorem limbsMulModLazyWith_implements {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : Implements mul' (limbsMulSpec w))
    (hadd : Implements add' (limbsAddSpec w)) :
    Implements (limbsMulModLazyWith w mLimbs mul' add') (limbsMulModLazySpec w mLimbs) :=
  ⟨limbsMulModLazyWith_sound hw hmBd hmul.sound hadd.sound,
   limbsMulModLazyWith_complete hw hmBd hmPos hmul hadd⟩

theorem limbsMulModLazy_implements {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    Implements (limbsMulModLazy (F := F) (H := H) (k := k) w cw mLimbs)
      (limbsMulModLazySpec w mLimbs) := by
  have hw : 2 ^ w ≤ FieldModel.modulus F := by
    have : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ w)
    omega
  exact limbsMulModLazyWith_implements hw hmBd hmPos
    (limbsMul_implements hw1 hcw hmod) (limbsAdd_implements hAddMod)

theorem limbsMulModWith_sound {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : Sound mul' (limbsMulSpec w))
    (hadd : Sound add' (limbsAddSpec w)) :
    Sound (limbsMulModWith w mLimbs mul' add') (limbsMulModSpec w mLimbs) := by
  intro n env ab hpre hc
  have hmAll := limbsBounded_all_eq_true hmBd
  by_cases hmPos : 0 < limbsToNat w mLimbs
  · have hmNe : (limbsToNat w mLimbs != 0) = true := by
      simp [bne_iff_ne, Nat.ne_of_gt hmPos]
    circuit_simp [limbsMulModWith, hmAll, hmNe, decide_eq_true hw, assertEq] at hc
    obtain ⟨hcRq, hcRr, hcLt, hcAb, hcQm, hcAdd, hCarry0, hcEq⟩ := hc
    set q : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => .var (.aux (n + i.val))⟩
    set r : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => .var (.aux (n + k + i.val))⟩
    set n1 := n + k + k
    set n2 := n1 + (assertLimbsRange (H := H) w q).size n1
    set n3 := n2 + (assertLimbsRange (H := H) w r).size n2
    set n4 := n3 + (assertLimbsLessThanConst (H := H) w mLimbs r).size n3
    set abProd := (mul' (ab.1, ab.2)).output n4
    set n5 := n4 + (mul' (ab.1, ab.2)).size n4
    set qmProd := (mul' (q, limbsConst mLimbs)).output n5
    set n6 := n5 + (mul' (q, limbsConst mLimbs)).size n5
    set rhs := (add' (qmProd, limbsZeroExtend r)).output n6
    set n7 := n6 + (add' (qmProd, limbsZeroExtend r)).size n6
    have hqBd : limbsBounded w (evalShape (In := Limbs k) env q) :=
      assertLimbsRange_sound hw n1 env q trivial hcRq
    have hrBd : limbsBounded w (evalShape (In := Limbs k) env r) :=
      assertLimbsRange_sound hw n2 env r trivial hcRr
    have hrLt : limbsToNat w (evalShape (In := Limbs k) env r) < limbsToNat w mLimbs :=
      assertLimbsLessThanConst_sound n3 env r hrBd hcLt
    have hmConstBd : limbsBounded w (evalShape (In := Limbs k) env (limbsConst mLimbs)) := by
      rw [evalShape_limbsConst]; exact hmBd
    have hAbSpec := hmul n4 env (ab.1, ab.2) hpre hcAb
    have hQmSpec := hmul n5 env (q, limbsConst mLimbs) ⟨hqBd, hmConstBd⟩ hcQm
    simp only [limbsMulSpec, evalShape_both, evalShape_limbsConst] at hAbSpec hQmSpec
    have hrExtBd : limbsBounded w (evalShape (In := Limbs (2 * k)) env (limbsZeroExtend r)) := by
      rw [evalShape_limbsZeroExtend]; exact limbsBounded_zeroExtend hrBd
    have hAddSpec := hadd n6 env (qmProd, limbsZeroExtend r) ⟨hQmSpec.1, hrExtBd⟩ hcAdd
    simp only [limbsAddSpec, evalShape_both, evalShape_limbsAddOut] at hAddSpec
    have hEqSpec := assertLimbsEq_sound n7 env (abProd, rhs.sum) trivial hcEq
    simp only [assertLimbsEqSpec, evalShape_both] at hEqSpec
    have hCarryZero : rhs.carry.eval env = 0 := eq_constraint_iff.mp hCarry0
    have hEuc :
        limbsToNat w (evalShape (In := Limbs k) env ab.1) *
          limbsToNat w (evalShape (In := Limbs k) env ab.2) =
        limbsToNat w (evalShape (In := Limbs k) env q) * limbsToNat w mLimbs +
          limbsToNat w (evalShape (In := Limbs k) env r) := by
      have hSum := hAddSpec.2.2
      rw [hCarryZero, FieldModel.toNat_zero, zero_mul, Nat.add_zero, evalShape_limbsZeroExtend,
          limbsToNat_zeroExtend] at hSum
      rw [← hAbSpec.2, hEqSpec, hSum, hQmSpec.2]
    circuit_simp [limbsMulModSpec, limbsMulModWith, hmAll, hmNe, decide_eq_true hw, assertEq,
      evalShape_limbsMulModOut, evalShape_both]
    refine ⟨hqBd, hrBd, ?_, ?_⟩
    · rw [hEuc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrLt]
    · rw [hEuc, Nat.add_comm (_ * _), Nat.mul_comm (_ : Nat) (limbsToNat w mLimbs),
        Nat.add_mul_div_left _ _ hmPos, Nat.div_eq_of_lt hrLt, Nat.zero_add]
  · have hmZero : (limbsToNat w mLimbs != 0) = false := by
      simp; omega
    circuit_simp [limbsMulModWith, hmAll, hmZero] at hc

theorem limbsMulModWith_complete {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : Implements mul' (limbsMulSpec w))
    (hadd : Implements add' (limbsAddSpec w)) :
    Complete (limbsMulModWith w mLimbs mul' add') (limbsMulModSpec w mLimbs) := by
  intro n h env ab hpre hadv hh
  have hmAll := limbsBounded_all_eq_true hmBd
  have hmNe : (limbsToNat w mLimbs != 0) = true := by
    simp [bne_iff_ne, Nat.ne_of_gt hmPos]
  circuit_simp [limbsMulModWith, hmAll, hmNe, decide_eq_true hw, assertEq] at hh ⊢
  obtain ⟨hhQ, hhR, hhRq, hhRr, hhLt, hhAb, hhQm, hhAdd, hhEq⟩ := hh
  set q : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => .var (.aux (n + i.val))⟩
  set r : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => .var (.aux (n + k + i.val))⟩
  set n1 := n + k + k
  set n2 := n1 + (assertLimbsRange (H := H) w q).size n1
  set n3 := n2 + (assertLimbsRange (H := H) w r).size n2
  set n4 := n3 + (assertLimbsLessThanConst (H := H) w mLimbs r).size n3
  set abProd := (mul' (ab.1, ab.2)).output n4
  set n5 := n4 + (mul' (ab.1, ab.2)).size n4
  set qmProd := (mul' (q, limbsConst mLimbs)).output n5
  set n6 := n5 + (mul' (q, limbsConst mLimbs)).size n5
  set rhs := (add' (qmProd, limbsZeroExtend r)).output n6
  set n7 := n6 + (add' (qmProd, limbsZeroExtend r)).size n6
  set aVal := limbsToNat w (evalShape (In := Limbs k) env ab.1)
  set bVal := limbsToNat w (evalShape (In := Limbs k) env ab.2)
  set mVal := limbsToNat w mLimbs
  have hmNe' : mVal ≠ 0 := Nat.ne_of_gt hmPos
  have hqEval : evalShape (In := Limbs k) env q = natToLimbs k w ((aVal * bVal) / mVal) := by
    simp only [evalShape_limbs, q]
    congr 1; apply Vector.ext; intro i hi
    simp only [Vector.getElem_map, Vector.getElem_ofFn, Lin.eval_var, Env.get_aux]
    have hgi := hhQ i hi
    simp only [hmNe', ↓reduceIte, natToLimbs, Vector.getElem_ofFn] at hgi ⊢
    exact hgi
  have hrEval : evalShape (In := Limbs k) env r = natToLimbs k w ((aVal * bVal) % mVal) := by
    simp only [evalShape_limbs, r]
    congr 1; apply Vector.ext; intro i hi
    simp only [Vector.getElem_map, Vector.getElem_ofFn, Lin.eval_var, Env.get_aux]
    have hgi := hhR i hi
    simp only [hmNe', ↓reduceIte, natToLimbs, Vector.getElem_ofFn] at hgi ⊢
    exact hgi
  have hqBd : limbsBounded w (evalShape (In := Limbs k) env q) := by
    rw [hqEval]; exact limbsBounded_natToLimbs hw _
  have hrBd : limbsBounded w (evalShape (In := Limbs k) env r) := by
    rw [hrEval]; exact limbsBounded_natToLimbs hw _
  have hqVal : limbsToNat w (evalShape (In := Limbs k) env q) = (aVal * bVal) / mVal := by
    rw [hqEval]
    exact limbsToNat_natToLimbs hw hadv
  have hrVal : limbsToNat w (evalShape (In := Limbs k) env r) = (aVal * bVal) % mVal := by
    rw [hrEval]
    have hremLt : (aVal * bVal) % mVal < (2 ^ w) ^ k :=
      Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd)
    exact limbsToNat_natToLimbs hw hremLt
  have hrLtVal : limbsToNat w (evalShape (In := Limbs k) env r) < mVal := by
    rw [hrVal]; exact Nat.mod_lt _ hmPos
  have hmConstBd : limbsBounded w (evalShape (In := Limbs k) env (limbsConst mLimbs)) := by
    rw [evalShape_limbsConst]; exact hmBd
  have hcRq := assertLimbsRange_complete hw n1 h env q trivial hqBd trivial hhRq
  have hcRr := assertLimbsRange_complete hw n2 h env r trivial hrBd trivial hhRr
  have hcLt := assertLimbsLessThanConst_complete hw hmBd n3 h env r hrBd hrLtVal trivial hhLt
  have hcAb := hmul.complete n4 h env (ab.1, ab.2) hpre trivial hhAb
  have hAbSpec := hmul.sound n4 env (ab.1, ab.2) hpre hcAb
  have hcQm := hmul.complete n5 h env (q, limbsConst mLimbs) ⟨hqBd, hmConstBd⟩ trivial hhQm
  have hQmSpec := hmul.sound n5 env (q, limbsConst mLimbs) ⟨hqBd, hmConstBd⟩ hcQm
  simp only [limbsMulSpec, evalShape_both, evalShape_limbsConst] at hAbSpec hQmSpec
  have hrExtBd : limbsBounded w (evalShape (In := Limbs (2 * k)) env (limbsZeroExtend r)) := by
    rw [evalShape_limbsZeroExtend]; exact limbsBounded_zeroExtend hrBd
  have hcAdd := hadd.complete n6 h env (qmProd, limbsZeroExtend r) ⟨hQmSpec.1, hrExtBd⟩ trivial hhAdd
  have hAddSpec := hadd.sound n6 env (qmProd, limbsZeroExtend r) ⟨hQmSpec.1, hrExtBd⟩ hcAdd
  simp only [limbsAddSpec, evalShape_both, evalShape_limbsAddOut] at hAddSpec
  have hSum := hAddSpec.2.2
  rw [evalShape_limbsZeroExtend, limbsToNat_zeroExtend] at hSum
  have hSumEq : limbsToNat w (evalShape (In := Limbs (2 * k)) env rhs.sum) +
      FieldModel.toNat (rhs.carry.eval env) * (2 ^ w) ^ (2 * k) = aVal * bVal := by
    rw [hSum, hQmSpec.2, hqVal, hrVal, Nat.mul_comm]
    exact Nat.div_add_mod (aVal * bVal) mVal
  have hProdLt : aVal * bVal < (2 ^ w) ^ (2 * k) := by
    have hpow : (2 ^ w) ^ (2 * k) = (2 ^ w) ^ k * (2 ^ w) ^ k := by
      rw [Nat.two_mul, Nat.pow_add]
    rw [hpow]
    exact Nat.mul_lt_mul_of_lt_of_lt (limbsToNat_lt hpre.1) (limbsToNat_lt hpre.2)
  have hCarry0Nat : FieldModel.toNat (rhs.carry.eval env) = 0 := by
    by_contra hne
    have hge1 : 1 ≤ FieldModel.toNat (rhs.carry.eval env) := by omega
    have hbig : (2 ^ w) ^ (2 * k) ≤
        FieldModel.toNat (rhs.carry.eval env) * (2 ^ w) ^ (2 * k) := by
      simpa using Nat.mul_le_mul_right ((2 ^ w) ^ (2 * k)) hge1
    omega
  have hCarry0 : rhs.carry.eval env = 0 := FieldModel.toNat_eq_zero.mp hCarry0Nat
  have hLimbsEq :
      evalShape (In := Limbs (2 * k)) env abProd =
      evalShape (In := Limbs (2 * k)) env rhs.sum := by
    rw [hCarry0Nat, zero_mul, Nat.add_zero] at hSumEq
    have hNatValEq : limbsToNat w (evalShape (In := Limbs (2 * k)) env abProd) =
        limbsToNat w (evalShape (In := Limbs (2 * k)) env rhs.sum) := by
      rw [hAbSpec.2, hSumEq]
    rw [limbs_eq_natToLimbs hAbSpec.1, limbs_eq_natToLimbs hAddSpec.1, hNatValEq]
  have hcEq := assertLimbsEq_complete n7 h env (abProd, rhs.sum) trivial hLimbsEq trivial hhEq
  exact ⟨hcRq, hcRr, hcLt, hcAb, hcQm, hcAdd, by rw [hCarry0, sub_self, zero_mul], hcEq⟩

theorem limbsMulModWith_implements {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : Implements mul' (limbsMulSpec w))
    (hadd : Implements add' (limbsAddSpec w)) :
    Implements (limbsMulModWith w mLimbs mul' add') (limbsMulModSpec w mLimbs) :=
  ⟨limbsMulModWith_sound hw hmBd hmul.sound hadd.sound,
   limbsMulModWith_complete hw hmBd hmPos hmul hadd⟩

theorem limbsMulMod_implements {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    Implements (limbsMulMod (F := F) (H := H) (k := k) w cw mLimbs) (limbsMulModSpec w mLimbs) := by
  have hw : 2 ^ w ≤ FieldModel.modulus F := by
    have : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ w)
    omega
  exact limbsMulModWith_implements hw hmBd hmPos
    (limbsMul_implements hw1 hcw hmod) (limbsAdd_implements hAddMod)

end AddAndMulProofs

section NonNativeOpsProofs

variable {F H : Type} [FieldModel F]

/-! ## `limbsOfBits`, `limbsToField`, and `fieldToLimbs` -/

private theorem limbSlice_idx_lt {k w m j : Nat} (hm : m < k) (hj : j < w) :
    m * w + j < k * w := by
  have h1 : m + 1 ≤ k := hm
  calc m * w + j
      < m * w + w := Nat.add_lt_add_left hj _
    _ = (m + 1) * w := by rw [Nat.succ_mul]
    _ ≤ k * w := Nat.mul_le_mul_right w h1

private theorem bitsPrefixNat_slice_add {k w : Nat} (v : Vector F (k * w))
    (m : Nat) (hm : m < k) :
    ∀ (j : Nat), j ≤ w →
      bitsPrefixNat v (m * w + j) =
        bitsPrefixNat v (m * w) +
          bitsPrefixNat (limbBitsSlice k w v ⟨m, hm⟩) j * (2 ^ w) ^ m
  | 0, _ => by simp [bitsPrefixNat]
  | j + 1, hj => by
    have ih := bitsPrefixNat_slice_add v m hm j (Nat.le_of_succ_le hj)
    have hidx : m * w + j < k * w := limbSlice_idx_lt hm hj
    have hget1 : v.getD (m * w + j) 0 = v[m * w + j] := by
      simp [Vector.getD, hidx]
    have hj_lt : j < w := hj
    have hget2 : (limbBitsSlice k w v ⟨m, hm⟩).getD j 0 = v[m * w + j] := by
      simp [Vector.getD, hj_lt, limbBitsSlice]
    have hpow : 2 ^ (m * w + j) = 2 ^ j * (2 ^ w) ^ m := by
      rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm w m, Nat.mul_comm]
    rw [show m * w + (j + 1) = (m * w + j) + 1 by omega]
    simp only [bitsPrefixNat, ih, hget1, hget2, hpow]
    ring

private theorem bitsPrefixNat_of_limbsOfBitsLin {k w : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F)
    (env : Env F) (bits : Vector (Lin F) (k * w))
    (hbool : ∀ i : Fin (k * w), IsBool (bits[i].eval env)) :
    ∀ (m : Nat) (hm : m ≤ k),
      limbsToNatAux w ((limbsOfBitsLin k w bits).limbs.map (Lin.eval env)) m hm =
        bitsPrefixNat (bits.map (Lin.eval env)) (m * w)
  | 0, _ => by simp [limbsToNatAux, bitsPrefixNat]
  | m + 1, hm => by
    have hm_le : m ≤ k := Nat.le_of_succ_le hm
    have hmlt : m < k := hm
    have ih := bitsPrefixNat_of_limbsOfBitsLin hw env bits hbool m hm_le
    simp only [limbsToNatAux, Vector.getElem_map, FieldModel.primeField_toNat]
    rw [ih]
    simp only [limbsOfBitsLin, Vector.getElem_ofFn, Lin.eval_compact]
    have hslice_bool : ∀ j : Fin w, IsBool ((limbBitsSlice k w bits ⟨m, hmlt⟩)[j].eval env) := by
      intro j
      simpa [limbBitsSlice] using hbool ⟨m * w + j.val, limbSlice_idx_lt hmlt j.isLt⟩
    have heval := fromBitsLin_eval env (limbBitsSlice k w bits ⟨m, hmlt⟩) hslice_bool
    have hmap_slice : (limbBitsSlice k w bits ⟨m, hmlt⟩).map (Lin.eval env) =
        limbBitsSlice k w (bits.map (Lin.eval env)) ⟨m, hmlt⟩ := by
      apply Vector.ext; intro j _hj
      simp [limbBitsSlice]
    rw [hmap_slice] at heval
    have hlt_pow : bitsToNat (limbBitsSlice k w (bits.map (Lin.eval env)) ⟨m, hmlt⟩) < 2 ^ w :=
      bitsToNat_lt _
    have hlt_mod : bitsToNat (limbBitsSlice k w (bits.map (Lin.eval env)) ⟨m, hmlt⟩) <
        FieldModel.modulus F := Nat.lt_of_lt_of_le hlt_pow hw
    rw [heval, FieldModel.toNat_natCast_of_lt hlt_mod]
    have hadd := bitsPrefixNat_slice_add (bits.map (Lin.eval env)) m hmlt w (Nat.le_refl w)
    rw [show (m + 1) * w = m * w + w by ring]
    exact hadd.symm

/-- Specification of `limbsOfBits k w`: on a `(k * w)`-bit boolean vector, outputs `w`-bounded
`k`-limb integer equal to `bitsToNat bits` (hence `natToLimbs k w (bitsToNat bits)`). -/
def limbsOfBitsSpec (k w : Nat) : Spec F H (Vec (k * w)) (Limbs k) where
  pre bits := ∀ i : Fin (k * w), IsBool bits[i]
  post bits out :=
    limbsBounded w out ∧
    limbsToNat w out = bitsToNat bits ∧
    out = natToLimbs k w (bitsToNat bits)

theorem limbsOfBits_sound (k w : Nat) :
    (limbsOfBitsSpec (F := F) (H := H) k w).Sound (limbsOfBits k w) := by
  intro n env bits hpre hc
  simp only [limbsOfBitsSpec, evalShape_vec] at hpre
  by_cases hw : 2 ^ w ≤ FieldModel.modulus F
  · circuit_simp [limbsOfBits, decide_eq_true hw] at hc ⊢
    have hbool : ∀ i : Fin (k * w), IsBool (bits[i].eval env) := by
      intro i; simpa using hpre i
    have hnat : limbsToNat w (evalShape (In := Limbs k) env (limbsOfBitsLin k w bits)) =
        bitsToNat (bits.map (Lin.eval env)) := by
      unfold limbsToNat
      rw [evalShape_limbs]
      exact bitsPrefixNat_of_limbsOfBitsLin hw env bits hbool k (Nat.le_refl k)
    have hbd : limbsBounded w (evalShape (In := Limbs k) env (limbsOfBitsLin k w bits)) := by
      intro i hi
      simp only [evalShape_limbs, Vector.getElem_map, limbsOfBitsLin, Vector.getElem_ofFn,
        Lin.eval_compact, FieldModel.primeField_toNat]
      have hslice_bool : ∀ j : Fin w, IsBool ((limbBitsSlice k w bits ⟨i, hi⟩)[j].eval env) := by
        intro j
        simpa [limbBitsSlice] using hbool ⟨i * w + j.val, limbSlice_idx_lt hi j.isLt⟩
      have heval := fromBitsLin_eval env (limbBitsSlice k w bits ⟨i, hi⟩) hslice_bool
      have hlt_pow : bitsToNat ((limbBitsSlice k w bits ⟨i, hi⟩).map (Lin.eval env)) < 2 ^ w :=
        bitsToNat_lt _
      rw [heval, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlt_pow hw)]
      exact hlt_pow
    refine ⟨hbd, hnat, ?_⟩
    rw [limbs_eq_natToLimbs hbd, hnat]
  · circuit_simp [limbsOfBits, decide_eq_false hw] at hc

theorem limbsOfBits_complete (k w : Nat) (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (limbsOfBitsSpec (F := F) (H := H) k w).Complete (limbsOfBits k w) := by
  circuit_complete [limbsOfBits, decide_eq_true hw]

theorem limbsOfBits_implements (k w : Nat) (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (limbsOfBitsSpec (F := F) (H := H) k w).Implements (limbsOfBits k w) :=
  ⟨limbsOfBits_sound k w, limbsOfBits_complete k w hw⟩

private theorem limbsToFieldAux_eval (w : Nat) {k : Nat} (env : Env F) (xs : Vector (Lin F) k) :
    ∀ (m : Nat) (hm : m ≤ k),
      (limbsToFieldAux w xs m hm).eval env =
        ((limbsToNatAux w (xs.map (Lin.eval env)) m hm : Nat) : F)
  | 0, _ => by simp [limbsToFieldAux, limbsToNatAux]
  | m + 1, hm => by
    simp only [limbsToFieldAux, limbsToNatAux, Lin.eval_add, Lin.eval_scale, Vector.getElem_map,
      FieldModel.primeField_toNat, Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat]
    rw [limbsToFieldAux_eval w env xs m (Nat.le_of_succ_le hm)]
    ring

/-- Evaluating `limbsToField w x` equals the field cast of `limbsToNat w x`. -/
theorem limbsToField_eval (w : Nat) {k : Nat} (env : Env F) (x : Limbs k (Lin F)) :
    (limbsToField w x).eval env =
      ((limbsToNat w (evalShape (In := Limbs k) env x) : Nat) : F) := by
  unfold limbsToField limbsToNat
  rw [evalShape_limbs]
  exact limbsToFieldAux_eval w env x.limbs k (Nat.le_refl k)

/-- Specification of `limbsToFieldGadget w`: zero-constraint recomposition to
`((limbsToNat w x : Nat) : F)`. -/
def limbsToFieldSpec (w : Nat) {k : Nat} : Spec F H (Limbs k) Single where
  post x out := out = ((limbsToNat w x : Nat) : F)

theorem limbsToFieldGadget_sound (w : Nat) {k : Nat} :
    (limbsToFieldSpec (F := F) (H := H) (k := k) w).Sound (limbsToFieldGadget w) := by
  intro n env x _ _
  circuit_simp [limbsToFieldSpec, limbsToFieldGadget]
  exact limbsToField_eval w env x

theorem limbsToFieldGadget_complete (w : Nat) {k : Nat} :
    (limbsToFieldSpec (F := F) (H := H) (k := k) w).Complete (limbsToFieldGadget w) := by
  circuit_complete [limbsToFieldGadget]

theorem limbsToFieldGadget_implements (w : Nat) {k : Nat} :
    (limbsToFieldSpec (F := F) (H := H) (k := k) w).Implements (limbsToFieldGadget w) :=
  ⟨limbsToFieldGadget_sound w, limbsToFieldGadget_complete w⟩

theorem bitsPrefixNat_zeroPad {m n : Nat} (hle : m ≤ n) (v : Vector F m) :
    ∀ (j : Nat), j ≤ n →
      bitsPrefixNat (Vector.ofFn fun i : Fin n => if h : i.val < m then v[i.val] else 0) j =
        if j ≤ m then bitsPrefixNat v j else bitsPrefixNat v m
  | 0, _ => by simp [bitsPrefixNat]
  | j + 1, hj => by
    have ih := bitsPrefixNat_zeroPad hle v j (Nat.le_of_succ_le hj)
    have hj_lt : j < n := hj
    set pad : Vector F n := Vector.ofFn fun i : Fin n => if h : i.val < m then v[i.val] else 0
    have hget_pad : pad.getD j 0 = if h : j < m then v[j] else 0 := by
      simp [Vector.getD, hj_lt, pad]
    by_cases hjm : j < m
    · have hle_j : j ≤ m := Nat.le_of_lt hjm
      have hle_j1 : j + 1 ≤ m := hjm
      have hget_v : v.getD j 0 = v[j] := by simp [Vector.getD, hjm]
      simp only [bitsPrefixNat, ih, hle_j, hle_j1, ↓reduceIte, hget_pad, hjm, ↓reduceDIte, hget_v]
    · have hnot_le_j1 : ¬ (j + 1 ≤ m) := by omega
      have hpad0 : pad.getD j 0 = 0 := by simp [hget_pad, hjm]
      by_cases hjeq : j = m
      · subst j
        simp [bitsPrefixNat, ih, hpad0, hnot_le_j1]
      · have hnot_le_j : ¬ (j ≤ m) := by omega
        simp [bitsPrefixNat, ih, hnot_le_j, hnot_le_j1, hpad0]

theorem bitsToNat_zeroPad {m n : Nat} (hle : m ≤ n) (v : Vector F m) :
    bitsToNat (Vector.ofFn fun i : Fin n => if h : i.val < m then v[i.val] else 0) =
      bitsToNat v := by
  unfold bitsToNat
  rw [bitsPrefixNat_zeroPad hle v n (Nat.le_refl n)]
  by_cases heq : n = m
  · subst heq; simp
  · have hnot : ¬ (n ≤ m) := by omega
    simp [hnot]

/-- Specification of `fieldToLimbs`: unconditionally converts any field element `x` into `k`
`w`-bit bounded limbs encoding `FieldModel.toNat x` (`natToLimbs k w (FieldModel.toNat x)`). -/
def fieldToLimbsSpec (k w : Nat) : Spec F H Single (Limbs k) where
  post x out :=
    limbsBounded w out ∧
    limbsToNat w out = FieldModel.toNat x ∧
    out = natToLimbs k w (FieldModel.toNat x)

theorem fieldToLimbs_sound (k w fullBits : Nat) (hle : fullBits ≤ k * w)
    (hFull : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (fieldToLimbsSpec (F := F) (H := H) k w).Sound (fieldToLimbs k w fullBits hle) := by
  intro n env x _ hc
  circuit_simp [fieldToLimbs] at hc ⊢
  rcases hc with ⟨hc_bits, hc_ofBits⟩
  have hbits := toBitsCanonical_sound (H := H) fullBits hFull n env x trivial hc_bits
  simp only [toBitsStrictModulusSpec, evalShape_single, evalShape_vec] at hbits
  set bits := (toBitsCanonical (H := H) fullBits x).output n
  set padded : Vector (Lin F) (k * w) :=
    Vector.ofFn fun i : Fin (k * w) => if h : i.val < fullBits then bits[i.val] else 0
  have hpad_bool : ∀ i : Fin (k * w), IsBool ((evalShape (In := Vec (k * w)) env padded)[i]) := by
    intro i
    by_cases hi : i.val < fullBits <;> simp only [evalShape_vec, padded, Vector.getElem_map,
      Fin.getElem_fin, Vector.getElem_ofFn, hi, ↓reduceDIte]
    · simpa using hbits.1 ⟨i.val, hi⟩
    · exact Or.inl (Lin.eval_zero env)
  have hof := limbsOfBits_sound (H := H) k w (n + (toBitsCanonical (H := H) fullBits x).size n)
    env padded hpad_bool hc_ofBits
  simp only [limbsOfBitsSpec, evalShape_vec] at hof
  have hpad_map : padded.map (Lin.eval env) =
      Vector.ofFn fun i : Fin (k * w) =>
        if h : i.val < fullBits then (bits.map (Lin.eval env))[i.val] else 0 := by
    apply Vector.ext; intro i hi
    by_cases hi' : i < fullBits <;> simp [padded, hi']
  have hpad_nat : bitsToNat (padded.map (Lin.eval env)) = FieldModel.toNat (x.eval env) := by
    rw [hpad_map, bitsToNat_zeroPad hle (bits.map (Lin.eval env)), hbits.2.2.1]
  circuit_simp [fieldToLimbsSpec]
  rcases hof with ⟨hbd, hnat, heq⟩
  refine ⟨hbd, hnat.trans hpad_nat, ?_⟩
  rw [heq, hpad_nat]

theorem fieldToLimbs_complete (k w fullBits : Nat) (hle : fullBits ≤ k * w)
    (hFull : FieldModel.modulus F ≤ 2 ^ fullBits) (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (fieldToLimbsSpec (F := F) (H := H) k w).Complete (fieldToLimbs k w fullBits hle) := by
  intro n h env x _ _ hh
  circuit_simp [fieldToLimbs] at hh ⊢
  rcases hh with ⟨hh_bits, hh_ofBits⟩
  have hc_bits := toBitsCanonical_complete (H := H) fullBits hFull n h env x trivial trivial hh_bits
  have hbits := toBitsCanonical_sound (H := H) fullBits hFull n env x trivial hc_bits
  simp only [toBitsStrictModulusSpec, evalShape_single, evalShape_vec] at hbits
  set bits := (toBitsCanonical (H := H) fullBits x).output n
  set padded : Vector (Lin F) (k * w) :=
    Vector.ofFn fun i : Fin (k * w) => if h : i.val < fullBits then bits[i.val] else 0
  have hpad_bool : ∀ i : Fin (k * w), IsBool ((evalShape (In := Vec (k * w)) env padded)[i]) := by
    intro i
    by_cases hi : i.val < fullBits <;> simp only [evalShape_vec, padded, Vector.getElem_map,
      Fin.getElem_fin, Vector.getElem_ofFn, hi, ↓reduceDIte]
    · simpa using hbits.1 ⟨i.val, hi⟩
    · exact Or.inl (Lin.eval_zero env)
  have hc_of := limbsOfBits_complete (H := H) k w hw
    (n + (toBitsCanonical (H := H) fullBits x).size n) h env padded hpad_bool trivial hh_ofBits
  exact ⟨hc_bits, hc_of⟩

theorem fieldToLimbs_implements (k w fullBits : Nat) (hle : fullBits ≤ k * w)
    (hFull : FieldModel.modulus F ≤ 2 ^ fullBits) (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (fieldToLimbsSpec (F := F) (H := H) k w).Implements (fieldToLimbs k w fullBits hle) :=
  ⟨fieldToLimbs_sound k w fullBits hle hFull, fieldToLimbs_complete k w fullBits hle hFull hw⟩

/-! ## `limbsReduceWith` / `limbsReduce` -/

/-- Functional specification of `limbsReduceWith` / `limbsReduce`: reduces a `w`-bounded `k`-limb
integer `x` modulo `mLimbs`, guaranteeing `limbsBounded w out` and
`limbsToNat w out = limbsToNat w x % limbsToNat w mLimbs`. -/
def limbsReduceSpec (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    Spec F H (Limbs k) (Limbs k) where
  pre x := limbsBounded w x
  post x out :=
    limbsBounded w out ∧
    limbsToNat w out = limbsToNat w x % limbsToNat w mLimbs

theorem limbsReduceWith_sound {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : Sound mul' (limbsMulSpec w))
    (hadd : Sound add' (limbsAddSpec w)) :
    Sound (limbsReduceWith w mLimbs mul' add') (limbsReduceSpec w mLimbs) := by
  intro n env x hpre hc
  have hmAll := limbsBounded_all_eq_true hmBd
  by_cases hmPos : 0 < limbsToNat w mLimbs
  · have hmNe : (limbsToNat w mLimbs != 0) = true := by
      simp [bne_iff_ne, Nat.ne_of_gt hmPos]
    circuit_simp [limbsReduceWith, hmAll, hmNe, decide_eq_true hw, assertEq] at hc
    obtain ⟨hcRq, hcRr, hcLt, hcQm, hcAdd, hCarry0, hcEq⟩ := hc
    set q : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => .var (.aux (n + i.val))⟩
    set r : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => .var (.aux (n + k + i.val))⟩
    set n1 := n + k + k
    set n2 := n1 + (assertLimbsRange (H := H) w q).size n1
    set n3 := n2 + (assertLimbsRange (H := H) w r).size n2
    set n4 := n3 + (assertLimbsLessThanConst (H := H) w mLimbs r).size n3
    set qmProd := (mul' (q, limbsConst mLimbs)).output n4
    set n5 := n4 + (mul' (q, limbsConst mLimbs)).size n4
    set rhs := (add' (qmProd, limbsZeroExtend r)).output n5
    set n6 := n5 + (add' (qmProd, limbsZeroExtend r)).size n5
    have hqBd : limbsBounded w (evalShape (In := Limbs k) env q) :=
      assertLimbsRange_sound hw n1 env q trivial hcRq
    have hrBd : limbsBounded w (evalShape (In := Limbs k) env r) :=
      assertLimbsRange_sound hw n2 env r trivial hcRr
    have hrLt : limbsToNat w (evalShape (In := Limbs k) env r) < limbsToNat w mLimbs :=
      assertLimbsLessThanConst_sound n3 env r hrBd hcLt
    have hmConstBd : limbsBounded w (evalShape (In := Limbs k) env (limbsConst mLimbs)) := by
      rw [evalShape_limbsConst]; exact hmBd
    have hQmSpec := hmul n4 env (q, limbsConst mLimbs) ⟨hqBd, hmConstBd⟩ hcQm
    simp only [limbsMulSpec, evalShape_both, evalShape_limbsConst] at hQmSpec
    have hrExtBd : limbsBounded w (evalShape (In := Limbs (2 * k)) env (limbsZeroExtend r)) := by
      rw [evalShape_limbsZeroExtend]; exact limbsBounded_zeroExtend hrBd
    have hAddSpec := hadd n5 env (qmProd, limbsZeroExtend r) ⟨hQmSpec.1, hrExtBd⟩ hcAdd
    simp only [limbsAddSpec, evalShape_both, evalShape_limbsAddOut] at hAddSpec
    have hEqSpec := assertLimbsEq_sound n6 env (limbsZeroExtend x, rhs.sum) trivial hcEq
    simp only [assertLimbsEqSpec, evalShape_both] at hEqSpec
    have hCarryZero : rhs.carry.eval env = 0 := eq_constraint_iff.mp hCarry0
    have hEuc :
        limbsToNat w (evalShape (In := Limbs k) env x) =
        limbsToNat w (evalShape (In := Limbs k) env q) * limbsToNat w mLimbs +
          limbsToNat w (evalShape (In := Limbs k) env r) := by
      have hSum := hAddSpec.2.2
      rw [hCarryZero, FieldModel.toNat_zero, zero_mul, Nat.add_zero, evalShape_limbsZeroExtend,
          limbsToNat_zeroExtend] at hSum
      have hEqNat := congrArg (limbsToNat w) hEqSpec
      rw [evalShape_limbsZeroExtend, limbsToNat_zeroExtend] at hEqNat
      rw [hEqNat, hSum, hQmSpec.2]
    circuit_simp [limbsReduceSpec, limbsReduceWith, hmAll, hmNe, decide_eq_true hw, assertEq]
    refine ⟨hrBd, ?_⟩
    rw [hEuc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrLt]
  · have hmZero : (limbsToNat w mLimbs != 0) = false := by
      simp; omega
    circuit_simp [limbsReduceWith, hmAll, hmZero] at hc

theorem limbsReduceWith_complete {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : Implements mul' (limbsMulSpec w))
    (hadd : Implements add' (limbsAddSpec w)) :
    Complete (limbsReduceWith w mLimbs mul' add') (limbsReduceSpec w mLimbs) := by
  intro n h env x hpre _ hh
  have hmAll := limbsBounded_all_eq_true hmBd
  have hmNe : (limbsToNat w mLimbs != 0) = true := by
    simp [bne_iff_ne, Nat.ne_of_gt hmPos]
  circuit_simp [limbsReduceWith, hmAll, hmNe, decide_eq_true hw, assertEq] at hh ⊢
  obtain ⟨hhQ, hhR, hhRq, hhRr, hhLt, hhQm, hhAdd, hhEq⟩ := hh
  set q : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => .var (.aux (n + i.val))⟩
  set r : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => .var (.aux (n + k + i.val))⟩
  set n1 := n + k + k
  set n2 := n1 + (assertLimbsRange (H := H) w q).size n1
  set n3 := n2 + (assertLimbsRange (H := H) w r).size n2
  set n4 := n3 + (assertLimbsLessThanConst (H := H) w mLimbs r).size n3
  set qmProd := (mul' (q, limbsConst mLimbs)).output n4
  set n5 := n4 + (mul' (q, limbsConst mLimbs)).size n4
  set rhs := (add' (qmProd, limbsZeroExtend r)).output n5
  set n6 := n5 + (add' (qmProd, limbsZeroExtend r)).size n5
  set xVal := limbsToNat w (evalShape (In := Limbs k) env x)
  set mVal := limbsToNat w mLimbs
  have hmNe' : mVal ≠ 0 := Nat.ne_of_gt hmPos
  have hqEval : evalShape (In := Limbs k) env q = natToLimbs k w (xVal / mVal) := by
    simp only [evalShape_limbs, q]
    congr 1; apply Vector.ext; intro i hi
    simp only [Vector.getElem_map, Vector.getElem_ofFn, Lin.eval_var, Env.get_aux]
    have hgi := hhQ i hi
    simp only [hmNe', ↓reduceIte, natToLimbs, Vector.getElem_ofFn] at hgi ⊢
    exact hgi
  have hrEval : evalShape (In := Limbs k) env r = natToLimbs k w (xVal % mVal) := by
    simp only [evalShape_limbs, r]
    congr 1; apply Vector.ext; intro i hi
    simp only [Vector.getElem_map, Vector.getElem_ofFn, Lin.eval_var, Env.get_aux]
    have hgi := hhR i hi
    simp only [hmNe', ↓reduceIte, natToLimbs, Vector.getElem_ofFn] at hgi ⊢
    exact hgi
  have hqBd : limbsBounded w (evalShape (In := Limbs k) env q) := by
    rw [hqEval]; exact limbsBounded_natToLimbs hw _
  have hrBd : limbsBounded w (evalShape (In := Limbs k) env r) := by
    rw [hrEval]; exact limbsBounded_natToLimbs hw _
  have hxLt : xVal < (2 ^ w) ^ k := limbsToNat_lt hpre
  have hqVal : limbsToNat w (evalShape (In := Limbs k) env q) = xVal / mVal := by
    rw [hqEval]
    exact limbsToNat_natToLimbs hw (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hxLt)
  have hrVal : limbsToNat w (evalShape (In := Limbs k) env r) = xVal % mVal := by
    rw [hrEval]
    have hremLt : xVal % mVal < (2 ^ w) ^ k :=
      Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd)
    exact limbsToNat_natToLimbs hw hremLt
  have hrLtVal : limbsToNat w (evalShape (In := Limbs k) env r) < mVal := by
    rw [hrVal]; exact Nat.mod_lt _ hmPos
  have hmConstBd : limbsBounded w (evalShape (In := Limbs k) env (limbsConst mLimbs)) := by
    rw [evalShape_limbsConst]; exact hmBd
  have hcRq := assertLimbsRange_complete hw n1 h env q trivial hqBd trivial hhRq
  have hcRr := assertLimbsRange_complete hw n2 h env r trivial hrBd trivial hhRr
  have hcLt := assertLimbsLessThanConst_complete hw hmBd n3 h env r hrBd hrLtVal trivial hhLt
  have hcQm := hmul.complete n4 h env (q, limbsConst mLimbs) ⟨hqBd, hmConstBd⟩ trivial hhQm
  have hQmSpec := hmul.sound n4 env (q, limbsConst mLimbs) ⟨hqBd, hmConstBd⟩ hcQm
  simp only [limbsMulSpec, evalShape_both, evalShape_limbsConst] at hQmSpec
  have hrExtBd : limbsBounded w (evalShape (In := Limbs (2 * k)) env (limbsZeroExtend r)) := by
    rw [evalShape_limbsZeroExtend]; exact limbsBounded_zeroExtend hrBd
  have hcAdd := hadd.complete n5 h env (qmProd, limbsZeroExtend r) ⟨hQmSpec.1, hrExtBd⟩ trivial hhAdd
  have hAddSpec := hadd.sound n5 env (qmProd, limbsZeroExtend r) ⟨hQmSpec.1, hrExtBd⟩ hcAdd
  simp only [limbsAddSpec, evalShape_both, evalShape_limbsAddOut] at hAddSpec
  have hSum := hAddSpec.2.2
  rw [evalShape_limbsZeroExtend, limbsToNat_zeroExtend] at hSum
  have hSumEq : limbsToNat w (evalShape (In := Limbs (2 * k)) env rhs.sum) +
      FieldModel.toNat (rhs.carry.eval env) * (2 ^ w) ^ (2 * k) = xVal := by
    rw [hSum, hQmSpec.2, hqVal, hrVal, Nat.mul_comm]
    exact Nat.div_add_mod xVal mVal
  have hxLt2k : xVal < (2 ^ w) ^ (2 * k) :=
    Nat.lt_of_lt_of_le hxLt (Nat.pow_le_pow_right (Nat.two_pow_pos w) (by omega))
  have hCarry0Nat : FieldModel.toNat (rhs.carry.eval env) = 0 := by
    by_contra hne
    have hge1 : 1 ≤ FieldModel.toNat (rhs.carry.eval env) := by omega
    have hbig : (2 ^ w) ^ (2 * k) ≤
        FieldModel.toNat (rhs.carry.eval env) * (2 ^ w) ^ (2 * k) := by
      simpa using Nat.mul_le_mul_right ((2 ^ w) ^ (2 * k)) hge1
    omega
  have hCarry0 : rhs.carry.eval env = 0 := FieldModel.toNat_eq_zero.mp hCarry0Nat
  have hLimbsEq :
      evalShape (In := Limbs (2 * k)) env (limbsZeroExtend x) =
      evalShape (In := Limbs (2 * k)) env rhs.sum := by
    rw [hCarry0Nat, zero_mul, Nat.add_zero] at hSumEq
    have hxExtBd : limbsBounded w (evalShape (In := Limbs (2 * k)) env (limbsZeroExtend x)) := by
      rw [evalShape_limbsZeroExtend]; exact limbsBounded_zeroExtend hpre
    have hNatValEq : limbsToNat w (evalShape (In := Limbs (2 * k)) env (limbsZeroExtend x)) =
        limbsToNat w (evalShape (In := Limbs (2 * k)) env rhs.sum) := by
      rw [evalShape_limbsZeroExtend, limbsToNat_zeroExtend, hSumEq]
    rw [limbs_eq_natToLimbs hxExtBd, limbs_eq_natToLimbs hAddSpec.1, hNatValEq]
  have hcEq := assertLimbsEq_complete n6 h env (limbsZeroExtend x, rhs.sum)
    trivial hLimbsEq trivial hhEq
  exact ⟨hcRq, hcRr, hcLt, hcQm, hcAdd, by rw [hCarry0, sub_self, zero_mul], hcEq⟩

theorem limbsReduceWith_implements {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : Implements mul' (limbsMulSpec w))
    (hadd : Implements add' (limbsAddSpec w)) :
    Implements (limbsReduceWith w mLimbs mul' add') (limbsReduceSpec w mLimbs) :=
  ⟨limbsReduceWith_sound hw hmBd hmul.sound hadd.sound,
   limbsReduceWith_complete hw hmBd hmPos hmul hadd⟩

theorem limbsReduce_implements {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    Implements (limbsReduce (F := F) (H := H) (k := k) w cw mLimbs) (limbsReduceSpec w mLimbs) := by
  have hw : 2 ^ w ≤ FieldModel.modulus F := by
    have : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ w)
    omega
  exact limbsReduceWith_implements hw hmBd hmPos
    (limbsMul_implements hw1 hcw hmod) (limbsAdd_implements hAddMod)

/-! ## `limbsAddModWith` / `limbsAddMod` -/

/-- Specification of `limbsAddModWith` / `limbsAddMod`:
- `pre`: inputs `a, b` have `w`-bit bounded limbs.
- `advice` (completeness-only, NOT assumed by `Sound`!): `val(a) + val(b) < 2 * val(m)` (holds
  automatically whenever `val(a) < val(m)` and `val(b) < val(m)`).
- `post`: `out` has `w`-bit bounded limbs and `limbsToNat w out = (limbsToNat w a + limbsToNat w b) % limbsToNat w mLimbs`. -/
def limbsAddModSpec (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    Spec F H (Both (Limbs k) (Limbs k)) (Limbs k) where
  pre ab := limbsBounded w ab.1 ∧ limbsBounded w ab.2
  advice _ ab :=
    limbsToNat w ab.1 + limbsToNat w ab.2 < 2 * limbsToNat w mLimbs
  post ab out :=
    limbsBounded w out ∧
    limbsToNat w out = (limbsToNat w ab.1 + limbsToNat w ab.2) % limbsToNat w mLimbs

/-- Convenience lemma: inputs strictly below `mLimbs` satisfy `limbsAddModSpec.advice`. -/
theorem limbsAddModSpec_advice_of_lt {w k : Nat} {mLimbs a b : Limbs k F} (h : H)
    (ha : limbsToNat w a < limbsToNat w mLimbs)
    (hb : limbsToNat w b < limbsToNat w mLimbs) :
    (limbsAddModSpec (H := H) w mLimbs).advice h (a, b) := by
  simp only [limbsAddModSpec]
  omega

private theorem qmLimbs_eval_prop {w k : Nat} (env : Env F) (qBit : Lin F)
    (mLimbs : Limbs k F) (hmBd : limbsBounded w mLimbs)
    (hqBool : IsBool (qBit.eval env)) :
    let qm : Limbs k (Lin F) := ⟨mLimbs.limbs.map fun l => .scale l qBit⟩
    limbsBounded w (evalShape (In := Limbs k) env qm) ∧
    limbsToNat w (evalShape (In := Limbs k) env qm) =
      FieldModel.toNat (qBit.eval env) * limbsToNat w mLimbs := by
  intro qm
  rcases hqBool with h0 | h1
  · have heval0 : evalShape (In := Limbs k) env qm = ⟨Vector.replicate k (0 : F)⟩ := by
      simp only [evalShape_limbs, qm]
      congr 1; apply Vector.ext; intro i hi
      simp [h0]
    have hbd0 : limbsBounded w (evalShape (In := Limbs k) env qm) := by
      intro i hi
      rw [heval0]
      simp [FieldModel.primeField_toNat, Nat.two_pow_pos w]
    have hval0 : limbsToNat w (evalShape (In := Limbs k) env qm) = 0 := by
      rw [heval0]
      have haux : ∀ (m : Nat) (hm : m ≤ k),
          limbsToNatAux w (Vector.replicate k (0 : F)) m hm = 0 := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          simp [limbsToNatAux, FieldModel.primeField_toNat, ih (Nat.le_of_succ_le hm)]
      exact haux k (Nat.le_refl k)
    refine ⟨hbd0, ?_⟩
    rw [hval0, h0, FieldModel.toNat_zero, zero_mul]
  · have heval1 : evalShape (In := Limbs k) env qm = mLimbs := by
      cases mLimbs with
      | mk v =>
        simp only [evalShape_limbs, qm]
        congr 1; apply Vector.ext; intro i hi
        simp [h1]
    refine ⟨by rw [heval1]; exact hmBd, ?_⟩
    rw [heval1, h1, FieldModel.toNat_one, one_mul]

theorem limbsAddModWith_sound {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs)
    {add' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsAddOut k (Lin F))}
    (hadd : Sound add' (limbsAddSpec w)) :
    Sound (limbsAddModWith w mLimbs add') (limbsAddModSpec w mLimbs) := by
  intro n env ab hpre hc
  have hmAll := limbsBounded_all_eq_true hmBd
  by_cases hmPos : 0 < limbsToNat w mLimbs
  · have hmNe : (limbsToNat w mLimbs != 0) = true := by
      simp [bne_iff_ne, Nat.ne_of_gt hmPos]
    circuit_simp [limbsAddModWith, hmAll, hmNe, decide_eq_true hw, assertBool, assertEq] at hc
    obtain ⟨hcQBool, hcRr, hcLt, hcLhs, hcRhs, hcEqSum, hCarryEq⟩ := hc
    set qBit : Lin F := .var (.aux n)
    set r : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => .var (.aux (n + 1 + i.val))⟩
    set n1 := n + 1 + k
    set n2 := n1 + (assertLimbsRange (H := H) w r).size n1
    set n3 := n2 + (assertLimbsLessThanConst (H := H) w mLimbs r).size n2
    set qmLimbs : Limbs k (Lin F) := ⟨mLimbs.limbs.map fun l => .scale l qBit⟩
    set lhs := (add' (ab.1, ab.2)).output n3
    set n4 := n3 + (add' (ab.1, ab.2)).size n3
    set rhs := (add' (qmLimbs, r)).output n4
    have hqBool : IsBool (qBit.eval env) := by
      simpa [qBit, IsBool] using bool_constraint_iff.mp hcQBool
    have hrBd : limbsBounded w (evalShape (In := Limbs k) env r) :=
      assertLimbsRange_sound hw n1 env r trivial hcRr
    have hrLt : limbsToNat w (evalShape (In := Limbs k) env r) < limbsToNat w mLimbs :=
      assertLimbsLessThanConst_sound n2 env r hrBd hcLt
    have ⟨hqmBd, hqmVal⟩ := qmLimbs_eval_prop env qBit mLimbs hmBd hqBool
    have hLhsSpec := hadd n3 env (ab.1, ab.2) hpre hcLhs
    have hRhsSpec := hadd n4 env (qmLimbs, r) ⟨hqmBd, hrBd⟩ hcRhs
    simp only [limbsAddSpec, evalShape_both, evalShape_limbsAddOut] at hLhsSpec hRhsSpec
    have hSumEq := assertLimbsEq_sound (n4 + (add' (qmLimbs, r)).size n4) env
      (lhs.sum, rhs.sum) trivial hcEqSum
    simp only [assertLimbsEqSpec, evalShape_both] at hSumEq
    have hCarry : lhs.carry.eval env = rhs.carry.eval env := eq_constraint_iff.mp hCarryEq
    have hAddEq :
        limbsToNat w (evalShape (In := Limbs k) env ab.1) +
          limbsToNat w (evalShape (In := Limbs k) env ab.2) =
        FieldModel.toNat (qBit.eval env) * limbsToNat w mLimbs +
          limbsToNat w (evalShape (In := Limbs k) env r) := by
      rw [← hLhsSpec.2.2, hSumEq, hCarry, hRhsSpec.2.2, hqmVal]
    circuit_simp [limbsAddModSpec, limbsAddModWith, hmAll, hmNe, decide_eq_true hw, assertBool,
      assertEq]
    refine ⟨hrBd, ?_⟩
    rw [hAddEq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrLt]
  · have hmZero : (limbsToNat w mLimbs != 0) = false := by
      simp; omega
    circuit_simp [limbsAddModWith, hmAll, hmZero] at hc

theorem limbsAddModWith_complete {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {add' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsAddOut k (Lin F))}
    (hadd : Implements add' (limbsAddSpec w)) :
    Complete (limbsAddModWith w mLimbs add') (limbsAddModSpec w mLimbs) := by
  intro n h env ab hpre hadv hh
  have hmAll := limbsBounded_all_eq_true hmBd
  have hmNe : (limbsToNat w mLimbs != 0) = true := by
    simp [bne_iff_ne, Nat.ne_of_gt hmPos]
  simp only [limbsAddModSpec, evalShape_both] at hadv
  circuit_simp [limbsAddModWith, hmAll, hmNe, decide_eq_true hw, assertBool, assertEq] at hh ⊢
  obtain ⟨hhQ, hhR, hhRr, hhLt, hhLhs, hhRhs, hhEqSum⟩ := hh
  set qBit : Lin F := .var (.aux n)
  set r : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => .var (.aux (n + 1 + i.val))⟩
  set n1 := n + 1 + k
  set n2 := n1 + (assertLimbsRange (H := H) w r).size n1
  set n3 := n2 + (assertLimbsLessThanConst (H := H) w mLimbs r).size n2
  set qmLimbs : Limbs k (Lin F) := ⟨mLimbs.limbs.map fun l => .scale l qBit⟩
  set lhs := (add' (ab.1, ab.2)).output n3
  set n4 := n3 + (add' (ab.1, ab.2)).size n3
  set rhs := (add' (qmLimbs, r)).output n4
  set aVal := limbsToNat w (evalShape (In := Limbs k) env ab.1)
  set bVal := limbsToNat w (evalShape (In := Limbs k) env ab.2)
  set mVal := limbsToNat w mLimbs
  have hmNe' : mVal ≠ 0 := Nat.ne_of_gt hmPos
  have hqEval : qBit.eval env = if aVal + bVal < mVal then 0 else 1 := by
    simpa [qBit, aVal, bVal, mVal] using hhQ
  have hqBool : IsBool (qBit.eval env) := by
    rw [hqEval]; split_ifs <;> simp [IsBool]
  have hrEval : evalShape (In := Limbs k) env r = natToLimbs k w ((aVal + bVal) % mVal) := by
    simp only [evalShape_limbs, r]
    congr 1; apply Vector.ext; intro i hi
    simp only [Vector.getElem_map, Vector.getElem_ofFn, Lin.eval_var, Env.get_aux]
    have hgi := hhR i hi
    simp only [hmNe', ↓reduceIte, natToLimbs, Vector.getElem_ofFn] at hgi ⊢
    exact hgi
  have hrBd : limbsBounded w (evalShape (In := Limbs k) env r) := by
    rw [hrEval]; exact limbsBounded_natToLimbs hw _
  have hrVal : limbsToNat w (evalShape (In := Limbs k) env r) = (aVal + bVal) % mVal := by
    rw [hrEval]
    have hremLt : (aVal + bVal) % mVal < (2 ^ w) ^ k :=
      Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd)
    exact limbsToNat_natToLimbs hw hremLt
  have hrLtVal : limbsToNat w (evalShape (In := Limbs k) env r) < mVal := by
    rw [hrVal]; exact Nat.mod_lt _ hmPos
  have ⟨hqmBd, hqmVal⟩ := qmLimbs_eval_prop env qBit mLimbs hmBd hqBool
  have hcRr := assertLimbsRange_complete hw n1 h env r trivial hrBd trivial hhRr
  have hcLt := assertLimbsLessThanConst_complete hw hmBd n2 h env r hrBd hrLtVal trivial hhLt
  have hcLhs := hadd.complete n3 h env (ab.1, ab.2) hpre trivial hhLhs
  have hLhsSpec := hadd.sound n3 env (ab.1, ab.2) hpre hcLhs
  have hcRhs := hadd.complete n4 h env (qmLimbs, r) ⟨hqmBd, hrBd⟩ trivial hhRhs
  have hRhsSpec := hadd.sound n4 env (qmLimbs, r) ⟨hqmBd, hrBd⟩ hcRhs
  simp only [limbsAddSpec, evalShape_both, evalShape_limbsAddOut] at hLhsSpec hRhsSpec
  have hQmR_eq : FieldModel.toNat (qBit.eval env) * mVal +
      limbsToNat w (evalShape (In := Limbs k) env r) = aVal + bVal := by
    rw [hqEval, hrVal]
    by_cases hlt : aVal + bVal < mVal
    · simp [hlt, Nat.mod_eq_of_lt hlt]
    · have hge : mVal ≤ aVal + bVal := Nat.le_of_not_lt hlt
      have hdiv1 : (aVal + bVal) / mVal = 1 := by
        have h1 : 1 ≤ (aVal + bVal) / mVal := (Nat.le_div_iff_mul_le hmPos).mpr (by omega)
        have h2 : (aVal + bVal) / mVal < 2 := (Nat.div_lt_iff_lt_mul hmPos).mpr (by omega)
        omega
      have hdm := Nat.div_add_mod (aVal + bVal) mVal
      rw [hdiv1, Nat.mul_one] at hdm
      simp [hlt, hdm]
  have hBothEq :
      limbsToNat w (evalShape (In := Limbs k) env lhs.sum) +
        FieldModel.toNat (lhs.carry.eval env) * (2 ^ w) ^ k =
      limbsToNat w (evalShape (In := Limbs k) env rhs.sum) +
        FieldModel.toNat (rhs.carry.eval env) * (2 ^ w) ^ k := by
    rw [hLhsSpec.2.2, hRhsSpec.2.2, hqmVal]
    change aVal + bVal = FieldModel.toNat (qBit.eval env) * mVal + _
    exact hQmR_eq.symm
  have hLhsSumLt : limbsToNat w (evalShape (In := Limbs k) env lhs.sum) < (2 ^ w) ^ k :=
    limbsToNat_lt hLhsSpec.1
  have hRhsSumLt : limbsToNat w (evalShape (In := Limbs k) env rhs.sum) < (2 ^ w) ^ k :=
    limbsToNat_lt hRhsSpec.1
  have hLhsCarry : IsBool (lhs.carry.eval env) := hLhsSpec.2.1
  have hRhsCarry : IsBool (rhs.carry.eval env) := hRhsSpec.2.1
  have hCarryNatEq : FieldModel.toNat (lhs.carry.eval env) = FieldModel.toNat (rhs.carry.eval env) := by
    rcases hLhsCarry with h1 | h1 <;> rcases hRhsCarry with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2] at hLhsSumLt hRhsSumLt hBothEq; omega
    · simp [h1, h2] at hLhsSumLt hRhsSumLt hBothEq; omega
    · simp [h1, h2]
  have hCarryEq : lhs.carry.eval env = rhs.carry.eval env :=
    FieldModel.toNat_injective hCarryNatEq
  have hSumNatEq :
      limbsToNat w (evalShape (In := Limbs k) env lhs.sum) =
      limbsToNat w (evalShape (In := Limbs k) env rhs.sum) := by
    rw [hCarryNatEq] at hBothEq; omega
  have hLimbsEq :
      evalShape (In := Limbs k) env lhs.sum = evalShape (In := Limbs k) env rhs.sum := by
    rw [limbs_eq_natToLimbs hLhsSpec.1, limbs_eq_natToLimbs hRhsSpec.1, hSumNatEq]
  have hcEqSum := assertLimbsEq_complete (n4 + (add' (qmLimbs, r)).size n4) h env
    (lhs.sum, rhs.sum) trivial hLimbsEq trivial hhEqSum
  refine ⟨bool_constraint_iff.mpr hqBool, hcRr, hcLt, hcLhs, hcRhs, hcEqSum, ?_⟩
  rw [hCarryEq, sub_self, zero_mul]

theorem limbsAddModWith_implements {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {add' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsAddOut k (Lin F))}
    (hadd : Implements add' (limbsAddSpec w)) :
    Implements (limbsAddModWith w mLimbs add') (limbsAddModSpec w mLimbs) :=
  ⟨limbsAddModWith_sound hw hmBd hadd.sound,
   limbsAddModWith_complete hw hmBd hmPos hadd⟩

theorem limbsAddMod_implements {w k : Nat} {mLimbs : Limbs k F}
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs) :
    Implements (limbsAddMod (F := F) (H := H) (k := k) w mLimbs) (limbsAddModSpec w mLimbs) := by
  have hw : 2 ^ w ≤ FieldModel.modulus F := by
    have : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ w)
    omega
  exact limbsAddModWith_implements hw hmBd hmPos (limbsAdd_implements hAddMod)

/-! ## `limbsMulAddModWith` / `limbsMulAddMod` -/

/-- Specification of `limbsMulAddModWith` / `limbsMulAddMod`: computes `(x₁ + r * x₂) % m` on
`w`-bounded `k`-limb inputs `(x₁, r, x₂)`. -/
def limbsMulAddModSpec (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    Spec F H (Triple (Limbs k) (Limbs k) (Limbs k)) (Limbs k) where
  pre inp := limbsBounded w inp.1 ∧ limbsBounded w inp.2.1 ∧ limbsBounded w inp.2.2
  advice _ inp :=
    (limbsToNat w inp.2.1 * limbsToNat w inp.2.2) / limbsToNat w mLimbs < (2 ^ w) ^ k ∧
    limbsToNat w inp.1 + (limbsToNat w inp.2.1 * limbsToNat w inp.2.2) % limbsToNat w mLimbs <
      2 * limbsToNat w mLimbs
  post inp out :=
    limbsBounded w out ∧
    limbsToNat w out =
      (limbsToNat w inp.1 + limbsToNat w inp.2.1 * limbsToNat w inp.2.2) % limbsToNat w mLimbs

/-- Convenience lemma: if `x₁ < m`, `r < m` (e.g. a 128-bit challenge), and `x₂` is `w`-bounded,
then `(x₁, r, x₂)` satisfies `limbsMulAddModSpec.advice`. -/
theorem limbsMulAddMod_advice_of_lt {w k : Nat} {mLimbs x₁ r x₂ : Limbs k F} (h : H)
    (hmPos : 0 < limbsToNat w mLimbs)
    (hx1 : limbsToNat w x₁ < limbsToNat w mLimbs)
    (hr : limbsToNat w r < limbsToNat w mLimbs)
    (hx2 : limbsBounded w x₂) :
    (limbsMulAddModSpec (H := H) w mLimbs).advice h (x₁, r, x₂) := by
  simp only [limbsMulAddModSpec]
  refine ⟨mul_div_lt_of_lt_mod hr (limbsToNat_lt hx2) hmPos, ?_⟩
  have hmod : (limbsToNat w r * limbsToNat w x₂) % limbsToNat w mLimbs < limbsToNat w mLimbs :=
    Nat.mod_lt _ hmPos
  omega

theorem limbsMulAddModWith_sound {w k : Nat} {mLimbs : Limbs k F}
    {mulMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsMulModOut k (Lin F))}
    {addMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hmulMod : Sound mulMod' (limbsMulModSpec w mLimbs))
    (haddMod : Sound addMod' (limbsAddModSpec w mLimbs)) :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).Sound
      (fun inp => limbsMulAddModWith mulMod' addMod' inp.1 inp.2.1 inp.2.2) := by
  intro n env inp hpre hc
  simp only [limbsMulAddModSpec, evalShape_both] at hpre
  circuit_simp [limbsMulAddModWith] at hc ⊢
  rcases hc with ⟨hc_mul, hc_add⟩
  have hMul := hmulMod n env (inp.2.1, inp.2.2) ⟨hpre.2.1, hpre.2.2⟩ hc_mul
  simp only [limbsMulModSpec, evalShape_both, evalShape_limbsMulModOut] at hMul
  set prod := (mulMod' (inp.2.1, inp.2.2)).output n
  have hAdd := haddMod (n + (mulMod' (inp.2.1, inp.2.2)).size n) env
    (inp.1, prod.rem) ⟨hpre.1, hMul.2.1⟩ hc_add
  simp only [limbsAddModSpec, evalShape_both] at hAdd
  refine ⟨hAdd.1, ?_⟩
  rw [hAdd.2, hMul.2.2.1, Nat.add_mod_mod]

theorem limbsMulAddModWith_complete {w k : Nat} {mLimbs : Limbs k F}
    {mulMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsMulModOut k (Lin F))}
    {addMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hmulMod : Implements mulMod' (limbsMulModSpec w mLimbs))
    (haddMod : Complete addMod' (limbsAddModSpec w mLimbs)) :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).Complete
      (fun inp => limbsMulAddModWith mulMod' addMod' inp.1 inp.2.1 inp.2.2) := by
  intro n h env inp hpre hadv hh
  simp only [limbsMulAddModSpec, evalShape_both] at hpre hadv
  circuit_simp [limbsMulAddModWith] at hh ⊢
  rcases hh with ⟨hh_mul, hh_add⟩
  have hc_mul := hmulMod.complete n h env (inp.2.1, inp.2.2) ⟨hpre.2.1, hpre.2.2⟩ hadv.1 hh_mul
  have hMul := hmulMod.sound n env (inp.2.1, inp.2.2) ⟨hpre.2.1, hpre.2.2⟩ hc_mul
  simp only [limbsMulModSpec, evalShape_both, evalShape_limbsMulModOut] at hMul
  set prod := (mulMod' (inp.2.1, inp.2.2)).output n
  have hadv_add : (limbsAddModSpec (H := H) w mLimbs).advice h
      (evalShape (In := Both (Limbs k) (Limbs k)) env (inp.1, prod.rem)) := by
    simp only [limbsAddModSpec, evalShape_both]
    rw [hMul.2.2.1]
    exact hadv.2
  have hc_add := haddMod (n + (mulMod' (inp.2.1, inp.2.2)).size n) h env
    (inp.1, prod.rem) ⟨hpre.1, hMul.2.1⟩ hadv_add hh_add
  exact ⟨hc_mul, hc_add⟩

theorem limbsMulAddModWith_implements {w k : Nat} {mLimbs : Limbs k F}
    {mulMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsMulModOut k (Lin F))}
    {addMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hmulMod : Implements mulMod' (limbsMulModSpec w mLimbs))
    (haddMod : Implements addMod' (limbsAddModSpec w mLimbs)) :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).Implements
      (fun inp => limbsMulAddModWith mulMod' addMod' inp.1 inp.2.1 inp.2.2) :=
  ⟨limbsMulAddModWith_sound hmulMod.sound haddMod.sound,
   limbsMulAddModWith_complete hmulMod haddMod.complete⟩

theorem limbsMulAddMod_implements {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).Implements
      (fun inp => limbsMulAddMod w cw mLimbs inp.1 inp.2.1 inp.2.2) :=
  limbsMulAddModWith_implements
    (limbsMulMod_implements hw1 hcw hmod hmBd hmPos hAddMod)
    (limbsAddMod_implements hAddMod hmBd hmPos)

/-! ## `assertLimbsCanonicalFast` (shared-bit canonical check) -/

section FastCanonicalProofs

variable {F H : Type} [FieldModel F]

private theorem bitsPrefixNat_flattenLimbBits_step {k w : Nat}
    (limbBits : Vector (Vector F w) k) (m : Nat) (hm : m < k) :
    ∀ j, j ≤ w →
      bitsPrefixNat (flattenLimbBits limbBits) (m * w + j) =
        bitsPrefixNat (flattenLimbBits limbBits) (m * w) +
          bitsPrefixNat limbBits[m] j * (2 ^ w) ^ m
  | 0, _ => by simp [bitsPrefixNat]
  | j + 1, hj => by
    have ih := bitsPrefixNat_flattenLimbBits_step limbBits m hm j (Nat.le_of_succ_le hj)
    have hlt_kw : m * w + j < k * w := by
      calc m * w + j < m * w + w := Nat.add_lt_add_left hj _
        _ = (m + 1) * w := by rw [Nat.succ_mul]
        _ ≤ k * w := Nat.mul_le_mul_right w hm
    have hwPos : 0 < w := by omega
    have hdiv : (m * w + j) / w = m := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hwPos, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hmod : (m * w + j) % w = j := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have hjlt : j < w := hj
    have hget : (flattenLimbBits limbBits).getD (m * w + j) 0 = limbBits[m].getD j 0 := by
      have h1 : (flattenLimbBits limbBits).getD (m * w + j) 0 = (flattenLimbBits limbBits)[m * w + j] := by
        simp [Vector.getD, Array.getD, hlt_kw]
      have h2 : limbBits[m].getD j 0 = limbBits[m][j] := by
        simp [Vector.getD, Array.getD, hjlt]
      rw [h1, h2]
      simp [flattenLimbBits, hdiv, hmod]
    have hstep : m * w + (j + 1) = (m * w + j) + 1 := by omega
    rw [hstep, bitsPrefixNat, bitsPrefixNat, ih, hget, Nat.pow_add, Nat.pow_mul]
    ring

private theorem bitsPrefixNat_flattenLimbBits_limbs {k w : Nat}
    (limbBits : Vector (Vector F w) k) (x : Limbs k F)
    (hx : ∀ i (hi : i < k), bitsToNat limbBits[i] = FieldModel.toNat x.limbs[i]) :
    ∀ m (hm : m ≤ k),
      bitsPrefixNat (flattenLimbBits limbBits) (m * w) = limbsToNatAux w x.limbs m hm
  | 0, _ => by simp [bitsPrefixNat, limbsToNatAux]
  | m + 1, hm => by
    have hmul : (m + 1) * w = m * w + w := Nat.succ_mul m w
    rw [hmul, bitsPrefixNat_flattenLimbBits_step limbBits m hm w (Nat.le_refl w),
        bitsPrefixNat_flattenLimbBits_limbs limbBits x hx m (Nat.le_of_succ_le hm)]
    simp only [limbsToNatAux, FieldModel.primeField_toNat]
    have hbm : bitsPrefixNat limbBits[m] w = FieldModel.toNat x.limbs[m] := hx m hm
    rw [hbm]

private theorem bitsToNat_flattenLimbBits {k w : Nat}
    (limbBits : Vector (Vector F w) k) (x : Limbs k F)
    (hx : ∀ i (hi : i < k), bitsToNat limbBits[i] = FieldModel.toNat x.limbs[i]) :
    bitsToNat (flattenLimbBits limbBits) = limbsToNat w x :=
  bitsPrefixNat_flattenLimbBits_limbs limbBits x hx k (Nat.le_refl k)

private theorem flattenLimbBits_map {α β : Type} {k w : Nat} (f : α → β)
    (limbBits : Vector (Vector α w) k) :
    (flattenLimbBits limbBits).map f = flattenLimbBits (limbBits.map (Vector.map f)) := by
  ext i hi
  simp [flattenLimbBits]

theorem assertLimbsCanonicalFast_sound {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).Sound
      (assertLimbsCanonicalFast w mLimbs) := by
  intro n env x _ hc
  by_cases hguard : (limbsBoundedBool w mLimbs && decide (2 ^ w ≤ FieldModel.modulus F)) = true
  · circuit_simp [assertLimbsCanonicalFast, hguard] at hc
    rcases hc with ⟨hcMap, hcLt⟩
    have hcMap' : ConstraintsHold env ((Circuit.mapVec x.limbs (toBits (H := H) w)).ops n) := by
      simpa [Circuit.ops_mapVec] using hcMap
    set limbBits := (Circuit.mapVec x.limbs (toBits (H := H) w)).output n
    have hEach : ∀ i (hi : i < k),
        (∀ j : Fin w, IsBool ((limbBits[i].map (Lin.eval env))[j])) ∧
        bitsToNat (limbBits[i].map (Lin.eval env)) = FieldModel.toNat (x.limbs[i].eval env) ∧
        FieldModel.toNat (x.limbs[i].eval env) < 2 ^ w := by
      intro i hi
      exact Circuit.output_mapVec_get env n x.limbs (toBits (H := H) w)
        (fun wire bits =>
          (∀ j : Fin w, IsBool ((bits.map (Lin.eval env))[j])) ∧
          bitsToNat (bits.map (Lin.eval env)) = FieldModel.toNat (wire.eval env) ∧
          FieldModel.toNat (wire.eval env) < 2 ^ w)
        hcMap'
        (fun j _ m hm => by
          have hs := (toBits_implements_canonical (H := H) w hw).sound m env x.limbs[j] trivial hm
          simp only [toBitsCanonicalSpec, evalShape_single, evalShape_vec] at hs
          exact ⟨hs.1, hs.2.2.1, hs.2.1⟩)
        i hi
    have hBd : limbsBounded w (evalShape (In := Limbs k) env x) := by
      intro i hi
      simpa only [evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using
        (hEach i hi).2.2
    have hAllBool : ∀ j : Fin (k * w),
        IsBool (((flattenLimbBits limbBits).map (Lin.eval env))[j]) := by
      intro j
      simp only [flattenLimbBits]
      have hwPos : 0 < w := by
        rcases Nat.eq_zero_or_pos w with rfl | hpos
        · exact absurd j.isLt (by simp)
        · exact hpos
      have hLimb : j.val / w < k := Nat.div_lt_of_lt_mul (Nat.mul_comm k w ▸ j.isLt)
      have hBit : j.val % w < w := Nat.mod_lt j.val hwPos
      simpa using (hEach (j.val / w) hLimb).1 ⟨j.val % w, hBit⟩
    have hLt := assertLessThanConstFast_sound (H := H) (k * w) (limbsToNat w mLimbs)
      _ env (flattenLimbBits limbBits) hAllBool hcLt
    simp only [assertLessThanConstSpec, evalShape_vec] at hLt
    rw [flattenLimbBits_map, bitsToNat_flattenLimbBits (limbBits.map (Vector.map (Lin.eval env)))
      (evalShape (In := Limbs k) env x) (fun i hi => by
        simpa [evalShape_limbs] using (hEach i hi).2.1)] at hLt
    exact ⟨hBd, hLt⟩
  · have hgf : (limbsBoundedBool w mLimbs && decide (2 ^ w ≤ FieldModel.modulus F)) = false :=
      Bool.eq_false_iff.mpr hguard
    circuit_simp [assertLimbsCanonicalFast, hgf] at hc

theorem assertLimbsCanonicalFast_complete {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) :
    (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).Complete
      (assertLimbsCanonicalFast w mLimbs) := by
  intro n h env x _ hprop _ hh
  simp only [assertLimbsCanonicalSpec] at hprop
  have hmBool : limbsBoundedBool w mLimbs = true := limbsBoundedBool_eq_true.mpr hmBd
  have hguard : (limbsBoundedBool w mLimbs && decide (2 ^ w ≤ FieldModel.modulus F)) = true := by
    simp [hmBool, hw]
  circuit_simp [assertLimbsCanonicalFast, hguard] at hh ⊢
  rcases hh with ⟨hhMap, hhLt⟩
  have hhMap' : Honest h env n ((Circuit.mapVec x.limbs (toBits (H := H) w)).ops n) := by
    simpa [Circuit.ops_mapVec] using hhMap
  have hcMap : ConstraintsHold env ((Circuit.mapVec x.limbs (toBits (H := H) w)).ops n) :=
    Circuit.constraintsHold_mapVec_of_honest h env n x.limbs (toBits (H := H) w) hhMap'
      (fun i hi m hm => by
        have hlt : FieldModel.toNat (x.limbs[i].eval env) < 2 ^ w := by
          simpa only [evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using
            hprop.1 i hi
        exact toBits_complete (H := H) w hw m h env x.limbs[i] trivial hlt hm)
  set limbBits := (Circuit.mapVec x.limbs (toBits (H := H) w)).output n
  have hEach : ∀ i (hi : i < k),
      (∀ j : Fin w, IsBool ((limbBits[i].map (Lin.eval env))[j])) ∧
      bitsToNat (limbBits[i].map (Lin.eval env)) = FieldModel.toNat (x.limbs[i].eval env) := by
    intro i hi
    exact Circuit.output_mapVec_get env n x.limbs (toBits (H := H) w)
      (fun wire bits =>
        (∀ j : Fin w, IsBool ((bits.map (Lin.eval env))[j])) ∧
        bitsToNat (bits.map (Lin.eval env)) = FieldModel.toNat (wire.eval env))
      hcMap
      (fun j _ m hm => by
        have hs := (toBits_implements_canonical (H := H) w hw).sound m env x.limbs[j] trivial hm
        simp only [toBitsCanonicalSpec, evalShape_single, evalShape_vec] at hs
        exact ⟨hs.1, hs.2.2.1⟩)
      i hi
  have hAllBool : ∀ j : Fin (k * w),
      IsBool (((flattenLimbBits limbBits).map (Lin.eval env))[j]) := by
    intro j
    simp only [flattenLimbBits]
    have hwPos : 0 < w := by
      rcases Nat.eq_zero_or_pos w with rfl | hpos
      · exact absurd j.isLt (by simp)
      · exact hpos
    have hLimb : j.val / w < k := Nat.div_lt_of_lt_mul (Nat.mul_comm k w ▸ j.isLt)
    have hBit : j.val % w < w := Nat.mod_lt j.val hwPos
    simpa using (hEach (j.val / w) hLimb).1 ⟨j.val % w, hBit⟩
  have hBitsLt : bitsToNat ((flattenLimbBits limbBits).map (Lin.eval env)) < limbsToNat w mLimbs := by
    rw [flattenLimbBits_map, bitsToNat_flattenLimbBits (limbBits.map (Vector.map (Lin.eval env)))
      (evalShape (In := Limbs k) env x) (fun i hi => by
        simpa [evalShape_limbs] using (hEach i hi).2)]
    exact hprop.2
  have hhLt' : Honest h env (n + (Circuit.mapVec x.limbs (toBits (H := H) w)).size n)
      ((assertLessThanConstFast (H := H) (k * w) (limbsToNat w mLimbs) (flattenLimbBits limbBits)).ops
        (n + (Circuit.mapVec x.limbs (toBits (H := H) w)).size n)) := by
    simpa [Circuit.ops_mapVec, Circuit.size] using hhLt
  have hcLt := assertLessThanConstFast_complete (H := H) (k * w) (limbsToNat w mLimbs)
    _ h env (flattenLimbBits limbBits) hAllBool hBitsLt trivial hhLt'
  exact ⟨by simpa [Circuit.ops_mapVec] using hcMap, hcLt⟩

theorem assertLimbsCanonicalFast_implements {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) :
    (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).Implements
      (assertLimbsCanonicalFast w mLimbs) :=
  ⟨assertLimbsCanonicalFast_sound hw, assertLimbsCanonicalFast_complete hw hmBd⟩

end FastCanonicalProofs

/-! ## `limbsMulAddModGrouped` and `limbsMulAddModFast` (fused super-column multiply-add) -/

section FastMulAddModProofs

variable {F H : Type} [FieldModel F]

/-- Native positive column `t` of `x₁ + r * x₂`. -/
private def mulAddPosColNat {k : Nat} (x₁ r x₂ : Limbs k F) (t : Nat) : Nat :=
  schoolbookColNat r x₂ t + if h : t < k then FieldModel.toNat x₁.limbs[t] else 0

/-- Native negative column `t` of `(qLo + qHi * B^k) * m + rem`. -/
private def mulAddNegColNat {k : Nat} (mLimbs qLo : Limbs k F) (qHi : F) (rem : Limbs k F)
    (t : Nat) : Nat :=
  schoolbookColNat qLo mLimbs t +
    (if h : k ≤ t ∧ t - k < k then FieldModel.toNat qHi * FieldModel.toNat mLimbs.limbs[t - k] else 0) +
    (if h : t < k then FieldModel.toNat rem.limbs[t] else 0)

/-- Native base-`2^(2w)` positive super-column `j`. -/
private def mulAddPosSupNat (w : Nat) {k : Nat} (x₁ r x₂ : Limbs k F) (j : Nat) : Nat :=
  mulAddPosColNat x₁ r x₂ (2 * j) + 2 ^ w * mulAddPosColNat x₁ r x₂ (2 * j + 1)

/-- Native base-`2^(2w)` negative super-column `j`. -/
private def mulAddNegSupNat (w : Nat) {k : Nat} (mLimbs qLo : Limbs k F) (qHi : F) (rem : Limbs k F)
    (j : Nat) : Nat :=
  mulAddNegColNat mLimbs qLo qHi rem (2 * j) + 2 ^ w * mulAddNegColNat mLimbs qLo qHi rem (2 * j + 1)

/-- Weighted sum of the first `m` base-`2^(2w)` positive super-columns. -/
private def posSupWeightedSum (w : Nat) {k : Nat} (x₁ r x₂ : Limbs k F) : Nat → Nat
  | 0 => 0
  | m + 1 => posSupWeightedSum w x₁ r x₂ m + mulAddPosSupNat w x₁ r x₂ m * (2 ^ (2 * w)) ^ m

/-- Weighted sum of the first `m` base-`2^(2w)` negative super-columns. -/
private def negSupWeightedSum (w : Nat) {k : Nat} (mLimbs qLo : Limbs k F) (qHi : F)
    (rem : Limbs k F) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    negSupWeightedSum w mLimbs qLo qHi rem m +
      mulAddNegSupNat w mLimbs qLo qHi rem m * (2 ^ (2 * w)) ^ m

private theorem eval_schoolbookColConstLinAux {k : Nat} (env : Env F)
    (q : Limbs k (Lin F)) (mLimbs : Limbs k F) (t : Nat) :
    ∀ (m : Nat) (hm : m ≤ k),
      (schoolbookColConstLinAux q mLimbs t m hm).eval env =
        ((schoolbookColNatAux (q.limbs.map (Lin.eval env)) mLimbs.limbs t m hm : Nat) : F)
  | 0, _ => by simp [schoolbookColConstLinAux, schoolbookColNatAux]
  | m + 1, hm => by
    simp only [schoolbookColConstLinAux, schoolbookColNatAux]
    by_cases hcond : m ≤ t ∧ t - m < k
    · simp only [dite_eq_left hcond, Lin.eval_add, Lin.eval_scale, Nat.cast_add, Nat.cast_mul,
        Vector.getElem_map, FieldModel.primeField_toNat, FieldModel.cast_toNat]
      rw [eval_schoolbookColConstLinAux env q mLimbs t m (Nat.le_of_succ_le hm), mul_comm]
    · simp only [dite_eq_right hcond]
      exact eval_schoolbookColConstLinAux env q mLimbs t m (Nat.le_of_succ_le hm)

private theorem eval_schoolbookColConstLin {k : Nat} (env : Env F)
    (q : Limbs k (Lin F)) (mLimbs : Limbs k F) (t : Nat) :
    (schoolbookColConstLin q mLimbs t).eval env =
      ((schoolbookColNat (evalShape (In := Limbs k) env q) mLimbs t : Nat) : F) :=
  eval_schoolbookColConstLinAux env q mLimbs t k (Nat.le_refl k)

private theorem mulAddPosColGadget_sound {k : Nat} (env : Env F)
    (x₁ r x₂ : Limbs k (Lin F)) (t n : Nat)
    (hc : ConstraintsHold env ((mulAddPosColGadget (H := H) x₁ r x₂ t).ops n)) :
    ((mulAddPosColGadget (H := H) x₁ r x₂ t).output n).eval env =
      ((mulAddPosColNat (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r)
          (evalShape (In := Limbs k) env x₂) t : Nat) : F) := by
  simp only [mulAddPosColGadget, Circuit.ops_bind, Circuit.output_bind, constraintsHold_append] at hc ⊢
  have hsb := schoolbookColGadgetAux_sound env r x₂ t k (Nat.le_refl k) n hc.1
  by_cases hlt : t < k
  · simp only [dite_eq_left hlt, Circuit.output_pure, Lin.eval_compact, Lin.eval_add,
      mulAddPosColNat, evalShape_limbs, Vector.getElem_map, Nat.cast_add, FieldModel.cast_toNat]
    simpa [schoolbookColGadget, schoolbookColNat] using hsb
  · simp only [dite_eq_right hlt, Circuit.output_pure, Lin.eval_compact, mulAddPosColNat,
      Nat.add_zero]
    simpa [schoolbookColGadget, schoolbookColNat] using hsb

private theorem mulAddPosColGadget_complete {k : Nat} (h : H) (env : Env F)
    (x₁ r x₂ : Limbs k (Lin F)) (t n : Nat)
    (hh : Honest h env n ((mulAddPosColGadget (H := H) x₁ r x₂ t).ops n)) :
    ConstraintsHold env ((mulAddPosColGadget (H := H) x₁ r x₂ t).ops n) := by
  simp only [mulAddPosColGadget, Circuit.ops_bind, honest_append, constraintsHold_append] at hh ⊢
  refine ⟨schoolbookColGadgetAux_complete h env r x₂ t k (Nat.le_refl k) n hh.1, ?_⟩
  by_cases hlt : t < k <;> simp [hlt]

private theorem eval_mulAddNegColLin {k : Nat} (env : Env F)
    (mLimbs : Limbs k F) (qLo : Limbs k (Lin F)) (qHi : Lin F) (rem : Limbs k (Lin F)) (t : Nat) :
    (mulAddNegColLin mLimbs qLo qHi rem t).eval env =
      ((mulAddNegColNat mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
          (evalShape (In := Limbs k) env rem) t : Nat) : F) := by
  simp only [mulAddNegColLin, mulAddNegColNat, Lin.eval_compact, Lin.eval_add,
    eval_schoolbookColConstLin, Nat.cast_add]
  congr 1
  · congr 1
    by_cases hq : k ≤ t ∧ t - k < k
    · simp only [dite_eq_left hq, Lin.eval_scale, Nat.cast_mul, FieldModel.cast_toNat, mul_comm]
    · simp only [dite_eq_right hq, Lin.eval_zero, Nat.cast_zero]
  · by_cases hr : t < k
    · simp only [dite_eq_left hr, evalShape_limbs, Vector.getElem_map, FieldModel.cast_toNat]
    · simp only [dite_eq_right hr, Lin.eval_zero, Nat.cast_zero]

/-- Bound on `mulAddPosColNat`: strictly less than `k * (2^w)^2 - 2^w + 1` (in fact `≤ k*(B-1)^2 + (B-1)`). -/
private theorem mulAddPosColNat_le {w k : Nat} {x₁ r x₂ : Limbs k F}
    (hx1 : limbsBounded w x₁) (hr : limbsBounded w r) (hx2 : limbsBounded w x₂) (t : Nat) :
    mulAddPosColNat x₁ r x₂ t ≤ k * (2 ^ w - 1) ^ 2 + (2 ^ w - 1) := by
  simp only [mulAddPosColNat]
  have h1 := schoolbookColNat_le hr hx2 t
  by_cases hlt : t < k
  · simp only [dite_eq_left hlt]
    have h2 : FieldModel.toNat x₁.limbs[t] ≤ 2 ^ w - 1 := by
      have := hx1 t hlt; simp only [FieldModel.primeField_toNat] at this; omega
    omega
  · simp only [dite_eq_right hlt]; omega

/-- Bound on `mulAddNegColNat`: since `t < k` and `k ≤ t` are mutually exclusive, at most one
extra `(2^w - 1)` term is added to `schoolbookColNat`. -/
private theorem mulAddNegColNat_le {w k : Nat} {mLimbs qLo rem : Limbs k F} {qHi : F}
    (hm : limbsBounded w mLimbs) (hq : limbsBounded w qLo) (hqHi : IsBool qHi)
    (hrem : limbsBounded w rem) (t : Nat) :
    mulAddNegColNat mLimbs qLo qHi rem t ≤ k * (2 ^ w - 1) ^ 2 + (2 ^ w - 1) := by
  simp only [mulAddNegColNat]
  have h1 := schoolbookColNat_le hq hm t
  by_cases hlt : t < k
  · have hnot : ¬ (k ≤ t ∧ t - k < k) := by omega
    simp only [dite_eq_left hlt, dite_eq_right hnot, Nat.add_zero]
    have h2 : FieldModel.toNat rem.limbs[t] ≤ 2 ^ w - 1 := by
      have := hrem t hlt; simp only [FieldModel.primeField_toNat] at this; omega
    omega
  · simp only [dite_eq_right hlt, Nat.add_zero]
    by_cases hqcond : k ≤ t ∧ t - k < k
    · simp only [dite_eq_left hqcond]
      have hm_le : FieldModel.toNat mLimbs.limbs[t - k] ≤ 2 ^ w - 1 := by
        have := hm (t - k) hqcond.2; simp only [FieldModel.primeField_toNat] at this; omega
      have hqHi_le : FieldModel.toNat qHi ≤ 1 := by
        rcases hqHi with hq0 | hq1
        · simp [hq0]
        · simp [hq1]
      have hprod : FieldModel.toNat qHi * FieldModel.toNat mLimbs.limbs[t - k] ≤ 2 ^ w - 1 := by
        calc FieldModel.toNat qHi * FieldModel.toNat mLimbs.limbs[t - k]
            ≤ 1 * (2 ^ w - 1) := Nat.mul_le_mul hqHi_le hm_le
          _ = 2 ^ w - 1 := Nat.one_mul _
      omega
    · simp only [dite_eq_right hqcond, Nat.add_zero]; omega

/-- Super-column bound: under `1 ≤ k`, `1 ≤ w`, `k * 2^w ≤ 2^cw`, any super-column
`col0 + 2^w * col1` with `col0, col1 ≤ k*(B-1)^2 + (B-1)` satisfies
`col0 + B * col1 + O < O * B^2` where `O = 2^(cw + 1)` and `B = 2^w`. -/
private theorem superCol_add_offset_lt {w cw k c0 c1 : Nat}
    (hk1 : 1 ≤ k) (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw)
    (hc0 : c0 ≤ k * (2 ^ w - 1) ^ 2 + (2 ^ w - 1))
    (hc1 : c1 ≤ k * (2 ^ w - 1) ^ 2 + (2 ^ w - 1)) :
    c0 + 2 ^ w * c1 + 2 ^ (cw + 1) < 2 ^ (cw + 1) * 2 ^ (2 * w) := by
  set B := 2 ^ w
  have hB2 : 2 ≤ B := by
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw1
    simpa [B] using this
  have hB2eq : 2 ^ (2 * w) = B * B := by rw [Nat.two_mul, Nat.pow_add]
  have hOeq : 2 ^ (cw + 1) = 2 * 2 ^ cw := by rw [Nat.pow_succ, Nat.mul_comm]
  set Bm1 := B - 1
  have hB_eq : B = Bm1 + 1 := by omega
  have hcol_le : k * Bm1 ^ 2 + Bm1 + B ≤ k * B * B := by
    have h1 : k * (Bm1 + 1) * (Bm1 + 1) = k * Bm1 ^ 2 + 2 * (k * Bm1) + k := by ring
    rw [hB_eq, h1]
    have h2 : Bm1 ≤ k * Bm1 := Nat.le_mul_of_pos_left Bm1 hk1
    omega
  have hc0' : c0 + B ≤ k * B * B := Nat.le_trans (Nat.add_le_add_right hc0 B) hcol_le
  have hc1' : c1 + B ≤ k * B * B := Nat.le_trans (Nat.add_le_add_right hc1 B) hcol_le
  have hsum_le : c0 + B * c1 + (B + B * B) ≤ k * B * B + B * (k * B * B) := by
    have h1 : B * c1 + B * B ≤ B * (k * B * B) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left B hc1'
    omega
  have hOge : 2 * (k * B) ≤ 2 ^ (cw + 1) := by rw [hOeq]; omega
  have hOge' : 2 * k * B ≤ 2 ^ (cw + 1) := by
    have : 2 * k * B = 2 * (k * B) := by ring
    omega
  have hBB_ge2 : 2 ≤ B * B := by
    calc 2 ≤ 2 * 2 := by omega
      _ ≤ B * B := Nat.mul_le_mul hB2 hB2
  have hO_mul : 2 * k * B * (B * B - 1) ≤ 2 ^ (cw + 1) * (B * B - 1) :=
    Nat.mul_le_mul_right (B * B - 1) hOge'
  have hBB_sub : B * B = (B * B - 1) + 1 := by omega
  have h1 : 2 ^ (cw + 1) * (B * B - 1) + 2 ^ (cw + 1) = 2 ^ (cw + 1) * (B * B) := by
    calc 2 ^ (cw + 1) * (B * B - 1) + 2 ^ (cw + 1)
        = 2 ^ (cw + 1) * ((B * B - 1) + 1) := by ring
      _ = 2 ^ (cw + 1) * (B * B) := by rw [← hBB_sub]
  have h2 : 2 * k * B * (B * B - 1) + 2 * k * B = 2 * k * B * (B * B) := by
    calc 2 * k * B * (B * B - 1) + 2 * k * B
        = 2 * k * B * ((B * B - 1) + 1) := by ring
      _ = 2 * k * B * (B * B) := by rw [← hBB_sub]
  have h3 : k * B * B + B * (k * B * B) + 2 * k * B ≤ 2 * k * B * (B * B) + B * B := by
    -- `k*B^2 + k*B^3 + 2*k*B ≤ 2*k*B^3 + B^2` ⟺ `k*B*(B + 2) ≤ k*B*(B^2) + B^2`
    -- Since `B ≥ 2`, `B + 2 ≤ B * B`!
    have hB_quad : B + 2 ≤ B * B := by
      have : 2 * B ≤ B * B := Nat.mul_le_mul_right B hB2
      omega
    have hmul : k * B * (B + 2) ≤ k * B * (B * B) := Nat.mul_le_mul_left (k * B) hB_quad
    have hL : k * B * B + B * (k * B * B) + 2 * k * B = k * B * (B + 2) + k * B * (B * B) := by ring
    have hR : 2 * k * B * (B * B) = k * B * (B * B) + k * B * (B * B) := by ring
    omega
  rw [hB2eq]
  omega

private theorem posSupWeightedSum_eq (w : Nat) {k : Nat} (x₁ r x₂ : Limbs k F) :
    posSupWeightedSum w x₁ r x₂ k = limbsToNat w x₁ + limbsToNat w r * limbsToNat w x₂ := by
  -- Express as sum of `2 * k` columns: `schoolbookWeightedSum + limbsToNat`.
  suffices h : ∀ m (hm : m ≤ k),
      posSupWeightedSum w x₁ r x₂ m =
        schoolbookWeightedSum w r x₂ (2 * m) +
          (if h2 : 2 * m ≤ k then limbsToNatAux w x₁.limbs (2 * m) h2
           else limbsToNatAux w x₁.limbs k (Nat.le_refl k)) by
    have hfull := h k (Nat.le_refl k)
    rw [schoolbookWeightedSum_eq_mul] at hfull
    by_cases hk0 : k = 0
    · subst hk0; simp [posSupWeightedSum, limbsToNat, limbsToNatAux]
    · have hnot : ¬ (2 * k ≤ k) := by omega
      simp only [hnot, ↓reduceDIte] at hfull
      simpa [limbsToNat, Nat.add_comm] using hfull
  intro m hm
  induction m with
  | zero => simp [posSupWeightedSum, schoolbookWeightedSum, limbsToNatAux]
  | succ m ih =>
    have hm_le : m ≤ k := Nat.le_of_succ_le hm
    have ih' := ih hm_le
    simp only [posSupWeightedSum, mulAddPosSupNat, mulAddPosColNat, ih']
    have h2s : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2s]
    simp only [schoolbookWeightedSum]
    have hpow1 : (2 ^ (2 * w)) ^ m = (2 ^ w) ^ (2 * m) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ring
    have hpow2 : 2 ^ w * (2 ^ (2 * w)) ^ m = (2 ^ w) ^ (2 * m + 1) := by
      rw [hpow1, Nat.pow_succ, Nat.mul_comm]
    -- Split on how `2*m` and `2*m + 1` compare with `k`.
    by_cases h2m2 : 2 * m + 1 + 1 ≤ k
    · have h2m1 : 2 * m + 1 < k := by omega
      have h2m0 : 2 * m < k := by omega
      have h2mle : 2 * m ≤ k := by omega
      simp only [h2m2, h2m1, h2m0, h2mle, ↓reduceDIte, limbsToNatAux, FieldModel.primeField_toNat]
      have he1 : (schoolbookColNat r x₂ (2 * m) + FieldModel.toNat x₁.limbs[2 * m] +
          2 ^ w * (schoolbookColNat r x₂ (2 * m + 1) + FieldModel.toNat x₁.limbs[2 * m + 1])) *
          (2 ^ (2 * w)) ^ m =
          (schoolbookColNat r x₂ (2 * m) + FieldModel.toNat x₁.limbs[2 * m]) * (2 ^ (2 * w)) ^ m +
          (schoolbookColNat r x₂ (2 * m + 1) + FieldModel.toNat x₁.limbs[2 * m + 1]) *
          (2 ^ w * (2 ^ (2 * w)) ^ m) := by ring
      rw [he1, hpow2, hpow1]; ring
    · by_cases h2m1 : 2 * m + 1 ≤ k
      · have h2m0 : 2 * m < k := by omega
        have h2mle : 2 * m ≤ k := by omega
        have hnot1 : ¬ (2 * m + 1 < k) := by omega
        have hkeq : k = 2 * m + 1 := by omega
        simp only [h2m2, hnot1, h2m0, h2mle, ↓reduceDIte]
        have haux_eq : limbsToNatAux w x₁.limbs k (Nat.le_refl k) =
            limbsToNatAux w x₁.limbs (2 * m) h2mle +
              FieldModel.toNat x₁.limbs[2 * m] * (2 ^ w) ^ (2 * m) := by
          have : limbsToNatAux w x₁.limbs (2 * m + 1) h2m1 =
              limbsToNatAux w x₁.limbs (2 * m) h2mle +
                FieldModel.toNat x₁.limbs[2 * m] * (2 ^ w) ^ (2 * m) := by
            simp [limbsToNatAux, FieldModel.primeField_toNat]
          simpa [hkeq] using this
        rw [haux_eq]
        have he1 : (schoolbookColNat r x₂ (2 * m) + FieldModel.toNat x₁.limbs[2 * m] +
            2 ^ w * (schoolbookColNat r x₂ (2 * m + 1) + 0)) * (2 ^ (2 * w)) ^ m =
            (schoolbookColNat r x₂ (2 * m) + FieldModel.toNat x₁.limbs[2 * m]) * (2 ^ (2 * w)) ^ m +
            schoolbookColNat r x₂ (2 * m + 1) * (2 ^ w * (2 ^ (2 * w)) ^ m) := by ring
        rw [he1, hpow2, hpow1]; ring
      · have hnot0 : ¬ (2 * m < k) := by omega
        have hnot1 : ¬ (2 * m + 1 < k) := by omega
        by_cases h2mle : 2 * m ≤ k
        · have hkeq : k = 2 * m := by omega
          simp only [h2m2, hnot1, hnot0, h2mle, ↓reduceDIte]
          have haux_eq : limbsToNatAux w x₁.limbs k (Nat.le_refl k) =
              limbsToNatAux w x₁.limbs (2 * m) h2mle := by
            simp [hkeq]
          rw [haux_eq]
          have he1 : (schoolbookColNat r x₂ (2 * m) + 0 +
              2 ^ w * (schoolbookColNat r x₂ (2 * m + 1) + 0)) * (2 ^ (2 * w)) ^ m =
              schoolbookColNat r x₂ (2 * m) * (2 ^ (2 * w)) ^ m +
              schoolbookColNat r x₂ (2 * m + 1) * (2 ^ w * (2 ^ (2 * w)) ^ m) := by ring
          rw [he1, hpow2, hpow1]; ring
        · simp only [h2m2, hnot1, hnot0, h2mle, ↓reduceDIte]
          have he1 : (schoolbookColNat r x₂ (2 * m) + 0 +
              2 ^ w * (schoolbookColNat r x₂ (2 * m + 1) + 0)) * (2 ^ (2 * w)) ^ m =
              schoolbookColNat r x₂ (2 * m) * (2 ^ (2 * w)) ^ m +
              schoolbookColNat r x₂ (2 * m + 1) * (2 ^ w * (2 ^ (2 * w)) ^ m) := by ring
          rw [he1, hpow2, hpow1]; ring

private theorem negSupWeightedSum_eq (w : Nat) {k : Nat} (mLimbs qLo : Limbs k F) (qHi : F)
    (rem : Limbs k F) :
    negSupWeightedSum w mLimbs qLo qHi rem k =
      (limbsToNat w qLo + FieldModel.toNat qHi * (2 ^ w) ^ k) * limbsToNat w mLimbs +
        limbsToNat w rem := by
  suffices h : ∀ m (hm : m ≤ k),
      negSupWeightedSum w mLimbs qLo qHi rem m =
        schoolbookWeightedSum w qLo mLimbs (2 * m) +
          (if hq : k ≤ 2 * m then
            FieldModel.toNat qHi * (2 ^ w) ^ k * limbsToNatAux w mLimbs.limbs (2 * m - k) (by omega)
           else 0) +
          (if hr : 2 * m ≤ k then limbsToNatAux w rem.limbs (2 * m) hr
           else limbsToNatAux w rem.limbs k (Nat.le_refl k)) by
    have hfull := h k (Nat.le_refl k)
    rw [schoolbookWeightedSum_eq_mul] at hfull
    by_cases hk0 : k = 0
    · subst hk0; simp [negSupWeightedSum, limbsToNat, limbsToNatAux]
    · have hk_le : k ≤ 2 * k := by omega
      have hnot : ¬ (2 * k ≤ k) := by omega
      have hsub : 2 * k - k = k := by omega
      simp only [hk_le, hnot, ↓reduceDIte] at hfull
      have hml : limbsToNatAux w mLimbs.limbs (2 * k - k) (by omega) = limbsToNat w mLimbs := by
        simp [limbsToNat, hsub]
      rw [hml] at hfull
      rw [hfull]
      simp only [limbsToNat]
      ring
  intro m hm
  induction m with
  | zero =>
    simp only [negSupWeightedSum, schoolbookWeightedSum, limbsToNatAux, Nat.mul_zero,
      Nat.zero_le, ↓reduceDIte, Nat.add_zero]
    by_cases hk0 : k ≤ 0
    · simp [hk0, limbsToNatAux]
    · simp [hk0]
  | succ m ih =>
    have hm_le : m ≤ k := Nat.le_of_succ_le hm
    have ih' := ih hm_le
    simp only [negSupWeightedSum, mulAddNegSupNat, mulAddNegColNat, ih']
    have hsw : schoolbookWeightedSum w qLo mLimbs (2 * (m + 1)) =
        schoolbookWeightedSum w qLo mLimbs (2 * m) +
          schoolbookColNat qLo mLimbs (2 * m) * (2 ^ w) ^ (2 * m) +
          schoolbookColNat qLo mLimbs (2 * m + 1) * (2 ^ w) ^ (2 * m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      simp [schoolbookWeightedSum]
    rw [hsw]
    have hpow1 : (2 ^ (2 * w)) ^ m = (2 ^ w) ^ (2 * m) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ring
    have hpow2 : 2 ^ w * (2 ^ (2 * w)) ^ m = (2 ^ w) ^ (2 * m + 1) := by
      rw [hpow1, Nat.pow_succ, Nat.mul_comm]
    have hstep_pow : ∀ t, k ≤ t → (2 ^ w) ^ t = (2 ^ w) ^ k * (2 ^ w) ^ (t - k) := by
      intro t hkt
      rw [← Nat.pow_add, Nat.add_sub_of_le hkt]
    by_cases h2m2 : 2 * (m + 1) ≤ k
    · have h2m1 : 2 * m + 1 < k := by omega
      have h2m0 : 2 * m < k := by omega
      have h2mle : 2 * m ≤ k := by omega
      have hnq0 : ¬ (k ≤ 2 * m ∧ 2 * m - k < k) := by omega
      have hnq1 : ¬ (k ≤ 2 * m + 1 ∧ 2 * m + 1 - k < k) := by omega
      have hnqm : ¬ (k ≤ 2 * m) := by omega
      have hrem_step : limbsToNatAux w rem.limbs (2 * (m + 1)) h2m2 =
          limbsToNatAux w rem.limbs (2 * m) h2mle +
            FieldModel.toNat rem.limbs[2 * m] * (2 ^ w) ^ (2 * m) +
            FieldModel.toNat rem.limbs[2 * m + 1] * (2 ^ w) ^ (2 * m + 1) := by
        have h1 : limbsToNatAux w rem.limbs (2 * m + 1 + 1) (by omega) =
            limbsToNatAux w rem.limbs (2 * m) h2mle +
              FieldModel.toNat rem.limbs[2 * m] * (2 ^ w) ^ (2 * m) +
              FieldModel.toNat rem.limbs[2 * m + 1] * (2 ^ w) ^ (2 * m + 1) := by
          simp [limbsToNatAux, FieldModel.primeField_toNat]
        simpa only [show 2 * (m + 1) = 2 * m + 1 + 1 by omega] using h1
      by_cases hq2 : k ≤ 2 * (m + 1)
      · have hkeq : 2 * (m + 1) - k = 0 := by omega
        simp only [h2m2, h2m1, h2m0, h2mle, hnq1, hnqm, hq2, false_and, ↓reduceDIte, hrem_step]
        have hzero : limbsToNatAux w mLimbs.limbs (2 * (m + 1) - k) (by omega) = 0 := by
          simp [hkeq, limbsToNatAux]
        rw [hzero]
        have he1 :
            (schoolbookColNat qLo mLimbs (2 * m) + 0 + FieldModel.toNat rem.limbs[2 * m] +
              2 ^ w * (schoolbookColNat qLo mLimbs (2 * m + 1) + 0 + FieldModel.toNat rem.limbs[2 * m + 1])) *
              (2 ^ (2 * w)) ^ m =
            (schoolbookColNat qLo mLimbs (2 * m) + FieldModel.toNat rem.limbs[2 * m]) * (2 ^ (2 * w)) ^ m +
            (schoolbookColNat qLo mLimbs (2 * m + 1) + FieldModel.toNat rem.limbs[2 * m + 1]) *
              (2 ^ w * (2 ^ (2 * w)) ^ m) := by ring
        rw [he1, hpow2, hpow1]; ring
      · simp only [h2m2, h2m1, h2m0, h2mle, hnq1, hnqm, hq2, false_and, ↓reduceDIte, hrem_step]
        have he1 :
            (schoolbookColNat qLo mLimbs (2 * m) + 0 + FieldModel.toNat rem.limbs[2 * m] +
              2 ^ w * (schoolbookColNat qLo mLimbs (2 * m + 1) + 0 + FieldModel.toNat rem.limbs[2 * m + 1])) *
              (2 ^ (2 * w)) ^ m =
            (schoolbookColNat qLo mLimbs (2 * m) + FieldModel.toNat rem.limbs[2 * m]) * (2 ^ (2 * w)) ^ m +
            (schoolbookColNat qLo mLimbs (2 * m + 1) + FieldModel.toNat rem.limbs[2 * m + 1]) *
              (2 ^ w * (2 ^ (2 * w)) ^ m) := by ring
        rw [he1, hpow2, hpow1]; ring
    · by_cases h2m1 : 2 * m + 1 ≤ k
      · have hkeq : k = 2 * m + 1 := by omega
        have h2m0 : 2 * m < k := by omega
        have h2mle : 2 * m ≤ k := by omega
        have hnot1 : ¬ (2 * m + 1 < k) := by omega
        have hnq0 : ¬ (k ≤ 2 * m ∧ 2 * m - k < k) := by omega
        have hnqm : ¬ (k ≤ 2 * m) := by omega
        have hq1 : k ≤ 2 * m + 1 ∧ 2 * m + 1 - k < k := by omega
        have hq2 : k ≤ 2 * (m + 1) := by omega
        simp only [h2m2, hnot1, h2m0, h2mle, hnqm, hq1, hq2, ↓reduceDIte]
        have hrem_eq : limbsToNatAux w rem.limbs k (Nat.le_refl k) =
            limbsToNatAux w rem.limbs (2 * m) h2mle +
              FieldModel.toNat rem.limbs[2 * m] * (2 ^ w) ^ (2 * m) := by
          have : limbsToNatAux w rem.limbs (2 * m + 1) h2m1 =
              limbsToNatAux w rem.limbs (2 * m) h2mle +
                FieldModel.toNat rem.limbs[2 * m] * (2 ^ w) ^ (2 * m) := by
            simp [limbsToNatAux, FieldModel.primeField_toNat]
          simpa [hkeq] using this
        have hsub2 : 2 * (m + 1) - k = 1 := by omega
        have hkpos : 0 < k := by omega
        have hm_eq : limbsToNatAux w mLimbs.limbs (2 * (m + 1) - k) (by omega) =
            FieldModel.toNat (mLimbs.limbs[0]'hkpos) := by
          have : limbsToNatAux w mLimbs.limbs 1 (by omega) =
              FieldModel.toNat (mLimbs.limbs[0]'hkpos) := by
            simp [limbsToNatAux, FieldModel.primeField_toNat]
          simpa [hsub2] using this
        have hm_idx : ∀ hp, FieldModel.toNat (mLimbs.limbs[2 * m + 1 - k]'hp) =
            FieldModel.toNat (mLimbs.limbs[0]'hkpos) := fun _ => by
          congr 2; omega
        have hp_k : (2 ^ w) ^ (2 * m + 1) = (2 ^ w) ^ k := by rw [hkeq]
        simp only [hrem_eq, hm_eq, hm_idx, false_and, and_self, ↓reduceDIte]
        have he1 :
            (schoolbookColNat qLo mLimbs (2 * m) + 0 + FieldModel.toNat rem.limbs[2 * m] +
              2 ^ w * (schoolbookColNat qLo mLimbs (2 * m + 1) +
                FieldModel.toNat qHi * FieldModel.toNat (mLimbs.limbs[0]'hkpos) + 0)) *
              (2 ^ (2 * w)) ^ m =
            (schoolbookColNat qLo mLimbs (2 * m) + FieldModel.toNat rem.limbs[2 * m]) * (2 ^ (2 * w)) ^ m +
            (schoolbookColNat qLo mLimbs (2 * m + 1) +
              FieldModel.toNat qHi * FieldModel.toNat (mLimbs.limbs[0]'hkpos)) *
              (2 ^ w * (2 ^ (2 * w)) ^ m) := by ring
        rw [he1, hpow2, hpow1]
        have he2 : FieldModel.toNat qHi * FieldModel.toNat (mLimbs.limbs[0]'hkpos) * (2 ^ w) ^ (2 * m + 1) =
            FieldModel.toNat qHi * (2 ^ w) ^ k * FieldModel.toNat (mLimbs.limbs[0]'hkpos) := by
          rw [hp_k]; ring
        have hstep :
            (schoolbookColNat qLo mLimbs (2 * m + 1) +
              FieldModel.toNat qHi * FieldModel.toNat (mLimbs.limbs[0]'hkpos)) * (2 ^ w) ^ (2 * m + 1) =
            schoolbookColNat qLo mLimbs (2 * m + 1) * (2 ^ w) ^ (2 * m + 1) +
            FieldModel.toNat qHi * FieldModel.toNat (mLimbs.limbs[0]'hkpos) * (2 ^ w) ^ (2 * m + 1) := by ring
        rw [hstep, he2]; ring
      · have hnot0 : ¬ (2 * m < k) := by omega
        have hnot1 : ¬ (2 * m + 1 < k) := by omega
        have hqm : k ≤ 2 * m := by omega
        have hq0 : k ≤ 2 * m ∧ 2 * m - k < k := by omega
        have hq1 : k ≤ 2 * m + 1 ∧ 2 * m + 1 - k < k := by omega
        have hq2 : k ≤ 2 * (m + 1) := by omega
        have hrem_same : (if hr : 2 * m ≤ k then limbsToNatAux w rem.limbs (2 * m) hr
            else limbsToNatAux w rem.limbs k (Nat.le_refl k)) =
            limbsToNatAux w rem.limbs k (Nat.le_refl k) := by
          by_cases h2mle : 2 * m ≤ k
          · have hkeq : k = 2 * m := by omega
            simp [hkeq]
          · simp [h2mle]
        rw [hrem_same]
        simp only [h2m2, hnot1, hnot0, hqm, hq0, hq1, hq2, and_self, ↓reduceDIte]
        have hsub_s1 : 2 * m + 1 - k = (2 * m - k) + 1 := by omega
        have hsub_s2 : 2 * (m + 1) - k = (2 * m - k) + 2 := by omega
        have hm_step : limbsToNatAux w mLimbs.limbs (2 * (m + 1) - k) (by omega) =
            limbsToNatAux w mLimbs.limbs (2 * m - k) (by omega) +
              FieldModel.toNat (mLimbs.limbs[2 * m - k]'(hq0.2)) * (2 ^ w) ^ (2 * m - k) +
              FieldModel.toNat (mLimbs.limbs[2 * m + 1 - k]'(hq1.2)) * (2 ^ w) ^ (2 * m + 1 - k) := by
          have h1 : limbsToNatAux w mLimbs.limbs ((2 * m - k) + 2) (by omega) =
              limbsToNatAux w mLimbs.limbs (2 * m - k) (by omega) +
                FieldModel.toNat (mLimbs.limbs[2 * m - k]'(by omega)) * (2 ^ w) ^ (2 * m - k) +
                FieldModel.toNat (mLimbs.limbs[(2 * m - k) + 1]'(by omega)) * (2 ^ w) ^ ((2 * m - k) + 1) := by
            simp [limbsToNatAux, FieldModel.primeField_toNat]
          simpa only [hsub_s2, hsub_s1] using h1
        have hp0 := hstep_pow (2 * m) hqm
        have hp1 := hstep_pow (2 * m + 1) (by omega)
        have hp1' : (2 ^ w) ^ (2 * m + 1 - k) = 2 ^ w * (2 ^ w) ^ (2 * m - k) := by
          rw [hsub_s1, Nat.pow_succ]; ring
        rw [hm_step]
        simp only [Nat.add_zero, Nat.add_mul, Nat.mul_add, hpow1]
        rw [hp0, hp1, hp1']; ring

private theorem weightedSum_mono (B : Nat) (f g : Nat → Nat)
    (hgS : ∀ i, g (i + 1) = g i + f i * B ^ i) :
    ∀ a b, a ≤ b → g a ≤ g b := by
  intro a b hab
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl _
  | succ b ih =>
    by_cases h1 : a ≤ b
    · rw [hgS]; exact Nat.le_trans (ih h1) (Nat.le_add_right _ _)
    · have ha : a = b + 1 := by omega
      subst ha
      exact Nat.le_refl _

private theorem weightedSum_sub_dvd (B : Nat) (f g : Nat → Nat)
    (hgS : ∀ i, g (i + 1) = g i + f i * B ^ i) :
    ∀ a b, a ≤ b → B ^ a ∣ (g b - g a) := by
  intro a b hab
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    by_cases h1 : a ≤ b
    · have hge : g a ≤ g b := weightedSum_mono B f g hgS a b h1
      rw [hgS b, Nat.add_comm (g b), Nat.add_sub_assoc hge]
      exact Nat.dvd_add (dvd_mul_of_dvd_right (Nat.pow_dvd_pow B h1) _) (ih h1)
    · have ha : a = b + 1 := by omega
      subst ha
      simp

/-- Soundness invariant of `mulAddSuperColCarryAux`: after `m` super-columns (`m ≤ k`),
the shifted carry `cOut < 2^(cw + 2)` satisfies the exact `Nat` telescoping identity
`posSupWeightedSum m + O * (B2^m) = negSupWeightedSum m + O + cOut * B2^m`?
Wait: check `m = 0`: `pos = 0, neg = 0, cOut = O` → `0 + O * 1 = 0 + cOut * 1`, i.e.:
`posSupWeightedSum m + O + O * (B2^m - 1)?` Even simpler, with NO subtraction:
`posSupWeightedSum m + O * (B2^m) = negSupWeightedSum m + ...`
Check `m = 0`: `O = cOut`.
Check step `m -> m+1`:
Equation `m`: `P_m + cIn + O * B2 = N_m + O + cOut * B2`.
Multiply by `B2^m`:
`P_m * B2^m + cIn * B2^m + O * B2^(m+1) = N_m * B2^m + O * B2^m + cOut * B2^(m+1)`.
If IH is `posSum m + O * B2^m = negSum m + cIn * B2^m + O`?
Wait: at `m = 0`: `0 + O * 1 = 0 + O * 1 + O` — off by `O`!
Check `posSum m + O = negSum m + cIn * B2^m`!
- `m = 0`: `0 + O = 0 + O * 1` — EXACT!
- Add `P_m * B2^m + O * B2^(m+1) = N_m * B2^m + O * B2^m + cOut * B2^(m+1) - cIn * B2^m`:
  Wait: `posSum (m+1) + O * B2^(m+1) + O` vs `negSum (m+1) + O * B2^m + cOut * B2^(m+1)` — `O * B2^m` doesn't cancel `O * B2^(m+1)` unless we sum `O * B2^j`!
Let `geomO m := ∑_{j < m} O * B2^j` (i.e. `geomO 0 = 0`, `geomO (m+1) = geomO m + O * B2^m`)!
Then check:
`posSum m + O + B2 * geomO m = negSum m + geomO m + cOut * B2^m`!
- `m = 0`: `0 + O + 0 = 0 + 0 + O * 1` — EXACT!
- Step `m → m + 1`:
  LHS: `posSum m + P_m * B2^m + O + B2 * geomO m + O * B2^(m+1)`
     = `(negSum m + geomO m + cIn * B2^m) + P_m * B2^m + O * B2^(m+1)`
     = `negSum m + geomO m + (P_m + cIn + O * B2) * B2^m`
     = `negSum m + geomO m + (N_m + O + cOut * B2) * B2^m`
     = `negSum (m+1) + (geomO m + O * B2^m) + cOut * B2^(m+1)`
     = `negSum (m+1) + geomO (m+1) + cOut * B2^(m+1)`!
- AND notice `O + B2 * geomO m = geomO m + O * B2^m`!! (Trivial induction on `m`!)
  SO `geomO m` CANCELS FROM BOTH SIDES IMMEDIATELY!!
  THE INVARIANT IS SIMPLY:
  `posSupWeightedSum m + O * B2^m = negSupWeightedSum m + cOut * B2^m`!!
  CHECK `m = 0`: `0 + O * 1 = 0 + O * 1` — EXACT!
  CHECK `m → m + 1`:
  `posSum m + P_m * B2^m + O * B2^(m+1)`
  `= posSum m + O * B2^m + (P_m + O * B2 - O) * B2^m` ... wait:
  `(posSum m + O * B2^m) + (P_m + cIn + O * B2) * B2^m`
  `= (negSum m + cIn * B2^m) + (N_m + O + cOut * B2) * B2^m`
  Cancel `cIn * B2^m` and `O * B2^m` from both sides:
  `posSum (m+1) + O * B2^(m+1) = negSum (m+1) + cOut * B2^(m+1)`!!
  ZERO `geomO` NEEDED AT ALL!! -/
private theorem mulAddSuperColCarryAux_sound {w cw k : Nat}
    (hk1 : 1 ≤ k) (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw)
    (hmod : 2 ^ (2 * w + cw + 3) ≤ FieldModel.modulus F)
    (env : Env F) (mLimbs : Limbs k F) (x₁ r x₂ qLo : Limbs k (Lin F)) (qHi : Lin F)
    (rem : Limbs k (Lin F))
    (hmBd : limbsBounded w mLimbs)
    (hx1 : limbsBounded w (evalShape (In := Limbs k) env x₁))
    (hr : limbsBounded w (evalShape (In := Limbs k) env r))
    (hx2 : limbsBounded w (evalShape (In := Limbs k) env x₂))
    (hqLo : limbsBounded w (evalShape (In := Limbs k) env qLo))
    (hqHi : IsBool (qHi.eval env))
    (hrem : limbsBounded w (evalShape (In := Limbs k) env rem)) :
    ∀ (m n : Nat),
      ConstraintsHold env ((mulAddSuperColCarryAux (H := H) w cw mLimbs x₁ r x₂ qLo qHi rem m).ops n) →
      let cOut := ((mulAddSuperColCarryAux (H := H) w cw mLimbs x₁ r x₂ qLo qHi rem m).output n).eval env
      FieldModel.toNat cOut < 2 ^ (cw + 2) ∧
      posSupWeightedSum w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r)
        (evalShape (In := Limbs k) env x₂) m + 2 ^ (cw + 1) * (2 ^ (2 * w)) ^ m =
      negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
        (evalShape (In := Limbs k) env rem) m + FieldModel.toNat cOut * (2 ^ (2 * w)) ^ m
  | 0, n, _ => by
    simp only [mulAddSuperColCarryAux, Circuit.output_pure, Lin.eval_const,
      posSupWeightedSum, negSupWeightedSum, pow_zero, mul_one, Nat.zero_add]
    have hO_lt : 2 ^ (cw + 1) < 2 ^ (cw + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hO_mod : 2 ^ (cw + 1) < FieldModel.modulus F :=
      Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by omega)) hmod
    rw [FieldModel.toNat_natCast_of_lt hO_mod]
    exact ⟨hO_lt, rfl⟩
  | m + 1, n, hc => by
    circuit_simp [mulAddSuperColCarryAux] at hc ⊢
    rcases hc with ⟨hcPrev, hcP0, hcP1, hcRng, hcEq⟩
    have ih := mulAddSuperColCarryAux_sound hk1 hw1 hcw hmod env mLimbs x₁ r x₂ qLo qHi rem
      hmBd hx1 hr hx2 hqLo hqHi hrem m n hcPrev
    set cIn := (mulAddSuperColCarryAux (H := H) w cw mLimbs x₁ r x₂ qLo qHi rem m).output n
    set n1 := n + (mulAddSuperColCarryAux (H := H) w cw mLimbs x₁ r x₂ qLo qHi rem m).size n
    set pos0 := (mulAddPosColGadget (H := H) x₁ r x₂ (2 * m)).output n1
    set n2 := n1 + (mulAddPosColGadget (H := H) x₁ r x₂ (2 * m)).size n1
    set pos1 := (mulAddPosColGadget (H := H) x₁ r x₂ (2 * m + 1)).output n2
    set n3 := n2 + (mulAddPosColGadget (H := H) x₁ r x₂ (2 * m + 1)).size n2
    have hP0 := mulAddPosColGadget_sound env x₁ r x₂ (2 * m) n1 hcP0
    have hP1 := mulAddPosColGadget_sound env x₁ r x₂ (2 * m + 1) n2 hcP1
    have hcw2_mod : 2 ^ (cw + 2) ≤ FieldModel.modulus F :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hmod
    set cOutW : Lin F := Lin.var (.aux n3)
    have hcOut_lt : FieldModel.toNat (cOutW.eval env) < 2 ^ (cw + 2) := by
      have hrng := assertRangeBits_sound (H := H) hcw2_mod _ env cOutW trivial hcRng
      simpa only [assertRangeBitsSpec, evalShape_single, FieldModel.primeField_toNat] using hrng
    circuit_simp [assertEq, eq_constraint_iff] at hcEq
    have hEqF :
        (Lin.compact (pos0 + Lin.scale ((2 ^ w : Nat) : F) pos1) + cIn +
          Lin.const (((2 ^ (cw + 1) * 2 ^ (2 * w) : Nat) : F))).eval env =
        (Lin.compact (mulAddNegColLin mLimbs qLo qHi rem (2 * m) +
          Lin.scale ((2 ^ w : Nat) : F) (mulAddNegColLin mLimbs qLo qHi rem (2 * m + 1))) +
          Lin.const (((2 ^ (cw + 1) : Nat) : F)) + Lin.scale ((2 ^ (2 * w) : Nat) : F) cOutW).eval env :=
      hcEq
    simp only [Lin.eval_add, Lin.eval_compact, Lin.eval_scale, Lin.eval_const,
      pos0, pos1, hP0, hP1, eval_mulAddNegColLin, Nat.cast_mul] at hEqF
    set P_m := mulAddPosSupNat w (evalShape (In := Limbs k) env x₁)
      (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) m
    set N_m := mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
      (evalShape (In := Limbs k) env rem) m
    have hLhsCast :
        ((P_m + FieldModel.toNat (cIn.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w) : Nat) : F) =
        ((N_m + 2 ^ (cw + 1) + FieldModel.toNat (cOutW.eval env) * 2 ^ (2 * w) : Nat) : F) := by
      simp only [P_m, N_m, mulAddPosSupNat, mulAddNegSupNat, Nat.cast_add, Nat.cast_mul,
        FieldModel.cast_toNat]
      linear_combination hEqF
    have hP_lt : P_m + 2 ^ (cw + 1) < 2 ^ (cw + 1) * 2 ^ (2 * w) :=
      superCol_add_offset_lt hk1 hw1 hcw (mulAddPosColNat_le hx1 hr hx2 (2 * m))
        (mulAddPosColNat_le hx1 hr hx2 (2 * m + 1))
    have hN_lt : N_m + 2 ^ (cw + 1) < 2 ^ (cw + 1) * 2 ^ (2 * w) :=
      superCol_add_offset_lt hk1 hw1 hcw (mulAddNegColNat_le hmBd hqLo hqHi hrem (2 * m))
        (mulAddNegColNat_le hmBd hqLo hqHi hrem (2 * m + 1))
    have hpow_eq : 2 ^ (cw + 2) * 2 ^ (2 * w) = 2 * (2 ^ (cw + 1) * 2 ^ (2 * w)) := by
      rw [show cw + 2 = (cw + 1) + 1 from rfl, Nat.pow_succ]; ring
    have hbound4 : 4 * (2 ^ (cw + 1) * 2 ^ (2 * w)) = 2 ^ (2 * w + cw + 3) := by
      rw [← Nat.pow_add]
      have : 4 = 2 ^ 2 := by decide
      rw [this, ← Nat.pow_add]; congr 1; omega
    have hLhsLt : P_m + FieldModel.toNat (cIn.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w) <
        FieldModel.modulus F := by
      have h1 : FieldModel.toNat (cIn.eval env) < 2 ^ (cw + 2) := ih.1
      have h2 : 2 ^ (cw + 2) ≤ 2 ^ (cw + 1) * 2 ^ (2 * w) := by
        have hB2 : 2 ≤ 2 ^ (2 * w) := by
          have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        rw [show cw + 2 = (cw + 1) + 1 from rfl, Nat.pow_succ]
        exact Nat.mul_le_mul_left _ hB2
      omega
    have hRhsLt : N_m + 2 ^ (cw + 1) + FieldModel.toNat (cOutW.eval env) * 2 ^ (2 * w) <
        FieldModel.modulus F := by
      have h1 : FieldModel.toNat (cOutW.eval env) * 2 ^ (2 * w) < 2 ^ (cw + 2) * 2 ^ (2 * w) :=
        Nat.mul_lt_mul_of_pos_right hcOut_lt (Nat.pow_pos (by omega))
      omega
    have hEqNat : P_m + FieldModel.toNat (cIn.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w) =
        N_m + 2 ^ (cw + 1) + FieldModel.toNat (cOutW.eval env) * 2 ^ (2 * w) := by
      have := congrArg FieldModel.toNat hLhsCast
      rwa [FieldModel.toNat_natCast_of_lt hLhsLt, FieldModel.toNat_natCast_of_lt hRhsLt] at this
    refine ⟨by simpa only [cOutW, Lin.eval, Env.get] using hcOut_lt, ?_⟩
    simp only [posSupWeightedSum, negSupWeightedSum]
    have hpow_succ : (2 ^ (2 * w)) ^ (m + 1) = (2 ^ (2 * w)) ^ m * 2 ^ (2 * w) := Nat.pow_succ _ _
    have hih := ih.2
    have hmul_eq :
        (P_m + FieldModel.toNat (cIn.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w)) * (2 ^ (2 * w)) ^ m =
        (N_m + 2 ^ (cw + 1) + FieldModel.toNat (cOutW.eval env) * 2 ^ (2 * w)) * (2 ^ (2 * w)) ^ m :=
      congrArg (· * (2 ^ (2 * w)) ^ m) hEqNat
    rw [hpow_succ]
    have hE1 :
        (P_m + FieldModel.toNat (cIn.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w)) * (2 ^ (2 * w)) ^ m =
        P_m * (2 ^ (2 * w)) ^ m + FieldModel.toNat (cIn.eval env) * (2 ^ (2 * w)) ^ m +
        2 ^ (cw + 1) * ((2 ^ (2 * w)) ^ m * 2 ^ (2 * w)) := by ring
    have hE2 :
        (N_m + 2 ^ (cw + 1) + FieldModel.toNat (cOutW.eval env) * 2 ^ (2 * w)) * (2 ^ (2 * w)) ^ m =
        N_m * (2 ^ (2 * w)) ^ m + 2 ^ (cw + 1) * (2 ^ (2 * w)) ^ m +
        FieldModel.toNat (cOutW.eval env) * ((2 ^ (2 * w)) ^ m * 2 ^ (2 * w)) := by ring
    simpa only [cOutW, Lin.eval, Env.get] using (by omega :
      posSupWeightedSum w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r)
        (evalShape (In := Limbs k) env x₂) m + P_m * (2 ^ (2 * w)) ^ m +
        2 ^ (cw + 1) * ((2 ^ (2 * w)) ^ m * 2 ^ (2 * w)) =
      negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
        (evalShape (In := Limbs k) env rem) m + N_m * (2 ^ (2 * w)) ^ m +
        FieldModel.toNat (cOutW.eval env) * ((2 ^ (2 * w)) ^ m * 2 ^ (2 * w)))

private theorem mulAddSuperColCarryAux_complete {w cw k : Nat}
    (hk1 : 1 ≤ k) (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw)
    (hmod : 2 ^ (2 * w + cw + 3) ≤ FieldModel.modulus F)
    (h : H) (env : Env F) (mLimbs : Limbs k F) (x₁ r x₂ qLo : Limbs k (Lin F)) (qHi : Lin F)
    (rem : Limbs k (Lin F))
    (hmBd : limbsBounded w mLimbs)
    (hx1 : limbsBounded w (evalShape (In := Limbs k) env x₁))
    (hr : limbsBounded w (evalShape (In := Limbs k) env r))
    (hx2 : limbsBounded w (evalShape (In := Limbs k) env x₂))
    (hqLo : limbsBounded w (evalShape (In := Limbs k) env qLo))
    (hqHi : IsBool (qHi.eval env))
    (hrem : limbsBounded w (evalShape (In := Limbs k) env rem))
    (htot : posSupWeightedSum w (evalShape (In := Limbs k) env x₁)
        (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) k =
      negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
        (evalShape (In := Limbs k) env rem) k) :
    ∀ (m : Nat), m ≤ k → ∀ (n : Nat),
      Honest h env n ((mulAddSuperColCarryAux (H := H) w cw mLimbs x₁ r x₂ qLo qHi rem m).ops n) →
      ConstraintsHold env ((mulAddSuperColCarryAux (H := H) w cw mLimbs x₁ r x₂ qLo qHi rem m).ops n)
  | 0, _, _, _ => by simp [mulAddSuperColCarryAux]
  | m + 1, hm, n, hh => by
    circuit_simp [mulAddSuperColCarryAux] at hh ⊢
    rcases hh with ⟨hhPrev, hhP0, hhP1, hhAlloc, hhRng, _⟩
    have hcPrev := mulAddSuperColCarryAux_complete hk1 hw1 hcw hmod h env mLimbs x₁ r x₂ qLo qHi
      rem hmBd hx1 hr hx2 hqLo hqHi hrem htot m (Nat.le_of_succ_le hm) n hhPrev
    have hPrevS := mulAddSuperColCarryAux_sound hk1 hw1 hcw hmod env mLimbs x₁ r x₂ qLo qHi rem
      hmBd hx1 hr hx2 hqLo hqHi hrem m n hcPrev
    set cIn := (mulAddSuperColCarryAux (H := H) w cw mLimbs x₁ r x₂ qLo qHi rem m).output n
    set n1 := n + (mulAddSuperColCarryAux (H := H) w cw mLimbs x₁ r x₂ qLo qHi rem m).size n
    have hcP0 := mulAddPosColGadget_complete h env x₁ r x₂ (2 * m) n1 hhP0
    have hP0 := mulAddPosColGadget_sound env x₁ r x₂ (2 * m) n1 hcP0
    set pos0 := (mulAddPosColGadget (H := H) x₁ r x₂ (2 * m)).output n1
    set n2 := n1 + (mulAddPosColGadget (H := H) x₁ r x₂ (2 * m)).size n1
    have hcP1 := mulAddPosColGadget_complete h env x₁ r x₂ (2 * m + 1) n2 hhP1
    have hP1 := mulAddPosColGadget_sound env x₁ r x₂ (2 * m + 1) n2 hcP1
    set pos1 := (mulAddPosColGadget (H := H) x₁ r x₂ (2 * m + 1)).output n2
    -- Prove divisibility by `2^(2*w)` from `htot` and `hPrevS.2`!
    set P_m := mulAddPosSupNat w (evalShape (In := Limbs k) env x₁)
      (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) m
    set N_m := mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
      (evalShape (In := Limbs k) env rem) m
    have hP_lt : P_m + 2 ^ (cw + 1) < 2 ^ (cw + 1) * 2 ^ (2 * w) :=
      superCol_add_offset_lt hk1 hw1 hcw (mulAddPosColNat_le hx1 hr hx2 (2 * m))
        (mulAddPosColNat_le hx1 hr hx2 (2 * m + 1))
    have hN_lt : N_m + 2 ^ (cw + 1) < 2 ^ (cw + 1) * 2 ^ (2 * w) :=
      superCol_add_offset_lt hk1 hw1 hcw (mulAddNegColNat_le hmBd hqLo hqHi hrem (2 * m))
        (mulAddNegColNat_le hmBd hqLo hqHi hrem (2 * m + 1))
    have hP_mod : P_m < FieldModel.modulus F := by
      have : 2 ^ (cw + 1) * 2 ^ (2 * w) ≤ 2 ^ (2 * w + cw + 3) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hN_mod : N_m < FieldModel.modulus F := by
      have : 2 ^ (cw + 1) * 2 ^ (2 * w) ≤ 2 ^ (2 * w + cw + 3) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hpSup_eval : (Lin.compact (pos0 + .scale ((2 ^ w : Nat) : F) pos1)).eval env = (P_m : F) := by
      simp only [Lin.eval_compact, Lin.eval_add, Lin.eval_scale, hP0, hP1, P_m, mulAddPosSupNat,
        Nat.cast_add, Nat.cast_mul]
    have hnSup_eval : (Lin.compact (mulAddNegColLin mLimbs qLo qHi rem (2 * m) +
        .scale ((2 ^ w : Nat) : F) (mulAddNegColLin mLimbs qLo qHi rem (2 * m + 1)))).eval env =
        (N_m : F) := by
      simp only [Lin.eval_compact, Lin.eval_add, Lin.eval_scale, eval_mulAddNegColLin, N_m,
        mulAddNegSupNat, Nat.cast_add, Nat.cast_mul]
    have hP_tail_dvd : (2 ^ (2 * w)) ^ (m + 1) ∣
        (posSupWeightedSum w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r)
          (evalShape (In := Limbs k) env x₂) k -
         posSupWeightedSum w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r)
          (evalShape (In := Limbs k) env x₂) (m + 1)) :=
      weightedSum_sub_dvd (2 ^ (2 * w)) _ _ (fun _ => rfl) (m + 1) k hm
    have hN_tail_dvd : (2 ^ (2 * w)) ^ (m + 1) ∣
        (negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
          (evalShape (In := Limbs k) env rem) k -
         negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
          (evalShape (In := Limbs k) env rem) (m + 1)) :=
      weightedSum_sub_dvd (2 ^ (2 * w)) _ _ (fun _ => rfl) (m + 1) k hm
    have hP_mono : posSupWeightedSum w (evalShape (In := Limbs k) env x₁)
        (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) (m + 1) ≤
        posSupWeightedSum w (evalShape (In := Limbs k) env x₁)
        (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) k :=
      weightedSum_mono (2 ^ (2 * w)) _ _ (fun _ => rfl) (m + 1) k hm
    have hN_mono : negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
        (evalShape (In := Limbs k) env rem) (m + 1) ≤
        negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
        (evalShape (In := Limbs k) env rem) k :=
      weightedSum_mono (2 ^ (2 * w)) _ _ (fun _ => rfl) (m + 1) k hm
    obtain ⟨kp, hkp⟩ := hP_tail_dvd
    obtain ⟨kn, hkn⟩ := hN_tail_dvd
    set lhs := P_m + FieldModel.toNat (cIn.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w)
    set rhs := N_m + 2 ^ (cw + 1)
    have hrhs_le : rhs ≤ lhs := by omega
    have hdiff_lt : lhs - rhs < 2 ^ (cw + 2) * 2 ^ (2 * w) := by
      have h1 : FieldModel.toNat (cIn.eval env) < 2 ^ (cw + 2) := hPrevS.1
      have h2 : 2 ^ (cw + 2) = 2 * 2 ^ (cw + 1) := by
        rw [show cw + 2 = (cw + 1) + 1 from rfl, Nat.pow_succ]; ring
      have h3 : 2 ^ (cw + 2) * 2 ^ (2 * w) = 2 * (2 ^ (cw + 1) * 2 ^ (2 * w)) := by
        rw [show cw + 2 = (cw + 1) + 1 from rfl, Nat.pow_succ]; ring
      omega
    -- Show `2^(2*w) ∣ (lhs - rhs)` using `hPrevS.2`, `htot`, `hkp`, `hkn`!
    have hdvd : 2 ^ (2 * w) ∣ (lhs - rhs) := by
      have hB2pos : 0 < (2 ^ (2 * w)) ^ m := Nat.pow_pos (Nat.pow_pos (by omega))
      have hmul_dvd : (2 ^ (2 * w)) ^ (m + 1) ∣ (lhs - rhs) * (2 ^ (2 * w)) ^ m := by
        have hstep_eq :
            posSupWeightedSum w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r)
              (evalShape (In := Limbs k) env x₂) (m + 1) + 2 ^ (cw + 1) * (2 ^ (2 * w)) ^ (m + 1) +
            rhs * (2 ^ (2 * w)) ^ m =
            negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
              (evalShape (In := Limbs k) env rem) (m + 1) + lhs * (2 ^ (2 * w)) ^ m := by
          simp only [posSupWeightedSum, negSupWeightedSum, lhs, rhs]
          have hps : (2 ^ (2 * w)) ^ (m + 1) = (2 ^ (2 * w)) ^ m * 2 ^ (2 * w) := Nat.pow_succ _ _
          have hih := hPrevS.2
          have hE1 : (P_m + FieldModel.toNat (cIn.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w)) * (2 ^ (2 * w)) ^ m =
              P_m * (2 ^ (2 * w)) ^ m + FieldModel.toNat (cIn.eval env) * (2 ^ (2 * w)) ^ m +
              2 ^ (cw + 1) * ((2 ^ (2 * w)) ^ m * 2 ^ (2 * w)) := by ring
          have hE2 : (N_m + 2 ^ (cw + 1)) * (2 ^ (2 * w)) ^ m =
              N_m * (2 ^ (2 * w)) ^ m + 2 ^ (cw + 1) * (2 ^ (2 * w)) ^ m := by ring
          rw [hps, hE1, hE2]
          dsimp only [P_m, N_m]
          omega
        have hsum_eq :
            posSupWeightedSum w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r)
              (evalShape (In := Limbs k) env x₂) (m + 1) + (2 ^ (2 * w)) ^ (m + 1) * kp =
            negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
              (evalShape (In := Limbs k) env rem) (m + 1) + (2 ^ (2 * w)) ^ (m + 1) * kn := by
          omega
        have hdiff_eq : (lhs - rhs) * (2 ^ (2 * w)) ^ m + (2 ^ (2 * w)) ^ (m + 1) * kp =
            (2 ^ (2 * w)) ^ (m + 1) * (2 ^ (cw + 1) + kn) := by
          have hsub : (lhs - rhs) * (2 ^ (2 * w)) ^ m + rhs * (2 ^ (2 * w)) ^ m = lhs * (2 ^ (2 * w)) ^ m := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hrhs_le]
          have hmulR : (2 ^ (2 * w)) ^ (m + 1) * (2 ^ (cw + 1) + kn) =
              2 ^ (cw + 1) * (2 ^ (2 * w)) ^ (m + 1) + (2 ^ (2 * w)) ^ (m + 1) * kn := by ring
          omega
        have hle_k : kp ≤ 2 ^ (cw + 1) + kn := by
          have hpos : 0 < (2 ^ (2 * w)) ^ (m + 1) := Nat.pow_pos (Nat.pow_pos (by omega))
          exact Nat.le_of_mul_le_mul_left (by omega :
            (2 ^ (2 * w)) ^ (m + 1) * kp ≤ (2 ^ (2 * w)) ^ (m + 1) * (2 ^ (cw + 1) + kn)) hpos
        refine ⟨2 ^ (cw + 1) + kn - kp, ?_⟩
        have : (2 ^ (2 * w)) ^ (m + 1) * (2 ^ (cw + 1) + kn - kp) + (2 ^ (2 * w)) ^ (m + 1) * kp =
            (2 ^ (2 * w)) ^ (m + 1) * (2 ^ (cw + 1) + kn) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle_k]
        omega
      rw [Nat.pow_succ, Nat.mul_comm] at hmul_dvd
      exact (Nat.mul_dvd_mul_iff_right hB2pos).mp hmul_dvd
    have hq_lt : (lhs - rhs) / 2 ^ (2 * w) < 2 ^ (cw + 2) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hdiff_lt)
    have hq_mod : (lhs - rhs) / 2 ^ (2 * w) < FieldModel.modulus F :=
      Nat.lt_of_lt_of_le hq_lt (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hmod)
    set n3 := n2 + (mulAddPosColGadget (H := H) x₁ r x₂ (2 * m + 1)).size n2
    have hAllocEq : env.aux n3 = (((lhs - rhs) / 2 ^ (2 * w) : Nat) : F) := by
      have hhAlloc' : env.aux n3 = _ := hhAlloc
      rw [hhAlloc', hpSup_eval, hnSup_eval, FieldModel.toNat_natCast_of_lt hP_mod,
          FieldModel.toNat_natCast_of_lt hN_mod]
    have hcw2_mod : 2 ^ (cw + 2) ≤ FieldModel.modulus F :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hmod
    have hcRng := assertRangeBits_complete (H := H) hcw2_mod (n3 + 1) h env (Lin.var (.aux n3))
      trivial
      (by
        simp only [assertRangeBitsSpec, evalShape_single, Lin.eval, Env.get, hAllocEq,
          FieldModel.toNat_natCast_of_lt hq_mod]
        exact hq_lt) trivial hhRng
    refine ⟨hcPrev, hcP0, hcP1, hcRng, ?_⟩
    circuit_simp [assertEq, eq_constraint_iff]
    simp only [Lin.eval_compact, Lin.eval,
      hP0, hP1, eval_mulAddNegColLin, hAllocEq, Nat.cast_mul]
    have hnat_eq : P_m + FieldModel.toNat (cIn.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w) =
        N_m + 2 ^ (cw + 1) + ((lhs - rhs) / 2 ^ (2 * w)) * 2 ^ (2 * w) := by
      have h1 : lhs = rhs + ((lhs - rhs) / 2 ^ (2 * w)) * 2 ^ (2 * w) := by
        rw [Nat.div_mul_cancel hdvd, Nat.add_sub_of_le hrhs_le]
      exact h1
    have hcast_eq := congrArg (fun x : Nat => (x : F)) hnat_eq
    simp only [P_m, N_m, mulAddPosSupNat, mulAddNegSupNat, Nat.cast_add, Nat.cast_mul,
      FieldModel.cast_toNat] at hcast_eq
    linear_combination hcast_eq

theorem limbsMulAddModGrouped_sound {w cw k : Nat} {mLimbs : Limbs k F} :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).Sound
      (fun inp => limbsMulAddModGrouped w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
  intro n env inp hpre hc
  simp only [limbsMulAddModSpec, evalShape_both] at hpre ⊢
  by_cases hguard : (decide (1 ≤ k) && decide (1 ≤ w) && decide (k * 2 ^ w ≤ 2 ^ cw) &&
      decide (2 ^ (2 * w + cw + 3) ≤ FieldModel.modulus F) &&
      limbsBoundedBool w mLimbs && (limbsToNat w mLimbs != 0)) = true
  · have hparts := hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hparts
    obtain ⟨⟨⟨⟨⟨hk1, hw1⟩, hcw⟩, hmod⟩, hmBool⟩, _hmNe0⟩ := hparts
    have hmBd : limbsBounded w mLimbs := limbsBoundedBool_eq_true.mp hmBool
    have hw : 2 ^ w ≤ FieldModel.modulus F :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hmod
    circuit_simp [limbsMulAddModGrouped, hguard] at hc ⊢
    rcases hc with ⟨hcQLo, hcQHi, hcRem, hcCarry, hcP0, hcP1, hcFinal⟩
    set qLo : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => Lin.var (.aux (n + i.val))⟩
    set qHi : Lin F := Lin.var (.aux (n + k))
    set rem : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => Lin.var (.aux (n + k + 1 + i.val))⟩
    have hqLoBd : limbsBounded w (evalShape (In := Limbs k) env qLo) :=
      assertLimbsRange_sound (H := H) hw _ env qLo trivial hcQLo
    have hqHiBool : IsBool (qHi.eval env) := by
      circuit_simp [assertBool] at hcQHi
      exact bool_constraint_iff.mp hcQHi
    have hRemCanon := assertLimbsCanonicalFast_sound (H := H) hw _ env rem trivial hcRem
    simp only [assertLimbsCanonicalSpec] at hRemCanon
    have hCarry := mulAddSuperColCarryAux_sound hk1 hw1 hcw hmod env mLimbs inp.1 inp.2.1 inp.2.2
      qLo qHi rem hmBd hpre.1 hpre.2.1 hpre.2.2 hqLoBd hqHiBool hRemCanon.1 (k - 1) _ hcCarry
    have hP0 := mulAddPosColGadget_sound env inp.1 inp.2.1 inp.2.2 (2 * (k - 1)) _ hcP0
    have hP1 := mulAddPosColGadget_sound env inp.1 inp.2.1 inp.2.2 (2 * (k - 1) + 1) _ hcP1
    -- Final super-column equation in `F`, lift to `Nat`, combine with `hCarry.2`:
    set cPrev := (mulAddSuperColCarryAux (H := H) w cw mLimbs inp.1 inp.2.1 inp.2.2
      qLo qHi rem (k - 1)).output _
    set P_last := mulAddPosSupNat w (evalShape (In := Limbs k) env inp.1)
      (evalShape (In := Limbs k) env inp.2.1) (evalShape (In := Limbs k) env inp.2.2) (k - 1)
    set N_last := mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
      (evalShape (In := Limbs k) env rem) (k - 1)
    have hFinalF :
        ((P_last + FieldModel.toNat (cPrev.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w) : Nat) : F) =
        ((N_last + (2 ^ (cw + 1) + 2 ^ (cw + 1) * 2 ^ (2 * w)) : Nat) : F) := by
      circuit_simp [assertEq, eq_constraint_iff] at hcFinal
      simp only [Lin.eval_add, Lin.eval_compact, Lin.eval_scale,
        hP0, hP1, eval_mulAddNegColLin, Nat.cast_add, Nat.cast_mul] at hcFinal
      simp only [P_last, N_last, mulAddPosSupNat, mulAddNegSupNat, Nat.cast_add, Nat.cast_mul,
        FieldModel.cast_toNat]
      linear_combination hcFinal
    have hP_lt : P_last + 2 ^ (cw + 1) < 2 ^ (cw + 1) * 2 ^ (2 * w) :=
      superCol_add_offset_lt hk1 hw1 hcw
        (mulAddPosColNat_le hpre.1 hpre.2.1 hpre.2.2 (2 * (k - 1)))
        (mulAddPosColNat_le hpre.1 hpre.2.1 hpre.2.2 (2 * (k - 1) + 1))
    have hN_lt : N_last + 2 ^ (cw + 1) < 2 ^ (cw + 1) * 2 ^ (2 * w) :=
      superCol_add_offset_lt hk1 hw1 hcw
        (mulAddNegColNat_le hmBd hqLoBd hqHiBool hRemCanon.1 (2 * (k - 1)))
        (mulAddNegColNat_le hmBd hqLoBd hqHiBool hRemCanon.1 (2 * (k - 1) + 1))
    have hbound4 : 4 * (2 ^ (cw + 1) * 2 ^ (2 * w)) = 2 ^ (2 * w + cw + 3) := by
      rw [← Nat.pow_add]
      have : 4 = 2 ^ 2 := by decide
      rw [this, ← Nat.pow_add]; congr 1; omega
    have hLhsLt : P_last + FieldModel.toNat (cPrev.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w) <
        FieldModel.modulus F := by
      have h1 : FieldModel.toNat (cPrev.eval env) < 2 ^ (cw + 2) := hCarry.1
      have h2 : 2 ^ (cw + 2) ≤ 2 ^ (cw + 1) * 2 ^ (2 * w) := by
        have hB2 : 2 ≤ 2 ^ (2 * w) := by
          have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        rw [show cw + 2 = (cw + 1) + 1 from rfl, Nat.pow_succ]
        exact Nat.mul_le_mul_left _ hB2
      omega
    have hRhsLt : N_last + (2 ^ (cw + 1) + 2 ^ (cw + 1) * 2 ^ (2 * w)) < FieldModel.modulus F := by
      omega
    have hFinalNat : P_last + FieldModel.toNat (cPrev.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w) =
        N_last + (2 ^ (cw + 1) + 2 ^ (cw + 1) * 2 ^ (2 * w)) := by
      have := congrArg FieldModel.toNat hFinalF
      rwa [FieldModel.toNat_natCast_of_lt hLhsLt, FieldModel.toNat_natCast_of_lt hRhsLt] at this
    have hk_eq : k - 1 + 1 = k := by omega
    have hFullEq' :
        posSupWeightedSum w (evalShape (In := Limbs k) env inp.1)
          (evalShape (In := Limbs k) env inp.2.1) (evalShape (In := Limbs k) env inp.2.2) (k - 1 + 1) =
        negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
          (evalShape (In := Limbs k) env rem) (k - 1 + 1) := by
      simp only [posSupWeightedSum, negSupWeightedSum]
      have hih := hCarry.2
      have hmul := congrArg (· * (2 ^ (2 * w)) ^ (k - 1)) hFinalNat
      nlinarith
    have hFullEq :
        posSupWeightedSum w (evalShape (In := Limbs k) env inp.1)
          (evalShape (In := Limbs k) env inp.2.1) (evalShape (In := Limbs k) env inp.2.2) k =
        negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
          (evalShape (In := Limbs k) env rem) k := by
      simpa only [hk_eq] using hFullEq'
    rw [posSupWeightedSum_eq, negSupWeightedSum_eq] at hFullEq
    refine ⟨hRemCanon.1, ?_⟩
    rw [hFullEq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hRemCanon.2]
  · have hgf : (decide (1 ≤ k) && decide (1 ≤ w) && decide (k * 2 ^ w ≤ 2 ^ cw) &&
        decide (2 ^ (2 * w + cw + 3) ≤ FieldModel.modulus F) &&
        limbsBoundedBool w mLimbs && (limbsToNat w mLimbs != 0)) = false :=
      Bool.eq_false_iff.mpr hguard
    circuit_simp [limbsMulAddModGrouped, hgf] at hc

theorem limbsMulAddModGrouped_complete {w cw k : Nat} {mLimbs : Limbs k F}
    (hk1 : 1 ≤ k) (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw)
    (hmod : 2 ^ (2 * w + cw + 3) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs) :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).Complete
      (fun inp => limbsMulAddModGrouped w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
  intro n h env inp hpre hadv hh
  simp only [limbsMulAddModSpec, evalShape_both] at hpre hadv
  have hw : 2 ^ w ≤ FieldModel.modulus F :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hmod
  have hmBool : limbsBoundedBool w mLimbs = true := limbsBoundedBool_eq_true.mpr hmBd
  have hmNe0 : (limbsToNat w mLimbs != 0) = true := by simp [Nat.ne_of_gt hmPos]
  have hguard : (decide (1 ≤ k) && decide (1 ≤ w) && decide (k * 2 ^ w ≤ 2 ^ cw) &&
      decide (2 ^ (2 * w + cw + 3) ≤ FieldModel.modulus F) &&
      limbsBoundedBool w mLimbs && (limbsToNat w mLimbs != 0)) = true := by
    simp [hk1, hw1, hcw, hmod, hmBool, hmNe0]
  circuit_simp [limbsMulAddModGrouped, hguard] at hh ⊢
  rcases hh with ⟨hhQLoAlloc, hhQHiAlloc, hhRemAlloc, hhQLo, hhQHi, hhRem, hhCarry, hhP0, hhP1, _⟩
  set x1Val := limbsToNat w (evalShape (In := Limbs k) env inp.1)
  set rVal := limbsToNat w (evalShape (In := Limbs k) env inp.2.1)
  set x2Val := limbsToNat w (evalShape (In := Limbs k) env inp.2.2)
  set mNat := limbsToNat w mLimbs
  set bkNat := (2 ^ w) ^ k
  set qVal := (x1Val + rVal * x2Val) / mNat
  set remVal := (x1Val + rVal * x2Val) % mNat
  have hqVal_le : qVal ≤ bkNat := by
    have hdiv_add : x1Val + rVal * x2Val =
        ((rVal * x2Val) / mNat) * mNat + (x1Val + (rVal * x2Val) % mNat) := by
      have hdm := Nat.div_add_mod (rVal * x2Val) mNat
      rw [Nat.mul_comm] at hdm
      omega
    have h1 : x1Val + (rVal * x2Val) % mNat < 2 * mNat := hadv.2
    have hlt_mul : x1Val + rVal * x2Val < mNat * ((rVal * x2Val) / mNat + 2) := by
      have h2 : ((rVal * x2Val) / mNat) * mNat + 2 * mNat = mNat * ((rVal * x2Val) / mNat + 2) := by
        ring
      omega
    have hq_lt : qVal < (rVal * x2Val) / mNat + 2 := Nat.div_lt_of_lt_mul hlt_mul
    have hqmul : (rVal * x2Val) / mNat < bkNat := hadv.1
    omega
  have hqHi_le : qVal / bkNat ≤ 1 := by
    have hbk_pos : 0 < bkNat := Nat.pow_pos (Nat.pow_pos (by omega))
    have : qVal < bkNat * 2 := by omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul this)
  set qLo : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => Lin.var (.aux (n + i.val))⟩
  set qHi : Lin F := Lin.var (.aux (n + k))
  set rem : Limbs k (Lin F) := ⟨Vector.ofFn fun i : Fin k => Lin.var (.aux (n + k + 1 + i.val))⟩
  have hqLoEq : evalShape (In := Limbs k) env qLo = natToLimbs k w (qVal % bkNat) := by
    simp only [evalShape_limbs, natToLimbs]
    congr 1; ext i hi
    simp only [Vector.getElem_map, Vector.getElem_ofFn, qLo, Lin.eval, Env.get]
    have := hhQLoAlloc i hi
    simpa only [mNat, bkNat, qVal, x1Val, rVal, x2Val, evalShape_limbs, natToLimbs,
      Vector.getElem_ofFn, Nat.ne_of_gt hmPos, ↓reduceIte] using this
  have hqHiEq : qHi.eval env = ((qVal / bkNat : Nat) : F) := by
    simp only [qHi, Lin.eval, Env.get]
    simpa only [mNat, bkNat, qVal, x1Val, rVal, x2Val, evalShape_limbs,
      Nat.ne_of_gt hmPos, ↓reduceIte] using hhQHiAlloc
  have hRemEq : evalShape (In := Limbs k) env rem = natToLimbs k w remVal := by
    simp only [evalShape_limbs, natToLimbs]
    congr 1; ext i hi
    simp only [Vector.getElem_map, Vector.getElem_ofFn, rem, Lin.eval, Env.get]
    have := hhRemAlloc i hi
    simpa only [mNat, remVal, x1Val, rVal, x2Val, evalShape_limbs, natToLimbs,
      Vector.getElem_ofFn, Nat.ne_of_gt hmPos, ↓reduceIte] using this
  have hqLoBd : limbsBounded w (evalShape (In := Limbs k) env qLo) := by
    rw [hqLoEq]; exact limbsBounded_natToLimbs hw _
  have hqHiBool : IsBool (qHi.eval env) := by
    rw [hqHiEq]
    cases hq : qVal / bkNat with
    | zero => simp [IsBool]
    | succ d =>
      have hd0 : d = 0 := by omega
      subst hd0; simp [IsBool]
  have hRemBd : limbsBounded w (evalShape (In := Limbs k) env rem) := by
    rw [hRemEq]; exact limbsBounded_natToLimbs hw _
  have hRemValLt : remVal < bkNat :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ hmPos) (Nat.le_of_lt (limbsToNat_lt hmBd))
  have hRemNat : limbsToNat w (evalShape (In := Limbs k) env rem) = remVal := by
    rw [hRemEq, limbsToNat_natToLimbs hw hRemValLt]
  have hRemCanon : limbsBounded w (evalShape (In := Limbs k) env rem) ∧
      limbsToNat w (evalShape (In := Limbs k) env rem) < mNat :=
    ⟨hRemBd, hRemNat ▸ Nat.mod_lt _ hmPos⟩
  have hqLoNat : limbsToNat w (evalShape (In := Limbs k) env qLo) = qVal % bkNat := by
    rw [hqLoEq, limbsToNat_natToLimbs hw (Nat.mod_lt _ (Nat.pow_pos (Nat.pow_pos (by omega))))]
  have hqHiNat : FieldModel.toNat (qHi.eval env) = qVal / bkNat := by
    rw [hqHiEq, FieldModel.toNat_natCast_of_lt]
    have h2mod : 2 ≤ FieldModel.modulus F := by
      have : 2 ^ 1 ≤ 2 ^ (2 * w + cw + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  have htot :
      posSupWeightedSum w (evalShape (In := Limbs k) env inp.1)
        (evalShape (In := Limbs k) env inp.2.1) (evalShape (In := Limbs k) env inp.2.2) k =
      negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
        (evalShape (In := Limbs k) env rem) k := by
    rw [posSupWeightedSum_eq, negSupWeightedSum_eq, hqLoNat, hqHiNat, hRemNat]
    have hq_recomp : qVal % bkNat + qVal / bkNat * bkNat = qVal := by
      rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod qVal bkNat
    have hbk_eq : (2 ^ w) ^ k = bkNat := rfl
    rw [hbk_eq, hq_recomp]
    have hdivmod := Nat.div_add_mod (x1Val + rVal * x2Val) mNat
    rw [Nat.mul_comm] at hdivmod
    exact hdivmod.symm
  have hcQLo := assertLimbsRange_complete (H := H) hw _ h env qLo trivial hqLoBd trivial hhQLo
  have hcRem := assertLimbsCanonicalFast_complete (H := H) hw hmBd _ h env rem trivial hRemCanon
    trivial hhRem
  have hcCarry := mulAddSuperColCarryAux_complete hk1 hw1 hcw hmod h env mLimbs
    inp.1 inp.2.1 inp.2.2 qLo qHi rem hmBd hpre.1 hpre.2.1 hpre.2.2 hqLoBd hqHiBool hRemBd
    htot (k - 1) (by omega) _ hhCarry
  have hCarryS := mulAddSuperColCarryAux_sound hk1 hw1 hcw hmod env mLimbs
    inp.1 inp.2.1 inp.2.2 qLo qHi rem hmBd hpre.1 hpre.2.1 hpre.2.2 hqLoBd hqHiBool hRemBd
    (k - 1) _ hcCarry
  have hcP0 := mulAddPosColGadget_complete h env inp.1 inp.2.1 inp.2.2 (2 * (k - 1)) _ hhP0
  have hP0 := mulAddPosColGadget_sound env inp.1 inp.2.1 inp.2.2 (2 * (k - 1)) _ hcP0
  have hcP1 := mulAddPosColGadget_complete h env inp.1 inp.2.1 inp.2.2 (2 * (k - 1) + 1) _ hhP1
  have hP1 := mulAddPosColGadget_sound env inp.1 inp.2.1 inp.2.2 (2 * (k - 1) + 1) _ hcP1
  refine ⟨hcQLo, ?_, hcRem, hcCarry, hcP0, hcP1, ?_⟩
  · circuit_simp [assertBool]
    exact bool_constraint_iff.mpr hqHiBool
  · circuit_simp [assertEq, eq_constraint_iff]
    simp only [Lin.eval_add, Lin.eval_compact, Lin.eval_scale,
      eval_mulAddNegColLin, Nat.cast_add, Nat.cast_mul]
    erw [hP0, hP1]
    have hk_eq : k - 1 + 1 = k := by omega
    have htot' :
        posSupWeightedSum w (evalShape (In := Limbs k) env inp.1)
          (evalShape (In := Limbs k) env inp.2.1) (evalShape (In := Limbs k) env inp.2.2) (k - 1 + 1) =
        negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
          (evalShape (In := Limbs k) env rem) (k - 1 + 1) := by
      simpa only [hk_eq] using htot
    simp only [posSupWeightedSum, negSupWeightedSum] at htot'
    have hB2pos : 0 < (2 ^ (2 * w)) ^ (k - 1) := Nat.pow_pos (Nat.pow_pos (by omega))
    set cPrev := (mulAddSuperColCarryAux (H := H) w cw mLimbs inp.1 inp.2.1 inp.2.2
      qLo qHi rem (k - 1)).output _
    set P_last := mulAddPosSupNat w (evalShape (In := Limbs k) env inp.1)
      (evalShape (In := Limbs k) env inp.2.1) (evalShape (In := Limbs k) env inp.2.2) (k - 1)
    set N_last := mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
      (evalShape (In := Limbs k) env rem) (k - 1)
    have hFinalNat : P_last + FieldModel.toNat (cPrev.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w) =
        N_last + (2 ^ (cw + 1) + 2 ^ (cw + 1) * 2 ^ (2 * w)) := by
      have hih : posSupWeightedSum w (evalShape (In := Limbs k) env inp.1)
            (evalShape (In := Limbs k) env inp.2.1) (evalShape (In := Limbs k) env inp.2.2) (k - 1) +
          2 ^ (cw + 1) * (2 ^ (2 * w)) ^ (k - 1) =
          negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
            (evalShape (In := Limbs k) env rem) (k - 1) +
          FieldModel.toNat (cPrev.eval env) * (2 ^ (2 * w)) ^ (k - 1) := hCarryS.2
      have hmul : (P_last + FieldModel.toNat (cPrev.eval env)) * (2 ^ (2 * w)) ^ (k - 1) =
          (N_last + 2 ^ (cw + 1)) * (2 ^ (2 * w)) ^ (k - 1) := by
        have hE1 : (P_last + FieldModel.toNat (cPrev.eval env)) * (2 ^ (2 * w)) ^ (k - 1) =
            P_last * (2 ^ (2 * w)) ^ (k - 1) + FieldModel.toNat (cPrev.eval env) * (2 ^ (2 * w)) ^ (k - 1) := by ring
        have hE2 : (N_last + 2 ^ (cw + 1)) * (2 ^ (2 * w)) ^ (k - 1) =
            N_last * (2 ^ (2 * w)) ^ (k - 1) + 2 ^ (cw + 1) * (2 ^ (2 * w)) ^ (k - 1) := by ring
        omega
      have hcancel := Nat.eq_of_mul_eq_mul_right hB2pos hmul
      omega
    have hcast := congrArg (fun x : Nat => (x : F)) hFinalNat
    simp only [P_last, N_last, mulAddPosSupNat, mulAddNegSupNat, Nat.cast_add, Nat.cast_mul,
      FieldModel.cast_toNat] at hcast
    linear_combination hcast

theorem limbsMulAddModFast_implements {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).Implements
      (fun inp => limbsMulAddModFast w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
  by_cases hfast : 1 ≤ k ∧ 1 ≤ w ∧ k * 2 ^ w ≤ 2 ^ cw ∧
      2 ^ (2 * w + cw + 3) ≤ PrimeField.modulus F
  · constructor
    · intro n env inp hpre hc
      simp only [limbsMulAddModFast, hfast] at hc ⊢
      exact limbsMulAddModGrouped_sound n env inp hpre hc
    · intro n h env inp hpre hadv hh
      simp only [limbsMulAddModFast, hfast] at hh ⊢
      exact limbsMulAddModGrouped_complete hfast.1 hw1 hcw hfast.2.2.2 hmBd hmPos n h env inp
        hpre hadv hh
  · constructor
    · intro n env inp hpre hc
      simp only [limbsMulAddModFast, hfast, ↓reduceIte] at hc ⊢
      exact (limbsMulAddMod_implements hw1 hcw hmod hmBd hmPos hAddMod).sound n env inp hpre hc
    · intro n h env inp hpre hadv hh
      simp only [limbsMulAddModFast, hfast, ↓reduceIte] at hh ⊢
      exact (limbsMulAddMod_implements hw1 hcw hmod hmBd hmPos hAddMod).complete n h env inp
        hpre hadv hh

end FastMulAddModProofs

end NonNativeOpsProofs

end Lurk
