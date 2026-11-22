module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Bits
public import LurkProofs.Gadgets.IsEqual
public import Lurk.Gadgets.NonNative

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

private def bitsNatSumAux {w : Nat} (bits : Vector F w) : (m : Nat) → m ≤ w → Nat
  | 0, _ => 0
  | m + 1, hm => bitsNatSumAux bits m (Nat.le_of_succ_le hm) + FieldModel.toNat bits[m] * 2 ^ m

private theorem bitsNatSumAux_lt {w : Nat} (bits : Vector F w) :
    ∀ (m : Nat) (hm : m ≤ w),
      (∀ i (hi : i < m), bits[i] = 0 ∨ bits[i] = 1) →
      bitsNatSumAux bits m hm < 2 ^ m
  | 0, _, _ => by simp [bitsNatSumAux]
  | m + 1, hm, hbool => by
    simp only [bitsNatSumAux]
    have ih := bitsNatSumAux_lt bits m (Nat.le_of_succ_le hm)
      (fun i hi => hbool i (Nat.lt_succ_of_lt hi))
    rcases hbool m (Nat.lt_succ_self m) with h0 | h1
    · rw [h0, FieldModel.toNat_zero, zero_mul, Nat.add_zero]
      calc bitsNatSumAux bits m (Nat.le_of_succ_le hm) < 2 ^ m := ih
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
    · rw [h1, FieldModel.toNat_one, one_mul, Nat.pow_succ]
      omega

private theorem eval_rangeBitsSumAux {w : Nat} (env : Env F) (bits : Vector (Lin F) w) :
    ∀ (m : Nat) (hm : m ≤ w),
      (rangeBitsSumAux bits m hm).eval env =
        ((bitsNatSumAux (bits.map (Lin.eval env)) m hm : Nat) : F)
  | 0, _ => by simp [rangeBitsSumAux, bitsNatSumAux]
  | m + 1, hm => by
    simp only [rangeBitsSumAux, bitsNatSumAux, Lin.eval_add, Lin.eval_scale, Vector.getElem_map,
      Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat]
    rw [eval_rangeBitsSumAux env bits m (Nat.le_of_succ_le hm)]
    ring

private theorem nat_testBit_sum (n : Nat) :
    ∀ (m w : Nat) (hm : m ≤ w),
      bitsNatSumAux (F := F)
        (Vector.ofFn fun i : Fin w => if n.testBit i.val then (1 : F) else 0) m hm =
      n % 2 ^ m
  | 0, _, _ => by simp [bitsNatSumAux, Nat.mod_one]
  | m + 1, w, hm => by
    simp only [bitsNatSumAux, Vector.getElem_ofFn]
    rw [nat_testBit_sum n m w (Nat.le_of_succ_le hm)]
    have hbit : FieldModel.toNat (if n.testBit m = true then (1 : F) else 0) = (n / 2 ^ m) % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hmod : (n / 2 ^ m) % 2 = 1
      · simp [hmod]
      · have h0 : (n / 2 ^ m) % 2 = 0 := by omega
        simp [h0]
    rw [hbit, Nat.pow_succ]
    exact nat_mod_mul_decomp n (2 ^ m) 2 (Nat.two_pow_pos m) (by omega)

private theorem rangeBitsBoolAux_size {w : Nat} (bits : Vector (Lin F) w) :
    ∀ (m : Nat) (hm : m ≤ w) (n : Nat),
      (rangeBitsBoolAux (H := H) bits m hm).size n = 0
  | 0, _, _ => by simp [rangeBitsBoolAux]
  | m + 1, hm, n => by
    circuit_simp [rangeBitsBoolAux, assertBool]
    exact rangeBitsBoolAux_size bits m (Nat.le_of_succ_le hm) n

private theorem rangeBitsBoolAux_sound {w : Nat} (env : Env F) (bits : Vector (Lin F) w) :
    ∀ (m : Nat) (hm : m ≤ w) (n : Nat),
      ConstraintsHold env ((rangeBitsBoolAux (H := H) bits m hm).ops n) →
      ∀ i (hi : i < m), bits[i].eval env = 0 ∨ bits[i].eval env = 1
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, n, hc, i, hi => by
    circuit_simp [rangeBitsBoolAux, assertBool] at hc
    obtain ⟨hcPrev, hBitM⟩ := hc
    by_cases him : i < m
    · exact rangeBitsBoolAux_sound env bits m (Nat.le_of_succ_le hm) n hcPrev i him
    · have hieq : i = m := by omega
      subst i
      exact bool_constraint_iff.mp hBitM

private theorem rangeBitsBoolAux_complete {w : Nat} (h : H) (env : Env F)
    (bits : Vector (Lin F) w) :
    ∀ (m : Nat) (hm : m ≤ w) (n : Nat),
      (∀ i (hi : i < m), bits[i].eval env = 0 ∨ bits[i].eval env = 1) →
      Honest h env n ((rangeBitsBoolAux (H := H) bits m hm).ops n) →
      ConstraintsHold env ((rangeBitsBoolAux (H := H) bits m hm).ops n)
  | 0, _, _, _, _ => by simp [rangeBitsBoolAux]
  | m + 1, hm, n, hbool, hh => by
    circuit_simp [rangeBitsBoolAux, assertBool] at hh ⊢
    refine ⟨rangeBitsBoolAux_complete h env bits m (Nat.le_of_succ_le hm) n
              (fun i hi => hbool i (Nat.lt_succ_of_lt hi)) hh, ?_⟩
    exact bool_constraint_iff.mpr (hbool m (Nat.lt_succ_self m))

/-- `AssertSpec` for `assertRangeBits w`: enforces `toNat x < 2 ^ w`. -/
def assertRangeBitsSpec (w : Nat) : AssertSpec F H Single where
  prop x := FieldModel.toNat x < 2 ^ w

theorem assertRangeBits_sound {w : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertRangeBitsSpec (F := F) (H := H) w).Sound (assertRangeBits w) := by
  intro n env x _ hc
  circuit_simp [assertRangeBits, decide_eq_true hw, assertEq, rangeBitsBoolAux_size] at hc
  obtain ⟨hcBool, hcSum⟩ := hc
  set bits : Vector (Lin F) w := Vector.ofFn fun i : Fin w => .var (.aux (n + i.val))
  have hbool := rangeBitsBoolAux_sound env bits w (Nat.le_refl w) (n + w) hcBool
  have hsumEq := eq_constraint_iff.mp hcSum
  rw [eval_rangeBitsSumAux] at hsumEq
  have hlt : bitsNatSumAux (bits.map (Lin.eval env)) w (Nat.le_refl w) < 2 ^ w :=
    bitsNatSumAux_lt (bits.map (Lin.eval env)) w (Nat.le_refl w) fun i hi => by
      simpa [Vector.getElem_map] using hbool i hi
  simp only [assertRangeBitsSpec, evalShape_single]
  rw [← hsumEq, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlt hw)]
  exact hlt

theorem assertRangeBits_complete {w : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertRangeBitsSpec (F := F) (H := H) w).Complete (assertRangeBits w) := by
  intro n h env x _ hprop _ hh
  simp only [assertRangeBitsSpec, evalShape_single] at hprop
  circuit_simp [assertRangeBits, decide_eq_true hw, assertEq, rangeBitsBoolAux_size] at hh ⊢
  set bits : Vector (Lin F) w := Vector.ofFn fun i : Fin w => .var (.aux (n + i.val))
  obtain ⟨hhBits, hhBool⟩ := hh
  have hEvalBits : bits.map (Lin.eval env) =
      Vector.ofFn fun i : Fin w =>
        if (FieldModel.toNat (x.eval env)).testBit i.val then (1 : F) else 0 := by
    apply Vector.ext
    intro i hi
    simp only [bits, Vector.getElem_map, Vector.getElem_ofFn, Lin.eval_var, Env.get_aux]
    exact hhBits i hi
  have hbool : ∀ i (hi : i < w), bits[i].eval env = 0 ∨ bits[i].eval env = 1 := by
    intro i hi
    have hEq := hhBits i hi
    simp only [bits, Vector.getElem_ofFn, Lin.eval_var, Env.get_aux]
    rw [hEq]
    split_ifs <;> simp
  refine ⟨rangeBitsBoolAux_complete h env bits w (Nat.le_refl w) (n + w) hbool hhBool, ?_⟩
  rw [eval_rangeBitsSumAux, hEvalBits]
  have hsum := nat_testBit_sum (F := F) (FieldModel.toNat (x.eval env)) w w (Nat.le_refl w)
  rw [hsum, Nat.mod_eq_of_lt hprop, FieldModel.cast_toNat, sub_self, zero_mul]

theorem assertRangeBits_implements {w : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertRangeBitsSpec (F := F) (H := H) w).Implements (assertRangeBits w) :=
  ⟨assertRangeBits_sound hw, assertRangeBits_complete hw⟩

/-! ## `assertLimbsRange` -/

/-- `AssertSpec` for `assertLimbsRange w`: enforces `limbsBounded w x`. -/
def assertLimbsRangeSpec (w : Nat) {k : Nat} : AssertSpec F H (Limbs k) where
  prop x := limbsBounded w x

theorem assertLimbsRangeAux_sound {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F)
    (env : Env F) (x : Limbs k (Lin F)) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat),
      ConstraintsHold env ((assertLimbsRangeAux (H := H) w x m hm).ops n) →
      ∀ i (hi : i < m), FieldModel.toNat (x.limbs[i].eval env) < 2 ^ w
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, n, hc, i, hi => by
    circuit_simp [assertLimbsRangeAux] at hc
    obtain ⟨hcPrev, hcM⟩ := hc
    by_cases him : i < m
    · exact assertLimbsRangeAux_sound hw env x m (Nat.le_of_succ_le hm) n hcPrev i him
    · have hieq : i = m := by omega
      subst i
      exact assertRangeBits_sound hw _ env x.limbs[m] trivial hcM

theorem assertLimbsRangeAux_complete {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F)
    (h : H) (env : Env F) (x : Limbs k (Lin F)) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat),
      (∀ i (hi : i < m), FieldModel.toNat (x.limbs[i].eval env) < 2 ^ w) →
      Honest h env n ((assertLimbsRangeAux (H := H) w x m hm).ops n) →
      ConstraintsHold env ((assertLimbsRangeAux (H := H) w x m hm).ops n)
  | 0, _, _, _, _ => by simp [assertLimbsRangeAux]
  | m + 1, hm, n, hbd, hh => by
    circuit_simp [assertLimbsRangeAux] at hh ⊢
    obtain ⟨hhPrev, hhM⟩ := hh
    refine ⟨assertLimbsRangeAux_complete hw h env x m (Nat.le_of_succ_le hm) n
              (fun i hi => hbd i (Nat.lt_succ_of_lt hi)) hhPrev, ?_⟩
    exact assertRangeBits_complete hw _ h env x.limbs[m] trivial (hbd m (Nat.lt_succ_self m))
      trivial hhM

theorem assertLimbsRange_sound {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertLimbsRangeSpec (F := F) (H := H) (k := k) w).Sound (assertLimbsRange w) := by
  intro n env x _ hc
  circuit_simp [assertLimbsRange] at hc
  intro i hi
  simpa [evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using
    assertLimbsRangeAux_sound hw env x k (Nat.le_refl k) n hc i hi

theorem assertLimbsRange_complete {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertLimbsRangeSpec (F := F) (H := H) (k := k) w).Complete (assertLimbsRange w) := by
  intro n h env x _ hprop _ hh
  circuit_simp [assertLimbsRange] at hh ⊢
  apply assertLimbsRangeAux_complete hw h env x k (Nat.le_refl k) n _ hh
  intro i hi
  simpa [assertLimbsRangeSpec, limbsBounded, evalShape_limbs, Vector.getElem_map,
    FieldModel.primeField_toNat] using hprop i hi

theorem assertLimbsRange_implements {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertLimbsRangeSpec (F := F) (H := H) (k := k) w).Implements (assertLimbsRange w) :=
  ⟨assertLimbsRange_sound hw, assertLimbsRange_complete hw⟩

/-! ## `assertLimbsEq` -/

/-- `AssertSpec` for `assertLimbsEq`: enforces limb-wise equality `a = b`. -/
def assertLimbsEqSpec {k : Nat} : AssertSpec F H (Both (Limbs k) (Limbs k)) where
  prop ab := ab.1 = ab.2

theorem assertLimbsEqAux_sound {k : Nat} (env : Env F) (a b : Limbs k (Lin F)) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat),
      ConstraintsHold env ((assertLimbsEqAux (H := H) a b m hm).ops n) →
      ∀ i (hi : i < m), a.limbs[i].eval env = b.limbs[i].eval env
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, n, hc, i, hi => by
    circuit_simp [assertLimbsEqAux, assertEq] at hc
    obtain ⟨hcPrev, hcM⟩ := hc
    by_cases him : i < m
    · exact assertLimbsEqAux_sound env a b m (Nat.le_of_succ_le hm) n hcPrev i him
    · have hieq : i = m := by omega
      subst i
      exact eq_constraint_iff.mp hcM

theorem assertLimbsEqAux_complete {k : Nat} (h : H) (env : Env F) (a b : Limbs k (Lin F)) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat),
      (∀ i (hi : i < m), a.limbs[i].eval env = b.limbs[i].eval env) →
      Honest h env n ((assertLimbsEqAux (H := H) a b m hm).ops n) →
      ConstraintsHold env ((assertLimbsEqAux (H := H) a b m hm).ops n)
  | 0, _, _, _, _ => by simp [assertLimbsEqAux]
  | m + 1, hm, n, heq, hh => by
    circuit_simp [assertLimbsEqAux, assertEq] at hh ⊢
    refine ⟨assertLimbsEqAux_complete h env a b m (Nat.le_of_succ_le hm) n
              (fun i hi => heq i (Nat.lt_succ_of_lt hi)) hh, ?_⟩
    exact eq_constraint_iff.mpr (heq m (Nat.lt_succ_self m))

theorem assertLimbsEq_sound {k : Nat} :
    (assertLimbsEqSpec (F := F) (H := H) (k := k)).Sound (fun ab => assertLimbsEq ab.1 ab.2) := by
  intro n env ab _ hc
  circuit_simp [assertLimbsEq] at hc
  have hEq := assertLimbsEqAux_sound env ab.1 ab.2 k (Nat.le_refl k) n hc
  simp only [assertLimbsEqSpec, evalShape_both, evalShape_limbs]
  congr 1
  apply Vector.ext
  intro i hi
  simpa [Vector.getElem_map] using hEq i hi

theorem assertLimbsEq_complete {k : Nat} :
    (assertLimbsEqSpec (F := F) (H := H) (k := k)).Complete (fun ab => assertLimbsEq ab.1 ab.2) := by
  intro n h env ab _ hprop _ hh
  circuit_simp [assertLimbsEq] at hh ⊢
  apply assertLimbsEqAux_complete h env ab.1 ab.2 k (Nat.le_refl k) n _ hh
  intro i hi
  simp only [assertLimbsEqSpec, evalShape_both, evalShape_limbs] at hprop
  have hv := congrArg (fun x : Limbs k F => x.limbs[i]) hprop
  simpa [Vector.getElem_map] using hv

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
    (out.carry = 0 ∨ out.carry = 1) ∧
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
      (out.2.eval env = 0 ∨ out.2.eval env = 1) ∧
      limbsToNatAux w (out.1.map (Lin.eval env)) m (Nat.le_refl m) +
        FieldModel.toNat (out.2.eval env) * (2 ^ w) ^ m =
        limbsToNatAux w (a.limbs.map (Lin.eval env)) m hm +
          limbsToNatAux w (b.limbs.map (Lin.eval env)) m hm
  | 0, _, _, _ => by
    simp [limbsAddAux, limbsToNatAux]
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
    have hcBool : env.aux (n1 + 1) = 0 ∨ env.aux (n1 + 1) = 1 :=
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

end Lurk
