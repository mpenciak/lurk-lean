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

set_option experimental.vcgen true

@[expose] public section

open scoped Std.WP

namespace Lurk

/-! ## `wfBelow` and `GenWf` helpers for non-native limb circuits -/

section NonNativeWfHelpers

variable {F H : Type} [PrimeField F]

private theorem genWf_of_limbs_map {k n : Nat} {noPub : Bool} {α : Type} {x : Limbs k (Lin F)}
    (f : H → Limbs k F → α) (hx : AllWires.all (Lin.wfBelow noPub n) x) :
    GenWf noPub n (fun h env => f h (evalShape (In := Limbs k) env x)) :=
  LawfulShape.genWf_of_shape f hx

private theorem genWf_of_limbs₂_map {k n : Nat} {noPub : Bool} {α : Type} {a b : Limbs k (Lin F)}
    (f : H → Limbs k F → Limbs k F → α)
    (ha : AllWires.all (Lin.wfBelow noPub n) a) (hb : AllWires.all (Lin.wfBelow noPub n) b) :
    GenWf noPub n (fun h env => f h (evalShape (In := Limbs k) env a) (evalShape (In := Limbs k) env b)) :=
  LawfulShape.genWf_of_shape (S := Both (Limbs k) (Limbs k)) (s := (a, b)) (fun h p => f h p.1 p.2) ⟨ha, hb⟩

private theorem genWf_of_limbs₃_map {k n : Nat} {noPub : Bool} {α : Type} {a b c : Limbs k (Lin F)}
    (f : H → Limbs k F → Limbs k F → Limbs k F → α)
    (ha : AllWires.all (Lin.wfBelow noPub n) a) (hb : AllWires.all (Lin.wfBelow noPub n) b)
    (hc : AllWires.all (Lin.wfBelow noPub n) c) :
    GenWf noPub n (fun h env =>
      f h (evalShape (In := Limbs k) env a) (evalShape (In := Limbs k) env b)
        (evalShape (In := Limbs k) env c)) :=
  LawfulShape.genWf_of_shape (S := Triple (Limbs k) (Limbs k) (Limbs k)) (s := (a, b, c))
    (fun h t => f h t.1 t.2.1 t.2.2) ⟨ha, hb, hc⟩

omit [PrimeField F] in
@[grind .] private theorem limbsConst_wfBelow {k m : Nat} {noPub : Bool} (c : Limbs k F) :
    AllWires.all (Lin.wfBelow noPub m) (limbsConst c) := fun _ _ => by simp [limbsConst]

@[grind ←] private theorem limbsZeroExtend_wfBelow {k m : Nat} {noPub : Bool} {x : Limbs k (Lin F)}
    (hx : AllWires.all (Lin.wfBelow noPub m) x) :
    AllWires.all (Lin.wfBelow noPub m) (limbsZeroExtend x) := fun i hi => by
  simp only [limbsZeroExtend, Vector.getElem_ofFn]; split_ifs with h; exact hx i h; simp

omit [PrimeField F] in
private theorem limbs_wfBelow_mono {k m₁ m₂ : Nat} {noPub : Bool} {x : Limbs k (Lin F)}
    (hx : AllWires.all (Lin.wfBelow noPub m₁) x) (hle : m₁ ≤ m₂) :
    AllWires.all (Lin.wfBelow noPub m₂) x :=
  LawfulShape.all_wfBelow_mono hle hx

omit [PrimeField F] in
private theorem limbBitsSlice_wfBelow {k w n : Nat} {noPub : Bool} {bits : Vector (Lin F) (k * w)}
    (hbits : ∀ (j : Nat) (hj : j < k * w), bits[j].wfBelow noPub n) (i : Fin k) :
    ∀ (j : Nat) (hj : j < w), (limbBitsSlice k w bits i)[j].wfBelow noPub n := fun j hj => by
  simp only [limbBitsSlice, Vector.getElem_ofFn]; exact hbits (i.val * w + j) (by nlinarith [i.isLt])

private theorem fromBitsPrefix_wfBelow {k n : Nat} {noPub : Bool} {bits : Vector (Lin F) k}
    (hb : ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) :
    ∀ m, (fromBitsPrefix bits m).wfBelow noPub n
  | 0 => by simp [fromBitsPrefix]
  | m + 1 => by
      simp only [fromBitsPrefix, Lin.wfBelow_add, Lin.wfBelow_scale]
      exact ⟨fromBitsPrefix_wfBelow hb m, by by_cases hm : m < k <;> simp [Vector.getD, hm, hb]⟩

private theorem limbsToFieldAux_wfBelow (w : Nat) {k n : Nat} {noPub : Bool} (xs : Vector (Lin F) k)
    (hxs : ∀ (i : Nat) (hi : i < k), xs[i].wfBelow noPub n) :
    ∀ (m : Nat) (hm : m ≤ k), (limbsToFieldAux w xs m hm).wfBelow noPub n
  | 0, _ => by simp [limbsToFieldAux]
  | m + 1, hm => by
      simp only [limbsToFieldAux, Lin.wfBelow_add, Lin.wfBelow_scale]
      exact ⟨limbsToFieldAux_wfBelow w xs hxs m (Nat.le_of_succ_le hm), hxs m hm⟩

private theorem limbsToField_wfBelow (w : Nat) {k n : Nat} {noPub : Bool} {x : Limbs k (Lin F)}
    (hx : AllWires.all (Lin.wfBelow noPub n) x) : (limbsToField w x).wfBelow noPub n :=
  limbsToFieldAux_wfBelow w x.limbs hx k (Nat.le_refl k)

private theorem schoolbookColConstLinAux_wfBelow {k n : Nat} {noPub : Bool}
    (q : Limbs k (Lin F)) (mLimbs : Limbs k F) (t : Nat)
    (hq : AllWires.all (Lin.wfBelow noPub n) q) :
    ∀ (m : Nat) (hm : m ≤ k), (schoolbookColConstLinAux q mLimbs t m hm).wfBelow noPub n
  | 0, _ => by simp [schoolbookColConstLinAux]
  | m + 1, hm => by
      simp only [schoolbookColConstLinAux]
      have ih := schoolbookColConstLinAux_wfBelow q mLimbs t hq m (Nat.le_of_succ_le hm)
      split_ifs; · exact (Lin.wfBelow_add ..).mpr ⟨ih, (Lin.wfBelow_scale ..).mpr (hq m hm)⟩
      · exact ih

private theorem mulAddNegColLin_wfBelow {k n : Nat} {noPub : Bool} (mLimbs : Limbs k F)
    (qLo : Limbs k (Lin F)) (qHi : Lin F) (rem : Limbs k (Lin F)) (t : Nat)
    (hqLo : AllWires.all (Lin.wfBelow noPub n) qLo) (hqHi : qHi.wfBelow noPub n)
    (hrem : AllWires.all (Lin.wfBelow noPub n) rem) :
    (mulAddNegColLin mLimbs qLo qHi rem t).wfBelow noPub n := by
  simp only [mulAddNegColLin]
  refine Lin.wfBelow_compact ((Lin.wfBelow_add ..).mpr ⟨(Lin.wfBelow_add ..).mpr ⟨
    schoolbookColConstLinAux_wfBelow qLo mLimbs t hqLo k (Nat.le_refl k),
    by split_ifs <;> simp [hqHi]⟩, by split_ifs with h; exact hrem t h; simp⟩)

end NonNativeWfHelpers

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

/-- Generic `forVec` assertion lifter: turns a pointwise 4-mode `Std.WP.Triple` into a vector-wide
4-mode assertion triple without repeating `Inv`/`hstep`/`hfor` boilerplate. -/
private theorem forVec_assert_all {α : Type} {k : Nat} (xs : Vector α k)
    (f : α → Circuit F H Unit) (P : Env F → α → Prop) (W : Bool → Nat → α → Prop)
    (hWmono : ∀ b n m a, n ≤ m → W b n a → W b m a)
    (hf : ∀ (i : Nat) (hi : i < k) post eposts,
      Std.WP.Triple (f xs[i])
        (fun mode n =>
          (match mode with | .sound _ => True | .complete _ env => P env xs[i] | .causal b => W b n xs[i]) ∧
          ∀ m, n ≤ m → (match mode with | .sound env | .complete _ env => P env xs[i] | .causal _ => True) →
            post () mode m)
        post eposts)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (Circuit.forVec xs f)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => ∀ i (hi : i < k), P env xs[i]
          | .causal b => ∀ i (hi : i < k), W b n xs[i]) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => ∀ i (hi : i < k), P env xs[i]
            | .causal _ => True) → post () mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  let Inv : Nat → CMode F H → Nat → Prop := fun i mode' s =>
    mode' = mode ∧ n ≤ s ∧
    match mode with
    | .sound env | .complete _ env => ∀ j (hj : j < i) (hjk : j < k), P env xs[j]
    | .causal _ => True
  refine (forVec_spec xs f Inv post eposts (fun i hi => by
    refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre (hf i hi _ eposts) ?_)
    intro mode' s hInv
    rcases hInv with ⟨rfl, hns, hdone⟩
    refine ⟨by cases mode' with
      | sound _ => trivial
      | complete _ _ => exact hpre i hi
      | causal b => exact hWmono b n s xs[i] hns (hpre i hi),
      fun s' hss' hpi => ⟨rfl, Nat.le_trans hns hss', by
        cases mode' with
        | sound _ | complete _ _ =>
            intro j hj hjk; by_cases hji : j < i; exact hdone j hji hjk; exact (by omega : j = i) ▸ hpi
        | causal _ => trivial⟩⟩)
    (fun mode' s hInv => by
      rcases hInv with ⟨rfl, hns, hdone⟩
      exact hcont s hns (by
        cases mode' with
        | sound _ | complete _ _ => exact fun j hj => hdone j hj hj
        | causal _ => trivial))).le_wp mode n ⟨rfl, Nat.le_refl n, by cases mode <;> simp⟩

/-! ## `assertRangeBits` -/

/-- `AssertSpec` for `assertRangeBits w`: enforces `toNat x < 2 ^ w`. -/
def assertRangeBitsSpec (w : Nat) : AssertSpec F H Single where
  prop x := FieldModel.toNat x < 2 ^ w

theorem assertRangeBits_relocVerified {w : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertRangeBitsSpec (F := F) (H := H) w).RelocVerified (assertRangeBits w) := by
  apply cwp_to_assert_relocVerified; intro x
  unfold assertRangeBits assertRangeBitsSpec
  have htb := (toBits_relocVerified_canonical (F := F) (H := H) w hw).spec x
  sym => vcgen [htb]; all_goals tactic => clear htb; split_cmode; all_goals grind [toBitsCanonicalSpec]

@[spec] theorem assertRangeBits_spec {w : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) (x : Lin F)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertRangeBits (H := H) w x)
      (fun mode n =>
        (match mode with
          | .sound _ => True | .complete _ env => FieldModel.toNat (x.eval env) < 2 ^ w
          | .causal noPub => x.wfBelow noPub n) ∧
        ∀ m, n ≤ m → (match mode with
          | .sound env | .complete _ env => FieldModel.toNat (x.eval env) < 2 ^ w
          | .causal _ => True) → post () mode m) post eposts := by
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
    ((assertRangeBits_relocVerified (F := F) (H := H) hw).spec x post eposts) ?_)
  intro mode n ⟨hpre, hcont⟩; cases mode <;> simp only [assertRangeBitsSpec] at * <;> grind

/-! ## `assertLimbsRange` -/

/-- `AssertSpec` for `assertLimbsRange w`: enforces `limbsBounded w x`. -/
def assertLimbsRangeSpec (w : Nat) {k : Nat} : AssertSpec F H (Limbs k) where
  prop x := limbsBounded w x

theorem assertLimbsRange_relocVerified {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertLimbsRangeSpec (F := F) (H := H) (k := k) w).RelocVerified (assertLimbsRange w) := by
  apply cwp_to_assert_relocVerified; intro x
  unfold assertLimbsRange assertLimbsRangeSpec
  have hfor := forVec_assert_all x.limbs (assertRangeBits (H := H) w)
    (fun env l => FieldModel.toNat (l.eval env) < 2 ^ w) (fun b n l => l.wfBelow b n)
    (fun _ _ _ _ hle h => h.mono hle) (fun i _ => assertRangeBits_spec hw x.limbs[i])
  sym =>
    vcgen [hfor]
    all_goals tactic =>
      clear hfor; split_cmode
      all_goals grind [limbsBounded, evalShape_limbs, FieldModel.primeField_toNat]

@[spec] theorem assertLimbsRange_spec {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F)
    (x : Limbs k (Lin F))
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertLimbsRange (H := H) w x)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => limbsBounded w (evalShape (In := Limbs k) env x)
          | .causal noPub => AllWires.all (Lin.wfBelow noPub n) x) ∧
        ∀ m, n ≤ m → (match mode with
          | .sound env | .complete _ env => limbsBounded w (evalShape (In := Limbs k) env x)
          | .causal _ => True) → post () mode m) post eposts := by
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
    ((assertLimbsRange_relocVerified (F := F) (H := H) (k := k) hw).spec x post eposts) ?_)
  intro mode n ⟨hpre, hcont⟩; cases mode <;> simp only [assertLimbsRangeSpec] at * <;> grind

/-! ## `assertLimbsEq` -/

/-- `AssertSpec` for `assertLimbsEq`: enforces limb-wise equality `a = b`. -/
def assertLimbsEqSpec {k : Nat} : AssertSpec F H (Both (Limbs k) (Limbs k)) where
  prop ab := ab.1 = ab.2

theorem assertLimbsEq_relocVerified {k : Nat} :
    (assertLimbsEqSpec (F := F) (H := H) (k := k)).RelocVerified (fun ab => assertLimbsEq ab.1 ab.2) := by
  apply cwp_to_assert_relocVerified; intro ⟨a, b⟩
  unfold assertLimbsEq assertLimbsEqSpec; dsimp only
  let pairs : Vector (Lin F × Lin F) k := Vector.ofFn fun i : Fin k => (a.limbs[i], b.limbs[i])
  have hfor := forVec_assert_all pairs (fun p => assertEq (H := H) p.1 p.2 "limb equality")
    (fun env p => p.1.eval env = p.2.eval env) (fun b n p => p.1.wfBelow b n ∧ p.2.wfBelow b n)
    (fun _ _ _ _ hle h => ⟨h.1.mono hle, h.2.mono hle⟩)
    (fun i _ post eposts => Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
      (assertEq_spec pairs[i].1 pairs[i].2 "limb equality" post eposts) fun mode n ⟨hp, hc⟩ => by
        cases mode with
        | sound _ | complete _ _ => exact ⟨hp, hc⟩
        | causal b => cases b; exact ⟨trivial, hc⟩; exact ⟨⟨hp.1.1, hp.2.1⟩, hc⟩))
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
    (scope_spec "assertLimbsEq" _ _ _) fun mode n hpre => (hfor _ _).le_wp mode n ?_)
  cases mode with
  | sound env =>
      refine ⟨trivial, fun _ _ heq => ?_⟩
      exact congrArg Limbs.mk (Vector.ext fun i hi => by simpa [pairs, Vector.getElem_map] using heq i hi)
  | complete _ env =>
      refine ⟨fun i hi => by
        simpa [pairs, evalShape_limbs, Vector.getElem_map] using congrArg (fun x : Limbs k F => x.limbs[i]) hpre.2.1,
        fun _ _ heq => ?_⟩
      exact congrArg Limbs.mk (Vector.ext fun i hi => by simpa [pairs, Vector.getElem_map] using heq i hi)
  | causal _ =>
      exact ⟨fun i hi => by simpa [pairs] using ⟨hpre.1 i hi, hpre.2 i hi⟩, fun _ _ _ => trivial⟩

@[spec] theorem assertLimbsEq_spec {k : Nat} (a b : Limbs k (Lin F))
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertLimbsEq (H := H) a b)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => evalShape (In := Limbs k) env a = evalShape (In := Limbs k) env b
          | .causal noPub => AllWires.all (Lin.wfBelow noPub n) a ∧ AllWires.all (Lin.wfBelow noPub n) b) ∧
        ∀ m, n ≤ m → (match mode with
          | .sound env | .complete _ env => evalShape (In := Limbs k) env a = evalShape (In := Limbs k) env b
          | .causal _ => True) → post () mode m) post eposts := by
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
    ((assertLimbsEq_relocVerified (F := F) (H := H) (k := k)).spec (a, b) post eposts) ?_)
  intro mode n ⟨hpre, hcont⟩; cases mode <;> simp only [assertLimbsEqSpec] at * <;> grind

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
    by_cases hlt_m : xm < mm; · exact Or.inl hlt_m
    by_cases heq_m : xm = mm; · exact Or.inr ⟨heq_m, by subst heq_m; omega⟩
    have : (mm + 1) * B ≤ xm * B := Nat.mul_le_mul_right B (by omega)
    nlinarith
  · rintro (hlt_m | ⟨rfl, hlt_low⟩)
    · have : (xm + 1) * B ≤ mm * B := Nat.mul_le_mul_right B hlt_m; nlinarith
    · omega

/-- `AssertSpec` for `assertLimbsLessThanConst w mLimbs`: assuming `limbsBounded w x`, enforces
`limbsToNat w x < limbsToNat w mLimbs`. -/
def assertLimbsLessThanConstSpec (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    AssertSpec F H (Limbs k) where
  pre x := limbsBounded w x
  prop x := limbsToNat w x < limbsToNat w mLimbs

private theorem assertLimbsLessThanConstAux_triple {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (x : Limbs k (Lin F)) :
    ∀ (m : Nat) (hm : m ≤ k)
      (post : Option (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (assertLimbsLessThanConstAux (H := H) w mLimbs x m hm)
        (fun mode n =>
          (match mode with
            | .sound env | .complete _ env => limbsBounded w (evalShape (In := Limbs k) env x)
            | .causal noPub => AllWires.all (Lin.wfBelow noPub n) x) ∧
          ∀ (out : Option (Lin F)) (m' : Nat), n ≤ m' →
            (match mode with
              | .sound env | .complete _ env =>
                  match out with
                  | none => ¬ (limbsToNatAux w (x.limbs.map (Lin.eval env)) m hm <
                      limbsToNatAux w mLimbs.limbs m hm)
                  | some lt =>
                      lt.eval env =
                        if limbsToNatAux w (x.limbs.map (Lin.eval env)) m hm <
                            limbsToNatAux w mLimbs.limbs m hm then 1 else 0
              | .causal noPub => match out with | none => True | some lt => lt.wfBelow noPub m') →
            post out mode m')
        post eposts
  | 0, _, post, eposts => by
      unfold assertLimbsLessThanConstAux
      sym => vcgen; · tactic => split_cmode; all_goals (rename_i hpre; exact hpre.2 none _ (Nat.le_refl _) (by simp [limbsToNatAux]))
  | m + 1, hm, post, eposts => by
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      have hih := assertLimbsLessThanConstAux_triple hw hmBd x m hm_le
      have htb := (toBits_relocVerified_canonical (F := F) (H := H) w hw).spec x.limbs[m]
      have hltc := (lessThanConst_relocVerified (F := F) (H := H) w
        (FieldModel.toNat mLimbs.limbs[m])).spec
      have heq := (isEqual_relocVerified (F := F) (H := H)).spec
      unfold assertLimbsLessThanConstAux
      have hstep_iff : ∀ (env : Env F), limbsBounded w (evalShape (In := Limbs k) env x) →
          (limbsToNatAux w (x.limbs.map (Lin.eval env)) (m + 1) hm <
            limbsToNatAux w mLimbs.limbs (m + 1) hm ↔
          FieldModel.toNat (x.limbs[m].eval env) < FieldModel.toNat mLimbs.limbs[m] ∨
            (FieldModel.toNat (x.limbs[m].eval env) = FieldModel.toNat mLimbs.limbs[m] ∧
              limbsToNatAux w (x.limbs.map (Lin.eval env)) m hm_le <
                limbsToNatAux w mLimbs.limbs m hm_le)) := fun env hx => by
        simpa [limbsToNatAux, FieldModel.primeField_toNat, Vector.getElem_map] using
          limbsToNatAux_step_lt_iff
            (xm := FieldModel.toNat (x.limbs[m].eval env)) (mm := FieldModel.toNat mLimbs.limbs[m])
            (limbsToNatAux_lt w (x.limbs.map (Lin.eval env)) m hm_le fun i hi => by
              simpa [limbsBounded, evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using hx i (by omega))
            (limbsToNatAux_lt w mLimbs.limbs m hm_le fun i hi => by
              simpa [limbsBounded, FieldModel.primeField_toNat] using hmBd i (by omega))
      have htoEq : ∀ (env : Env F),
          FieldModel.toNat (x.limbs[m].eval env) = FieldModel.toNat mLimbs.limbs[m] ↔
            x.limbs[m].eval env = mLimbs.limbs[m] :=
        fun _ => ⟨fun h => FieldModel.toNat_injective h, congrArg _⟩
      sym =>
        vcgen [hih, htb, hltc, heq]
        all_goals tactic =>
          clear hih htb hltc heq; split_cmode
          all_goals grind [toBitsCanonicalSpec, limbsBounded, evalShape_limbs,
            FieldModel.primeField_toNat, IsBool]

theorem assertLimbsLessThanConst_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) :
    (assertLimbsLessThanConstSpec (F := F) (H := H) w mLimbs).RelocVerified
      (assertLimbsLessThanConst w mLimbs) := by
  apply cwp_to_assert_relocVerified; intro x
  unfold assertLimbsLessThanConst assertLimbsLessThanConstSpec
  have hguard : (limbsBoundedBool w mLimbs && decide (2 ^ w ≤ FieldModel.modulus F)) = true := by
    simp [limbsBoundedBool_eq_true.mpr hmBd, hw]
  have haux := assertLimbsLessThanConstAux_triple (F := F) (H := H) hw hmBd x k (Nat.le_refl k)
  sym =>
    vcgen [haux]
    · tactic => clear haux; split_cmode; exact hguard
    all_goals tactic =>
      clear haux; split_cmode
      all_goals grind [limbsToNat, evalShape_limbs]

@[spec] theorem assertLimbsLessThanConst_spec {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (x : Limbs k (Lin F))
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertLimbsLessThanConst (H := H) w mLimbs x)
      (fun mode n =>
        (match mode with
          | .sound env => limbsBounded w (evalShape (In := Limbs k) env x)
          | .complete _ env =>
              limbsBounded w (evalShape (In := Limbs k) env x) ∧
              limbsToNat w (evalShape (In := Limbs k) env x) < limbsToNat w mLimbs
          | .causal noPub => AllWires.all (Lin.wfBelow noPub n) x) ∧
        ∀ m, n ≤ m → (match mode with
          | .sound env | .complete _ env => limbsToNat w (evalShape (In := Limbs k) env x) < limbsToNat w mLimbs
          | .causal _ => True) → post () mode m) post eposts := by
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
    ((assertLimbsLessThanConst_relocVerified (F := F) (H := H) hw hmBd).spec x post eposts) ?_)
  intro mode n ⟨hpre, hcont⟩; cases mode <;> simp only [assertLimbsLessThanConstSpec] at * <;> grind

/-! ## `assertLimbsCanonical` -/

/-- `AssertSpec` for `assertLimbsCanonical w mLimbs`: enforces that `x` is a canonical residue,
i.e. `limbsBounded w x ∧ limbsToNat w x < limbsToNat w mLimbs`. -/
def assertLimbsCanonicalSpec (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    AssertSpec F H (Limbs k) where
  prop x := limbsBounded w x ∧ limbsToNat w x < limbsToNat w mLimbs

theorem assertLimbsCanonical_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) :
    (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).RelocVerified
      (assertLimbsCanonical w mLimbs) := by
  apply cwp_to_assert_relocVerified; intro x
  unfold assertLimbsCanonical assertLimbsCanonicalSpec
  have h1 := assertLimbsRange_spec (F := F) (H := H) (k := k) hw x
  have h2 := assertLimbsLessThanConst_spec (F := F) (H := H) hw hmBd x
  sym => vcgen [h1, h2]; all_goals tactic => clear h1 h2; split_cmode; all_goals grind

end RangeAndEqProofs

section AddAndMulProofs

variable {F H : Type} [FieldModel F]

private theorem div_mod_cast_eq (n base : Nat) :
    ((n % base : Nat) : F) + ((base : Nat) : F) * ((n / base : Nat) : F) = (n : F) := by
  have h := congrArg (Nat.cast (R := F)) (Nat.div_add_mod n base)
  simp only [Nat.cast_add, Nat.cast_mul] at h; linear_combination h

private theorem vector_map_push {α β : Type} {m : Nat} (f : α → β) (v : Vector α m) (x : α) :
    (v.push x).map f = (v.map f).push (f x) := by
  ext i hi; by_cases h : i < m
  · simp [Vector.getElem_push_lt h]
  · have : i = m := by omega
    subst this; simp [Vector.getElem_push_eq]

private theorem carry_zero_of_sum_lt {w n : Nat} {sum : Limbs n F} {carry : F} {rhs : Nat}
    (h : limbsToNat w sum + FieldModel.toNat carry * (2 ^ w) ^ n = rhs)
    (hlt : rhs < (2 ^ w) ^ n) : carry = 0 := by
  apply FieldModel.toNat_eq_zero.mp; by_contra hne
  have : 1 * (2 ^ w) ^ n ≤ FieldModel.toNat carry * (2 ^ w) ^ n :=
    Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hne)
  omega

/-- Base-`2^w` limb representation uniqueness: any `w`-bit bounded `Limbs n F` is recovered by
`natToLimbs n w (limbsToNat w x)`. -/
theorem limbs_eq_natToLimbs {w n : Nat} {x : Limbs n F} (hx : limbsBounded w x) :
    x = natToLimbs n w (limbsToNat w x) := by
  cases x with
  | mk v =>
    simp only [natToLimbs]; congr 1; ext i hi; simp only [Vector.getElem_ofFn]
    have hsplit : ∀ (m : Nat) (hm : m ≤ n), i < m →
        (limbsToNatAux w v m hm / (2 ^ w) ^ i) % 2 ^ w = FieldModel.toNat v[i] := by
      intro m; induction m with
      | zero => intro _ h; omega
      | succ m ih =>
        intro hm hlt; simp only [limbsToNatAux, FieldModel.primeField_toNat]
        by_cases him : i < m
        · obtain ⟨q', hq'⟩ := Nat.pow_dvd_pow (2 ^ w) him
          have hmul : FieldModel.toNat v[m] * (2 ^ w) ^ m = (FieldModel.toNat v[m] * q' * 2 ^ w) * (2 ^ w) ^ i := by
            rw [hq', Nat.pow_succ]; ring
          rw [hmul, Nat.add_mul_div_right _ _ (Nat.pow_pos (Nat.two_pow_pos w)), Nat.add_mul_mod_self_right]
          exact ih (Nat.le_of_succ_le hm) him
        · have hieq : i = m := by omega
          subst i
          have hlow := limbsToNatAux_lt w v m (Nat.le_of_succ_le hm) fun j hj => by simpa [limbsBounded, FieldModel.primeField_toNat] using hx j (by omega)
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (Nat.two_pow_pos w)), Nat.div_eq_of_lt hlow, Nat.zero_add]
          exact Nat.mod_eq_of_lt (by simpa [limbsBounded, FieldModel.primeField_toNat] using hx m hi)
    unfold limbsToNat; rw [hsplit n (Nat.le_refl n) hi, FieldModel.cast_toNat]

private theorem euclid_honest_check {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {val : Nat} (hval : val < (2 ^ w) ^ (2 * k)) (hqLt : val / limbsToNat w mLimbs < (2 ^ w) ^ k)
    {qmProd rhsSum : Limbs (2 * k) F} {rhsCarry : F}
    (hqm : limbsToNat w qmProd = limbsToNat w (natToLimbs (F := F) k w (val / limbsToNat w mLimbs)) * limbsToNat w mLimbs)
    (hsum : limbsToNat w rhsSum + FieldModel.toNat rhsCarry * (2 ^ w) ^ (2 * k) =
      limbsToNat w qmProd + limbsToNat w (limbsZeroExtend (natToLimbs (F := F) k w (val % limbsToNat w mLimbs)))) :
    rhsCarry = 0 ∧ limbsToNat w rhsSum = val := by
  rw [limbsToNat_zeroExtend, hqm, limbsToNat_natToLimbs hw hqLt,
    limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd)),
    Nat.mul_comm _ (limbsToNat w mLimbs), Nat.div_add_mod] at hsum
  have hc0 : rhsCarry = 0 := carry_zero_of_sum_lt hsum hval
  exact ⟨hc0, by simpa [hc0] using hsum⟩

private theorem limbs_eq_of_toNat_eq {w n : Nat} {a b : Limbs n F}
    (ha : limbsBounded w a) (hb : limbsBounded w b) (heq : limbsToNat w a = limbsToNat w b) : a = b :=
  (limbs_eq_natToLimbs ha).trans ((congrArg (natToLimbs n w) heq).trans (limbs_eq_natToLimbs hb).symm)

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

private theorem limbsAddAux_triple {w k : Nat} (hw : 2 ^ (w + 1) ≤ FieldModel.modulus F)
    (a b : Limbs k (Lin F)) :
    ∀ (m : Nat) (hm : m ≤ k)
      (post : Vector (Lin F) m × Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (limbsAddAux (H := H) w a b m hm)
        (fun mode n =>
          (match mode with
            | .sound env | .complete _ env =>
                limbsBounded w (evalShape (In := Limbs k) env a) ∧
                limbsBounded w (evalShape (In := Limbs k) env b)
            | .causal noPub =>
                AllWires.all (Lin.wfBelow noPub n) a ∧ AllWires.all (Lin.wfBelow noPub n) b) ∧
          ∀ (out : Vector (Lin F) m × Lin F) (m' : Nat), n ≤ m' →
            (match mode with
              | .sound env | .complete _ env =>
                  (∀ i (hi : i < m), FieldModel.toNat (out.1[i].eval env) < 2 ^ w) ∧
                  IsBool (out.2.eval env) ∧
                  limbsToNatAux w (out.1.map (Lin.eval env)) m (Nat.le_refl m) +
                    FieldModel.toNat (out.2.eval env) * (2 ^ w) ^ m =
                    limbsToNatAux w (a.limbs.map (Lin.eval env)) m hm +
                      limbsToNatAux w (b.limbs.map (Lin.eval env)) m hm
              | .causal noPub =>
                  (∀ i (hi : i < m), out.1[i].wfBelow noPub m') ∧ out.2.wfBelow noPub m') →
            post out mode m')
        post eposts
  | 0, _, post, eposts => by
      unfold limbsAddAux
      sym => vcgen; · tactic => split_cmode; all_goals (rename_i hpre; exact hpre.2 (#v[], 0) _ (Nat.le_refl _) (by simp [limbsToNatAux, IsBool]))
  | m + 1, hm, post, eposts => by
      have hw_le : 2 ^ w ≤ FieldModel.modulus F := Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ w)) hw
      have hih := limbsAddAux_triple hw a b m (Nat.le_of_succ_le hm)
      have hrb := assertRangeBits_spec (F := F) (H := H) hw_le
      unfold limbsAddAux
      sym =>
        vcgen [hih, hrb]
        · tactic => clear hih hrb; split_cmode; all_goals (rename_i hpre; exact hpre.1)
        · tactic =>
            clear hih hrb; split_cmode
            case causal.false | causal.true =>
              rename_i hpre hprev
              exact GenWf.of_lin₃_map (fun _ x y z => (((PrimeField.toNat x + PrimeField.toNat y + PrimeField.toNat z) % 2 ^ w : Nat) : F))
                ((hpre.1.1 m hm).mono (by omega)) ((hpre.1.2 m hm).mono (by omega)) hprev.2
        · tactic =>
            clear hih hrb; split_cmode
            case causal.false | causal.true =>
              rename_i hpre hprev _
              exact GenWf.of_lin₃_map (fun _ x y z => (((PrimeField.toNat x + PrimeField.toNat y + PrimeField.toNat z) / 2 ^ w : Nat) : F))
                ((hpre.1.1 m hm).mono (by omega)) ((hpre.1.2 m hm).mono (by omega)) (hprev.2.mono (by omega))
        · tactic =>
            clear hih hrb; split_cmode
            case complete =>
              let prev := ‹Vector (Lin F) m × Lin F›; let env := ‹Env F›
              rename_i _ _ hs hcOut; simp only [Lin.eval_add, Lin.eval_scale, hs, hcOut]
              have h := div_mod_cast_eq (F := F) (PrimeField.toNat (a.limbs[m].eval env) +
                PrimeField.toNat (b.limbs[m].eval env) + PrimeField.toNat (prev.2.eval env)) (2 ^ w)
              simp only [Nat.cast_add, FieldModel.primeField_toNat, FieldModel.cast_toNat] at h; exact h.symm
            case causal.true => rename_i hpre hprev hs hcOut; exact ⟨⟨⟨(hpre.1.1 m hm).1, (hpre.1.2 m hm).1⟩, hprev.2.1⟩, hs.1, hcOut.1⟩
        · tactic =>
            clear hih hrb; split_cmode
            case complete =>
              let prev := ‹Vector (Lin F) m × Lin F›; let env := ‹Env F›
              rename_i _ _ hs _ _; rw [hs]
              have hlt := Nat.mod_lt (PrimeField.toNat (a.limbs[m].eval env) + PrimeField.toNat (b.limbs[m].eval env) + PrimeField.toNat (prev.2.eval env)) (Nat.two_pow_pos w)
              rwa [FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlt hw_le)]
            case causal.false | causal.true => solve_wfBelow
        · tactic =>
            clear hih hrb; split_cmode
            case complete =>
              let prev := ‹Vector (Lin F) m × Lin F›
              rename_i env hpre hprev _ hcOut _ _
              have haLt : FieldModel.toNat (a.limbs[m].eval env) < 2 ^ w := by simpa [limbsBounded, evalShape_limbs, FieldModel.primeField_toNat] using hpre.1.1 m hm
              have hbLt : FieldModel.toNat (b.limbs[m].eval env) < 2 ^ w := by simpa [limbsBounded, evalShape_limbs, FieldModel.primeField_toNat] using hpre.1.2 m hm
              have hcLe : FieldModel.toNat (prev.2.eval env) ≤ 1 := by rcases hprev.2.1 with h | h <;> rw [show prev.2.eval env = _ from h] <;> simp
              have hdivLt : (FieldModel.toNat (a.limbs[m].eval env) + FieldModel.toNat (b.limbs[m].eval env) + FieldModel.toNat (prev.2.eval env)) / 2 ^ w < 2 := by
                rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)]; omega
              rw [hcOut]; simp only [FieldModel.primeField_toNat]
              generalize (FieldModel.toNat (a.limbs[m].eval env) + FieldModel.toNat (b.limbs[m].eval env) + FieldModel.toNat (prev.2.eval env)) / 2 ^ w = d at hdivLt ⊢
              rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> simp
            case causal.true => rename_i hcOut _ _; exact hcOut.1
        · tactic =>
            clear hih hrb; split_cmode
            case sound | complete =>
              let prev := ‹Vector (Lin F) m × Lin F›
              rename_i env hpre hprev _ _ hEq hsLt hcBool
              refine hpre.2 _ _ (by omega) ?_
              have haLt : FieldModel.toNat (a.limbs[m].eval env) < 2 ^ w := by simpa [limbsBounded, evalShape_limbs, FieldModel.primeField_toNat] using hpre.1.1 m hm
              have hbLt : FieldModel.toNat (b.limbs[m].eval env) < 2 ^ w := by simpa [limbsBounded, evalShape_limbs, FieldModel.primeField_toNat] using hpre.1.2 m hm
              have hcInLe : FieldModel.toNat (prev.2.eval env) ≤ 1 := by rcases hprev.2.1 with h | h <;> rw [show prev.2.eval env = _ from h] <;> simp
              have hcOutLe : FieldModel.toNat (cOut.eval env) ≤ 1 := by rcases hcBool with h | h <;> rw [h] <;> simp
              have hNatEq : FieldModel.toNat (a.limbs[m].eval env) + FieldModel.toNat (b.limbs[m].eval env) +
                  FieldModel.toNat (prev.2.eval env) =
                  FieldModel.toNat (s.eval env) + 2 ^ w * FieldModel.toNat (cOut.eval env) := by
                have hcMul : 2 ^ w * FieldModel.toNat (cOut.eval env) ≤ 2 ^ w := by simpa using Nat.mul_le_mul_left (2 ^ w) hcOutLe
                apply FieldModel.natCast_injective_of_lt (F := F) (by rw [Nat.pow_succ] at hw; omega) (by rw [Nat.pow_succ] at hw; omega)
                simp only [Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat]
                simpa only [Lin.eval_add, Lin.eval_scale, ai, bi, baseF, baseNat] using hEq
              refine ⟨fun i hi => by
                dsimp only; by_cases him : i < m
                · rw [Vector.getElem_push_lt him]; exact hprev.1 i him
                · have hEqI : i = m := by omega
                  subst hEqI; rw [Vector.getElem_push_eq]; exact hsLt,
                hcBool, ?_⟩
              rw [vector_map_push, limbsToNat_push]
              simp only [limbsToNatAux, Vector.getElem_map, FieldModel.primeField_toNat, Nat.pow_succ]
              have hmul := congrArg (· * (2 ^ w) ^ m) hNatEq
              have ihSum := hprev.2.2
              have hassoc : 2 ^ w * FieldModel.toNat (cOut.eval env) * (2 ^ w) ^ m = FieldModel.toNat (cOut.eval env) * ((2 ^ w) ^ m * 2 ^ w) := by ring
              simp only [Nat.add_mul, hassoc, prev] at hmul
              omega
            case causal.false | causal.true =>
              rename_i hpre hprev hs hcOut _ _ _
              refine hpre.2 _ _ (by omega) ⟨fun i hi => by
                dsimp only; by_cases him : i < m
                · rw [Vector.getElem_push_lt him]; exact (hprev.1 i him).mono (by omega)
                · have hEqI : i = m := by omega
                  subst hEqI; rw [Vector.getElem_push_eq]; exact hs.mono (by omega),
                hcOut.mono (by omega)⟩

theorem limbsAdd_relocVerified {w k : Nat} (hw : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsAddSpec (F := F) (H := H) (k := k) w).RelocVerified (limbsAdd w) := by
  apply cwp_to_relocVerified; intro ⟨a, b⟩
  unfold limbsAdd limbsAddSpec; dsimp only
  have haux := limbsAddAux_triple (F := F) (H := H) hw a b k (Nat.le_refl k)
  sym =>
    vcgen [haux]
    · tactic => clear haux; split_cmode; simp [hw]
    · tactic => clear haux; split_cmode; all_goals grind
    · tactic =>
        clear haux; split_cmode
        case sound | complete =>
          rename_i hres
          exact ⟨fun i hi => by simpa [Vector.getElem_map, FieldModel.primeField_toNat] using hres.1 i hi, hres.2.1, hres.2.2⟩
        case causal.false | causal.true => rename_i hres; exact ⟨hres.1, hres.2⟩

/-! ## `limbsMul` -/

private theorem schoolbookColGadgetAux_triple {k : Nat} (a b : Limbs k (Lin F)) (t : Nat) :
    ∀ (m : Nat) (hm : m ≤ k)
      (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (schoolbookColGadgetAux (H := H) a b t m hm)
        (fun mode n =>
          (match mode with
            | .sound _ | .complete _ _ => True
            | .causal noPub => AllWires.all (Lin.wfBelow noPub n) a ∧ AllWires.all (Lin.wfBelow noPub n) b) ∧
          ∀ (r : Lin F) (m' : Nat), n ≤ m' →
            (match mode with
              | .sound env | .complete _ env =>
                  r.eval env = ((schoolbookColNatAux (a.limbs.map (Lin.eval env)) (b.limbs.map (Lin.eval env)) t m hm : Nat) : F)
              | .causal noPub => r.wfBelow noPub m') → post r mode m') post eposts
  | 0, _, post, eposts => by
      unfold schoolbookColGadgetAux
      sym => vcgen; · tactic => split_cmode; all_goals (rename_i hpre; exact hpre.2 0 _ (Nat.le_refl _) (by simp [schoolbookColNatAux]))
  | m + 1, hm, post, eposts => by
      have hih := schoolbookColGadgetAux_triple a b t m (Nat.le_of_succ_le hm)
      unfold schoolbookColGadgetAux
      by_cases hcond : m ≤ t ∧ t - m < k
      · simp only [dite_eq_left hcond]
        sym =>
          vcgen [hih]
          all_goals tactic =>
            clear hih; split_cmode
            all_goals first
              | grind
              | (rename_i hpre hprev hprod; refine hpre.2 _ _ (by omega) ?_;
                 simp_all [schoolbookColNatAux, Lin.eval_add, Nat.cast_add, Nat.cast_mul,
                   Vector.getElem_map, FieldModel.primeField_toNat, FieldModel.cast_toNat])
      · simp only [dite_eq_right hcond]
        sym =>
          vcgen [hih]
          all_goals tactic =>
            clear hih; split_cmode
            all_goals first | grind | (rename_i hpre hprev; exact hpre.2 _ _ (by omega) (by simpa [schoolbookColNatAux, dite_eq_right hcond] using hprev))

/-- Specification of `limbsMul w cw`: under `limbsBounded w` inputs, outputs a `2k`-limb bounded
integer whose `Nat` value equals `limbsToNat w a * limbsToNat w b`. -/
def limbsMulSpec (w : Nat) {k : Nat} :
    Spec F H (Both (Limbs k) (Limbs k)) (Limbs (2 * k)) where
  pre ab := limbsBounded w ab.1 ∧ limbsBounded w ab.2
  post ab out :=
    limbsBounded w out ∧ limbsToNat w out = limbsToNat w ab.1 * limbsToNat w ab.2

private theorem limbsMulCarryAux_triple {w cw k : Nat}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (a b : Limbs k (Lin F)) :
    ∀ (m : Nat) (hm : m ≤ 2 * k)
      (post : Vector (Lin F) m × Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (limbsMulCarryAux (H := H) w cw a b m hm)
        (fun mode n =>
          (match mode with
            | .sound env | .complete _ env =>
                limbsBounded w (evalShape (In := Limbs k) env a) ∧
                limbsBounded w (evalShape (In := Limbs k) env b)
            | .causal noPub =>
                AllWires.all (Lin.wfBelow noPub n) a ∧ AllWires.all (Lin.wfBelow noPub n) b) ∧
          ∀ (out : Vector (Lin F) m × Lin F) (m' : Nat), n ≤ m' →
            (match mode with
              | .sound env | .complete _ env =>
                  (∀ i (hi : i < m), FieldModel.toNat (out.1[i].eval env) < 2 ^ w) ∧
                  FieldModel.toNat (out.2.eval env) < 2 ^ cw ∧
                  limbsToNatAux w (out.1.map (Lin.eval env)) m (Nat.le_refl m) +
                    FieldModel.toNat (out.2.eval env) * (2 ^ w) ^ m =
                    schoolbookWeightedSum w (evalShape (In := Limbs k) env a)
                      (evalShape (In := Limbs k) env b) m
              | .causal noPub =>
                  (∀ i (hi : i < m), out.1[i].wfBelow noPub m') ∧ out.2.wfBelow noPub m') →
            post out mode m')
        post eposts
  | 0, _, post, eposts => by
      unfold limbsMulCarryAux
      sym => vcgen; · tactic => split_cmode; all_goals (rename_i hpre; exact hpre.2 (#v[], 0) _ (Nat.le_refl _) (by simp [limbsToNatAux, schoolbookWeightedSum]))
  | m + 1, hm, post, eposts => by
      have hw_le : 2 ^ w ≤ FieldModel.modulus F := Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right w cw)) hmod
      have hcw_le : 2 ^ cw ≤ FieldModel.modulus F := Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left cw w)) hmod
      have hih := limbsMulCarryAux_triple hw1 hcw hmod a b m (Nat.le_of_succ_le hm)
      have hcol := schoolbookColGadgetAux_triple (F := F) (H := H) a b m k (Nat.le_refl k)
      have hrbW := assertRangeBits_spec (F := F) (H := H) hw_le
      have hrbC := assertRangeBits_spec (F := F) (H := H) hcw_le
      unfold limbsMulCarryAux schoolbookColGadget
      sym =>
        vcgen [hih, hcol, hrbW, hrbC]
        · tactic => clear hih hcol hrbW hrbC; split_cmode; all_goals (rename_i hpre; exact hpre.1)
        · tactic => clear hih hcol hrbW hrbC; split_cmode; all_goals grind
        · tactic =>
            clear hih hcol hrbW hrbC; split_cmode
            case causal.false | causal.true =>
              rename_i _ hprev hcolW
              exact GenWf.of_lin₂_map (fun _ x y => (((PrimeField.toNat x + PrimeField.toNat y) % 2 ^ w : Nat) : F))
                hcolW (hprev.2.mono (by omega))
        · tactic =>
            clear hih hcol hrbW hrbC; split_cmode
            case causal.false | causal.true =>
              rename_i _ hprev hcolW _
              exact GenWf.of_lin₂_map (fun _ x y => (((PrimeField.toNat x + PrimeField.toNat y) / 2 ^ w : Nat) : F))
                (hcolW.mono (by omega)) (hprev.2.mono (by omega))
        · tactic =>
            clear hih hcol hrbW hrbC; split_cmode
            case complete =>
              let prev := ‹Vector (Lin F) m × Lin F›; let env := ‹Env F›
              rename_i _ _ _ hp hcOut; simp only [Lin.eval_add, Lin.eval_scale, hp, hcOut]
              have h := div_mod_cast_eq (F := F) (PrimeField.toNat (col.eval env) + PrimeField.toNat (prev.2.eval env)) (2 ^ w)
              simp only [Nat.cast_add, FieldModel.primeField_toNat, FieldModel.cast_toNat] at h; exact h.symm
            case causal.true => rename_i hprev hcolW hpW hcOutW; exact ⟨⟨hcolW.1, hprev.2.1⟩, hpW.1, hcOutW.1⟩
        · tactic =>
            clear hih hcol hrbW hrbC; split_cmode
            case complete =>
              let prev := ‹Vector (Lin F) m × Lin F›; let env := ‹Env F›
              rename_i _ _ _ hp _ _; rw [hp]
              have hlt := Nat.mod_lt (PrimeField.toNat (col.eval env) + PrimeField.toNat (prev.2.eval env)) (Nat.two_pow_pos w)
              rwa [FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlt hw_le)]
            case causal.false | causal.true => solve_wfBelow
        · tactic =>
            clear hih hcol hrbW hrbC; split_cmode
            case complete =>
              let prev := ‹Vector (Lin F) m × Lin F›
              rename_i env hpre hprev hcolEq _ hcOut _ _
              have htot := schoolbook_col_carry_lt hw1 hcw (schoolbookColNat_le hpre.1.1 hpre.1.2 m) hprev.2.1
              have hColToNat : FieldModel.toNat (col.eval env) = schoolbookColNat (evalShape (In := Limbs k) env a) (evalShape (In := Limbs k) env b) m := by
                simp only [evalShape_limbs, schoolbookColNat] at htot ⊢
                rw [hcolEq, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) htot) hmod)]
              have hcDivLt : (FieldModel.toNat (col.eval env) + FieldModel.toNat (prev.2.eval env)) / 2 ^ w < 2 ^ cw := by
                rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), hColToNat]; rw [Nat.pow_add, Nat.mul_comm] at htot; exact htot
              rw [hcOut]; simp only [FieldModel.primeField_toNat]
              rwa [FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hcDivLt hcw_le)]
            case causal.false | causal.true => solve_wfBelow
        · tactic =>
            clear hih hcol hrbW hrbC; split_cmode
            case sound | complete =>
              let prev := ‹Vector (Lin F) m × Lin F›
              rename_i env hpre hprev hcolEq _ _ hEq hpLt hcOutLt
              refine hpre.2 _ _ (by omega) ?_
              have hLhsLt := Nat.lt_of_lt_of_le (schoolbook_col_carry_lt hw1 hcw (schoolbookColNat_le hpre.1.1 hpre.1.2 m) hprev.2.1) hmod
              have hRhsLt : FieldModel.toNat (pLimb.eval env) + 2 ^ w * FieldModel.toNat (cOut.eval env) < FieldModel.modulus F := by
                have := Nat.mul_le_mul_left (2 ^ w) hcOutLt; rw [Nat.pow_add] at hmod; nlinarith
              have hNatEq : schoolbookColNat (evalShape (In := Limbs k) env a) (evalShape (In := Limbs k) env b) m +
                  FieldModel.toNat (prev.2.eval env) = FieldModel.toNat (pLimb.eval env) + 2 ^ w * FieldModel.toNat (cOut.eval env) := by
                apply FieldModel.natCast_injective_of_lt (F := F) hLhsLt hRhsLt
                simp only [Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat, schoolbookColNat]
                simpa only [Lin.eval_add, Lin.eval_scale, baseF, baseNat, hcolEq] using hEq
              refine ⟨fun i hi => by
                dsimp only; by_cases him : i < m
                · rw [Vector.getElem_push_lt him]; exact hprev.1 i him
                · have hEqI : i = m := by omega
                  subst hEqI; rw [Vector.getElem_push_eq]; exact hpLt,
                hcOutLt, ?_⟩
              rw [vector_map_push, limbsToNat_push]; simp only [schoolbookWeightedSum, Nat.pow_succ, evalShape_limbs] at hNatEq ⊢
              have hmul := congrArg (· * (2 ^ w) ^ m) hNatEq; have ihSum := hprev.2.2
              have hassoc : 2 ^ w * FieldModel.toNat (cOut.eval env) * (2 ^ w) ^ m = FieldModel.toNat (cOut.eval env) * ((2 ^ w) ^ m * 2 ^ w) := by ring
              simp only [Nat.add_mul, hassoc, prev] at hmul
              omega
            case causal.false | causal.true =>
              rename_i hpre hprev _ hpW hcOutW _ _ _
              refine hpre.2 _ _ (by omega) ⟨fun i hi => by
                dsimp only; by_cases him : i < m
                · rw [Vector.getElem_push_lt him]; exact (hprev.1 i him).mono (by omega)
                · have hEqI : i = m := by omega
                  subst hEqI; rw [Vector.getElem_push_eq]; exact hpW.mono (by omega),
                hcOutW.mono (by omega)⟩

theorem limbsMul_relocVerified {w cw k : Nat}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F) :
    (limbsMulSpec (F := F) (H := H) (k := k) w).RelocVerified (limbsMul w cw) := by
  apply cwp_to_relocVerified; intro ⟨a, b⟩
  unfold limbsMul limbsMulSpec; dsimp only
  have haux := limbsMulCarryAux_triple (F := F) (H := H) hw1 hcw hmod a b (2 * k) (Nat.le_refl _)
  sym =>
    vcgen [haux]
    · tactic => clear haux; split_cmode; simp [hw1, hcw, hmod]
    · tactic => clear haux; split_cmode; all_goals grind
    · tactic =>
        clear haux; split_cmode
        case complete =>
          rename_i env hpre _ hres
          have hsum := hres.2.2; rw [schoolbookWeightedSum_eq_mul] at hsum
          have hlt : limbsToNat w (evalShape (In := Limbs k) env a) * limbsToNat w (evalShape (In := Limbs k) env b) < (2 ^ w) ^ (2 * k) := by
            rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt (limbsToNat_lt hpre.1.1) (limbsToNat_lt hpre.1.2)
          simpa [Lin.eval_zero, evalShape_limbs] using carry_zero_of_sum_lt (sum := ⟨_⟩) hsum hlt
        case causal.true => rename_i hres; exact ⟨hres.2.1, by simp⟩
    · tactic =>
        clear haux; split_cmode
        case sound | complete =>
          rename_i _ hres hFinal0
          have hsum := hres.2.2; simp only [Lin.eval_zero] at hFinal0
          rw [hFinal0, FieldModel.toNat_zero, zero_mul, Nat.add_zero, schoolbookWeightedSum_eq_mul] at hsum
          exact ⟨fun i hi => by simpa [Vector.getElem_map, FieldModel.primeField_toNat] using hres.1 i hi, hsum⟩
        case causal.false | causal.true => grind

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
  advice _ ab := (limbsToNat w ab.1 * limbsToNat w ab.2) / limbsToNat w mLimbs < (2 ^ w) ^ k
  post ab out :=
    limbsBounded w out.quot ∧ limbsBounded w out.rem ∧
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
  advice _ ab := (limbsToNat w ab.1 * limbsToNat w ab.2) / limbsToNat w mLimbs < (2 ^ w) ^ k
  post ab out :=
    limbsBounded w out.quot ∧ limbsBounded w out.rem ∧
    limbsToNat w out.rem = (limbsToNat w ab.1 * limbsToNat w ab.2) % limbsToNat w mLimbs ∧
    limbsToNat w out.quot = (limbsToNat w ab.1 * limbsToNat w ab.2) / limbsToNat w mLimbs

private theorem evalShape_limbsZeroExtend {k : Nat} (env : Env F) (x : Limbs k (Lin F)) :
    evalShape (In := Limbs (2 * k)) env (limbsZeroExtend x) =
      limbsZeroExtend (evalShape (In := Limbs k) env x) := by
  simp only [evalShape_limbs, limbsZeroExtend]; congr 1; ext i hi
  simp only [Vector.getElem_map, Vector.getElem_ofFn]; split_ifs <;> simp

private theorem evalShape_limbsZeroExtend_vec {k : Nat} (env : Env F) (v : Vector (Lin F) k) :
    ({ limbs := (limbsZeroExtend (⟨v⟩ : Limbs k (Lin F))).limbs.map (Lin.eval env) } : Limbs (2 * k) F) =
      limbsZeroExtend ({ limbs := v.map (Lin.eval env) } : Limbs k F) := by
  simpa only [evalShape_limbs] using evalShape_limbsZeroExtend env ⟨v⟩

private theorem limbsMulMod_honest {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {a b : Limbs k F} (ha : limbsBounded w a) (hb : limbsBounded w b)
    (hqLt : (limbsToNat w a * limbsToNat w b) / limbsToNat w mLimbs < (2 ^ w) ^ k)
    {qmProd rhsSum : Limbs (2 * k) F} {rhsCarry : F}
    (hqm : limbsToNat w qmProd = limbsToNat w (natToLimbs (F := F) k w ((limbsToNat w a * limbsToNat w b) / limbsToNat w mLimbs)) * limbsToNat w mLimbs)
    (hsum : limbsToNat w rhsSum + FieldModel.toNat rhsCarry * (2 ^ w) ^ (2 * k) =
      limbsToNat w qmProd + limbsToNat w (limbsZeroExtend (natToLimbs (F := F) k w ((limbsToNat w a * limbsToNat w b) % limbsToNat w mLimbs)))) :
    rhsCarry = 0 ∧ limbsToNat w rhsSum = limbsToNat w a * limbsToNat w b :=
  euclid_honest_check hw hmBd hmPos
    (by rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt (limbsToNat_lt ha) (limbsToNat_lt hb))
    hqLt hqm hsum

theorem limbsMulModLazyWith_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) → Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : (limbsMulSpec (F := F) (H := H) w).RelocVerified mul')
    (hadd : (limbsAddSpec (F := F) (H := H) w).RelocVerified add') :
    (limbsMulModLazySpec (F := F) (H := H) w mLimbs).RelocVerified
      (limbsMulModLazyWith w mLimbs mul' add') := by
  apply cwp_to_relocVerified; intro ⟨a, b⟩
  unfold limbsMulModLazyWith limbsMulModLazySpec; dsimp only
  have hmAll := limbsBoundedBool_eq_true.mpr hmBd
  have hmNe0 : limbsToNat w mLimbs ≠ 0 := Nat.ne_of_gt hmPos
  have hmulS := hmul.spec; have haddS := hadd.spec
  have hrb := assertLimbsRange_spec (F := F) (H := H) (k := k) hw
  sym =>
    vcgen [hmulS, haddS, hrb]
    · tactic => clear hmulS haddS hrb; split_cmode; simp [hmAll, hmNe0]
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _
          exact genWf_of_limbs₂_map (fun _ av bv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else (limbsToNat w av * limbsToNat w bv) / limbsToNat w mLimbs)).limbs)
            (limbs_wfBelow_mono hpre.1 (by omega)) (limbs_wfBelow_mono hpre.2 (by omega))
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _ _
          exact genWf_of_limbs₂_map (fun _ av bv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else (limbsToNat w av * limbsToNat w bv) % limbsToNat w mLimbs)).limbs)
            (limbs_wfBelow_mono hpre.1 (by omega)) (limbs_wfBelow_mono hpre.2 (by omega))
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case complete => rename_i hq _; simp [hq.2, limbsBounded_natToLimbs hw]
        case causal.false | causal.true => grind
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case complete => rename_i hr _; simp [hr.2, limbsBounded_natToLimbs hw]
        case causal.false | causal.true => grind
    · tactic => clear hmulS haddS hrb; split_cmode; all_goals grind [limbsMulSpec]
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case sound => rename_i hqBd _ _; exact ⟨hqBd, by simpa only [← evalShape_limbs, evalShape_limbsConst] using hmBd⟩
        case complete => rename_i hqBd _ _; exact ⟨⟨hqBd, by simpa only [← evalShape_limbs, evalShape_limbsConst] using hmBd⟩, trivial⟩
        case causal.false | causal.true => rename_i hqW _ _ _ _; exact ⟨limbs_wfBelow_mono hqW (by omega), limbsConst_wfBelow mLimbs⟩
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case sound => rename_i hrBd _ hQm; exact ⟨hQm.1, by rw [evalShape_limbsZeroExtend_vec]; exact limbsBounded_zeroExtend hrBd⟩
        case complete => rename_i hrBd _ hQm; exact ⟨⟨hQm.1, by rw [evalShape_limbsZeroExtend_vec]; exact limbsBounded_zeroExtend hrBd⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hrW _ _ _ hQmW
          exact ⟨hQmW, limbsZeroExtend_wfBelow (limbs_wfBelow_mono hrW (by omega))⟩
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case complete =>
          rename_i env hpre _ hq hr _ _ _ hQm hAdd
          simp only [limbsMulSpec, limbsAddSpec, evalShape_limbsZeroExtend_vec, hq.2, hr.2, hmNe0, ↓reduceIte] at hQm hAdd
          have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by simpa [evalShape_limbs] using evalShape_limbsConst env mLimbs
          rw [hmc] at hQm
          simpa [Lin.eval_zero] using (limbsMulMod_honest hw hmBd hmPos hpre.1.1 hpre.1.2 hpre.2 hQm.2 hAdd.2.2).1
        case causal.true => rename_i hAdd; exact ⟨hAdd.2.1, by simp⟩
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case complete =>
          rename_i env hpre _ hq hr _ _ hAb hQm hAdd _
          simp only [limbsMulSpec, limbsAddSpec, evalShape_limbsZeroExtend_vec, hq.2, hr.2, hmNe0, ↓reduceIte] at hAb hQm hAdd
          have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by simpa [evalShape_limbs] using evalShape_limbsConst env mLimbs
          rw [hmc] at hQm
          have hEq := limbs_eq_of_toNat_eq hAb.1 hAdd.1 (hAb.2.trans (limbsMulMod_honest hw hmBd hmPos hpre.1.1 hpre.1.2 hpre.2 hQm.2 hAdd.2.2).2.symm)
          simpa [evalShape_limbs] using congrArg Limbs.limbs hEq
        case causal.false | causal.true => grind
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case sound | complete =>
          let env := ‹Env F›
          rename_i hqBd hrBd hAb hQm hAdd hCarry0 hEq
          simp only [limbsMulSpec, limbsAddSpec, Lin.eval_zero, evalShape_limbsZeroExtend_vec] at hAb hQm hAdd hCarry0
          have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by simpa [evalShape_limbs] using evalShape_limbsConst env mLimbs
          rw [hmc] at hQm
          have hSum := hAdd.2.2
          rw [hCarry0, FieldModel.toNat_zero, zero_mul, Nat.add_zero, limbsToNat_zeroExtend] at hSum
          exact ⟨hqBd, hrBd, by rw [← hAb.2, hEq, hSum, hQm.2]⟩
        case causal.false | causal.true => grind

theorem limbsMulModLazy_relocVerified {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsMulModLazySpec (F := F) (H := H) w mLimbs).RelocVerified
      (limbsMulModLazy (F := F) (H := H) (k := k) w cw mLimbs) :=
  limbsMulModLazyWith_relocVerified (Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ w)) hAddMod)
    hmBd hmPos (limbsMul_relocVerified hw1 hcw hmod) (limbsAdd_relocVerified hAddMod)

theorem limbsMulModWith_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) → Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : (limbsMulSpec (F := F) (H := H) w).RelocVerified mul')
    (hadd : (limbsAddSpec (F := F) (H := H) w).RelocVerified add') :
    (limbsMulModSpec (F := F) (H := H) w mLimbs).RelocVerified
      (limbsMulModWith w mLimbs mul' add') := by
  apply cwp_to_relocVerified; intro ⟨a, b⟩
  unfold limbsMulModWith limbsMulModSpec; dsimp only
  have hmAll := limbsBoundedBool_eq_true.mpr hmBd
  have hmNe0 : limbsToNat w mLimbs ≠ 0 := Nat.ne_of_gt hmPos
  have hmulS := hmul.spec; have haddS := hadd.spec
  have hrb := assertLimbsRange_spec (F := F) (H := H) (k := k) hw
  have hlt := assertLimbsLessThanConst_spec (F := F) (H := H) hw hmBd
  sym =>
    vcgen [hmulS, haddS, hrb, hlt]
    · tactic => clear hmulS haddS hrb hlt; split_cmode; simp [hmAll, hmNe0, hw]
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _
          exact genWf_of_limbs₂_map (fun _ av bv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else (limbsToNat w av * limbsToNat w bv) / limbsToNat w mLimbs)).limbs)
            (limbs_wfBelow_mono hpre.1 (by omega)) (limbs_wfBelow_mono hpre.2 (by omega))
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _ _
          exact genWf_of_limbs₂_map (fun _ av bv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else (limbsToNat w av * limbsToNat w bv) % limbsToNat w mLimbs)).limbs)
            (limbs_wfBelow_mono hpre.1 (by omega)) (limbs_wfBelow_mono hpre.2 (by omega))
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case complete => rename_i hq _; simp [hq.2, limbsBounded_natToLimbs hw]
        case causal.false | causal.true => grind
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case complete => rename_i hr _; simp [hr.2, limbsBounded_natToLimbs hw]
        case causal.false | causal.true => grind
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case sound => rename_i hrBd; exact hrBd
        case complete =>
          rename_i hr _ hrBd; refine ⟨hrBd, ?_⟩
          simp only [hr.2, hmNe0, ↓reduceIte]
          rw [limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))]
          exact Nat.mod_lt _ hmPos
        case causal.false | causal.true => grind
    · tactic => clear hmulS haddS hrb hlt; split_cmode; all_goals grind [limbsMulSpec]
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case sound => rename_i hqBd _ _ _; exact ⟨hqBd, by simpa only [← evalShape_limbs, evalShape_limbsConst] using hmBd⟩
        case complete => rename_i hqBd _ _ _; exact ⟨⟨hqBd, by simpa only [← evalShape_limbs, evalShape_limbsConst] using hmBd⟩, trivial⟩
        case causal.false | causal.true => rename_i hqW _ _ _ _ _; exact ⟨limbs_wfBelow_mono hqW (by omega), limbsConst_wfBelow mLimbs⟩
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case sound => rename_i hrBd _ _ hQm; exact ⟨hQm.1, by rw [evalShape_limbsZeroExtend_vec]; exact limbsBounded_zeroExtend hrBd⟩
        case complete => rename_i hrBd _ _ hQm; exact ⟨⟨hQm.1, by rw [evalShape_limbsZeroExtend_vec]; exact limbsBounded_zeroExtend hrBd⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hrW _ _ _ _ hQmW
          exact ⟨hQmW, limbsZeroExtend_wfBelow (limbs_wfBelow_mono hrW (by omega))⟩
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case complete =>
          rename_i env hpre _ hq hr _ _ _ _ hQm hAdd
          simp only [limbsMulSpec, limbsAddSpec, evalShape_limbsZeroExtend_vec, hq.2, hr.2, hmNe0, ↓reduceIte] at hQm hAdd
          have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by simpa [evalShape_limbs] using evalShape_limbsConst env mLimbs
          rw [hmc] at hQm
          simpa [Lin.eval_zero] using (limbsMulMod_honest hw hmBd hmPos hpre.1.1 hpre.1.2 hpre.2 hQm.2 hAdd.2.2).1
        case causal.true => rename_i hAdd; exact ⟨hAdd.2.1, by simp⟩
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case complete =>
          rename_i env hpre _ hq hr _ _ _ hAb hQm hAdd _
          simp only [limbsMulSpec, limbsAddSpec, evalShape_limbsZeroExtend_vec, hq.2, hr.2, hmNe0, ↓reduceIte] at hAb hQm hAdd
          have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by simpa [evalShape_limbs] using evalShape_limbsConst env mLimbs
          rw [hmc] at hQm
          have hEq := limbs_eq_of_toNat_eq hAb.1 hAdd.1 (hAb.2.trans (limbsMulMod_honest hw hmBd hmPos hpre.1.1 hpre.1.2 hpre.2 hQm.2 hAdd.2.2).2.symm)
          simpa [evalShape_limbs] using congrArg Limbs.limbs hEq
        case causal.false | causal.true => grind
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case sound | complete =>
          let env := ‹Env F›
          rename_i hqBd hrBd hrLt hAb hQm hAdd hCarry0 hEq
          simp only [limbsMulSpec, limbsAddSpec, Lin.eval_zero, evalShape_limbsZeroExtend_vec] at hAb hQm hAdd hCarry0
          have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by simpa [evalShape_limbs] using evalShape_limbsConst env mLimbs
          rw [hmc] at hQm
          have hSum := hAdd.2.2
          rw [hCarry0, FieldModel.toNat_zero, zero_mul, Nat.add_zero, limbsToNat_zeroExtend] at hSum
          have hEuc : limbsToNat w ({ limbs := Vector.map (Lin.eval env) a.limbs } : Limbs k F) *
                limbsToNat w ({ limbs := Vector.map (Lin.eval env) b.limbs } : Limbs k F) =
              limbsToNat w ({ limbs := Vector.map (Lin.eval env) qVec } : Limbs k F) * limbsToNat w mLimbs +
                limbsToNat w ({ limbs := Vector.map (Lin.eval env) rVec } : Limbs k F) := by
            rw [← hAb.2, hEq, hSum, hQm.2]
          exact ⟨hqBd, hrBd,
            by rw [hEuc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrLt],
            by rw [hEuc, Nat.add_comm (_ * _), Nat.mul_comm (_ : Nat) (limbsToNat w mLimbs), Nat.add_mul_div_left _ _ hmPos, Nat.div_eq_of_lt hrLt, Nat.zero_add]⟩
        case causal.false | causal.true => grind

theorem limbsMulMod_relocVerified {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsMulModSpec (F := F) (H := H) w mLimbs).RelocVerified
      (limbsMulMod (F := F) (H := H) (k := k) w cw mLimbs) :=
  limbsMulModWith_relocVerified (Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ w)) hAddMod)
    hmBd hmPos (limbsMul_relocVerified hw1 hcw hmod) (limbsAdd_relocVerified hAddMod)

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

theorem limbsOfBits_relocVerified (k w : Nat) (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (limbsOfBitsSpec (F := F) (H := H) k w).RelocVerified (limbsOfBits k w) := by
  apply cwp_to_relocVerified; intro bits
  unfold limbsOfBits limbsOfBitsSpec
  sym =>
    vcgen
    · tactic => split_cmode; exact decide_eq_true hw
    · tactic =>
        split_cmode
        case sound | complete =>
          rename_i env hpre _
          have hbool : ∀ i : Fin (k * w), IsBool (bits[i].eval env) := fun i => by first | simpa using hpre i | simpa using hpre.1 i
          have hnat : limbsToNat w (evalShape (In := Limbs k) env (limbsOfBitsLin k w bits)) = bitsToNat (bits.map (Lin.eval env)) :=
            bitsPrefixNat_of_limbsOfBitsLin hw env bits hbool k (Nat.le_refl k)
          have hbd : limbsBounded w (evalShape (In := Limbs k) env (limbsOfBitsLin k w bits)) := fun i hi => by
            simp only [evalShape_limbs, Vector.getElem_map, limbsOfBitsLin, Vector.getElem_ofFn, Lin.eval_compact, FieldModel.primeField_toNat]
            have heval := fromBitsLin_eval env (limbBitsSlice k w bits ⟨i, hi⟩) fun j => by
              simpa [limbBitsSlice] using hbool ⟨i * w + j.val, limbSlice_idx_lt hi j.isLt⟩
            rw [heval, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le (bitsToNat_lt _) hw)]
            exact bitsToNat_lt _
          exact ⟨hbd, hnat, by simpa only [evalShape_limbs] using (limbs_eq_natToLimbs hbd).trans (congrArg (natToLimbs k w) hnat)⟩
        case causal.false | causal.true =>
          rename_i hpre _; intro i hi; simp only [limbsOfBitsLin, Vector.getElem_ofFn]
          exact Lin.wfBelow_compact (fromBitsPrefix_wfBelow
            (limbBitsSlice_wfBelow (fun j hj => (hpre j hj).mono (by omega)) ⟨i, hi⟩) w)

private theorem limbsToFieldAux_eval (w : Nat) {k : Nat} (env : Env F) (xs : Vector (Lin F) k) :
    ∀ (m : Nat) (hm : m ≤ k),
      (limbsToFieldAux w xs m hm).eval env =
        ((limbsToNatAux w (xs.map (Lin.eval env)) m hm : Nat) : F)
  | 0, _ => by simp [limbsToFieldAux, limbsToNatAux]
  | m + 1, hm => by
    simp only [limbsToFieldAux, limbsToNatAux, Lin.eval_add, Lin.eval_scale, Vector.getElem_map,
      FieldModel.primeField_toNat, Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat,
      limbsToFieldAux_eval w env xs m (Nat.le_of_succ_le hm)]
    ring

/-- Evaluating `limbsToField w x` equals the field cast of `limbsToNat w x`. -/
theorem limbsToField_eval (w : Nat) {k : Nat} (env : Env F) (x : Limbs k (Lin F)) :
    (limbsToField w x).eval env =
      ((limbsToNat w (evalShape (In := Limbs k) env x) : Nat) : F) :=
  limbsToFieldAux_eval w env x.limbs k (Nat.le_refl k)

/-- Specification of `limbsToFieldGadget w`: zero-constraint recomposition to
`((limbsToNat w x : Nat) : F)`. -/
def limbsToFieldSpec (w : Nat) {k : Nat} : Spec F H (Limbs k) Single where
  post x out := out = ((limbsToNat w x : Nat) : F)

theorem limbsToFieldGadget_relocVerified (w : Nat) {k : Nat} :
    (limbsToFieldSpec (F := F) (H := H) (k := k) w).RelocVerified (limbsToFieldGadget w) := by
  apply cwp_to_relocVerified; intro x; unfold limbsToFieldGadget limbsToFieldSpec
  sym =>
    vcgen
    · tactic =>
        split_cmode
        case sound | complete => exact limbsToField_eval w _ x
        case causal.false | causal.true => rename_i hpre; exact limbsToField_wfBelow w hpre

theorem bitsPrefixNat_zeroPad {m n : Nat} (hle : m ≤ n) (v : Vector F m) :
    ∀ (j : Nat), j ≤ n →
      bitsPrefixNat (Vector.ofFn fun i : Fin n => if h : i.val < m then v[i.val] else 0) j =
        if j ≤ m then bitsPrefixNat v j else bitsPrefixNat v m
  | 0, _ => by simp [bitsPrefixNat]
  | j + 1, hj => by
    have ih := bitsPrefixNat_zeroPad hle v j (Nat.le_of_succ_le hj)
    set pad : Vector F n := Vector.ofFn fun i : Fin n => if h : i.val < m then v[i.val] else 0
    have hget : pad.getD j 0 = if h : j < m then v[j] else 0 := by simp [Vector.getD, show j < n by omega, pad]
    by_cases hjm : j < m
    · have hget_v : v.getD j 0 = v[j] := by simp [Vector.getD, hjm]
      simp only [bitsPrefixNat, ih, Nat.le_of_lt hjm, show j + 1 ≤ m by omega, hjm, ↓reduceIte, ↓reduceDIte, hget, hget_v]
    · have hpad0 : pad.getD j 0 = 0 := by simp [hget, hjm]
      by_cases hjeq : j = m
      · subst j; simp [bitsPrefixNat, ih, hpad0]
      · simp [bitsPrefixNat, ih, hpad0, show ¬ (j ≤ m) by omega, show ¬ (j + 1 ≤ m) by omega]

theorem bitsToNat_zeroPad {m n : Nat} (hle : m ≤ n) (v : Vector F m) :
    bitsToNat (Vector.ofFn fun i : Fin n => if h : i.val < m then v[i.val] else 0) =
      bitsToNat v := by
  unfold bitsToNat; rw [bitsPrefixNat_zeroPad hle v n (Nat.le_refl n)]
  split_ifs with h; · exact congrArg (bitsPrefixNat v) (by omega)
  · rfl

/-- Specification of `fieldToLimbs`: unconditionally converts any field element `x` into `k`
`w`-bit bounded limbs encoding `FieldModel.toNat x` (`natToLimbs k w (FieldModel.toNat x)`). -/
def fieldToLimbsSpec (k w : Nat) : Spec F H Single (Limbs k) where
  post x out :=
    limbsBounded w out ∧ limbsToNat w out = FieldModel.toNat x ∧ out = natToLimbs k w (FieldModel.toNat x)

theorem fieldToLimbs_relocVerified (k w fullBits : Nat) (hle : fullBits ≤ k * w)
    (hFull : FieldModel.modulus F ≤ 2 ^ fullBits) (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (fieldToLimbsSpec (F := F) (H := H) k w).RelocVerified (fieldToLimbs k w fullBits hle) := by
  apply cwp_to_relocVerified; intro x; unfold fieldToLimbs fieldToLimbsSpec
  have htb := (toBitsCanonical_relocVerified (F := F) (H := H) fullBits hFull).spec x
  have hlob := (limbsOfBits_relocVerified (F := F) (H := H) k w hw).spec
  sym =>
    vcgen [htb, hlob]
    · tactic => clear htb hlob; split_cmode; all_goals grind [toBitsStrictModulusSpec]
    · tactic =>
        clear htb hlob; split_cmode
        case sound =>
          rename_i env _ hbits; simp only [toBitsStrictModulusSpec] at hbits
          intro i; simp only [padded, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map]
          split_ifs with hi; simpa using hbits.1 ⟨i.val, hi⟩; exact Or.inl (Lin.eval_zero env)
        case complete =>
          rename_i env _ hbits; simp only [toBitsStrictModulusSpec] at hbits
          refine ⟨fun i => ?_, trivial⟩
          simp only [padded, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map]
          split_ifs with hi; simpa using hbits.1 ⟨i.val, hi⟩; exact Or.inl (Lin.eval_zero env)
        case causal.false | causal.true =>
          rename_i _ hbits; intro i hi; simp only [padded, Vector.getElem_ofFn]; split_ifs with hlt; exact hbits i hlt; simp
    · tactic =>
        clear htb hlob; split_cmode
        case sound | complete =>
          rename_i env _ hbits hof; simp only [toBitsStrictModulusSpec, limbsOfBitsSpec] at hbits hof
          have hpad_map : padded.map (Lin.eval env) = Vector.ofFn fun i : Fin (k * w) =>
              if h : i.val < fullBits then (Vector.map (Lin.eval env) bits)[i.val] else 0 := by
            ext i hi; by_cases hi' : i < fullBits <;> simp [padded, hi']
          have hpad_nat : bitsToNat (padded.map (Lin.eval env)) = FieldModel.toNat (x.eval env) := by
            rw [hpad_map, bitsToNat_zeroPad hle, hbits.2.2.1]
          exact ⟨hof.1, hof.2.1.trans hpad_nat, by rw [hof.2.2, hpad_nat]⟩
        case causal.false | causal.true => exact ‹_›

/-! ## `limbsReduceWith` / `limbsReduce` -/

/-- Functional specification of `limbsReduceWith` / `limbsReduce`: reduces a `w`-bounded `k`-limb
integer `x` modulo `mLimbs`, guaranteeing `limbsBounded w out` and
`limbsToNat w out = limbsToNat w x % limbsToNat w mLimbs`. -/
def limbsReduceSpec (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    Spec F H (Limbs k) (Limbs k) where
  pre x := limbsBounded w x
  post x out := limbsBounded w out ∧ limbsToNat w out = limbsToNat w x % limbsToNat w mLimbs

theorem limbsReduceWith_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) → Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : (limbsMulSpec (F := F) (H := H) w).RelocVerified mul')
    (hadd : (limbsAddSpec (F := F) (H := H) w).RelocVerified add') :
    (limbsReduceSpec (F := F) (H := H) w mLimbs).RelocVerified
      (limbsReduceWith w mLimbs mul' add') := by
  apply cwp_to_relocVerified; intro x; unfold limbsReduceWith limbsReduceSpec
  have hmAll := limbsBoundedBool_eq_true.mpr hmBd
  have hmNe0 : limbsToNat w mLimbs ≠ 0 := Nat.ne_of_gt hmPos
  have hmulS := hmul.spec; have haddS := hadd.spec
  have hrb := assertLimbsRange_spec (F := F) (H := H) (k := k) hw
  have hlt := assertLimbsLessThanConst_spec (F := F) (H := H) hw hmBd
  have hHonest : ∀ (xv : Limbs k F) (qmProd rhsSum : Limbs (2 * k) F) (rhsCarry : F),
      limbsBounded w xv →
      limbsToNat w qmProd = limbsToNat w (natToLimbs k w (limbsToNat w xv / limbsToNat w mLimbs)) * limbsToNat w mLimbs →
      limbsToNat w rhsSum + FieldModel.toNat rhsCarry * (2 ^ w) ^ (2 * k) =
        limbsToNat w qmProd + limbsToNat w (limbsZeroExtend (natToLimbs k w (limbsToNat w xv % limbsToNat w mLimbs))) →
      rhsCarry = 0 ∧ limbsToNat w rhsSum = limbsToNat w xv := fun xv _ _ _ hxv =>
    euclid_honest_check hw hmBd hmPos
      (Nat.lt_of_lt_of_le (limbsToNat_lt hxv) (Nat.pow_le_pow_right (Nat.two_pow_pos w) (by omega)))
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (limbsToNat_lt hxv))
  sym =>
    vcgen [hmulS, haddS, hrb, hlt]
    · tactic => clear hmulS haddS hrb hlt hHonest; split_cmode; simp [hmAll, hmNe0, hw]
    · tactic =>
        clear hmulS haddS hrb hlt hHonest; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _
          exact genWf_of_limbs_map (fun _ xv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else limbsToNat w xv / limbsToNat w mLimbs)).limbs)
            (limbs_wfBelow_mono hpre (by omega))
    · tactic =>
        clear hmulS haddS hrb hlt hHonest; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _ _
          exact genWf_of_limbs_map (fun _ xv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else limbsToNat w xv % limbsToNat w mLimbs)).limbs)
            (limbs_wfBelow_mono hpre (by omega))
    · tactic =>
        clear hmulS haddS hrb hlt hHonest; split_cmode
        case complete => rename_i hq _; simp [q, hq.2, limbsBounded_natToLimbs hw]
        case causal.false | causal.true => grind
    · tactic =>
        clear hmulS haddS hrb hlt hHonest; split_cmode
        case complete => rename_i hr _; simp [r, hr.2, limbsBounded_natToLimbs hw]
        case causal.false | causal.true => grind
    · tactic =>
        clear hmulS haddS hrb hlt hHonest; split_cmode
        case sound => rename_i hrBd; exact hrBd
        case complete =>
          rename_i hr _ hrBd; refine ⟨hrBd, ?_⟩
          simp only [r, hr.2, mNat, hmNe0, ↓reduceIte]
          rw [limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))]
          exact Nat.mod_lt _ hmPos
        case causal.false | causal.true => grind
    · tactic =>
        clear hmulS haddS hrb hlt hHonest; split_cmode
        case sound => rename_i hqBd _ _; exact ⟨hqBd, by simpa only [← evalShape_limbs, evalShape_limbsConst] using hmBd⟩
        case complete => rename_i hqBd _ _; exact ⟨⟨hqBd, by simpa only [← evalShape_limbs, evalShape_limbsConst] using hmBd⟩, trivial⟩
        case causal.false | causal.true => rename_i hqW _ _ _ _; exact ⟨limbs_wfBelow_mono hqW (by omega), limbsConst_wfBelow mLimbs⟩
    · tactic =>
        clear hmulS haddS hrb hlt hHonest; split_cmode
        case sound => rename_i hrBd _ hQm; exact ⟨hQm.1, by rw [evalShape_limbsZeroExtend_vec]; exact limbsBounded_zeroExtend hrBd⟩
        case complete => rename_i hrBd _ hQm; exact ⟨⟨hQm.1, by rw [evalShape_limbsZeroExtend_vec]; exact limbsBounded_zeroExtend hrBd⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hrW _ _ _ hQmW
          exact ⟨hQmW, limbsZeroExtend_wfBelow (limbs_wfBelow_mono hrW (by omega))⟩
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case complete =>
          rename_i env hpre _ hq hr _ _ _ hQm hAdd
          simp only [limbsMulSpec, limbsAddSpec, rExt, q, r, evalShape_limbsZeroExtend_vec, hq.2, hr.2, mNat, hmNe0, ↓reduceIte] at hQm hAdd
          have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by simpa [evalShape_limbs] using evalShape_limbsConst env mLimbs
          rw [hmc] at hQm
          simpa [Lin.eval_zero] using (hHonest _ _ _ _ hpre.1 hQm.2 hAdd.2.2).1
        case causal.true => rename_i hAdd; exact ⟨hAdd.2.1, by simp⟩
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case complete =>
          rename_i env hpre _ hq hr _ _ _ hQm hAdd _
          simp only [limbsMulSpec, limbsAddSpec, rExt, q, r, evalShape_limbsZeroExtend_vec, hq.2, hr.2, mNat, hmNe0, ↓reduceIte] at hQm hAdd
          have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by simpa [evalShape_limbs] using evalShape_limbsConst env mLimbs
          rw [hmc] at hQm
          have hEq := limbs_eq_of_toNat_eq (limbsBounded_zeroExtend hpre.1) hAdd.1
            ((limbsToNat_zeroExtend w _).trans (hHonest _ _ _ _ hpre.1 hQm.2 hAdd.2.2).2.symm)
          rw [← evalShape_limbsZeroExtend_vec] at hEq
          simpa [evalShape_limbs] using congrArg Limbs.limbs hEq
        case causal.false | causal.true =>
          rename_i hAdd _
          exact ⟨limbsZeroExtend_wfBelow (limbs_wfBelow_mono ‹AllWires.all (Lin.wfBelow _ _) x› (by omega)), limbs_wfBelow_mono hAdd.1 (by omega)⟩
    · tactic =>
        clear hmulS haddS hrb hlt hHonest; split_cmode
        case sound | complete =>
          let env := ‹Env F›
          rename_i hrBd hrLt hQm hAdd hCarry0 hEq
          simp only [limbsMulSpec, limbsAddSpec, Lin.eval_zero, rExt, r, evalShape_limbsZeroExtend_vec] at hQm hAdd hCarry0
          have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by simpa [evalShape_limbs] using evalShape_limbsConst env mLimbs
          rw [hmc] at hQm
          have hSum := hAdd.2.2; rw [hCarry0, FieldModel.toNat_zero, zero_mul, Nat.add_zero, limbsToNat_zeroExtend] at hSum
          have hEqNat := congrArg (limbsToNat w) hEq
          rw [evalShape_limbsZeroExtend_vec, limbsToNat_zeroExtend] at hEqNat
          exact ⟨hrBd, by rw [hEqNat, hSum, hQm.2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrLt]⟩
        case causal.false | causal.true => grind

theorem limbsReduce_relocVerified {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsReduceSpec (F := F) (H := H) w mLimbs).RelocVerified
      (limbsReduce (F := F) (H := H) (k := k) w cw mLimbs) :=
  limbsReduceWith_relocVerified (Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ w)) hAddMod)
    hmBd hmPos (limbsMul_relocVerified hw1 hcw hmod) (limbsAdd_relocVerified hAddMod)

/-! ## `limbsAddModWith` / `limbsAddMod` -/

/-- Specification of `limbsAddModWith` / `limbsAddMod`:
- `pre`: inputs `a, b` have `w`-bit bounded limbs.
- `advice` (completeness-only, NOT assumed by `Sound`!): `val(a) + val(b) < 2 * val(m)` (holds
  automatically whenever `val(a) < val(m)` and `val(b) < val(m)`).
- `post`: `out` has `w`-bit bounded limbs and `limbsToNat w out = (limbsToNat w a + limbsToNat w b) % limbsToNat w mLimbs`. -/
def limbsAddModSpec (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    Spec F H (Both (Limbs k) (Limbs k)) (Limbs k) where
  pre ab := limbsBounded w ab.1 ∧ limbsBounded w ab.2
  advice _ ab := limbsToNat w ab.1 + limbsToNat w ab.2 < 2 * limbsToNat w mLimbs
  post ab out :=
    limbsBounded w out ∧ limbsToNat w out = (limbsToNat w ab.1 + limbsToNat w ab.2) % limbsToNat w mLimbs

/-- Convenience lemma: inputs strictly below `mLimbs` satisfy `limbsAddModSpec.advice`. -/
theorem limbsAddModSpec_advice_of_lt {w k : Nat} {mLimbs a b : Limbs k F} (h : H)
    (ha : limbsToNat w a < limbsToNat w mLimbs) (hb : limbsToNat w b < limbsToNat w mLimbs) :
    (limbsAddModSpec (H := H) w mLimbs).advice h (a, b) := by
  simp only [limbsAddModSpec]; omega

private theorem qmLimbs_eval_prop {w k : Nat} (env : Env F) (qBit : Lin F)
    (mLimbs : Limbs k F) (hmBd : limbsBounded w mLimbs) (hqBool : IsBool (qBit.eval env)) :
    let qm : Limbs k (Lin F) := ⟨mLimbs.limbs.map fun l => .scale l qBit⟩
    limbsBounded w (evalShape (In := Limbs k) env qm) ∧
    limbsToNat w (evalShape (In := Limbs k) env qm) =
      FieldModel.toNat (qBit.eval env) * limbsToNat w mLimbs := by
  intro qm; rcases hqBool with h0 | h1
  · have heval0 : evalShape (In := Limbs k) env qm = ⟨Vector.replicate k (0 : F)⟩ := by
      simp only [evalShape_limbs, qm]; congr 1; ext i hi; simp [h0]
    have haux : ∀ (m : Nat) (hm : m ≤ k), limbsToNatAux w (Vector.replicate k (0 : F)) m hm = 0 := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih => intro hm; simp [limbsToNatAux, FieldModel.primeField_toNat, ih (Nat.le_of_succ_le hm)]
    exact ⟨fun i hi => by rw [heval0]; simp [FieldModel.primeField_toNat, Nat.two_pow_pos w],
      by rw [heval0, limbsToNat, haux k (Nat.le_refl k), h0, FieldModel.toNat_zero, zero_mul]⟩
  · have heval1 : evalShape (In := Limbs k) env qm = mLimbs := by
      cases mLimbs; simp only [evalShape_limbs, qm]; congr 1; ext i hi; simp [h1]
    exact ⟨heval1 ▸ hmBd, by rw [heval1, h1, FieldModel.toNat_one, one_mul]⟩

private theorem addMod_honest_eq {w k : Nat} {mLimbs a b lSum rSum : Limbs k F} {lCarry rCarry : F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hadv : limbsToNat w a + limbsToNat w b < 2 * limbsToNat w mLimbs)
    (hlBd : limbsBounded w lSum) (hrBd : limbsBounded w rSum)
    (hlBool : IsBool lCarry) (hrBool : IsBool rCarry)
    (hL : limbsToNat w lSum + FieldModel.toNat lCarry * (2 ^ w) ^ k = limbsToNat w a + limbsToNat w b)
    (hR : limbsToNat w rSum + FieldModel.toNat rCarry * (2 ^ w) ^ k =
      FieldModel.toNat (if limbsToNat w a + limbsToNat w b < limbsToNat w mLimbs then (0 : F) else 1) * limbsToNat w mLimbs +
        limbsToNat w (natToLimbs (F := F) k w ((limbsToNat w a + limbsToNat w b) % limbsToNat w mLimbs))) :
    lSum = rSum ∧ lCarry = rCarry := by
  rw [limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))] at hR
  have hEq : limbsToNat w lSum + FieldModel.toNat lCarry * (2 ^ w) ^ k =
      limbsToNat w rSum + FieldModel.toNat rCarry * (2 ^ w) ^ k := by
    rw [hL, hR]; split_ifs with hlt
    · simp [Nat.mod_eq_of_lt hlt]
    · have hdiv1 : (limbsToNat w a + limbsToNat w b) / limbsToNat w mLimbs = 1 := by
        have h1 := (Nat.le_div_iff_mul_le hmPos).mpr (by omega : 1 * limbsToNat w mLimbs ≤ limbsToNat w a + limbsToNat w b)
        have h2 := (Nat.div_lt_iff_lt_mul hmPos).mpr (by omega : limbsToNat w a + limbsToNat w b < 2 * limbsToNat w mLimbs)
        omega
      have hdm := Nat.div_add_mod (limbsToNat w a + limbsToNat w b) (limbsToNat w mLimbs)
      rw [hdiv1, Nat.mul_one] at hdm; simp [hdm]
  have hLlt := limbsToNat_lt hlBd; have hRlt := limbsToNat_lt hrBd
  have hC : FieldModel.toNat lCarry = FieldModel.toNat rCarry := by
    rcases hlBool with h1 | h1 <;> rcases hrBool with h2 | h2 <;> simp [h1, h2] at hEq ⊢ <;> omega
  exact ⟨limbs_eq_of_toNat_eq hlBd hrBd (by rw [hC] at hEq; omega), FieldModel.toNat_injective hC⟩

theorem limbsAddModWith_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {add' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsAddOut k (Lin F))}
    (hadd : (limbsAddSpec (F := F) (H := H) w).RelocVerified add') :
    (limbsAddModSpec (F := F) (H := H) w mLimbs).RelocVerified
      (limbsAddModWith w mLimbs add') := by
  apply cwp_to_relocVerified; intro ⟨a, b⟩; unfold limbsAddModWith limbsAddModSpec; dsimp only
  have hmAll := limbsBoundedBool_eq_true.mpr hmBd
  have hmNe0 : limbsToNat w mLimbs ≠ 0 := Nat.ne_of_gt hmPos
  have haddS := hadd.spec
  have hrb := assertLimbsRange_spec (F := F) (H := H) (k := k) hw
  have hlt := assertLimbsLessThanConst_spec (F := F) (H := H) hw hmBd
  sym =>
    vcgen [haddS, hrb, hlt]
    · tactic => clear haddS hrb hlt; split_cmode; simp [hmAll, hmNe0, hw]
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _
          exact genWf_of_limbs₂_map (fun _ av bv => if limbsToNat w av + limbsToNat w bv < limbsToNat w mLimbs then (0 : F) else 1)
            (limbs_wfBelow_mono hpre.1 (by omega)) (limbs_wfBelow_mono hpre.2 (by omega))
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _ _
          exact genWf_of_limbs₂_map (fun _ av bv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else (limbsToNat w av + limbsToNat w bv) % limbsToNat w mLimbs)).limbs)
            (limbs_wfBelow_mono hpre.1 (by omega)) (limbs_wfBelow_mono hpre.2 (by omega))
    · tactic => clear haddS hrb hlt; split_cmode; all_goals grind
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case complete => rename_i hr _; simp [hr.2, limbsBounded_natToLimbs hw]
        case causal.false | causal.true => grind
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case sound => rename_i hrBd; exact hrBd
        case complete =>
          rename_i hr _ hrBd; refine ⟨hrBd, ?_⟩; simp only [hr.2, hmNe0, ↓reduceIte]
          rw [limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))]; exact Nat.mod_lt _ hmPos
        case causal.false | causal.true => grind
    · tactic => clear haddS hrb hlt; split_cmode; all_goals grind [limbsAddSpec]
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case sound => rename_i hqBool hrBd _ _; exact ⟨(qmLimbs_eval_prop _ qBit mLimbs hmBd hqBool).1, hrBd⟩
        case complete => rename_i hqBool hrBd _ _; exact ⟨⟨(qmLimbs_eval_prop _ qBit mLimbs hmBd hqBool).1, hrBd⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hq hr _ _ _ _
          exact ⟨fun i hi => by simp only [Vector.getElem_map, Lin.wfBelow_scale]; exact hq.mono (by omega), limbs_wfBelow_mono hr (by omega)⟩
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case complete =>
          rename_i env hpre _ hq hr hqBool _ _ hLhs hRhs
          simp only [limbsAddSpec] at hLhs hRhs
          have hqm := (qmLimbs_eval_prop env qBit mLimbs hmBd hqBool).2
          simp only [evalShape_limbs] at hqm
          have hR := hRhs.2.2; rw [hqm, hq] at hR
          simp only [hr.2, hmNe0, ↓reduceIte] at hR
          have heq := (addMod_honest_eq hw hmBd hmPos hpre.2 hLhs.1 hRhs.1 hLhs.2.1 hRhs.2.1 hLhs.2.2 hR).1
          simpa [evalShape_limbs] using congrArg Limbs.limbs heq
        case causal.false | causal.true => grind
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case complete =>
          rename_i env hpre _ hq hr hqBool _ _ hLhs hRhs _
          simp only [limbsAddSpec] at hLhs hRhs
          have hqm := (qmLimbs_eval_prop env qBit mLimbs hmBd hqBool).2
          simp only [evalShape_limbs] at hqm
          have hR := hRhs.2.2; rw [hqm, hq] at hR
          simp only [hr.2, hmNe0, ↓reduceIte] at hR
          exact (addMod_honest_eq hw hmBd hmPos hpre.2 hLhs.1 hRhs.1 hLhs.2.1 hRhs.2.1 hLhs.2.2 hR).2
        case causal.true => rename_i hLhs hRhs _; exact ⟨hLhs.2.1, hRhs.2.1⟩
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case sound | complete =>
          let env := ‹Env F›
          rename_i hqBool hrBd hrLt hLhs hRhs hSumEq hCarryEq
          simp only [limbsAddSpec] at hLhs hRhs
          have hqm := (qmLimbs_eval_prop env qBit mLimbs hmBd hqBool).2
          simp only [evalShape_limbs] at hqm
          have hAddEq : limbsToNat w ({ limbs := Vector.map (Lin.eval env) a.limbs } : Limbs k F) +
                limbsToNat w ({ limbs := Vector.map (Lin.eval env) b.limbs } : Limbs k F) =
              FieldModel.toNat (qBit.eval env) * limbsToNat w mLimbs +
                limbsToNat w ({ limbs := Vector.map (Lin.eval env) rVec } : Limbs k F) := by
            rw [← hLhs.2.2, hSumEq, hCarryEq, hRhs.2.2, hqm]
          exact ⟨hrBd, by rw [hAddEq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrLt]⟩
        case causal.false | causal.true => grind

theorem limbsAddMod_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs) :
    (limbsAddModSpec (F := F) (H := H) w mLimbs).RelocVerified
      (limbsAddMod (F := F) (H := H) (k := k) w mLimbs) :=
  limbsAddModWith_relocVerified (Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ w)) hAddMod)
    hmBd hmPos (limbsAdd_relocVerified hAddMod)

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
    limbsToNat w out = (limbsToNat w inp.1 + limbsToNat w inp.2.1 * limbsToNat w inp.2.2) % limbsToNat w mLimbs

/-- Convenience lemma: if `x₁ < m`, `r < m` (e.g. a 128-bit challenge), and `x₂` is `w`-bounded,
then `(x₁, r, x₂)` satisfies `limbsMulAddModSpec.advice`. -/
theorem limbsMulAddMod_advice_of_lt {w k : Nat} {mLimbs x₁ r x₂ : Limbs k F} (h : H)
    (hmPos : 0 < limbsToNat w mLimbs)
    (hx1 : limbsToNat w x₁ < limbsToNat w mLimbs) (hr : limbsToNat w r < limbsToNat w mLimbs)
    (hx2 : limbsBounded w x₂) :
    (limbsMulAddModSpec (H := H) w mLimbs).advice h (x₁, r, x₂) :=
  ⟨mul_div_lt_of_lt_mod hr (limbsToNat_lt hx2) hmPos,
   by dsimp only [limbsMulAddModSpec]; have := Nat.mod_lt (limbsToNat w r * limbsToNat w x₂) hmPos; omega⟩

theorem limbsMulAddModWith_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    {mulMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsMulModOut k (Lin F))}
    {addMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hmulMod : (limbsMulModSpec (F := F) (H := H) w mLimbs).RelocVerified mulMod')
    (haddMod : (limbsAddModSpec (F := F) (H := H) w mLimbs).RelocVerified addMod') :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified
      (fun inp => limbsMulAddModWith mulMod' addMod' inp.1 inp.2.1 inp.2.2) := by
  apply cwp_to_relocVerified; intro ⟨x₁, r, x₂⟩
  unfold limbsMulAddModWith limbsMulAddModSpec; dsimp only
  have hmS := hmulMod.spec; have haS := haddMod.spec
  sym =>
    vcgen [hmS, haS]
    all_goals tactic =>
      clear hmS haS; split_cmode
      all_goals grind [limbsMulModSpec, limbsAddModSpec, Nat.add_mod_mod]

theorem limbsMulAddMod_relocVerified {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified
      (fun inp => limbsMulAddMod w cw mLimbs inp.1 inp.2.1 inp.2.2) :=
  limbsMulAddModWith_relocVerified
    (limbsMulMod_relocVerified hw1 hcw hmod hmBd hmPos hAddMod)
    (limbsAddMod_relocVerified hAddMod hmBd hmPos)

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
    have hlt_kw : m * w + j < k * w := limbSlice_idx_lt hm hj
    have hwPos : 0 < w := by omega
    have hdiv : (m * w + j) / w = m := by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hwPos, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hmod : (m * w + j) % w = j := by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have hget : (flattenLimbBits limbBits).getD (m * w + j) 0 = limbBits[m].getD j 0 := by
      simp [Vector.getD, Array.getD, hlt_kw, show j < w by omega, flattenLimbBits, hdiv, hmod]
    rw [show m * w + (j + 1) = (m * w + j) + 1 by omega, bitsPrefixNat, bitsPrefixNat, ih, hget, Nat.pow_add, Nat.pow_mul]; ring

private theorem bitsPrefixNat_flattenLimbBits_limbs {k w : Nat}
    (limbBits : Vector (Vector F w) k) (x : Limbs k F)
    (hx : ∀ i (hi : i < k), bitsToNat limbBits[i] = FieldModel.toNat x.limbs[i]) :
    ∀ m (hm : m ≤ k),
      bitsPrefixNat (flattenLimbBits limbBits) (m * w) = limbsToNatAux w x.limbs m hm
  | 0, _ => by simp [bitsPrefixNat, limbsToNatAux]
  | m + 1, hm => by
    rw [Nat.succ_mul, bitsPrefixNat_flattenLimbBits_step limbBits m hm w (Nat.le_refl w),
      bitsPrefixNat_flattenLimbBits_limbs limbBits x hx m (Nat.le_of_succ_le hm)]
    simp only [limbsToNatAux, FieldModel.primeField_toNat]; rw [show bitsPrefixNat limbBits[m] w = FieldModel.toNat x.limbs[m] from hx m hm]

private theorem flattenLimbBits_map {α β : Type} {k w : Nat} (f : α → β)
    (limbBits : Vector (Vector α w) k) :
    (flattenLimbBits limbBits).map f = flattenLimbBits (limbBits.map (Vector.map f)) := by
  ext i hi; simp [flattenLimbBits]

private theorem mapVec_toBits_triple {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F)
    (x : Limbs k (Lin F)) (post : Vector (Vector (Lin F) w) k → CMode F H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (Circuit.mapVec x.limbs (toBits (H := H) w))
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => limbsBounded w (evalShape (In := Limbs k) env x)
          | .causal noPub => AllWires.all (Lin.wfBelow noPub n) x) ∧
        ∀ ys m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                (∀ j : Fin (k * w), IsBool (((flattenLimbBits ys).map (Lin.eval env))[j])) ∧
                limbsBounded w (evalShape (In := Limbs k) env x) ∧
                bitsToNat ((flattenLimbBits ys).map (Lin.eval env)) =
                  limbsToNat w (evalShape (In := Limbs k) env x)
            | .causal noPub => ∀ j (hj : j < k * w), (flattenLimbBits ys)[j].wfBelow noPub m) →
          post ys mode m)
      post eposts := by
  constructor; intro mode n ⟨hpre, hcont⟩
  let Inv : Nat → List (Vector (Lin F) w) → CMode F H → Nat → Prop := fun i acc mode' cur =>
    mode' = mode ∧ n ≤ cur ∧ ∃ hlen : acc.length = i,
    match mode with
    | .sound env | .complete _ env =>
        ∀ j (hj : j < i) (hjk : j < k),
          (∀ b : Fin w, IsBool (((acc[j]'(hlen ▸ hj)).map (Lin.eval env))[b])) ∧
          bitsToNat ((acc[j]'(hlen ▸ hj)).map (Lin.eval env)) = FieldModel.toNat (x.limbs[j].eval env) ∧
          FieldModel.toNat (x.limbs[j].eval env) < 2 ^ w
    | .causal noPub => ∀ j (hj : j < i) b (hb : b < w), (acc[j]'(hlen ▸ hj))[b].wfBelow noPub cur
  refine (mapVec_spec x.limbs (toBits (H := H) w) Inv post eposts (fun i hi acc hlen => by
    refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ((toBits_relocVerified_canonical w hw).spec x.limbs[i] _ eposts) ?_)
    intro mode' cur hInv; rcases hInv with ⟨rfl, hnc, _, hdone⟩
    refine ⟨by cases mode' with
      | sound _ => trivial
      | complete _ _ => exact ⟨trivial, by simpa [toBitsCanonicalSpec, limbsBounded, evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using hpre i hi⟩
      | causal _ => exact (hpre i hi).mono hnc,
      fun y cur' hcc' hy => ⟨rfl, Nat.le_trans hnc hcc', by simp [hlen], by
        cases mode' with
        | sound _ | complete _ _ =>
            simp only [toBitsCanonicalSpec] at hy; intro j hj hjk
            by_cases hji : j < i
            · simpa [List.getElem_append_left (by omega : j < acc.length)] using hdone j hji hjk
            · have : j = i := by omega
              subst this; simp only [List.getElem_append_right (by omega : acc.length ≤ j), hlen, Nat.sub_self, List.getElem_cons_zero]
              exact ⟨fun b => by simpa [Vector.getElem_map] using hy.1 b, hy.2.2.1, hy.2.1⟩
        | causal _ =>
            intro j hj b hb; by_cases hji : j < i
            · simpa [List.getElem_append_left (by omega : j < acc.length)] using (hdone j hji b hb).mono hcc'
            · have : j = i := by omega
              subst this; simpa [List.getElem_append_right (by omega : acc.length ≤ j), hlen] using hy b hb⟩⟩)
    (fun ys mode' cur hInv => by
      rcases hInv with ⟨rfl, hnc, _, hdone⟩
      exact hcont ys cur hnc (by
        cases mode' with
        | sound env | complete _ env =>
            have hEach : ∀ i (hi : i < k), (∀ b : Fin w, IsBool ((ys[i].map (Lin.eval env))[b])) ∧
                bitsToNat (ys[i].map (Lin.eval env)) = FieldModel.toNat (x.limbs[i].eval env) ∧
                FieldModel.toNat (x.limbs[i].eval env) < 2 ^ w := fun i hi => by simpa using hdone i hi hi
            refine ⟨fun j => by
              have hwPos : 0 < w := by rcases Nat.eq_zero_or_pos w with rfl | hp; exact absurd j.isLt (by simp); exact hp
              simpa [flattenLimbBits] using (hEach (j.val / w) (Nat.div_lt_of_lt_mul (Nat.mul_comm k w ▸ j.isLt))).1 ⟨j.val % w, Nat.mod_lt j.val hwPos⟩,
              fun i hi => by simpa [evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using (hEach i hi).2.2,
              by rw [flattenLimbBits_map, bitsToNat, bitsPrefixNat_flattenLimbBits_limbs (ys.map (Vector.map (Lin.eval env)))
                (evalShape (In := Limbs k) env x) (fun i hi => by simpa [evalShape_limbs] using (hEach i hi).2.1) k (Nat.le_refl k)]; rfl⟩
        | causal _ =>
            intro j hj
            have hwPos : 0 < w := by rcases Nat.eq_zero_or_pos w with rfl | hp; omega; exact hp
            simpa [flattenLimbBits, Vector.getElem_ofFn] using hdone (j / w) (Nat.div_lt_of_lt_mul (Nat.mul_comm k w ▸ hj)) (j % w) (Nat.mod_lt j hwPos)))).le_wp mode n ⟨rfl, Nat.le_refl n, rfl, by cases mode <;> simp⟩

theorem assertLimbsCanonicalFast_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) :
    (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).RelocVerified
      (assertLimbsCanonicalFast w mLimbs) := by
  apply cwp_to_assert_relocVerified; intro x
  unfold assertLimbsCanonicalFast assertLimbsCanonicalSpec
  have hguard : (limbsBoundedBool w mLimbs && decide (2 ^ w ≤ FieldModel.modulus F)) = true := by
    simp [limbsBoundedBool_eq_true.mpr hmBd, hw]
  have hmap := mapVec_toBits_triple (F := F) (H := H) hw x
  have hlt := (assertLessThanConstFast_relocVerified (F := F) (H := H) (k * w) (limbsToNat w mLimbs)).spec
  sym =>
    vcgen [hmap, hlt]
    · tactic => clear hmap hlt; split_cmode; exact hguard
    all_goals tactic =>
      clear hmap hlt; split_cmode
      all_goals grind [assertLessThanConstSpec]

@[spec] theorem assertLimbsCanonicalFast_spec {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (x : Limbs k (Lin F))
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertLimbsCanonicalFast (H := H) w mLimbs x)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env =>
              limbsBounded w (evalShape (In := Limbs k) env x) ∧
              limbsToNat w (evalShape (In := Limbs k) env x) < limbsToNat w mLimbs
          | .causal noPub => AllWires.all (Lin.wfBelow noPub n) x) ∧
        ∀ m, n ≤ m → (match mode with
          | .sound env | .complete _ env =>
              limbsBounded w (evalShape (In := Limbs k) env x) ∧
              limbsToNat w (evalShape (In := Limbs k) env x) < limbsToNat w mLimbs
          | .causal _ => True) → post () mode m) post eposts := by
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
    ((assertLimbsCanonicalFast_relocVerified (F := F) (H := H) hw hmBd).spec x post eposts) ?_)
  intro mode n ⟨hpre, hcont⟩; cases mode <;> simp only [assertLimbsCanonicalSpec] at * <;> grind

theorem assertLimbsCanonicalFast_implements {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) :
    (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).Implements
      (assertLimbsCanonicalFast w mLimbs) :=
  (assertLimbsCanonicalFast_relocVerified hw hmBd).implements

end FastCanonicalProofs

/-! ## `limbsMulAddModGrouped` and `limbsMulAddModFast` (fused super-column multiply-add) -/

section FastMulAddModProofs

variable {F H : Type} [FieldModel F]

/-- Generic base-`B` weighted sum `∑_{i < n} f i * B ^ i`. -/
private def wSum (B : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => wSum B f n + f n * B ^ n

private theorem wSum_add (B : Nat) (f g : Nat → Nat) :
    ∀ n, wSum B (fun t => f t + g t) n = wSum B f n + wSum B g n
  | 0 => rfl
  | n + 1 => by simp only [wSum, wSum_add B f g n]; ring

private theorem wSum_pair (w : Nat) (f : Nat → Nat) :
    ∀ m, wSum (2 ^ (2 * w)) (fun j => f (2 * j) + 2 ^ w * f (2 * j + 1)) m = wSum (2 ^ w) f (2 * m)
  | 0 => rfl
  | m + 1 => by
      have hp1 : (2 ^ (2 * w)) ^ m = (2 ^ w) ^ (2 * m) := by rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ring
      have hp2 : 2 ^ w * (2 ^ (2 * w)) ^ m = (2 ^ w) ^ (2 * m + 1) := by rw [hp1, Nat.pow_succ, Nat.mul_comm]
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]; simp only [wSum, wSum_pair w f m]
      calc wSum (2 ^ w) f (2 * m) + (f (2 * m) + 2 ^ w * f (2 * m + 1)) * (2 ^ (2 * w)) ^ m
          = wSum (2 ^ w) f (2 * m) + f (2 * m) * (2 ^ (2 * w)) ^ m + f (2 * m + 1) * (2 ^ w * (2 ^ (2 * w)) ^ m) := by ring
        _ = _ := by rw [hp2, hp1]

private theorem wSum_mono (B : Nat) (f : Nat → Nat) : ∀ a b, a ≤ b → wSum B f a ≤ wSum B f b
  | _, 0, h => by cases Nat.eq_zero_of_le_zero h; exact Nat.le_refl _
  | a, b + 1, h => by
      by_cases h1 : a ≤ b
      · exact Nat.le_trans (wSum_mono B f a b h1) (Nat.le_add_right _ _)
      · have : a = b + 1 := by omega
        subst this; exact Nat.le_refl _

private theorem wSum_sub_dvd (B : Nat) (f : Nat → Nat) : ∀ a b, a ≤ b → B ^ a ∣ (wSum B f b - wSum B f a)
  | _, 0, h => by cases Nat.eq_zero_of_le_zero h; simp
  | a, b + 1, h => by
      by_cases h1 : a ≤ b
      · rw [wSum, Nat.add_comm (wSum B f b), Nat.add_sub_assoc (wSum_mono B f a b h1)]
        exact Nat.dvd_add (dvd_mul_of_dvd_right (Nat.pow_dvd_pow B h1) _) (wSum_sub_dvd B f a b h1)
      · have : a = b + 1 := by omega
        subst this; simp

private theorem wSum_schoolbook (w : Nat) {k : Nat} (a b : Limbs k F) :
    ∀ n, wSum (2 ^ w) (schoolbookColNat a b) n = schoolbookWeightedSum w a b n
  | 0 => rfl
  | n + 1 => by simp only [wSum, schoolbookWeightedSum, wSum_schoolbook w a b n]

private theorem wSum_limbs_le (w : Nat) {k : Nat} (x : Limbs k F) :
    ∀ m (hm : m ≤ k), wSum (2 ^ w) (fun t => if h : t < k then FieldModel.toNat x.limbs[t] else 0) m =
      limbsToNatAux w x.limbs m hm
  | 0, _ => rfl
  | m + 1, hm => by simp only [wSum, limbsToNatAux, FieldModel.primeField_toNat, show m < k by omega, ↓reduceDIte, wSum_limbs_le w x m (Nat.le_of_succ_le hm)]

private theorem wSum_limbs_ge (w : Nat) {k : Nat} (x : Limbs k F) :
    ∀ m, k ≤ m → wSum (2 ^ w) (fun t => if h : t < k then FieldModel.toNat x.limbs[t] else 0) m = limbsToNat w x
  | 0, hk => by cases Nat.eq_zero_of_le_zero hk; rfl
  | m + 1, hk => by
      by_cases hkm : k ≤ m
      · simp [wSum, show ¬ (m < k) by omega, wSum_limbs_ge w x m hkm]
      · have : m + 1 = k := by omega
        subst this; exact wSum_limbs_le w x (m + 1) (Nat.le_refl _)

private theorem wSum_shifted_limbs (w : Nat) {k : Nat} (c : Nat) (mLimbs : Limbs k F) :
    ∀ n (hn : n ≤ 2 * k),
      wSum (2 ^ w) (fun t => if h : k ≤ t ∧ t - k < k then c * FieldModel.toNat mLimbs.limbs[t - k] else 0) n =
        if h : k ≤ n then c * (2 ^ w) ^ k * limbsToNatAux w mLimbs.limbs (n - k) (by omega) else 0
  | 0, _ => by by_cases hk : k ≤ 0 <;> simp [wSum, hk, limbsToNatAux]
  | n + 1, hn => by
      rw [wSum, wSum_shifted_limbs w c mLimbs n (Nat.le_of_succ_le hn)]
      by_cases hkn : k ≤ n
      · have hcond : k ≤ n ∧ n - k < k := ⟨hkn, by omega⟩
        have hstep : (n + 1) - k = (n - k) + 1 := by omega
        have hp : (2 ^ w) ^ n = (2 ^ w) ^ k * (2 ^ w) ^ (n - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hkn]
        simp only [dite_eq_left hkn, dite_eq_left (show k ≤ n + 1 by omega), dite_eq_left hcond]
        have hl : limbsToNatAux w mLimbs.limbs (n + 1 - k) (by omega) =
            limbsToNatAux w mLimbs.limbs (n - k) (by omega) + FieldModel.toNat mLimbs.limbs[n - k] * (2 ^ w) ^ (n - k) := by
          have h1 : limbsToNatAux w mLimbs.limbs ((n - k) + 1) (by omega) =
              limbsToNatAux w mLimbs.limbs (n - k) (by omega) + FieldModel.toNat mLimbs.limbs[n - k] * (2 ^ w) ^ (n - k) := by
            simp [limbsToNatAux, FieldModel.primeField_toNat]
          have heq : ∀ (a b : Nat) (ha : a ≤ k) (hb : b ≤ k), a = b →
              limbsToNatAux w mLimbs.limbs a ha = limbsToNatAux w mLimbs.limbs b hb := fun _ _ _ _ h => by subst h; rfl
          exact (heq _ _ _ _ hstep).trans h1
        rw [hl, hp]; ring
      · have hnot : ¬ (k ≤ n ∧ n - k < k) := fun h => hkn h.1
        simp only [dite_eq_right hkn, dite_eq_right hnot, zero_mul, Nat.add_zero]
        by_cases hkn1 : k ≤ n + 1
        · simp [hkn1, show n + 1 - k = 0 by omega, limbsToNatAux]
        · simp [hkn1]

private def mulAddPosColNat {k : Nat} (x₁ r x₂ : Limbs k F) (t : Nat) : Nat :=
  schoolbookColNat r x₂ t + if h : t < k then FieldModel.toNat x₁.limbs[t] else 0

private def mulAddNegColNat {k : Nat} (mLimbs qLo : Limbs k F) (qHi : F) (rem : Limbs k F) (t : Nat) : Nat :=
  schoolbookColNat qLo mLimbs t +
    (if h : k ≤ t ∧ t - k < k then FieldModel.toNat qHi * FieldModel.toNat mLimbs.limbs[t - k] else 0) +
    (if h : t < k then FieldModel.toNat rem.limbs[t] else 0)

private def mulAddPosSupNat (w : Nat) {k : Nat} (x₁ r x₂ : Limbs k F) (j : Nat) : Nat :=
  mulAddPosColNat x₁ r x₂ (2 * j) + 2 ^ w * mulAddPosColNat x₁ r x₂ (2 * j + 1)

private def mulAddNegSupNat (w : Nat) {k : Nat} (mLimbs qLo : Limbs k F) (qHi : F) (rem : Limbs k F) (j : Nat) : Nat :=
  mulAddNegColNat mLimbs qLo qHi rem (2 * j) + 2 ^ w * mulAddNegColNat mLimbs qLo qHi rem (2 * j + 1)

private theorem posSupWeightedSum_eq (w : Nat) {k : Nat} (x₁ r x₂ : Limbs k F) :
    wSum (2 ^ (2 * w)) (mulAddPosSupNat w x₁ r x₂) k = limbsToNat w x₁ + limbsToNat w r * limbsToNat w x₂ := by
  rw [show mulAddPosSupNat w x₁ r x₂ = fun j => mulAddPosColNat x₁ r x₂ (2 * j) + 2 ^ w * mulAddPosColNat x₁ r x₂ (2 * j + 1) from rfl,
    wSum_pair, show mulAddPosColNat x₁ r x₂ = fun t => schoolbookColNat r x₂ t + if h : t < k then FieldModel.toNat x₁.limbs[t] else 0 from rfl,
    wSum_add, wSum_schoolbook, schoolbookWeightedSum_eq_mul, wSum_limbs_ge w x₁ (2 * k) (by omega), Nat.add_comm]

private theorem negSupWeightedSum_eq (w : Nat) {k : Nat} (mLimbs qLo : Limbs k F) (qHi : F) (rem : Limbs k F) :
    wSum (2 ^ (2 * w)) (mulAddNegSupNat w mLimbs qLo qHi rem) k =
      (limbsToNat w qLo + FieldModel.toNat qHi * (2 ^ w) ^ k) * limbsToNat w mLimbs + limbsToNat w rem := by
  rw [show mulAddNegSupNat w mLimbs qLo qHi rem = fun j => mulAddNegColNat mLimbs qLo qHi rem (2 * j) + 2 ^ w * mulAddNegColNat mLimbs qLo qHi rem (2 * j + 1) from rfl,
    wSum_pair, show mulAddNegColNat mLimbs qLo qHi rem = fun t => (schoolbookColNat qLo mLimbs t +
      (if h : k ≤ t ∧ t - k < k then FieldModel.toNat qHi * FieldModel.toNat mLimbs.limbs[t - k] else 0)) +
      (if h : t < k then FieldModel.toNat rem.limbs[t] else 0) from rfl,
    wSum_add, wSum_add, wSum_schoolbook, schoolbookWeightedSum_eq_mul,
    wSum_shifted_limbs w (FieldModel.toNat qHi) mLimbs (2 * k) (Nat.le_refl _),
    wSum_limbs_ge w rem (2 * k) (by omega)]
  have hsub : 2 * k - k = k := by omega
  simp only [show k ≤ 2 * k by omega, ↓reduceDIte]
  have hml : limbsToNatAux w mLimbs.limbs (2 * k - k) (by omega) = limbsToNat w mLimbs := by simp [limbsToNat, hsub]
  rw [hml]; ring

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
        Vector.getElem_map, FieldModel.primeField_toNat, FieldModel.cast_toNat,
        eval_schoolbookColConstLinAux env q mLimbs t m (Nat.le_of_succ_le hm), mul_comm]
    · simp only [dite_eq_right hcond]; exact eval_schoolbookColConstLinAux env q mLimbs t m (Nat.le_of_succ_le hm)

private theorem mulAddPosColGadget_triple {k : Nat} (x₁ r x₂ : Limbs k (Lin F)) (t : Nat)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (mulAddPosColGadget (H := H) x₁ r x₂ t)
      (fun mode n =>
        (match mode with
          | .sound _ | .complete _ _ => True
          | .causal noPub => AllWires.all (Lin.wfBelow noPub n) x₁ ∧ AllWires.all (Lin.wfBelow noPub n) r ∧ AllWires.all (Lin.wfBelow noPub n) x₂) ∧
        ∀ (res : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                res.eval env = ((mulAddPosColNat (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) t : Nat) : F)
            | .causal noPub => res.wfBelow noPub m) → post res mode m) post eposts := by
  have hsb := schoolbookColGadgetAux_triple (F := F) (H := H) r x₂ t k (Nat.le_refl k)
  unfold mulAddPosColGadget schoolbookColGadget
  by_cases hlt : t < k
  · simp only [dite_eq_left hlt]
    sym =>
      vcgen [hsb]
      all_goals tactic =>
        clear hsb; split_cmode
        all_goals first
          | grind
          | (rename_i hpre hcol; refine hpre.2 _ _ (by omega) ?_;
             simp only [Lin.eval_compact, Lin.eval_add, hcol, mulAddPosColNat, dite_eq_left hlt,
               Vector.getElem_map, Nat.cast_add, FieldModel.cast_toNat, schoolbookColNat])
  · simp only [dite_eq_right hlt]
    sym =>
      vcgen [hsb]
      all_goals tactic =>
        clear hsb; split_cmode
        all_goals first
          | grind
          | (rename_i hpre hcol; exact hpre.2 _ _ (by omega) (by simp only [Lin.eval_compact, hcol, mulAddPosColNat, dite_eq_right hlt, Nat.add_zero, schoolbookColNat]))

private theorem eval_mulAddNegColLin {k : Nat} (env : Env F)
    (mLimbs : Limbs k F) (qLo : Limbs k (Lin F)) (qHi : Lin F) (rem : Limbs k (Lin F)) (t : Nat) :
    (mulAddNegColLin mLimbs qLo qHi rem t).eval env =
      ((mulAddNegColNat mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
          (evalShape (In := Limbs k) env rem) t : Nat) : F) := by
  simp only [mulAddNegColLin, mulAddNegColNat, Lin.eval_compact, Lin.eval_add, schoolbookColConstLin,
    eval_schoolbookColConstLinAux, schoolbookColNat, Nat.cast_add]
  congr 1
  · congr 1; split_ifs <;> simp [FieldModel.cast_toNat, mul_comm]
  · split_ifs <;> simp [evalShape_limbs, FieldModel.cast_toNat]

private theorem mulAddPosColNat_le {w k : Nat} {x₁ r x₂ : Limbs k F}
    (hx1 : limbsBounded w x₁) (hr : limbsBounded w r) (hx2 : limbsBounded w x₂) (t : Nat) :
    mulAddPosColNat x₁ r x₂ t ≤ k * (2 ^ w - 1) ^ 2 + (2 ^ w - 1) := by
  simp only [mulAddPosColNat]; have := schoolbookColNat_le hr hx2 t
  split_ifs with hlt
  · have := hx1 t hlt; simp only [FieldModel.primeField_toNat] at this; omega
  · omega

private theorem mulAddNegColNat_le {w k : Nat} {mLimbs qLo rem : Limbs k F} {qHi : F}
    (hm : limbsBounded w mLimbs) (hq : limbsBounded w qLo) (hqHi : IsBool qHi) (hrem : limbsBounded w rem) (t : Nat) :
    mulAddNegColNat mLimbs qLo qHi rem t ≤ k * (2 ^ w - 1) ^ 2 + (2 ^ w - 1) := by
  simp only [mulAddNegColNat]; have := schoolbookColNat_le hq hm t
  by_cases hlt : t < k
  · have hnot : ¬ (k ≤ t ∧ t - k < k) := by omega
    simp only [dite_eq_left hlt, dite_eq_right hnot, Nat.add_zero]
    have := hrem t hlt; simp only [FieldModel.primeField_toNat] at this; omega
  · simp only [dite_eq_right hlt, Nat.add_zero]
    by_cases hqcond : k ≤ t ∧ t - k < k
    · simp only [dite_eq_left hqcond]
      have hm_le : FieldModel.toNat mLimbs.limbs[t - k] ≤ 2 ^ w - 1 := by
        have := hm (t - k) hqcond.2; simp only [FieldModel.primeField_toNat] at this; omega
      have hqHi_le : FieldModel.toNat qHi ≤ 1 := by rcases hqHi with h | h <;> simp [h]
      have : FieldModel.toNat qHi * FieldModel.toNat mLimbs.limbs[t - k] ≤ 2 ^ w - 1 := by nlinarith
      omega
    · simp only [dite_eq_right hqcond, Nat.add_zero]; omega

private theorem superCol_add_offset_lt {w cw k c0 c1 : Nat}
    (hk1 : 1 ≤ k) (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw)
    (hc0 : c0 ≤ k * (2 ^ w - 1) ^ 2 + (2 ^ w - 1)) (hc1 : c1 ≤ k * (2 ^ w - 1) ^ 2 + (2 ^ w - 1)) :
    c0 + 2 ^ w * c1 + 2 ^ (cw + 1) < 2 ^ (cw + 1) * 2 ^ (2 * w) := by
  set B := 2 ^ w; set O := 2 ^ (cw + 1)
  have hB2 : 2 ≤ B := by simpa [B] using Nat.pow_le_pow_right (by omega : 0 < 2) hw1
  have hB2eq : 2 ^ (2 * w) = B * B := by rw [Nat.two_mul, Nat.pow_add]
  have hOge : 2 * k * B ≤ O := by
    have : O = 2 * 2 ^ cw := by dsimp only [O]; rw [Nat.pow_succ, Nat.mul_comm]
    nlinarith
  have hcol_le : k * (B - 1) ^ 2 + (B - 1) + B ≤ k * B * B := by
    set Bm1 := B - 1; have hBe : B = Bm1 + 1 := by omega
    rw [hBe]; have : Bm1 ≤ k * Bm1 := Nat.le_mul_of_pos_left Bm1 hk1; nlinarith
  have hBB : B + 2 ≤ B * B := by nlinarith
  rw [hB2eq]; nlinarith

/-- Shared arithmetic step for super-column carry soundness and final check. -/
private theorem superCol_field_to_nat_eq {w cw : Nat}
    (hw1 : 1 ≤ w) (hmod : 2 ^ (2 * w + cw + 3) ≤ FieldModel.modulus F)
    {P N cIn cOut : Nat}
    (hP : P + 2 ^ (cw + 1) < 2 ^ (cw + 1) * 2 ^ (2 * w))
    (hN : N + 2 ^ (cw + 1) < 2 ^ (cw + 1) * 2 ^ (2 * w))
    (hcIn : cIn < 2 ^ (cw + 2)) (hcOut : cOut < 2 ^ (cw + 2))
    (hF : ((P + cIn + 2 ^ (cw + 1) * 2 ^ (2 * w) : Nat) : F) =
          ((N + 2 ^ (cw + 1) + cOut * 2 ^ (2 * w) : Nat) : F)) :
    P + cIn + 2 ^ (cw + 1) * 2 ^ (2 * w) = N + 2 ^ (cw + 1) + cOut * 2 ^ (2 * w) := by
  have hbound4 : 4 * (2 ^ (cw + 1) * 2 ^ (2 * w)) = 2 ^ (2 * w + cw + 3) := by
    rw [← Nat.pow_add, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega
  have h2cw : 2 ^ (cw + 2) = 2 * 2 ^ (cw + 1) := by rw [show cw + 2 = (cw + 1) + 1 from rfl, Nat.pow_succ]; ring
  have hB2 : 2 ≤ 2 ^ (2 * w) := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ 2 * w)
  have hLhsLt : P + cIn + 2 ^ (cw + 1) * 2 ^ (2 * w) < FieldModel.modulus F := by nlinarith
  have hRhsLt : N + 2 ^ (cw + 1) + cOut * 2 ^ (2 * w) < FieldModel.modulus F := by nlinarith
  exact FieldModel.natCast_injective_of_lt (F := F) hLhsLt hRhsLt hF

/-- Shared completeness arithmetic for super-column carry division. -/
private theorem superCol_step_div_exact {w cw k m : Nat} (hm : m + 1 ≤ k)
    (P N : Nat → Nat) {cIn : Nat}
    (hcIn : cIn < 2 ^ (cw + 2))
    (hP : P m + 2 ^ (cw + 1) < 2 ^ (cw + 1) * 2 ^ (2 * w))
    (hN : N m + 2 ^ (cw + 1) < 2 ^ (cw + 1) * 2 ^ (2 * w))
    (hih : wSum (2 ^ (2 * w)) P m + 2 ^ (cw + 1) * (2 ^ (2 * w)) ^ m =
           wSum (2 ^ (2 * w)) N m + cIn * (2 ^ (2 * w)) ^ m)
    (htot : wSum (2 ^ (2 * w)) P k = wSum (2 ^ (2 * w)) N k) :
    let lhs := P m + cIn + 2 ^ (cw + 1) * 2 ^ (2 * w)
    let rhs := N m + 2 ^ (cw + 1)
    (lhs - rhs) / 2 ^ (2 * w) < 2 ^ (cw + 2) ∧
    lhs = rhs + ((lhs - rhs) / 2 ^ (2 * w)) * 2 ^ (2 * w) := by
  intro lhs rhs
  have h2cw : 2 ^ (cw + 2) = 2 * 2 ^ (cw + 1) := by rw [show cw + 2 = (cw + 1) + 1 from rfl, Nat.pow_succ]; ring
  have h2cwB : 2 ^ (2 * w) * 2 ^ (cw + 2) = 2 * (2 ^ (cw + 1) * 2 ^ (2 * w)) := by rw [h2cw]; ring
  have hq_lt : (lhs - rhs) / 2 ^ (2 * w) < 2 ^ (cw + 2) :=
    Nat.div_lt_of_lt_mul (by dsimp only [lhs, rhs]; rw [h2cwB]; omega)
  obtain ⟨kp, hkp⟩ := wSum_sub_dvd (2 ^ (2 * w)) P (m + 1) k hm
  obtain ⟨kn, hkn⟩ := wSum_sub_dvd (2 ^ (2 * w)) N (m + 1) k hm
  have hPm := wSum_mono (2 ^ (2 * w)) P (m + 1) k hm
  have hNm := wSum_mono (2 ^ (2 * w)) N (m + 1) k hm
  have hB2pos : 0 < (2 ^ (2 * w)) ^ m := Nat.pow_pos (Nat.pow_pos (by omega))
  have hB2spos : 0 < (2 ^ (2 * w)) ^ (m + 1) := Nat.pow_pos (Nat.pow_pos (by omega))
  have hrhs_le : rhs ≤ lhs := by omega
  have hdiff_eq : (lhs - rhs) * (2 ^ (2 * w)) ^ m + (2 ^ (2 * w)) ^ (m + 1) * kp =
      (2 ^ (2 * w)) ^ (m + 1) * (2 ^ (cw + 1) + kn) := by
    have hps : (2 ^ (2 * w)) ^ (m + 1) = (2 ^ (2 * w)) ^ m * 2 ^ (2 * w) := Nat.pow_succ _ _
    have hsub : (lhs - rhs) * (2 ^ (2 * w)) ^ m + rhs * (2 ^ (2 * w)) ^ m = lhs * (2 ^ (2 * w)) ^ m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hrhs_le]
    have hstep : wSum (2 ^ (2 * w)) P (m + 1) + 2 ^ (cw + 1) * (2 ^ (2 * w)) ^ (m + 1) + rhs * (2 ^ (2 * w)) ^ m =
        wSum (2 ^ (2 * w)) N (m + 1) + lhs * (2 ^ (2 * w)) ^ m := by simp only [wSum, lhs, rhs]; nlinarith
    have hsum : wSum (2 ^ (2 * w)) P (m + 1) + (2 ^ (2 * w)) ^ (m + 1) * kp =
        wSum (2 ^ (2 * w)) N (m + 1) + (2 ^ (2 * w)) ^ (m + 1) * kn := by omega
    nlinarith
  have hdvd : 2 ^ (2 * w) ∣ (lhs - rhs) := by
    have hmul_dvd : (2 ^ (2 * w)) ^ (m + 1) ∣ (lhs - rhs) * (2 ^ (2 * w)) ^ m := by
      have hle_k : kp ≤ 2 ^ (cw + 1) + kn := Nat.le_of_mul_le_mul_left (by omega) hB2spos
      refine ⟨2 ^ (cw + 1) + kn - kp, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    rw [Nat.pow_succ, Nat.mul_comm] at hmul_dvd
    exact (Nat.mul_dvd_mul_iff_right hB2pos).mp hmul_dvd
  exact ⟨hq_lt, by rw [Nat.div_mul_cancel hdvd, Nat.add_sub_of_le hrhs_le]⟩

/-- Shared honest witness decomposition for `limbsMulAddModGrouped`. -/
private theorem grouped_honest_decomp {w cw k : Nat} {mLimbs x₁ r x₂ : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmod : 2 ^ (2 * w + cw + 3) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hadv1 : (limbsToNat w r * limbsToNat w x₂) / limbsToNat w mLimbs < (2 ^ w) ^ k)
    (hadv2 : limbsToNat w x₁ + (limbsToNat w r * limbsToNat w x₂) % limbsToNat w mLimbs < 2 * limbsToNat w mLimbs) :
    let tot := limbsToNat w x₁ + limbsToNat w r * limbsToNat w x₂
    let qVal := tot / limbsToNat w mLimbs
    let qLo := natToLimbs (F := F) k w (qVal % (2 ^ w) ^ k)
    let qHi : F := ((qVal / (2 ^ w) ^ k : Nat) : F)
    let rem := natToLimbs (F := F) k w (tot % limbsToNat w mLimbs)
    IsBool qHi ∧
    wSum (2 ^ (2 * w)) (mulAddPosSupNat w x₁ r x₂) k =
      wSum (2 ^ (2 * w)) (mulAddNegSupNat w mLimbs qLo qHi rem) k := by
  intro tot qVal qLo qHi rem
  have hbk_pos : 0 < (2 ^ w) ^ k := Nat.pow_pos (Nat.two_pow_pos w)
  have hqVal_le : qVal ≤ (2 ^ w) ^ k := by
    have hdm := Nat.div_add_mod (limbsToNat w r * limbsToNat w x₂) (limbsToNat w mLimbs)
    have hlt_mul : tot < limbsToNat w mLimbs * ((limbsToNat w r * limbsToNat w x₂) / limbsToNat w mLimbs + 2) := by
      dsimp only [tot]; nlinarith
    have := Nat.div_lt_of_lt_mul hlt_mul; omega
  have hqHi_le : qVal / (2 ^ w) ^ k ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega : qVal < (2 ^ w) ^ k * 2))
  have hbool : IsBool qHi := by
    dsimp only [qHi]; generalize qVal / (2 ^ w) ^ k = d at hqHi_le ⊢
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> simp [IsBool]
  have h2mod : 2 ≤ FieldModel.modulus F := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ 2 * w + cw + 3)) hmod
  have hqHiNat : FieldModel.toNat qHi = qVal / (2 ^ w) ^ k := FieldModel.toNat_natCast_of_lt (by omega)
  have hqLoNat : limbsToNat w qLo = qVal % (2 ^ w) ^ k := limbsToNat_natToLimbs hw (Nat.mod_lt _ hbk_pos)
  have hRemNat : limbsToNat w rem = tot % limbsToNat w mLimbs :=
    limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))
  refine ⟨hbool, ?_⟩
  rw [posSupWeightedSum_eq, negSupWeightedSum_eq, hqLoNat, hqHiNat, hRemNat]
  have h1 := Nat.div_add_mod qVal ((2 ^ w) ^ k)
  have h2 := Nat.div_add_mod tot (limbsToNat w mLimbs)
  rw [Nat.mul_comm (qVal / _), Nat.add_comm (qVal % _), h1, Nat.mul_comm qVal, h2]

private theorem mulAddSuperColCarryAux_triple {w cw k : Nat}
    (hk1 : 1 ≤ k) (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw)
    (hmod : 2 ^ (2 * w + cw + 3) ≤ FieldModel.modulus F)
    (mLimbs : Limbs k F) (hmBd : limbsBounded w mLimbs)
    (x₁ r x₂ qLo : Limbs k (Lin F)) (qHi : Lin F) (rem : Limbs k (Lin F)) :
    ∀ (m : Nat) (_hm : m ≤ k)
      (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (mulAddSuperColCarryAux (H := H) w cw mLimbs x₁ r x₂ qLo qHi rem m)
        (fun mode n =>
          (match mode with
            | .sound env =>
                limbsBounded w (evalShape (In := Limbs k) env x₁) ∧
                limbsBounded w (evalShape (In := Limbs k) env r) ∧
                limbsBounded w (evalShape (In := Limbs k) env x₂) ∧
                limbsBounded w (evalShape (In := Limbs k) env qLo) ∧
                IsBool (qHi.eval env) ∧ limbsBounded w (evalShape (In := Limbs k) env rem)
            | .complete _ env =>
                limbsBounded w (evalShape (In := Limbs k) env x₁) ∧
                limbsBounded w (evalShape (In := Limbs k) env r) ∧
                limbsBounded w (evalShape (In := Limbs k) env x₂) ∧
                limbsBounded w (evalShape (In := Limbs k) env qLo) ∧
                IsBool (qHi.eval env) ∧ limbsBounded w (evalShape (In := Limbs k) env rem) ∧
                wSum (2 ^ (2 * w)) (mulAddPosSupNat w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂)) k =
                wSum (2 ^ (2 * w)) (mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env) (evalShape (In := Limbs k) env rem)) k
            | .causal noPub =>
                AllWires.all (Lin.wfBelow noPub n) x₁ ∧ AllWires.all (Lin.wfBelow noPub n) r ∧
                AllWires.all (Lin.wfBelow noPub n) x₂ ∧ AllWires.all (Lin.wfBelow noPub n) qLo ∧
                qHi.wfBelow noPub n ∧ AllWires.all (Lin.wfBelow noPub n) rem) ∧
          ∀ (cOut : Lin F) (m' : Nat), n ≤ m' →
            (match mode with
              | .sound env | .complete _ env =>
                  FieldModel.toNat (cOut.eval env) < 2 ^ (cw + 2) ∧
                  wSum (2 ^ (2 * w)) (mulAddPosSupNat w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂)) m +
                    2 ^ (cw + 1) * (2 ^ (2 * w)) ^ m =
                  wSum (2 ^ (2 * w)) (mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env) (evalShape (In := Limbs k) env rem)) m +
                    FieldModel.toNat (cOut.eval env) * (2 ^ (2 * w)) ^ m
              | .causal noPub => cOut.wfBelow noPub m') → post cOut mode m') post eposts
  | 0, _, post, eposts => by
      unfold mulAddSuperColCarryAux
      sym =>
        vcgen
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i hpre; refine hpre.2 _ _ (Nat.le_refl _) ?_
              simp only [Lin.eval_const, wSum, pow_zero, mul_one, Nat.zero_add]
              rw [FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by omega : cw + 1 < 2 * w + cw + 3)) hmod)]
              exact ⟨Nat.pow_lt_pow_right (by omega) (by omega), rfl⟩
            case causal.false | causal.true => rename_i hpre; exact hpre.2 _ _ (Nat.le_refl _) (by simp)
  | m + 1, hm, post, eposts => by
      have hcw2_mod : 2 ^ (cw + 2) ≤ FieldModel.modulus F := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hmod
      have hO_mod : 2 ^ (cw + 1) * 2 ^ (2 * w) ≤ FieldModel.modulus F :=
        Nat.le_trans (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)) hmod
      have hih := mulAddSuperColCarryAux_triple hk1 hw1 hcw hmod mLimbs hmBd x₁ r x₂ qLo qHi rem m (Nat.le_of_succ_le hm)
      have hp0 := mulAddPosColGadget_triple (F := F) (H := H) x₁ r x₂ (2 * m)
      have hp1 := mulAddPosColGadget_triple (F := F) (H := H) x₁ r x₂ (2 * m + 1)
      have hrb := assertRangeBits_spec (F := F) (H := H) hcw2_mod
      unfold mulAddSuperColCarryAux
      sym =>
        vcgen [hih, hp0, hp1, hrb]
        · tactic => clear hih hp0 hp1 hrb; split_cmode; all_goals (rename_i hpre; exact hpre.1)
        · tactic => clear hih hp0 hp1 hrb; split_cmode; all_goals grind
        · tactic => clear hih hp0 hp1 hrb; split_cmode; all_goals grind
        · tactic =>
            clear hih hp0 hp1 hrb; split_cmode
            case causal.false | causal.true =>
              rename_i hpre hcIn hp0W hp1W
              have hn0 := mulAddNegColLin_wfBelow mLimbs qLo qHi rem (2 * m) (limbs_wfBelow_mono hpre.1.2.2.2.1 (by omega)) (hpre.1.2.2.2.2.1.mono (by omega)) (limbs_wfBelow_mono hpre.1.2.2.2.2.2 (by omega))
              have hn1 := mulAddNegColLin_wfBelow mLimbs qLo qHi rem (2 * m + 1) (limbs_wfBelow_mono hpre.1.2.2.2.1 (by omega)) (hpre.1.2.2.2.2.1.mono (by omega)) (limbs_wfBelow_mono hpre.1.2.2.2.2.2 (by omega))
              exact GenWf.of_lin₃_map (fun _ pSup nSup cInV => (((PrimeField.toNat pSup + PrimeField.toNat cInV + 2 ^ (cw + 1) * 2 ^ (2 * w) - (PrimeField.toNat nSup + 2 ^ (cw + 1))) / 2 ^ (2 * w) : Nat) : F))
                (Lin.wfBelow_compact (by rw [Lin.wfBelow_add, Lin.wfBelow_scale]; exact ⟨hp0W.mono (by omega), hp1W⟩))
                (Lin.wfBelow_compact (by rw [Lin.wfBelow_add, Lin.wfBelow_scale]; exact ⟨hn0.mono (by omega), hn1.mono (by omega)⟩))
                (hcIn.mono (by omega))
        · tactic =>
            clear hih hp0 hp1 hrb; split_cmode
            case complete =>
              rename_i env hpre hPrevS hP0 hP1 hAlloc
              rcases hpre.1 with ⟨hx1, hr, hx2, hqLo, hqHi, hrem, htot⟩
              have hP := superCol_add_offset_lt hk1 hw1 hcw (mulAddPosColNat_le hx1 hr hx2 (2 * m)) (mulAddPosColNat_le hx1 hr hx2 (2 * m + 1))
              have hN := superCol_add_offset_lt hk1 hw1 hcw (mulAddNegColNat_le hmBd hqLo hqHi hrem (2 * m)) (mulAddNegColNat_le hmBd hqLo hqHi hrem (2 * m + 1))
              have hstep := superCol_step_div_exact hm _ _ hPrevS.1 hP hN hPrevS.2 htot
              have hpE : Lin.eval env pos0 + ((2 ^ w : Nat) : F) * Lin.eval env pos1 =
                  (mulAddPosSupNat w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) m : F) := by
                simp only [hP0, hP1, evalShape_limbs, mulAddPosSupNat, Nat.cast_add, Nat.cast_mul]
              have hnE : (mulAddNegColLin mLimbs qLo qHi rem (2 * m)).eval env + ((2 ^ w : Nat) : F) * (mulAddNegColLin mLimbs qLo qHi rem (2 * m + 1)).eval env =
                  (mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env) (evalShape (In := Limbs k) env rem) m : F) := by
                simp only [eval_mulAddNegColLin, mulAddNegSupNat, Nat.cast_add, Nat.cast_mul]
              have hP_lt : mulAddPosSupNat w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) m < FieldModel.modulus F :=
                Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hP) hO_mod
              have hN_lt : mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env) (evalShape (In := Limbs k) env rem) m < FieldModel.modulus F :=
                Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hN) hO_mod
              simp only [evalShape_limbs] at hP_lt hN_lt hpE hnE
              rw [hAlloc]; dsimp only [pSup, nSup, oNat, b2Nat, baseF, baseNat]
              simp only [Lin.eval_compact, Lin.eval_add, Lin.eval_scale, hpE, hnE, FieldModel.primeField_toNat,
                FieldModel.toNat_natCast_of_lt hP_lt, FieldModel.toNat_natCast_of_lt hN_lt]
              rw [FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hstep.1 hcw2_mod)]
              exact hstep.1
            case causal.false | causal.true => solve_wfBelow
        · tactic =>
            clear hih hp0 hp1 hrb; split_cmode
            case complete =>
              rename_i env hpre hPrevS hP0 hP1 hAlloc _
              rcases hpre.1 with ⟨hx1, hr, hx2, hqLo, hqHi, hrem, htot⟩
              have hP := superCol_add_offset_lt hk1 hw1 hcw (mulAddPosColNat_le hx1 hr hx2 (2 * m)) (mulAddPosColNat_le hx1 hr hx2 (2 * m + 1))
              have hN := superCol_add_offset_lt hk1 hw1 hcw (mulAddNegColNat_le hmBd hqLo hqHi hrem (2 * m)) (mulAddNegColNat_le hmBd hqLo hqHi hrem (2 * m + 1))
              have hstep := superCol_step_div_exact hm _ _ hPrevS.1 hP hN hPrevS.2 htot
              have hpE : Lin.eval env pos0 + ((2 ^ w : Nat) : F) * Lin.eval env pos1 =
                  (mulAddPosSupNat w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) m : F) := by
                simp only [hP0, hP1, evalShape_limbs, mulAddPosSupNat, Nat.cast_add, Nat.cast_mul]
              have hnE : (mulAddNegColLin mLimbs qLo qHi rem (2 * m)).eval env + ((2 ^ w : Nat) : F) * (mulAddNegColLin mLimbs qLo qHi rem (2 * m + 1)).eval env =
                  (mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env) (evalShape (In := Limbs k) env rem) m : F) := by
                simp only [eval_mulAddNegColLin, mulAddNegSupNat, Nat.cast_add, Nat.cast_mul]
              have hP_lt : mulAddPosSupNat w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) m < FieldModel.modulus F :=
                Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hP) hO_mod
              have hN_lt : mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env) (evalShape (In := Limbs k) env rem) m < FieldModel.modulus F :=
                Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hN) hO_mod
              have hcast := congrArg (Nat.cast (R := F)) hstep.2
              simp only [Lin.eval_add, Lin.eval_scale, Lin.eval_const, hAlloc]
              dsimp only [pSup, nSup, oNat, b2Nat, baseF, baseNat, oF, ob2F, b2F]
              simp only [Lin.eval_compact, Lin.eval_add, Lin.eval_scale, hpE, hnE,
                FieldModel.primeField_toNat, FieldModel.toNat_natCast_of_lt hP_lt, FieldModel.toNat_natCast_of_lt hN_lt]
              simp only [Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat, evalShape_limbs] at hcast ⊢
              linear_combination hcast
            case causal.true =>
              rename_i hpre hcIn hp0W hp1W hcOutW _
              have hn0 := mulAddNegColLin_wfBelow mLimbs qLo qHi rem (2 * m) (limbs_wfBelow_mono hpre.1.2.2.2.1 (by omega)) (hpre.1.2.2.2.2.1.mono (by omega)) (limbs_wfBelow_mono hpre.1.2.2.2.2.2 (by omega))
              have hn1 := mulAddNegColLin_wfBelow mLimbs qLo qHi rem (2 * m + 1) (limbs_wfBelow_mono hpre.1.2.2.2.1 (by omega)) (hpre.1.2.2.2.2.1.mono (by omega)) (limbs_wfBelow_mono hpre.1.2.2.2.2.2 (by omega))
              exact ⟨⟨⟨Lin.noPub_compact ⟨hp0W.1, hp1W.1⟩, hcIn.1⟩, trivial⟩, ⟨Lin.noPub_compact ⟨hn0.1, hn1.1⟩, trivial⟩, hcOutW.1⟩
        · tactic =>
            clear hih hp0 hp1 hrb; split_cmode
            case sound | complete =>
              rename_i env hpre ih hP0 hP1 _ hcOut_lt hEqF
              refine hpre.2 _ _ (by omega) ⟨hcOut_lt, ?_⟩
              have hx1 := hpre.1.1; have hr := hpre.1.2.1; have hx2 := hpre.1.2.2.1
              have hqLo := hpre.1.2.2.2.1; have hqHi := hpre.1.2.2.2.2.1
              have hrem : limbsBounded w (evalShape (In := Limbs k) env rem) := by first | exact hpre.1.2.2.2.2.2 | exact hpre.1.2.2.2.2.2.1
              have hP := superCol_add_offset_lt hk1 hw1 hcw (mulAddPosColNat_le hx1 hr hx2 (2 * m)) (mulAddPosColNat_le hx1 hr hx2 (2 * m + 1))
              have hN := superCol_add_offset_lt hk1 hw1 hcw (mulAddNegColNat_le hmBd hqLo hqHi hrem (2 * m)) (mulAddNegColNat_le hmBd hqLo hqHi hrem (2 * m + 1))
              have hF : ((mulAddPosSupNat w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) m + FieldModel.toNat (cIn.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w) : Nat) : F) =
                  ((mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env) (evalShape (In := Limbs k) env rem) m + 2 ^ (cw + 1) + FieldModel.toNat (cOut.eval env) * 2 ^ (2 * w) : Nat) : F) := by
                dsimp only [pSup, nSup, baseF, b2F, oF, ob2F, baseNat, b2Nat, oNat] at hEqF
                simp only [Lin.eval_add, Lin.eval_scale, Lin.eval_const, Lin.eval_compact, hP0, hP1, eval_mulAddNegColLin,
                  mulAddPosSupNat, mulAddNegSupNat, Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat, evalShape_limbs] at hEqF ⊢
                linear_combination hEqF
              have hEqNat := superCol_field_to_nat_eq hw1 hmod hP hN ih.1 hcOut_lt hF
              rw [wSum, wSum, Nat.pow_succ (2 ^ (2 * w)) m]
              have hmul := congrArg (· * (2 ^ (2 * w)) ^ m) hEqNat
              have hih' := ih.2
              have ha1 : 2 ^ (cw + 1) * 2 ^ (2 * w) * (2 ^ (2 * w)) ^ m = 2 ^ (cw + 1) * ((2 ^ (2 * w)) ^ m * 2 ^ (2 * w)) := by ring
              have ha2 : FieldModel.toNat (cOut.eval env) * 2 ^ (2 * w) * (2 ^ (2 * w)) ^ m = FieldModel.toNat (cOut.eval env) * ((2 ^ (2 * w)) ^ m * 2 ^ (2 * w)) := by ring
              simp only [evalShape_limbs, mulAddPosSupNat, mulAddNegSupNat, Nat.add_mul, ha1, ha2] at hmul hih' ⊢; omega
            case causal.false | causal.true => rename_i hpre _ _ _ hcOutW _ _; exact hpre.2 _ _ (by omega) (hcOutW.mono (by omega))

theorem limbsMulAddModGrouped_relocVerified {w cw k : Nat} {mLimbs : Limbs k F}
    (hk1 : 1 ≤ k) (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw)
    (hmod : 2 ^ (2 * w + cw + 3) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs) :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified
      (fun inp => limbsMulAddModGrouped w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
  apply cwp_to_relocVerified; intro ⟨x₁, r, x₂⟩
  unfold limbsMulAddModGrouped limbsMulAddModSpec; dsimp only
  have hw : 2 ^ w ≤ FieldModel.modulus F := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hmod
  have hmNe : limbsToNat w mLimbs ≠ 0 := Nat.ne_of_gt hmPos
  have hguard : (decide (1 ≤ k) && decide (1 ≤ w) && decide (k * 2 ^ w ≤ 2 ^ cw) &&
      decide (2 ^ (2 * w + cw + 3) ≤ FieldModel.modulus F) &&
      limbsBoundedBool w mLimbs && (limbsToNat w mLimbs != 0)) = true := by
    simp [hk1, hw1, hcw, hmod, limbsBoundedBool_eq_true.mpr hmBd, hmNe]
  have hrb := assertLimbsRange_spec (F := F) (H := H) (k := k) hw
  have hcf := assertLimbsCanonicalFast_spec (F := F) (H := H) hw hmBd
  have hcarry := mulAddSuperColCarryAux_triple (F := F) (H := H) hk1 hw1 hcw hmod mLimbs hmBd x₁ r x₂
  have hp0 := mulAddPosColGadget_triple (F := F) (H := H) x₁ r x₂ (2 * (k - 1))
  have hp1 := mulAddPosColGadget_triple (F := F) (H := H) x₁ r x₂ (2 * (k - 1) + 1)
  sym =>
    vcgen [hrb, hcf, hcarry, hp0, hp1]
    · tactic => clear hrb hcf hcarry hp0 hp1; split_cmode; exact hguard
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _
          exact genWf_of_limbs₃_map (fun _ av bv cv => (natToLimbs k w ((if limbsToNat w mLimbs = 0 then 0 else (limbsToNat w av + limbsToNat w bv * limbsToNat w cv) / limbsToNat w mLimbs) % (2 ^ w) ^ k)).limbs)
            (limbs_wfBelow_mono hpre.1 (by omega)) (limbs_wfBelow_mono hpre.2.1 (by omega)) (limbs_wfBelow_mono hpre.2.2 (by omega))
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _ _
          exact genWf_of_limbs₃_map (fun _ av bv cv => (((if limbsToNat w mLimbs = 0 then 0 else (limbsToNat w av + limbsToNat w bv * limbsToNat w cv) / limbsToNat w mLimbs) / (2 ^ w) ^ k : Nat) : F))
            (limbs_wfBelow_mono hpre.1 (by omega)) (limbs_wfBelow_mono hpre.2.1 (by omega)) (limbs_wfBelow_mono hpre.2.2 (by omega))
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _ _ _
          exact genWf_of_limbs₃_map (fun _ av bv cv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else (limbsToNat w av + limbsToNat w bv * limbsToNat w cv) % limbsToNat w mLimbs)).limbs)
            (limbs_wfBelow_mono hpre.1 (by omega)) (limbs_wfBelow_mono hpre.2.1 (by omega)) (limbs_wfBelow_mono hpre.2.2 (by omega))
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case complete => rename_i hqLo _ _; simp [hqLo.2, limbsBounded_natToLimbs hw]
        case causal.false | causal.true => grind
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case complete =>
          rename_i hpre _ _ hqHi _ _
          rw [hqHi]; simp only [hmNe, ↓reduceIte]
          exact (grouped_honest_decomp hw hmod hmBd hmPos hpre.2.1 hpre.2.2).1
        case causal.true => rename_i hqHi _ _; exact hqHi.1
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case complete =>
          rename_i hrem _ _
          simp only [hrem.2, hmNe, ↓reduceIte]
          exact ⟨limbsBounded_natToLimbs hw _, by rw [limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))]; exact Nat.mod_lt _ hmPos⟩
        case causal.false | causal.true => grind
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case sound => rename_i hpre _ _ _ _ hqLoBd hqHiBool hRemCanon; exact ⟨hpre.1, hpre.2.1, hpre.2.2, hqLoBd, hqHiBool, hRemCanon.1⟩
        case complete =>
          rename_i hpre _ hqLo hqHi hrem hqLoBd hqHiBool hRemCanon
          refine ⟨hpre.1.1, hpre.1.2.1, hpre.1.2.2, hqLoBd, hqHiBool, hRemCanon.1, ?_⟩
          have hd := (grouped_honest_decomp hw hmod hmBd hmPos hpre.2.1 hpre.2.2).2
          simpa only [evalShape_limbs, hqLo.2, hqHi, hrem.2, hmNe, ↓reduceIte] using hd
        case causal.false | causal.true => grind
    · tactic => clear hrb hcf hcarry hp0 hp1; split_cmode; all_goals grind
    · tactic => clear hrb hcf hcarry hp0 hp1; split_cmode; all_goals grind
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case complete =>
          rename_i env hpre _ hqLo hqHi hrem _ _ _ hCarryS hP0 hP1
          have htot := (grouped_honest_decomp hw hmod hmBd hmPos hpre.2.1 hpre.2.2).2
          have htot' : wSum (2 ^ (2 * w)) (mulAddPosSupNat w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂)) (k - 1 + 1) =
              wSum (2 ^ (2 * w)) (mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env ⟨qLoVec⟩) (qHi.eval env) (evalShape (In := Limbs k) env ⟨remVec⟩)) (k - 1 + 1) := by
            rw [show k - 1 + 1 = k by omega]; simpa only [evalShape_limbs, hqLo.2, hqHi, hrem.2, hmNe, ↓reduceIte] using htot
          simp only [wSum] at htot'
          have hih := hCarryS.2; simp only [evalShape_limbs] at htot' hih
          have hmul : (mulAddPosSupNat w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) (k - 1) + FieldModel.toNat (cPrev.eval env)) * (2 ^ (2 * w)) ^ (k - 1) =
              (mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env ⟨qLoVec⟩) (qHi.eval env) (evalShape (In := Limbs k) env ⟨remVec⟩) (k - 1) + 2 ^ (cw + 1)) * (2 ^ (2 * w)) ^ (k - 1) := by
            simp only [evalShape_limbs, Nat.add_mul]; omega
          have hcancel := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (Nat.pow_pos (by omega))) hmul
          have hcast := congrArg (Nat.cast (R := F)) (show mulAddPosSupNat w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) (k - 1) + FieldModel.toNat (cPrev.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w) =
            mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env ⟨qLoVec⟩) (qHi.eval env) (evalShape (In := Limbs k) env ⟨remVec⟩) (k - 1) + (2 ^ (cw + 1) + 2 ^ (cw + 1) * 2 ^ (2 * w)) by omega)
          simp only [Lin.eval_add, Lin.eval_scale, Lin.eval_const, Lin.eval_compact, hP0, hP1, eval_mulAddNegColLin,
            mulAddPosSupNat, mulAddNegSupNat, Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat, evalShape_limbs] at hcast ⊢
          linear_combination hcast
        case causal.true =>
          rename_i hqLo hqHi hrem _ _ _ hcPrev hp0W hp1W
          have hn0 := mulAddNegColLin_wfBelow mLimbs ⟨qLoVec⟩ qHi ⟨remVec⟩ (2 * (k - 1)) (limbs_wfBelow_mono hqLo (by omega)) (hqHi.mono (by omega)) hrem
          have hn1 := mulAddNegColLin_wfBelow mLimbs ⟨qLoVec⟩ qHi ⟨remVec⟩ (2 * (k - 1) + 1) (limbs_wfBelow_mono hqLo (by omega)) (hqHi.mono (by omega)) hrem
          exact ⟨⟨⟨Lin.noPub_compact ⟨hp0W.1, hp1W.1⟩, hcPrev.1⟩, trivial⟩, ⟨Lin.noPub_compact ⟨hn0.1, hn1.1⟩, trivial⟩⟩
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case sound | complete =>
          rename_i env hpre _ _ _ _ hqLoBd hqHiBool hRemCanon hCarry hP0 hP1 hcFinal
          have hx1 : limbsBounded w (evalShape (In := Limbs k) env x₁) := by first | exact hpre.1 | exact hpre.1.1
          have hr : limbsBounded w (evalShape (In := Limbs k) env r) := by first | exact hpre.2.1 | exact hpre.1.2.1
          have hx2 : limbsBounded w (evalShape (In := Limbs k) env x₂) := by first | exact hpre.2.2 | exact hpre.1.2.2
          have hP := superCol_add_offset_lt hk1 hw1 hcw (mulAddPosColNat_le hx1 hr hx2 (2 * (k - 1))) (mulAddPosColNat_le hx1 hr hx2 (2 * (k - 1) + 1))
          have hN := superCol_add_offset_lt hk1 hw1 hcw (mulAddNegColNat_le hmBd hqLoBd hqHiBool hRemCanon.1 (2 * (k - 1))) (mulAddNegColNat_le hmBd hqLoBd hqHiBool hRemCanon.1 (2 * (k - 1) + 1))
          have hFinalF : ((mulAddPosSupNat w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) (k - 1) + FieldModel.toNat (cPrev.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w) : Nat) : F) =
              ((mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env ⟨qLoVec⟩) (qHi.eval env) (evalShape (In := Limbs k) env ⟨remVec⟩) (k - 1) + 2 ^ (cw + 1) + 2 ^ (cw + 1) * 2 ^ (2 * w) : Nat) : F) := by
            simp only [Lin.eval_add, Lin.eval_scale, Lin.eval_const, Lin.eval_compact, hP0, hP1, eval_mulAddNegColLin,
              mulAddPosSupNat, mulAddNegSupNat, Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat, evalShape_limbs] at hcFinal ⊢
            linear_combination hcFinal
          have hFinalNat := superCol_field_to_nat_eq hw1 hmod hP hN hCarry.1 (Nat.pow_lt_pow_right (by omega) (by omega)) hFinalF
          have hFullEq' : wSum (2 ^ (2 * w)) (mulAddPosSupNat w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂)) (k - 1 + 1) =
              wSum (2 ^ (2 * w)) (mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env ⟨qLoVec⟩) (qHi.eval env) (evalShape (In := Limbs k) env ⟨remVec⟩)) (k - 1 + 1) := by
            simp only [wSum]
            have hih := hCarry.2; have hmul := congrArg (· * (2 ^ (2 * w)) ^ (k - 1)) hFinalNat
            simp only [evalShape_limbs, mulAddPosSupNat, mulAddNegSupNat, Nat.add_mul] at hih hmul ⊢; omega
          have hFullEq : wSum (2 ^ (2 * w)) (mulAddPosSupNat w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂)) k =
              wSum (2 ^ (2 * w)) (mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env ⟨qLoVec⟩) (qHi.eval env) (evalShape (In := Limbs k) env ⟨remVec⟩)) k := by
            simpa only [show k - 1 + 1 = k by omega] using hFullEq'
          rw [posSupWeightedSum_eq, negSupWeightedSum_eq] at hFullEq
          simp only [evalShape_limbs] at hFullEq
          exact ⟨hRemCanon.1, by rw [hFullEq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hRemCanon.2]⟩
        case causal.false | causal.true => grind
    · tactic => clear hrb hcf hcarry hp0 hp1; split_cmode; all_goals omega

theorem limbsMulAddModFast_relocVerified {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified
      (fun inp => limbsMulAddModFast w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
  by_cases hfast : 1 ≤ k ∧ 1 ≤ w ∧ k * 2 ^ w ≤ 2 ^ cw ∧ 2 ^ (2 * w + cw + 3) ≤ FieldModel.modulus F
  · have hEq : (fun inp : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) => limbsMulAddModFast (H := H) w cw mLimbs inp.1 inp.2.1 inp.2.2) =
        (fun inp => limbsMulAddModGrouped (H := H) w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
      funext inp; rw [limbsMulAddModFast, FieldModel.primeField_modulus, ite_eq_left hfast]
    exact hEq ▸ limbsMulAddModGrouped_relocVerified hfast.1 hw1 hcw hfast.2.2.2 hmBd hmPos
  · have hEq : (fun inp : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) => limbsMulAddModFast (H := H) w cw mLimbs inp.1 inp.2.1 inp.2.2) =
        (fun inp => limbsMulAddMod (H := H) w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
      funext inp; rw [limbsMulAddModFast, FieldModel.primeField_modulus, ite_eq_right hfast]
    exact hEq ▸ limbsMulAddMod_relocVerified hw1 hcw hmod hmBd hmPos hAddMod

end FastMulAddModProofs

end NonNativeOpsProofs

end Lurk
