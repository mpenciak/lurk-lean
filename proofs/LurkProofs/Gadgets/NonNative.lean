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

private theorem genWf_of_limbs {k n : Nat} {noPub : Bool} {x : Limbs k (Lin F)}
    (hx : AllWires.all (Lin.wfBelow noPub n) x) :
    GenWf (H := H) noPub n (fun _ env => evalShape (In := Limbs k) env x) := by
  cases noPub
  · intro _ e₁ e₂ hagree
    simp only [evalShape_limbs]; congr 1; ext i hi
    simp only [Vector.getElem_map]
    exact Lin.eval_eq_of_agreeBelow hagree (hx i hi).2
  · intro _ e₁ e₂ hagree
    simp only [evalShape_limbs]; congr 1; ext i hi
    simp only [Vector.getElem_map]
    exact Reloc.lin_eval_eq_of_agreeAuxBelow hagree (hx i hi).1 (hx i hi).2

private theorem genWf_of_limbs_map {k n : Nat} {noPub : Bool} {α : Type} {x : Limbs k (Lin F)}
    (f : H → Limbs k F → α) (hx : AllWires.all (Lin.wfBelow noPub n) x) :
    GenWf noPub n (fun h env => f h (evalShape (In := Limbs k) env x)) :=
  (genWf_of_limbs hx).comp f

private theorem genWf_of_limbs₂_map {k n : Nat} {noPub : Bool} {α : Type} {a b : Limbs k (Lin F)}
    (f : H → Limbs k F → Limbs k F → α)
    (ha : AllWires.all (Lin.wfBelow noPub n) a) (hb : AllWires.all (Lin.wfBelow noPub n) b) :
    GenWf noPub n (fun h env => f h (evalShape (In := Limbs k) env a) (evalShape (In := Limbs k) env b)) :=
  GenWf.comp₂ f (genWf_of_limbs ha) (genWf_of_limbs hb)

private theorem genWf_of_limbs₃_map {k n : Nat} {noPub : Bool} {α : Type} {a b c : Limbs k (Lin F)}
    (f : H → Limbs k F → Limbs k F → Limbs k F → α)
    (ha : AllWires.all (Lin.wfBelow noPub n) a)
    (hb : AllWires.all (Lin.wfBelow noPub n) b)
    (hc : AllWires.all (Lin.wfBelow noPub n) c) :
    GenWf noPub n (fun h env =>
      f h (evalShape (In := Limbs k) env a) (evalShape (In := Limbs k) env b)
        (evalShape (In := Limbs k) env c)) := by
  cases noPub
  · intro h e₁ e₂ hagree
    dsimp only
    have h1 := genWf_of_limbs (H := H) (noPub := false) ha h e₁ e₂ hagree
    have h2 := genWf_of_limbs (H := H) (noPub := false) hb h e₁ e₂ hagree
    have h3 := genWf_of_limbs (H := H) (noPub := false) hc h e₁ e₂ hagree
    dsimp only at h1 h2 h3
    rw [h1, h2, h3]
  · intro h e₁ e₂ hagree
    dsimp only
    have h1 := genWf_of_limbs (H := H) (noPub := true) ha h e₁ e₂ hagree
    have h2 := genWf_of_limbs (H := H) (noPub := true) hb h e₁ e₂ hagree
    have h3 := genWf_of_limbs (H := H) (noPub := true) hc h e₁ e₂ hagree
    dsimp only at h1 h2 h3
    rw [h1, h2, h3]

omit [PrimeField F] in
private theorem limbsConst_wfBelow {k m : Nat} {noPub : Bool} (c : Limbs k F) :
    AllWires.all (Lin.wfBelow noPub m) (limbsConst c) := by
  intro i hi; simp [limbsConst]

private theorem limbsZeroExtend_wfBelow {k m : Nat} {noPub : Bool} {x : Limbs k (Lin F)}
    (hx : AllWires.all (Lin.wfBelow noPub m) x) :
    AllWires.all (Lin.wfBelow noPub m) (limbsZeroExtend x) := by
  intro i hi
  simp only [limbsZeroExtend, Vector.getElem_ofFn]
  split_ifs with h
  · exact hx i h
  · simp

omit [PrimeField F] in
private theorem limbs_wfBelow_mono {k m₁ m₂ : Nat} {noPub : Bool} {x : Limbs k (Lin F)}
    (hx : AllWires.all (Lin.wfBelow noPub m₁) x) (hle : m₁ ≤ m₂) :
    AllWires.all (Lin.wfBelow noPub m₂) x :=
  fun i hi => (hx i hi).mono hle

omit [PrimeField F] in
private theorem limbBitsSlice_wfBelow {k w n : Nat} {noPub : Bool} {bits : Vector (Lin F) (k * w)}
    (hbits : ∀ (j : Nat) (hj : j < k * w), bits[j].wfBelow noPub n)
    (i : Fin k) :
    ∀ (j : Nat) (hj : j < w), (limbBitsSlice k w bits i)[j].wfBelow noPub n := by
  intro j hj
  simp only [limbBitsSlice, Vector.getElem_ofFn]
  exact hbits (i.val * w + j) (by nlinarith [i.isLt])

private theorem fromBitsPrefix_wfBelow {k n : Nat} {noPub : Bool} {bits : Vector (Lin F) k}
    (hb : ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) :
    ∀ m, (fromBitsPrefix bits m).wfBelow noPub n
  | 0 => by simp [fromBitsPrefix]
  | m + 1 => by
      simp only [fromBitsPrefix, Lin.wfBelow_add, Lin.wfBelow_scale]
      refine ⟨fromBitsPrefix_wfBelow hb m, ?_⟩
      by_cases hm : m < k
      · simpa [Vector.getD, hm] using hb m hm
      · simp [Vector.getD, hm]

private theorem fromBitsLin_wfBelow {k n : Nat} {noPub : Bool} {bits : Vector (Lin F) k}
    (hb : ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) :
    (fromBitsLin bits).wfBelow noPub n :=
  fromBitsPrefix_wfBelow hb k

private theorem limbsToFieldAux_wfBelow (w : Nat) {k n : Nat} {noPub : Bool} (xs : Vector (Lin F) k)
    (hxs : ∀ (i : Nat) (hi : i < k), xs[i].wfBelow noPub n) :
    ∀ (m : Nat) (hm : m ≤ k), (limbsToFieldAux w xs m hm).wfBelow noPub n
  | 0, _ => by simp [limbsToFieldAux]
  | m + 1, hm => by
      simp only [limbsToFieldAux, Lin.wfBelow_add, Lin.wfBelow_scale]
      exact ⟨limbsToFieldAux_wfBelow w xs hxs m (Nat.le_of_succ_le hm), hxs m hm⟩

private theorem limbsToField_wfBelow (w : Nat) {k n : Nat} {noPub : Bool} {x : Limbs k (Lin F)}
    (hx : AllWires.all (Lin.wfBelow noPub n) x) :
    (limbsToField w x).wfBelow noPub n :=
  limbsToFieldAux_wfBelow w x.limbs hx k (Nat.le_refl k)

/-- `[PrimeField F]` causality projection for `limbsToFieldGadget` (used by `Nova/Augmented.lean`). -/
theorem limbsToFieldGadget_causal (w : Nat) {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := Limbs k) (Out := Single) (limbsToFieldGadget w) := by
  intro n x hx
  simp only [limbsToFieldGadget, opsCausal_pure, Circuit.output_pure, Circuit.size_pure,
    Nat.add_zero, true_and, allWires_single]
  exact (limbsToField_wfBelow (noPub := false) w (fun i hi => ⟨trivial, hx i hi⟩)).2

private theorem schoolbookColConstLinAux_wfBelow {k n : Nat} {noPub : Bool}
    (q : Limbs k (Lin F)) (mLimbs : Limbs k F) (t : Nat)
    (hq : AllWires.all (Lin.wfBelow noPub n) q) :
    ∀ (m : Nat) (hm : m ≤ k), (schoolbookColConstLinAux q mLimbs t m hm).wfBelow noPub n
  | 0, _ => by simp [schoolbookColConstLinAux]
  | m + 1, hm => by
      simp only [schoolbookColConstLinAux]
      split_ifs with h
      · simp only [Lin.wfBelow_add, Lin.wfBelow_scale]
        exact ⟨schoolbookColConstLinAux_wfBelow q mLimbs t hq m (Nat.le_of_succ_le hm), hq m hm⟩
      · exact schoolbookColConstLinAux_wfBelow q mLimbs t hq m (Nat.le_of_succ_le hm)

private theorem mulAddNegColLin_wfBelow {k n : Nat} {noPub : Bool} (mLimbs : Limbs k F)
    (qLo : Limbs k (Lin F)) (qHi : Lin F) (rem : Limbs k (Lin F)) (t : Nat)
    (hqLo : AllWires.all (Lin.wfBelow noPub n) qLo)
    (hqHi : qHi.wfBelow noPub n)
    (hrem : AllWires.all (Lin.wfBelow noPub n) rem) :
    (mulAddNegColLin mLimbs qLo qHi rem t).wfBelow noPub n := by
  simp only [mulAddNegColLin]
  have h1 : (schoolbookColConstLinAux qLo mLimbs t k (Nat.le_refl k)).wfBelow noPub n :=
    schoolbookColConstLinAux_wfBelow qLo mLimbs t hqLo k (Nat.le_refl k)
  have h2 : (if h : k ≤ t ∧ t - k < k then Lin.scale mLimbs.limbs[t - k] qHi else 0).wfBelow noPub n := by
    split_ifs <;> simp [hqHi]
  have h3 : (if h : t < k then rem.limbs[t] else 0).wfBelow noPub n := by
    split_ifs with h
    · exact hrem t h
    · simp
  exact Lin.wfBelow_compact (by rw [Lin.wfBelow_add, Lin.wfBelow_add]; exact ⟨⟨h1, h2⟩, h3⟩)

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

/-! ## `assertRangeBits` -/

/-- `AssertSpec` for `assertRangeBits w`: enforces `toNat x < 2 ^ w`. -/
def assertRangeBitsSpec (w : Nat) : AssertSpec F H Single where
  prop x := FieldModel.toNat x < 2 ^ w

theorem assertRangeBits_relocVerified {w : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertRangeBitsSpec (F := F) (H := H) w).RelocVerified (assertRangeBits w) := by
  apply cwp_to_assert_relocVerified
  intro x
  unfold assertRangeBits assertRangeBitsSpec
  have htb := (toBits_relocVerified_canonical (F := F) (H := H) w hw).spec x
  sym =>
    vcgen [htb]
    · tactic => clear htb; split_cmode; all_goals grind [toBitsCanonicalSpec]
    · tactic => clear htb; split_cmode; all_goals grind [toBitsCanonicalSpec]

@[spec] theorem assertRangeBits_spec {w : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) (x : Lin F)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertRangeBits (H := H) w x)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => FieldModel.toNat (x.eval env) < 2 ^ w
          | .causal noPub => x.wfBelow noPub n) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => FieldModel.toNat (x.eval env) < 2 ^ w
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  have ht := (assertRangeBits_relocVerified (F := F) (H := H) hw).spec x post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨trivial, fun m hnm hp => hcont m hnm (by simpa [assertRangeBitsSpec] using hp)⟩
  | complete _ _ =>
      exact ⟨⟨trivial, by simpa [assertRangeBitsSpec] using hpre, trivial⟩,
        fun m hnm hp => hcont m hnm (by simpa [assertRangeBitsSpec] using hp)⟩
  | causal _ => exact ⟨hpre, hcont⟩

theorem assertRangeBits_causal (w : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := UnitShape) (assertRangeBits w) := by
  intro n x hx
  simp only [assertRangeBits, allWires_single, allWires_const, opsCausal_scope,
    output_scope, size_scope] at hx ⊢
  refine ⟨?_, trivial⟩
  refine (causal_bind_vec (Q := fun _ (_ : Unit) => True)
    (toBits_causal (F := F) (H := H) w n x hx) fun _ _ _ _ => ⟨by simp, trivial⟩).1

/-! ## `assertLimbsRange` -/

/-- `AssertSpec` for `assertLimbsRange w`: enforces `limbsBounded w x`. -/
def assertLimbsRangeSpec (w : Nat) {k : Nat} : AssertSpec F H (Limbs k) where
  prop x := limbsBounded w x

theorem assertLimbsRange_relocVerified {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertLimbsRangeSpec (F := F) (H := H) (k := k) w).RelocVerified (assertLimbsRange w) := by
  apply cwp_to_assert_relocVerified
  intro x
  unfold assertLimbsRange assertLimbsRangeSpec
  let Inv : Nat → CMode F H → Nat → Prop := fun i mode cur =>
    match mode with
    | .sound env => ∀ (j : Nat) (_ : j < i) (hjk : j < k), FieldModel.toNat (x.limbs[j].eval env) < 2 ^ w
    | .complete _ env =>
        limbsBounded w (evalShape (In := Limbs k) env x) ∧
        ∀ (j : Nat) (_ : j < i) (hjk : j < k), FieldModel.toNat (x.limbs[j].eval env) < 2 ^ w
    | .causal noPub => AllWires.all (Lin.wfBelow noPub cur) x
  have hstep : ∀ (i : Nat) (hi : i < k),
      Std.WP.Triple (assertRangeBits (H := H) w x.limbs[i]) (Inv i) (fun _ => Inv (i + 1))
        Std.WP.EStackEnd.mk := by
    intro i hi
    have hrb := assertRangeBits_spec (F := F) (H := H) hw x.limbs[i]
    sym =>
      vcgen [hrb]
      · tactic =>
          clear hrb
          split_cmode
          case complete =>
            rename_i hinv
            simpa [limbsBounded, evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using
              hinv.1 i hi
          case causal.false | causal.true => rename_i hinv; exact hinv i hi
      · tactic =>
          clear hrb
          split_cmode
          case sound =>
            rename_i hinv hi_lt
            intro j hj _
            by_cases hji : j < i
            · exact hinv j hji (by omega)
            · have hjeq : j = i := by omega
              subst hjeq; exact hi_lt
          case complete =>
            rename_i hinv hi_lt
            refine ⟨hinv.1, fun j hj _ => ?_⟩
            by_cases hji : j < i
            · exact hinv.2 j hji (by omega)
            · have hjeq : j = i := by omega
              subst hjeq; exact hi_lt
          case causal.false | causal.true =>
            rename_i hinv _
            exact limbs_wfBelow_mono hinv (by omega)
  have hfor := forVec_spec x.limbs (assertRangeBits (H := H) w) Inv
    (fun _ mode _ =>
      match mode with
      | .sound env | .complete _ env => limbsBounded w (evalShape (In := Limbs k) env x)
      | .causal _ => True)
    Std.WP.EStackEnd.mk hstep
    (fun mode _ hinv => by
      cases mode with
      | sound env =>
          intro j hj
          simpa [evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using hinv j hj hj
      | complete _ env => exact hinv.1
      | causal _ => trivial)
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
    (scope_spec "assertLimbsRange" (Circuit.forVec x.limbs (assertRangeBits (H := H) w)) _ Std.WP.EStackEnd.mk)
    fun mode n hpre => hfor.le_wp mode n ?_)
  cases mode with
  | sound _ => intro j hj; omega
  | complete _ _ => exact ⟨hpre.2.1, fun j hj => by omega⟩
  | causal _ => exact hpre

@[spec] theorem assertLimbsRange_spec {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F)
    (x : Limbs k (Lin F))
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertLimbsRange (H := H) w x)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => limbsBounded w (evalShape (In := Limbs k) env x)
          | .causal noPub => AllWires.all (Lin.wfBelow noPub n) x) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => limbsBounded w (evalShape (In := Limbs k) env x)
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  have ht := (assertLimbsRange_relocVerified (F := F) (H := H) (k := k) hw).spec x post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨trivial, fun m hnm hp => hcont m hnm (by simpa [assertLimbsRangeSpec] using hp)⟩
  | complete _ _ =>
      exact ⟨⟨trivial, by simpa [assertLimbsRangeSpec] using hpre, trivial⟩,
        fun m hnm hp => hcont m hnm (by simpa [assertLimbsRangeSpec] using hp)⟩
  | causal _ => exact ⟨hpre, hcont⟩

theorem assertLimbsRange_causal (w : Nat) {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := Limbs k) (Out := UnitShape) (assertLimbsRange w) := by
  intro n x hx
  simp only [assertLimbsRange, allWires_limbs, allWires_const, opsCausal_scope,
    output_scope, size_scope] at hx ⊢
  refine ⟨?_, trivial⟩
  exact opsCausal_forVec n x.limbs (assertRangeBits w) fun i hi m hnm =>
    (assertRangeBits_causal (F := F) (H := H) w m x.limbs[i] ((hx i hi).mono hnm)).1

/-! ## `assertLimbsEq` -/

/-- `AssertSpec` for `assertLimbsEq`: enforces limb-wise equality `a = b`. -/
def assertLimbsEqSpec {k : Nat} : AssertSpec F H (Both (Limbs k) (Limbs k)) where
  prop ab := ab.1 = ab.2

theorem assertLimbsEq_relocVerified {k : Nat} :
    (assertLimbsEqSpec (F := F) (H := H) (k := k)).RelocVerified (fun ab => assertLimbsEq ab.1 ab.2) := by
  apply cwp_to_assert_relocVerified
  intro ⟨a, b⟩
  unfold assertLimbsEq assertLimbsEqSpec
  dsimp only
  let pairs : Vector (Lin F × Lin F) k := Vector.ofFn fun i : Fin k => (a.limbs[i], b.limbs[i])
  let Inv : Nat → CMode F H → Nat → Prop := fun i mode cur =>
    match mode with
    | .sound env => ∀ (j : Nat) (_ : j < i) (hjk : j < k), a.limbs[j].eval env = b.limbs[j].eval env
    | .complete _ env =>
        evalShape (In := Limbs k) env a = evalShape (In := Limbs k) env b ∧
        ∀ (j : Nat) (_ : j < i) (hjk : j < k), a.limbs[j].eval env = b.limbs[j].eval env
    | .causal noPub =>
        AllWires.all (Lin.wfBelow noPub cur) a ∧ AllWires.all (Lin.wfBelow noPub cur) b
  have hstep : ∀ (i : Nat) (hi : i < k),
      Std.WP.Triple (assertEq (H := H) pairs[i].1 pairs[i].2 "limb equality")
        (Inv i) (fun _ => Inv (i + 1)) Std.WP.EStackEnd.mk := by
    intro i hi
    sym =>
      vcgen
      · tactic =>
          split_cmode
          case complete =>
            rename_i hinv
            have hv := congrArg (fun x : Limbs k F => x.limbs[i]) hinv.1
            simpa [pairs, evalShape_limbs, Vector.getElem_map] using hv
          case causal.true =>
            rename_i hinv
            exact ⟨by simpa [pairs] using (hinv.1 i hi).1, by simpa [pairs] using (hinv.2 i hi).1⟩
      · tactic =>
          split_cmode
          case sound =>
            rename_i hinv heq
            intro j hj _
            by_cases hji : j < i
            · exact hinv j hji (by omega)
            · have hjeq : j = i := by omega
              subst hjeq; simpa [pairs] using heq
          case complete =>
            rename_i hinv heq
            refine ⟨hinv.1, fun j hj _ => ?_⟩
            by_cases hji : j < i
            · exact hinv.2 j hji (by omega)
            · have hjeq : j = i := by omega
              subst hjeq; simpa [pairs] using heq
          case causal.false | causal.true =>
            rename_i hinv _
            exact ⟨limbs_wfBelow_mono hinv.1 (by omega), limbs_wfBelow_mono hinv.2 (by omega)⟩
  have hfor := forVec_spec pairs (fun p => assertEq (H := H) p.1 p.2 "limb equality") Inv
    (fun _ mode _ =>
      match mode with
      | .sound env | .complete _ env =>
          evalShape (In := Limbs k) env a = evalShape (In := Limbs k) env b
      | .causal _ => True)
    Std.WP.EStackEnd.mk hstep
    (fun mode _ hinv => by
      cases mode with
      | sound env =>
          simp only [evalShape_limbs]; congr 1; ext j hj
          simpa [Vector.getElem_map] using hinv j hj hj
      | complete _ _ => exact hinv.1
      | causal _ => trivial)
  dsimp only [pairs] at hfor
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
    (scope_spec "assertLimbsEq"
      (Circuit.forVec (Vector.ofFn fun i : Fin k => (a.limbs[i], b.limbs[i]))
        (fun p => assertEq (H := H) p.1 p.2 "limb equality"))
      _ Std.WP.EStackEnd.mk)
    fun mode n hpre => hfor.le_wp mode n ?_)
  cases mode with
  | sound _ => intro j hj; omega
  | complete _ _ => exact ⟨hpre.2.1, fun j hj => by omega⟩
  | causal _ => exact hpre

@[spec] theorem assertLimbsEq_spec {k : Nat} (a b : Limbs k (Lin F))
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertLimbsEq (H := H) a b)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => evalShape (In := Limbs k) env a = evalShape (In := Limbs k) env b
          | .causal noPub => AllWires.all (Lin.wfBelow noPub n) a ∧ AllWires.all (Lin.wfBelow noPub n) b) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => evalShape (In := Limbs k) env a = evalShape (In := Limbs k) env b
            | .causal _ => True) → post () mode m)
      post eposts := by
  have ht := (assertLimbsEq_relocVerified (F := F) (H := H) (k := k)).spec (a, b) post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht fun mode n ⟨hpre, hcont⟩ => ?_)
  cases mode with
  | sound _ => exact ⟨trivial, hcont⟩
  | complete _ _ => exact ⟨⟨trivial, hpre, trivial⟩, hcont⟩
  | causal _ => exact ⟨hpre, hcont⟩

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
                            limbsToNatAux w mLimbs.limbs m hm
                        then 1 else 0
              | .causal noPub =>
                  match out with
                  | none => True
                  | some lt => lt.wfBelow noPub m') →
            post out mode m')
        post eposts
  | 0, _, post, eposts => by
      unfold assertLimbsLessThanConstAux
      sym =>
        vcgen
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i hpre
              exact hpre.2 none _ (Nat.le_refl _) (by simp [limbsToNatAux])
            case causal.false | causal.true =>
              rename_i hpre
              exact hpre.2 none _ (Nat.le_refl _) trivial
  | m + 1, hm, post, eposts => by
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      have hih := assertLimbsLessThanConstAux_triple hw hmBd x m hm_le
      have htb := (toBits_relocVerified_canonical (F := F) (H := H) w hw).spec x.limbs[m]
      have hltc := (lessThanConst_relocVerified (F := F) (H := H) w
        (FieldModel.toNat mLimbs.limbs[m])).spec
      have heq := (isEqual_relocVerified (F := F) (H := H)).spec
      unfold assertLimbsLessThanConstAux
      have hstep_iff : ∀ (env : Env F),
          limbsBounded w (evalShape (In := Limbs k) env x) →
          (limbsToNatAux w (x.limbs.map (Lin.eval env)) (m + 1) hm <
            limbsToNatAux w mLimbs.limbs (m + 1) hm ↔
          FieldModel.toNat (x.limbs[m].eval env) < FieldModel.toNat mLimbs.limbs[m] ∨
            (FieldModel.toNat (x.limbs[m].eval env) = FieldModel.toNat mLimbs.limbs[m] ∧
              limbsToNatAux w (x.limbs.map (Lin.eval env)) m hm_le <
                limbsToNatAux w mLimbs.limbs m hm_le)) := by
        intro env hx
        have hxLow : limbsToNatAux w (x.limbs.map (Lin.eval env)) m hm_le < (2 ^ w) ^ m :=
          limbsToNatAux_lt w _ m hm_le fun i hi => by
            simpa [evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using
              hx i (Nat.lt_of_lt_of_le hi hm_le)
        have hmLow : limbsToNatAux w mLimbs.limbs m hm_le < (2 ^ w) ^ m :=
          limbsToNatAux_lt w mLimbs.limbs m hm_le fun i hi => by
            simpa [limbsBounded, FieldModel.primeField_toNat] using
              hmBd i (Nat.lt_of_lt_of_le hi hm_le)
        simpa [limbsToNatAux, FieldModel.primeField_toNat, Vector.getElem_map] using
          limbsToNatAux_step_lt_iff (xm := FieldModel.toNat (x.limbs[m].eval env))
            (mm := FieldModel.toNat mLimbs.limbs[m]) hxLow hmLow
      sym =>
        vcgen [hih, htb, hltc, heq]
        · tactic => clear hih htb hltc heq; split_cmode; all_goals (rename_i hpre; exact hpre.1)
        · tactic =>
            clear hih htb hltc heq
            split_cmode
            case sound | complete =>
              rename_i hpre hprev
              subst prev
              refine hpre.2 none _ (by omega) ?_
              dsimp only at hprev ⊢
              rw [hstep_iff _ hpre.1]
              rintro (hlt0 | ⟨_, hlow⟩)
              · have hm0 : FieldModel.toNat mLimbs.limbs[m] = 0 := by
                  simpa [mVal, FieldModel.primeField_toNat] using ‹mVal = 0›
                omega
              · exact hprev hlow
            case causal.false | causal.true =>
              rename_i hpre _
              exact hpre.2 none _ (by omega) trivial
        · tactic =>
            clear hih htb hltc heq
            split_cmode
            case sound => simp [toBitsCanonicalSpec]
            case complete =>
              rename_i hpre _
              have hx_m := hpre.1 m hm
              exact ⟨by simp [toBitsCanonicalSpec],
                by simpa [toBitsCanonicalSpec, limbsBounded, evalShape_limbs, Vector.getElem_map,
                  FieldModel.primeField_toNat] using hx_m⟩
            case causal.false | causal.true =>
              rename_i hpre _
              exact (hpre.1 m hm).mono (by omega)
        · tactic =>
            clear hih htb hltc heq
            split_cmode
            case sound | complete =>
              rename_i hbits
              simpa [toBitsCanonicalSpec, evalShape_vec] using hbits.1
            case causal.false | causal.true =>
              rename_i hbits
              exact hbits
        · tactic =>
            clear hih htb hltc heq
            split_cmode
            case sound | complete =>
              rename_i hpre hprev hbits hlt
              subst prev
              refine hpre.2 (some _) _ (by omega) ?_
              dsimp only at hprev ⊢
              simp only [toBitsCanonicalSpec] at hbits
              rw [hlt, hbits.2.2.1]
              dsimp only [mVal]
              simp only [FieldModel.primeField_toNat, hstep_iff _ hpre.1, hprev, or_false, and_false]
            case causal.false | causal.true =>
              rename_i hpre _ _ hlt
              exact hpre.2 (some _) _ (by omega) hlt
        · tactic =>
            clear hih htb hltc heq
            split_cmode
            case causal.false | causal.true =>
              rename_i hpre _
              exact ⟨(hpre.1 m hm).mono (by omega), by simp⟩
        · tactic =>
            clear hih htb hltc heq
            split_cmode
            case sound | complete =>
              rename_i hprev heq_r
              subst prev
              dsimp only at hprev
              simp only [Lin.eval_const] at heq_r
              exact ⟨by rw [heq_r]; exact IsBool.ite _, by rw [hprev]; exact IsBool.ite _⟩
            case causal.false | causal.true =>
              rename_i hprev heq_r
              subst prev
              dsimp only at hprev
              exact ⟨heq_r, hprev.mono (by omega)⟩
        · tactic =>
            clear hih htb hltc heq
            split_cmode
            case sound | complete =>
              rename_i hpre hprev heq_r hand
              subst prev
              refine hpre.2 (some _) _ (by omega) ?_
              dsimp only at hprev ⊢
              simp only [Lin.eval_const] at heq_r
              let env : Env F := ‹Env F›
              have hm0 : FieldModel.toNat mLimbs.limbs[m] = 0 := by
                simpa [mVal, FieldModel.primeField_toNat] using ‹mVal = 0›
              have heq_iff : x.limbs[m].eval env = mLimbs.limbs[m] ↔
                  FieldModel.toNat (x.limbs[m].eval env) = FieldModel.toNat mLimbs.limbs[m] :=
                FieldModel.toNat_eq_iff.symm
              rw [hand, heq_r, hprev]
              have hs := hstep_iff env hpre.1
              dsimp only [env] at heq_iff hs
              simp only [heq_iff, hs, hm0, Nat.not_lt_zero, false_or]
              grind
            case causal.false | causal.true =>
              rename_i hpre _ _ hand
              exact hpre.2 (some _) _ (by omega) hand
        · tactic =>
            clear hih htb hltc heq
            split_cmode
            case sound => simp [toBitsCanonicalSpec]
            case complete =>
              rename_i hpre _ _ _
              have hx_m := hpre.1 m hm
              exact ⟨by simp [toBitsCanonicalSpec],
                by simpa [toBitsCanonicalSpec, limbsBounded, evalShape_limbs, Vector.getElem_map,
                  FieldModel.primeField_toNat] using hx_m⟩
            case causal.false | causal.true =>
              rename_i hpre _ _ _
              exact (hpre.1 m hm).mono (by omega)
        · tactic =>
            clear hih htb hltc heq
            split_cmode
            case sound | complete =>
              rename_i hbits
              simpa [toBitsCanonicalSpec, evalShape_vec] using hbits.1
            case causal.false | causal.true =>
              rename_i hbits
              exact hbits
        · tactic =>
            clear hih htb hltc heq
            split_cmode
            case sound | complete =>
              rename_i hand _ hlt
              exact ⟨by rw [hlt]; exact IsBool.ite _, by rw [hand]; exact IsBool.ite _⟩
            case causal.false | causal.true =>
              rename_i hand _ hlt
              exact ⟨hlt, hand.mono (by omega)⟩
        · tactic =>
            clear hih htb hltc heq
            split_cmode
            case sound | complete =>
              rename_i hpre hprev heq_r hand hbits hlt hor
              subst prev
              refine hpre.2 (some _) _ (by omega) ?_
              dsimp only at hprev ⊢
              simp only [Lin.eval_const] at heq_r
              simp only [toBitsCanonicalSpec] at hbits
              let env : Env F := ‹Env F›
              have heq_iff : x.limbs[m].eval env = mLimbs.limbs[m] ↔
                  FieldModel.toNat (x.limbs[m].eval env) = FieldModel.toNat mLimbs.limbs[m] :=
                FieldModel.toNat_eq_iff.symm
              rw [hor, hlt, hand, heq_r, hprev, hbits.2.2.1]
              dsimp only [mVal]
              have hs := hstep_iff env hpre.1
              dsimp only [env] at heq_iff hs
              simp only [heq_iff, FieldModel.primeField_toNat, hs]
              grind
            case causal.false | causal.true =>
              rename_i hpre _ _ _ _ _ hor
              exact hpre.2 (some _) _ (by omega) hor

theorem assertLimbsLessThanConst_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) :
    (assertLimbsLessThanConstSpec (F := F) (H := H) w mLimbs).RelocVerified
      (assertLimbsLessThanConst w mLimbs) := by
  apply cwp_to_assert_relocVerified
  intro x
  unfold assertLimbsLessThanConst assertLimbsLessThanConstSpec
  have hmAll : limbsBoundedBool w mLimbs = true := limbsBoundedBool_eq_true.mpr hmBd
  have hguard : (limbsBoundedBool w mLimbs && decide (2 ^ w ≤ FieldModel.modulus F)) = true := by
    simp [hmAll, hw]
  have haux := assertLimbsLessThanConstAux_triple (F := F) (H := H) hw hmBd x k (Nat.le_refl k)
  sym =>
    vcgen [haux]
    · tactic => clear haux; split_cmode; exact hguard
    · tactic =>
        clear haux
        split_cmode
        case sound => rename_i hpre _; exact hpre
        case complete => rename_i hpre _; exact hpre.1
        case causal.false | causal.true => rename_i hpre _; exact limbs_wfBelow_mono hpre (by omega)
    · tactic =>
        clear haux
        split_cmode
        case complete =>
          rename_i hpre _ hnone
          subst_vars
          dsimp only at hnone
          exact absurd (by simpa [limbsToNat] using hpre.2.1) hnone
        case causal.true => simp
    · tactic =>
        clear haux
        split_cmode
        case sound | complete =>
          rename_i h01
          exact absurd h01 zero_ne_one
    · tactic =>
        clear haux
        split_cmode
        case complete =>
          rename_i hpre _ hlt
          subst_vars
          dsimp only at hlt
          rw [hlt]
          let env : Env F := ‹Env F›
          have hlt' : limbsToNatAux w (x.limbs.map (Lin.eval env)) k (Nat.le_refl k) <
              limbsToNatAux w mLimbs.limbs k (Nat.le_refl k) := by
            simpa [limbsToNat, evalShape_limbs] using hpre.2.1
          dsimp only [env] at hlt'
          simp [hlt']
        case causal.true =>
          rename_i hlt
          subst_vars
          dsimp only at hlt
          exact ⟨hlt.1, by simp⟩
    · tactic =>
        clear haux
        split_cmode
        case sound =>
          rename_i hlt h1
          subst_vars
          dsimp only at hlt
          rw [hlt] at h1
          by_contra hnot
          let env : Env F := ‹Env F›
          have hnot' : ¬ (limbsToNatAux w (x.limbs.map (Lin.eval env)) k (Nat.le_refl k) <
              limbsToNatAux w mLimbs.limbs k (Nat.le_refl k)) := by
            simpa [limbsToNat, evalShape_limbs] using hnot
          dsimp only [env] at hnot'
          simp only [hnot', ↓reduceIte] at h1
          exact zero_ne_one h1
        case complete =>
          rename_i hpre _ _ _
          exact hpre.2.1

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
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                limbsToNat w (evalShape (In := Limbs k) env x) < limbsToNat w mLimbs
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  have ht := (assertLimbsLessThanConst_relocVerified (F := F) (H := H) hw hmBd).spec x post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨by simpa [assertLimbsLessThanConstSpec] using hpre,
      fun m hnm hp => hcont m hnm (by simpa [assertLimbsLessThanConstSpec] using hp)⟩
  | complete _ _ =>
      exact ⟨⟨by simpa [assertLimbsLessThanConstSpec] using hpre.1,
        by simpa [assertLimbsLessThanConstSpec] using hpre.2, trivial⟩,
        fun m hnm hp => hcont m hnm (by simpa [assertLimbsLessThanConstSpec] using hp)⟩
  | causal _ => exact ⟨hpre, hcont⟩

theorem assertLimbsLessThanConst_causal (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Limbs k) (Out := UnitShape)
      (assertLimbsLessThanConst w mLimbs) := by
  intro n x hx
  have haux : ∀ (m : Nat) (hm : m ≤ k),
      OpsCausal n ((assertLimbsLessThanConstAux (H := H) w mLimbs x m hm).ops n) ∧
        match (assertLimbsLessThanConstAux (H := H) w mLimbs x m hm).output n with
        | none => True
        | some lt => lt.auxBelow (n + (assertLimbsLessThanConstAux (H := H) w mLimbs x m hm).size n) := by
    intro m hm
    induction m with
    | zero => simp [assertLimbsLessThanConstAux]
    | succ m ih =>
        have hm_le : m ≤ k := Nat.le_of_succ_le hm
        simp only [assertLimbsLessThanConstAux]
        refine causal_bind
          (P := fun cur (o : Option (Lin F)) => match o with | none => True | some lt => lt.auxBelow cur)
          (Q := fun cur (o : Option (Lin F)) => match o with | none => True | some lt => lt.auxBelow cur)
          (ih hm_le) fun m1 prev hm01 hprev => ?_
        cases prev with
        | none =>
            by_cases hm0 : PrimeField.toNat mLimbs.limbs[m] = 0
            · simp only [hm0, ↓reduceIte, opsCausal_pure, Circuit.output_pure, true_and]
            · simp only [hm0, ↓reduceIte]
              refine causal_bind_vec (Q := fun cur (o : Option (Lin F)) => match o with | none => True | some lt => lt.auxBelow cur)
                (toBits_causal (F := F) (H := H) w m1 x.limbs[m] ((hx m hm).mono hm01))
                fun m2 bits _ hbits => ?_
              refine causal_bind_lin (Q := fun cur (o : Option (Lin F)) => match o with | none => True | some lt => lt.auxBelow cur)
                (lessThanConst_causal (F := F) (H := H) w (PrimeField.toNat mLimbs.limbs[m]) m2 bits hbits)
                fun _ lt _ hlt => ⟨by simp, by simpa using hlt⟩
        | some prevLt =>
            refine causal_bind_lin (Q := fun cur (o : Option (Lin F)) => match o with | none => True | some lt => lt.auxBelow cur)
              (isEqual_causal (F := F) (H := H) m1 (x.limbs[m], .const mLimbs.limbs[m])
                ⟨(hx m hm).mono hm01, trivial⟩) fun m2 eqHere hm12 heq => ?_
            refine causal_bind_lin (Q := fun cur (o : Option (Lin F)) => match o with | none => True | some lt => lt.auxBelow cur)
              (boolAnd_causal (F := F) (H := H) m2 (eqHere, prevLt) ⟨heq, hprev.mono hm12⟩)
              fun m3 tieLt hm23 htie => ?_
            by_cases hm0 : PrimeField.toNat mLimbs.limbs[m] = 0
            · simp only [hm0, ↓reduceIte, opsCausal_pure, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, true_and]
              exact htie
            · simp only [hm0, ↓reduceIte]
              refine causal_bind_vec (Q := fun cur (o : Option (Lin F)) => match o with | none => True | some lt => lt.auxBelow cur)
                (toBits_causal (F := F) (H := H) w m3 x.limbs[m]
                  ((hx m hm).mono (Nat.le_trans hm01 (Nat.le_trans hm12 hm23))))
                fun m4 bits hm34 hbits => ?_
              refine causal_bind_lin (Q := fun cur (o : Option (Lin F)) => match o with | none => True | some lt => lt.auxBelow cur)
                (lessThanConst_causal (F := F) (H := H) w (PrimeField.toNat mLimbs.limbs[m]) m4 bits hbits)
                fun m5 ltHere hm45 hlt => ?_
              refine causal_bind_lin (Q := fun cur (o : Option (Lin F)) => match o with | none => True | some lt => lt.auxBelow cur)
                (boolOr_causal (F := F) (H := H) m5 (ltHere, tieLt)
                  ⟨hlt, htie.mono (Nat.le_trans hm34 hm45)⟩)
                fun _ r _ hr => ⟨by simp, by simpa using hr⟩
  simp only [assertLimbsLessThanConst, opsCausal_scope, output_scope, size_scope,
    opsCausal_bind_guard, output_bind_guard, size_bind_guard, allWires_const]
  refine ⟨?_, trivial⟩
  refine (causal_bind
    (P := fun cur (o : Option (Lin F)) => match o with | none => True | some lt => lt.auxBelow cur)
    (Q := fun _ (_ : Unit) => True) (haux k (Nat.le_refl k)) fun _ o _ _ => ?_).1
  cases o <;> simp [assertEq]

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
  apply cwp_to_assert_relocVerified
  intro x
  unfold assertLimbsCanonical assertLimbsCanonicalSpec
  have h1 := assertLimbsRange_spec (F := F) (H := H) (k := k) hw x
  have h2 := assertLimbsLessThanConst_spec (F := F) (H := H) hw hmBd x
  sym =>
    vcgen [h1, h2]
    all_goals tactic =>
      clear h1 h2
      split_cmode
      all_goals grind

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
      sym =>
        vcgen
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i hpre
              exact hpre.2 (#v[], 0) _ (Nat.le_refl _) (by simp [limbsToNatAux, IsBool])
            case causal.false | causal.true =>
              rename_i hpre
              exact hpre.2 (#v[], 0) _ (Nat.le_refl _) ⟨fun i hi => by omega, by simp⟩
  | m + 1, hm, post, eposts => by
      have hw_le : 2 ^ w ≤ FieldModel.modulus F := by
        have : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ w)
        omega
      have hih := limbsAddAux_triple hw a b m (Nat.le_of_succ_le hm)
      have hrb := assertRangeBits_spec (F := F) (H := H) hw_le
      unfold limbsAddAux
      sym =>
        vcgen [hih, hrb]
        · tactic => clear hih hrb; split_cmode; all_goals (rename_i hpre; exact hpre.1)
        · tactic =>
            clear hih hrb
            split_cmode
            case causal.false | causal.true =>
              rename_i hpre hprev
              exact GenWf.of_lin₃_map
                (fun _ x y z =>
                  (((PrimeField.toNat x + PrimeField.toNat y + PrimeField.toNat z) % 2 ^ w : Nat) : F))
                ((hpre.1.1 m hm).mono (by omega))
                ((hpre.1.2 m hm).mono (by omega))
                hprev.2
        · tactic =>
            clear hih hrb
            split_cmode
            case causal.false | causal.true =>
              rename_i hpre hprev _
              exact GenWf.of_lin₃_map
                (fun _ x y z =>
                  (((PrimeField.toNat x + PrimeField.toNat y + PrimeField.toNat z) / 2 ^ w : Nat) : F))
                ((hpre.1.1 m hm).mono (by omega))
                ((hpre.1.2 m hm).mono (by omega))
                (hprev.2.mono (by omega))
        · tactic =>
            clear hih hrb
            split_cmode
            case complete =>
              rename_i _ _ hs hcOut
              simp only [Lin.eval_add, Lin.eval_scale, hs, hcOut]
              have hdivmod : ∀ (u v c : F),
                  (((PrimeField.toNat u + PrimeField.toNat v + PrimeField.toNat c) % 2 ^ w : Nat) : F) +
                  ((2 ^ w : Nat) : F) *
                  (((PrimeField.toNat u + PrimeField.toNat v + PrimeField.toNat c) / 2 ^ w : Nat) : F) =
                  u + v + c := by
                intro u v c
                have h := Nat.div_add_mod (PrimeField.toNat u + PrimeField.toNat v + PrimeField.toNat c) (2 ^ w)
                rw [Nat.add_comm] at h
                have hc := congrArg (Nat.cast (R := F)) h
                simpa only [Nat.cast_add, Nat.cast_mul, FieldModel.primeField_toNat, FieldModel.cast_toNat] using hc
              exact (hdivmod _ _ _).symm
            case causal.true =>
              rename_i hpre hprev hs hcOut
              exact ⟨⟨⟨(hpre.1.1 m hm).1, (hpre.1.2 m hm).1⟩, hprev.2.1⟩, hs.1, hcOut.1⟩
        · tactic =>
            clear hih hrb
            split_cmode
            case complete =>
              rename_i _ _ hs _ _
              rw [hs]
              exact (FieldModel.toNat_natCast_of_lt
                (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) hw_le)).trans_lt
                (Nat.mod_lt _ (Nat.two_pow_pos w))
            case causal.false | causal.true => solve_wfBelow
        · tactic =>
            clear hih hrb
            split_cmode
            case complete =>
              rename_i hpre hprev _ hcOut _ _
              let env : Env F := ‹Env F›
              let prev : Vector (Lin F) m × Lin F := ‹Vector (Lin F) m × Lin F›
              rw [hcOut]
              dsimp only [ai, bi, baseNat]
              have haLt : FieldModel.toNat (a.limbs[m].eval env) < 2 ^ w := by
                simpa [limbsBounded, evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using
                  hpre.1.1 m hm
              have hbLt : FieldModel.toNat (b.limbs[m].eval env) < 2 ^ w := by
                simpa [limbsBounded, evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using
                  hpre.1.2 m hm
              have hcInLe : FieldModel.toNat (prev.2.eval env) ≤ 1 := by
                dsimp only [env, prev]
                rcases hprev.2.1 with h0 | h0 <;> simp [h0]
              have htotLt : PrimeField.toNat (a.limbs[m].eval env) +
                  PrimeField.toNat (b.limbs[m].eval env) + PrimeField.toNat (prev.2.eval env) < 2 ^ (w + 1) := by
                simp only [FieldModel.primeField_toNat]; rw [Nat.pow_succ]; omega
              have hdivLt : (PrimeField.toNat (a.limbs[m].eval env) +
                  PrimeField.toNat (b.limbs[m].eval env) + PrimeField.toNat (prev.2.eval env)) / 2 ^ w < 2 := by
                rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)]
                rw [Nat.pow_succ] at htotLt; omega
              dsimp only [env, prev] at hdivLt
              cases h0 : (PrimeField.toNat (a.limbs[m].eval ‹Env F›) +
                  PrimeField.toNat (b.limbs[m].eval ‹Env F›) +
                  PrimeField.toNat (‹Vector (Lin F) m × Lin F›.2.eval ‹Env F›)) / 2 ^ w with
              | zero => left; exact Nat.cast_zero
              | succ d =>
                  have hd0 : d = 0 := by rw [h0] at hdivLt; omega
                  subst hd0; right; exact Nat.cast_one
            case causal.true =>
              rename_i hcOut _ _
              exact hcOut.1
        · tactic =>
            clear hih hrb
            split_cmode
            case sound | complete =>
              rename_i hpre hprev _ _ hEq hsLt hcBool
              let env : Env F := ‹Env F›
              let prev : Vector (Lin F) m × Lin F := ‹Vector (Lin F) m × Lin F›
              refine hpre.2 _ _ (by omega) ?_
              have haLt : FieldModel.toNat (a.limbs[m].eval env) < 2 ^ w := by
                simpa [limbsBounded, evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using
                  hpre.1.1 m hm
              have hbLt : FieldModel.toNat (b.limbs[m].eval env) < 2 ^ w := by
                simpa [limbsBounded, evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using
                  hpre.1.2 m hm
              have hcInLe : FieldModel.toNat (prev.2.eval env) ≤ 1 := by
                rcases hprev.2.1 with h0 | h0 <;> simp [env, prev, h0]
              have hLhsLt : FieldModel.toNat (a.limbs[m].eval env) +
                  FieldModel.toNat (b.limbs[m].eval env) + FieldModel.toNat (prev.2.eval env) <
                  FieldModel.modulus F := by
                rw [Nat.pow_succ] at hw; omega
              have hRhsLt : FieldModel.toNat (s.eval env) + 2 ^ w * FieldModel.toNat (cOut.eval env) <
                  FieldModel.modulus F := by
                rw [Nat.pow_succ] at hw
                have : 2 ^ w * FieldModel.toNat (cOut.eval env) ≤ 2 ^ w := by
                  rcases hcBool with h0 | h0 <;> simp [env, h0]
                dsimp only [env] at this ⊢
                omega
              have hNatEq : FieldModel.toNat (a.limbs[m].eval env) +
                  FieldModel.toNat (b.limbs[m].eval env) + FieldModel.toNat (prev.2.eval env) =
                  FieldModel.toNat (s.eval env) + 2 ^ w * FieldModel.toNat (cOut.eval env) := by
                apply FieldModel.natCast_injective_of_lt (F := F) hLhsLt hRhsLt
                simp only [Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat, env, prev]
                simpa only [Lin.eval_add, Lin.eval_scale] using hEq
              refine ⟨fun i hi => ?_, hcBool, ?_⟩
              · by_cases him : i < m
                · rw [Vector.getElem_push_lt him]; exact hprev.1 i him
                · have hieq : i = m := by omega
                  subst hieq; rw [Vector.getElem_push_eq]; exact hsLt
              · have hmapPush : (prev.1.push s).map (Lin.eval env) =
                    (prev.1.map (Lin.eval env)).push (s.eval env) := by
                  apply Vector.ext; intro i hi
                  by_cases him : i < m
                  · simp [Vector.getElem_map, Vector.getElem_push_lt him]
                  · have hieq : i = m := by omega
                    subst hieq; simp [Vector.getElem_push_eq]
                dsimp only [env, prev] at hmapPush hNatEq ⊢
                rw [hmapPush, limbsToNat_push]
                simp only [limbsToNatAux, Vector.getElem_map, FieldModel.primeField_toNat, Nat.pow_succ]
                have ihSum := hprev.2.2
                have hpow_m : (FieldModel.toNat (Lin.eval ‹Env F› a.limbs[m]) +
                    FieldModel.toNat (Lin.eval ‹Env F› b.limbs[m]) +
                    FieldModel.toNat (Lin.eval ‹Env F› ‹Vector (Lin F) m × Lin F›.2)) * (2 ^ w) ^ m =
                    (FieldModel.toNat (Lin.eval ‹Env F› s) +
                    2 ^ w * FieldModel.toNat (Lin.eval ‹Env F› cOut)) * (2 ^ w) ^ m :=
                  congrArg (· * (2 ^ w) ^ m) hNatEq
                have hE1 : (FieldModel.toNat (Lin.eval ‹Env F› a.limbs[m]) +
                    FieldModel.toNat (Lin.eval ‹Env F› b.limbs[m]) +
                    FieldModel.toNat (Lin.eval ‹Env F› ‹Vector (Lin F) m × Lin F›.2)) * (2 ^ w) ^ m =
                    FieldModel.toNat (Lin.eval ‹Env F› a.limbs[m]) * (2 ^ w) ^ m +
                    FieldModel.toNat (Lin.eval ‹Env F› b.limbs[m]) * (2 ^ w) ^ m +
                    FieldModel.toNat (Lin.eval ‹Env F› ‹Vector (Lin F) m × Lin F›.2) * (2 ^ w) ^ m := by ring
                have hE2 : (FieldModel.toNat (Lin.eval ‹Env F› s) +
                    2 ^ w * FieldModel.toNat (Lin.eval ‹Env F› cOut)) * (2 ^ w) ^ m =
                    FieldModel.toNat (Lin.eval ‹Env F› s) * (2 ^ w) ^ m +
                    FieldModel.toNat (Lin.eval ‹Env F› cOut) * ((2 ^ w) ^ m * 2 ^ w) := by ring
                dsimp only [env, prev] at hE1 hE2 hpow_m
                omega
            case causal.false | causal.true =>
              rename_i hpre hprev hs hcOut _ _ _
              refine hpre.2 _ _ (by omega) ⟨fun i hi => ?_, hcOut.mono (by omega)⟩
              by_cases him : i < m
              · rw [Vector.getElem_push_lt him]; exact (hprev.1 i him).mono (by omega)
              · have hieq : i = m := by omega
                subst hieq; rw [Vector.getElem_push_eq]; exact hs.mono (by omega)

theorem limbsAdd_relocVerified {w k : Nat} (hw : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsAddSpec (F := F) (H := H) (k := k) w).RelocVerified (limbsAdd w) := by
  apply cwp_to_relocVerified
  intro ⟨a, b⟩
  unfold limbsAdd limbsAddSpec
  dsimp only
  have haux := limbsAddAux_triple (F := F) (H := H) hw a b k (Nat.le_refl k)
  sym =>
    vcgen [haux]
    · tactic => clear haux; split_cmode; exact decide_eq_true hw
    · tactic =>
        clear haux
        split_cmode
        case sound => rename_i hpre _; exact hpre
        case complete => rename_i hpre _; exact hpre.1
        case causal.false | causal.true =>
          rename_i hpre _
          exact ⟨limbs_wfBelow_mono hpre.1 (by omega), limbs_wfBelow_mono hpre.2 (by omega)⟩
    · tactic =>
        clear haux
        split_cmode
        case sound | complete =>
          rename_i _ hres
          refine ⟨fun i hi => by simpa [Vector.getElem_map, FieldModel.primeField_toNat] using hres.1 i hi,
            hres.2.1, hres.2.2⟩
        case causal.false | causal.true =>
          rename_i _ _ hres
          exact hres

theorem limbsAdd_causal (w : Nat) {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := Both (Limbs k) (Limbs k)) (Out := LimbsAddOut k)
      (limbsAdd w) := by
  intro n ⟨a, b⟩ ⟨ha, hb⟩
  have haux : ∀ (m : Nat) (hm : m ≤ k),
      OpsCausal n ((limbsAddAux (H := H) w a b m hm).ops n) ∧
        (∀ i (hi : i < m), ((limbsAddAux (H := H) w a b m hm).output n).1[i].auxBelow
          (n + (limbsAddAux (H := H) w a b m hm).size n)) ∧
        ((limbsAddAux (H := H) w a b m hm).output n).2.auxBelow
          (n + (limbsAddAux (H := H) w a b m hm).size n) := by
    intro m hm
    induction m with
    | zero => simp [limbsAddAux]
    | succ m ih =>
        simp only [limbsAddAux]
        refine causal_bind
          (P := fun cur (o : Vector (Lin F) m × Lin F) =>
            (∀ i (hi : i < m), o.1[i].auxBelow cur) ∧ o.2.auxBelow cur)
          (Q := fun cur (o : Vector (Lin F) (m + 1) × Lin F) =>
            (∀ i (hi : i < m + 1), o.1[i].auxBelow cur) ∧ o.2.auxBelow cur)
          (ih (Nat.le_of_succ_le hm)) fun m1 prev hm01 hprev => ?_
        have hgs : GenCausal m1 (fun (_ : H) env =>
            let tot := PrimeField.toNat (a.limbs[m].eval env) +
              PrimeField.toNat (b.limbs[m].eval env) + PrimeField.toNat (prev.2.eval env)
            ((tot % 2 ^ w : Nat) : F)) :=
          GenCausal.of_lin₃_map
            (fun _ x y z => (((PrimeField.toNat x + PrimeField.toNat y + PrimeField.toNat z) % 2 ^ w : Nat) : F))
            ((ha m hm).mono hm01) ((hb m hm).mono hm01) hprev.2
        refine causal_bind_lin (Q := fun cur (o : Vector (Lin F) (m + 1) × Lin F) =>
            (∀ i (hi : i < m + 1), o.1[i].auxBelow cur) ∧ o.2.auxBelow cur)
          ⟨by simpa [FieldModel.primeField_toNat] using hgs, by simp⟩ fun m2 s hm12 hs => ?_
        have hgc : GenCausal m2 (fun (_ : H) env =>
            let tot := PrimeField.toNat (a.limbs[m].eval env) +
              PrimeField.toNat (b.limbs[m].eval env) + PrimeField.toNat (prev.2.eval env)
            ((tot / 2 ^ w : Nat) : F)) :=
          GenCausal.of_lin₃_map
            (fun _ x y z => (((PrimeField.toNat x + PrimeField.toNat y + PrimeField.toNat z) / 2 ^ w : Nat) : F))
            ((ha m hm).mono (Nat.le_trans hm01 hm12))
            ((hb m hm).mono (Nat.le_trans hm01 hm12))
            (hprev.2.mono hm12)
        refine causal_bind_lin (Q := fun cur (o : Vector (Lin F) (m + 1) × Lin F) =>
            (∀ i (hi : i < m + 1), o.1[i].auxBelow cur) ∧ o.2.auxBelow cur)
          ⟨by simpa [FieldModel.primeField_toNat] using hgc, by simp⟩ fun m3 cOut hm23 hcOut => ?_
        refine causal_seq (Q := fun cur (o : Vector (Lin F) (m + 1) × Lin F) =>
            (∀ i (hi : i < m + 1), o.1[i].auxBelow cur) ∧ o.2.auxBelow cur)
          (by simp [assertEq]) fun m4 hm34 => ?_
        refine causal_seq (Q := fun cur (o : Vector (Lin F) (m + 1) × Lin F) =>
            (∀ i (hi : i < m + 1), o.1[i].auxBelow cur) ∧ o.2.auxBelow cur)
          (assertRangeBits_causal (F := F) (H := H) w m4 s (hs.mono (Nat.le_trans hm23 hm34))).1
          fun m5 hm45 => ?_
        refine causal_seq (Q := fun cur (o : Vector (Lin F) (m + 1) × Lin F) =>
            (∀ i (hi : i < m + 1), o.1[i].auxBelow cur) ∧ o.2.auxBelow cur)
          (by simp [assertBool]) fun m6 hm56 => ?_
        refine ⟨by simp, ?_⟩
        simp only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero]
        refine ⟨fun i hi => ?_, hcOut.mono (Nat.le_trans hm34 (Nat.le_trans hm45 hm56))⟩
        by_cases him : i < m
        · rw [Vector.getElem_push_lt him]
          exact (hprev.1 i him).mono (by omega)
        · have hieq : i = m := by omega
          subst hieq; rw [Vector.getElem_push_eq]; exact hs.mono (by omega)
  simp only [limbsAdd, opsCausal_scope, output_scope, size_scope,
    opsCausal_bind_guard, output_bind_guard, size_bind_guard]
  refine causal_bind
    (P := fun cur (o : Vector (Lin F) k × Lin F) =>
      (∀ i (hi : i < k), o.1[i].auxBelow cur) ∧ o.2.auxBelow cur)
    (Q := fun cur (o : LimbsAddOut k (Lin F)) => AllWires.all (Lin.auxBelow cur) o)
    (haux k (Nat.le_refl k)) fun m1 o _ ho => ?_
  refine ⟨by simp, ?_⟩
  simp only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero]
  exact ho

/-! ## `limbsMul` -/

private theorem schoolbookColGadgetAux_triple {k : Nat} (a b : Limbs k (Lin F)) (t : Nat) :
    ∀ (m : Nat) (hm : m ≤ k)
      (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (schoolbookColGadgetAux (H := H) a b t m hm)
        (fun mode n =>
          (match mode with
            | .sound _ | .complete _ _ => True
            | .causal noPub =>
                AllWires.all (Lin.wfBelow noPub n) a ∧ AllWires.all (Lin.wfBelow noPub n) b) ∧
          ∀ (r : Lin F) (m' : Nat), n ≤ m' →
            (match mode with
              | .sound env | .complete _ env =>
                  r.eval env =
                    ((schoolbookColNatAux (a.limbs.map (Lin.eval env)) (b.limbs.map (Lin.eval env))
                        t m hm : Nat) : F)
              | .causal noPub => r.wfBelow noPub m') →
            post r mode m')
        post eposts
  | 0, _, post, eposts => by
      unfold schoolbookColGadgetAux
      sym =>
        vcgen
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i hpre
              exact hpre.2 0 _ (Nat.le_refl _) (by simp [schoolbookColNatAux])
            case causal.false | causal.true =>
              rename_i hpre
              exact hpre.2 0 _ (Nat.le_refl _) (by simp)
  | m + 1, hm, post, eposts => by
      have hih := schoolbookColGadgetAux_triple a b t m (Nat.le_of_succ_le hm)
      unfold schoolbookColGadgetAux
      by_cases hcond : m ≤ t ∧ t - m < k
      · simp only [dite_eq_left hcond]
        sym =>
          vcgen [hih]
          · tactic => clear hih; split_cmode; all_goals grind
          · tactic =>
              clear hih
              split_cmode
              case causal.false | causal.true =>
                rename_i hpre _
                exact ⟨(hpre.1.1 m hm).mono (by omega), (hpre.1.2 (t - m) hcond.2).mono (by omega)⟩
          · tactic =>
              clear hih
              split_cmode
              case sound | complete =>
                rename_i hpre hprev hmul
                refine hpre.2 _ _ (by omega) ?_
                simp only [schoolbookColNatAux, dite_eq_left hcond, Lin.eval_add, hprev, hmul,
                  Nat.cast_add, Nat.cast_mul, Vector.getElem_map, FieldModel.primeField_toNat,
                  FieldModel.cast_toNat]
              case causal.false | causal.true =>
                rename_i hpre hprev hmul
                exact hpre.2 _ _ (by omega)
                  (by rw [Lin.wfBelow_add]; exact ⟨hprev.mono (by omega), hmul⟩)
      · simp only [dite_eq_right hcond]
        sym =>
          vcgen [hih]
          · tactic => clear hih; split_cmode; all_goals grind
          · tactic =>
              clear hih
              split_cmode
              case sound | complete =>
                rename_i _ hpre hprev
                exact hpre.2 _ _ (by omega) (by simpa [schoolbookColNatAux, dite_eq_right hcond] using hprev)
              case causal.false | causal.true =>
                rename_i hpre hprev
                exact hpre.2 _ _ (by omega) hprev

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
      sym =>
        vcgen
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i hpre
              exact hpre.2 (#v[], 0) _ (Nat.le_refl _)
                (by simp [limbsToNatAux, schoolbookWeightedSum])
            case causal.false | causal.true =>
              rename_i hpre
              exact hpre.2 (#v[], 0) _ (Nat.le_refl _) ⟨fun i hi => by omega, by simp⟩
  | m + 1, hm, post, eposts => by
      have hw_le : 2 ^ w ≤ FieldModel.modulus F := by
        have : 2 ^ w ≤ 2 ^ (w + cw) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right w cw)
        omega
      have hcw_le : 2 ^ cw ≤ FieldModel.modulus F := by
        have : 2 ^ cw ≤ 2 ^ (w + cw) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left cw w)
        omega
      have hih := limbsMulCarryAux_triple hw1 hcw hmod a b m (Nat.le_of_succ_le hm)
      have hcol := schoolbookColGadgetAux_triple (F := F) (H := H) a b m k (Nat.le_refl k)
      have hrbW := assertRangeBits_spec (F := F) (H := H) hw_le
      have hrbC := assertRangeBits_spec (F := F) (H := H) hcw_le
      unfold limbsMulCarryAux schoolbookColGadget
      sym =>
        vcgen [hih, hcol, hrbW, hrbC]
        · tactic => clear hih hcol hrbW hrbC; split_cmode; all_goals (rename_i hpre; exact hpre.1)
        · tactic =>
            clear hih hcol hrbW hrbC
            split_cmode
            case causal.false | causal.true =>
              rename_i hpre _
              exact ⟨limbs_wfBelow_mono hpre.1.1 (by omega), limbs_wfBelow_mono hpre.1.2 (by omega)⟩
        · tactic =>
            clear hih hcol hrbW hrbC
            split_cmode
            case causal.false | causal.true =>
              rename_i _ hprev hcolW
              exact GenWf.of_lin₂_map
                (fun _ x y => (((PrimeField.toNat x + PrimeField.toNat y) % 2 ^ w : Nat) : F))
                hcolW (hprev.2.mono (by omega))
        · tactic =>
            clear hih hcol hrbW hrbC
            split_cmode
            case causal.false | causal.true =>
              rename_i _ hprev hcolW _
              exact GenWf.of_lin₂_map
                (fun _ x y => (((PrimeField.toNat x + PrimeField.toNat y) / 2 ^ w : Nat) : F))
                (hcolW.mono (by omega)) (hprev.2.mono (by omega))
        · tactic =>
            clear hih hcol hrbW hrbC
            split_cmode
            case complete =>
              rename_i _ _ _ hp hcOut
              simp only [Lin.eval_add, Lin.eval_scale, hp, hcOut]
              have hdivmod : ∀ (u c : F),
                  (((PrimeField.toNat u + PrimeField.toNat c) % 2 ^ w : Nat) : F) +
                  ((2 ^ w : Nat) : F) *
                  (((PrimeField.toNat u + PrimeField.toNat c) / 2 ^ w : Nat) : F) = u + c := by
                intro u c
                have h := Nat.div_add_mod (PrimeField.toNat u + PrimeField.toNat c) (2 ^ w)
                rw [Nat.add_comm] at h
                have hc := congrArg (Nat.cast (R := F)) h
                simpa only [Nat.cast_add, Nat.cast_mul, FieldModel.primeField_toNat, FieldModel.cast_toNat] using hc
              exact (hdivmod _ _).symm
            case causal.true =>
              rename_i hprev hcolW hpW hcOutW
              exact ⟨⟨hcolW.1, hprev.2.1⟩, hpW.1, hcOutW.1⟩
        · tactic =>
            clear hih hcol hrbW hrbC
            split_cmode
            case complete =>
              rename_i _ _ _ hp _ _
              rw [hp]
              exact (FieldModel.toNat_natCast_of_lt
                (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) hw_le)).trans_lt
                (Nat.mod_lt _ (Nat.two_pow_pos w))
            case causal.false | causal.true => solve_wfBelow
        · tactic =>
            clear hih hcol hrbW hrbC
            split_cmode
            case complete =>
              rename_i hpre hprev hcolEq _ hcOut _ _
              let env : Env F := ‹Env F›
              let prev : Vector (Lin F) m × Lin F := ‹Vector (Lin F) m × Lin F›
              rw [hcOut]
              have hColLe := schoolbookColNat_le hpre.1.1 hpre.1.2 m
              have hColNatLt : schoolbookColNat (evalShape (In := Limbs k) env a)
                  (evalShape (In := Limbs k) env b) m < FieldModel.modulus F := by
                have := schoolbook_col_carry_lt hw1 hcw hColLe hprev.2.1
                exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this) hmod
              have hColToNat : FieldModel.toNat (col.eval env) =
                  schoolbookColNat (evalShape (In := Limbs k) env a)
                    (evalShape (In := Limbs k) env b) m := by
                dsimp only [env] at hColNatLt ⊢
                simp only [evalShape_limbs, schoolbookColNat] at hColNatLt ⊢
                rw [hcolEq, FieldModel.toNat_natCast_of_lt hColNatLt]
              have htotLt : PrimeField.toNat (col.eval env) + PrimeField.toNat (prev.2.eval env) <
                  2 ^ (w + cw) := by
                simp only [FieldModel.primeField_toNat, hColToNat]
                exact schoolbook_col_carry_lt hw1 hcw hColLe hprev.2.1
              have hcDivLt : (PrimeField.toNat (col.eval env) + PrimeField.toNat (prev.2.eval env)) / 2 ^ w <
                  2 ^ cw := by
                rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)]
                rw [Nat.pow_add, Nat.mul_comm] at htotLt
                exact htotLt
              dsimp only [env, prev] at hcDivLt
              rw [FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hcDivLt hcw_le)]
              exact hcDivLt
            case causal.false | causal.true => solve_wfBelow
        · tactic =>
            clear hih hcol hrbW hrbC
            split_cmode
            case sound | complete =>
              rename_i hpre hprev hcolEq _ _ hEq hpLt hcOutLt
              let env : Env F := ‹Env F›
              let prev : Vector (Lin F) m × Lin F := ‹Vector (Lin F) m × Lin F›
              refine hpre.2 _ _ (by omega) ?_
              have hColLe := schoolbookColNat_le hpre.1.1 hpre.1.2 m
              have hLhsLt : schoolbookColNat (evalShape (In := Limbs k) env a)
                  (evalShape (In := Limbs k) env b) m + FieldModel.toNat (prev.2.eval env) <
                  FieldModel.modulus F :=
                Nat.lt_of_lt_of_le (schoolbook_col_carry_lt hw1 hcw hColLe hprev.2.1) hmod
              have hRhsLt : FieldModel.toNat (pLimb.eval env) + 2 ^ w * FieldModel.toNat (cOut.eval env) <
                  FieldModel.modulus F := by
                have hmul : 2 ^ w * (FieldModel.toNat (cOut.eval env) + 1) ≤ 2 ^ w * 2 ^ cw :=
                  Nat.mul_le_mul_left _ hcOutLt
                have hstep : FieldModel.toNat (pLimb.eval env) + 2 ^ w * FieldModel.toNat (cOut.eval env) <
                    2 ^ w * (FieldModel.toNat (cOut.eval env) + 1) := by
                  rw [Nat.mul_add, Nat.mul_one]; dsimp only [env]; omega
                rw [Nat.pow_add] at hmod; omega
              have hNatEq : schoolbookColNat (evalShape (In := Limbs k) env a)
                  (evalShape (In := Limbs k) env b) m + FieldModel.toNat (prev.2.eval env) =
                  FieldModel.toNat (pLimb.eval env) + 2 ^ w * FieldModel.toNat (cOut.eval env) := by
                apply FieldModel.natCast_injective_of_lt (F := F) hLhsLt hRhsLt
                simp only [Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat, env, prev, evalShape_limbs,
                  schoolbookColNat]
                have hcolEq' : (schoolbookColNatAux (Vector.map (Lin.eval ‹Env F›) a.limbs)
                    (Vector.map (Lin.eval ‹Env F›) b.limbs) m k (Nat.le_refl k) : F) = Lin.eval ‹Env F› col :=
                  hcolEq.symm
                rw [hcolEq']
                simpa only [Lin.eval_add, Lin.eval_scale] using hEq
              refine ⟨fun i hi => ?_, hcOutLt, ?_⟩
              · by_cases him : i < m
                · rw [Vector.getElem_push_lt him]; exact hprev.1 i him
                · have hieq : i = m := by omega
                  subst hieq; rw [Vector.getElem_push_eq]; exact hpLt
              · have hmapPush : (prev.1.push pLimb).map (Lin.eval env) =
                    (prev.1.map (Lin.eval env)).push (pLimb.eval env) := by
                  apply Vector.ext; intro i hi
                  by_cases him : i < m
                  · simp [Vector.getElem_map, Vector.getElem_push_lt him]
                  · have hieq : i = m := by omega
                    subst hieq; simp [Vector.getElem_push_eq]
                dsimp only [env, prev] at hmapPush hNatEq ⊢
                simp only [evalShape_limbs] at hNatEq
                rw [hmapPush, limbsToNat_push]
                simp only [schoolbookWeightedSum, Nat.pow_succ]
                have ihSum := hprev.2.2
                have hpow_m := congrArg (· * (2 ^ w) ^ m) hNatEq
                have hE1 : (schoolbookColNat { limbs := Vector.map (Lin.eval ‹Env F›) a.limbs }
                    { limbs := Vector.map (Lin.eval ‹Env F›) b.limbs } m +
                    FieldModel.toNat (Lin.eval ‹Env F› ‹Vector (Lin F) m × Lin F›.2)) * (2 ^ w) ^ m =
                    schoolbookColNat { limbs := Vector.map (Lin.eval ‹Env F›) a.limbs }
                    { limbs := Vector.map (Lin.eval ‹Env F›) b.limbs } m * (2 ^ w) ^ m +
                    FieldModel.toNat (Lin.eval ‹Env F› ‹Vector (Lin F) m × Lin F›.2) * (2 ^ w) ^ m := by ring
                have hE2 : (FieldModel.toNat (Lin.eval ‹Env F› pLimb) +
                    2 ^ w * FieldModel.toNat (Lin.eval ‹Env F› cOut)) * (2 ^ w) ^ m =
                    FieldModel.toNat (Lin.eval ‹Env F› pLimb) * (2 ^ w) ^ m +
                    FieldModel.toNat (Lin.eval ‹Env F› cOut) * ((2 ^ w) ^ m * 2 ^ w) := by ring
                dsimp only [env, prev] at hE1 hE2 hpow_m
                omega
            case causal.false | causal.true =>
              rename_i hpre hprev _ hpW hcOutW _ _ _
              refine hpre.2 _ _ (by omega) ⟨fun i hi => ?_, hcOutW.mono (by omega)⟩
              by_cases him : i < m
              · rw [Vector.getElem_push_lt him]; exact (hprev.1 i him).mono (by omega)
              · have hieq : i = m := by omega
                subst hieq; rw [Vector.getElem_push_eq]; exact hpW.mono (by omega)

theorem limbsMul_relocVerified {w cw k : Nat}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F) :
    (limbsMulSpec (F := F) (H := H) (k := k) w).RelocVerified (limbsMul w cw) := by
  apply cwp_to_relocVerified
  intro ⟨a, b⟩
  unfold limbsMul limbsMulSpec
  dsimp only
  have haux := limbsMulCarryAux_triple (F := F) (H := H) hw1 hcw hmod a b (2 * k) (Nat.le_refl _)
  sym =>
    vcgen [haux]
    · tactic =>
        clear haux
        split_cmode
        simp [hw1, hcw, hmod]
    · tactic =>
        clear haux
        split_cmode
        case sound => rename_i hpre _; exact hpre
        case complete => rename_i hpre _; exact hpre.1
        case causal.false | causal.true =>
          rename_i hpre _
          exact ⟨limbs_wfBelow_mono hpre.1 (by omega), limbs_wfBelow_mono hpre.2 (by omega)⟩
    · tactic =>
        clear haux
        split_cmode
        case complete =>
          rename_i hpre _ hres
          have hsum := hres.2.2
          rw [schoolbookWeightedSum_eq_mul] at hsum
          have hprodLt :=
            show _ < (2 ^ w) ^ (2 * k) by
              have hpow : (2 ^ w) ^ (2 * k) = (2 ^ w) ^ k * (2 ^ w) ^ k := by
                rw [Nat.two_mul, Nat.pow_add]
              rw [hpow]
              exact Nat.mul_lt_mul_of_lt_of_lt (limbsToNat_lt hpre.1.1) (limbsToNat_lt hpre.1.2)
          rw [Lin.eval_zero]
          apply FieldModel.toNat_eq_zero.mp
          by_contra hne
          have hge1 : 1 ≤ _ := Nat.pos_of_ne_zero hne
          have hbig := Nat.mul_le_mul_right ((2 ^ w) ^ (2 * k)) hge1
          rw [Nat.one_mul] at hbig
          omega
        case causal.true =>
          rename_i hres
          exact ⟨hres.2.1, by simp⟩
    · tactic =>
        clear haux
        split_cmode
        case sound | complete =>
          rename_i _ hres hFinal0
          have hsum := hres.2.2
          simp only [Lin.eval_zero] at hFinal0
          rw [hFinal0, FieldModel.toNat_zero, zero_mul, Nat.add_zero, schoolbookWeightedSum_eq_mul] at hsum
          refine ⟨fun i hi => by simpa [Vector.getElem_map, FieldModel.primeField_toNat] using hres.1 i hi, hsum⟩
        case causal.false | causal.true =>
          rename_i _ _ hres _
          exact fun i hi => (hres.1 i hi).mono (by omega)

private theorem limbsMulCarryAux_causal_triple (w cw : Nat) {k : Nat} (a b : Limbs k (Lin F)) :
    ∀ (m : Nat) (hm : m ≤ 2 * k)
      (post : Vector (Lin F) m × Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (limbsMulCarryAux (H := H) w cw a b m hm)
        (fun mode n =>
          (match mode with
            | .sound _ | .complete _ _ => False
            | .causal noPub =>
                noPub = false ∧ AllWires.all (Lin.auxBelow n) a ∧ AllWires.all (Lin.auxBelow n) b) ∧
          ∀ out s, n ≤ s →
            (match mode with
              | .sound _ | .complete _ _ => True
              | .causal noPub =>
                  noPub = false ∧ (∀ i (hi : i < m), out.1[i].auxBelow s) ∧ out.2.auxBelow s) →
            post out mode s)
        post eposts
  | 0, _, post, _ => by
      constructor
      intro mode n ⟨hpre, hcont⟩
      rw [wp_circuit_eq]; dsimp only [limbsMulCarryAux]; rw [cwp_pure_eq]
      cases mode with
      | sound _ | complete _ _ => exact hpre.elim
      | causal b => exact hcont (#v[], 0) n (Nat.le_refl n) ⟨hpre.1, fun _ hi => by omega, trivial⟩
  | m + 1, hm, post, eposts => by
      have hih := limbsMulCarryAux_causal_triple w cw a b m (Nat.le_of_succ_le hm)
      have hsb := schoolbookColGadgetAux_triple (F := F) (H := H) a b m k (Nat.le_refl k)
      have hrbW := (Verified.mk (S := { pre _ := False, post _ _ := True })
        ⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩
        (assertRangeBits_causal (F := F) (H := H) w)).spec
      have hrbC := (Verified.mk (S := { pre _ := False, post _ _ := True })
        ⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩
        (assertRangeBits_causal (F := F) (H := H) cw)).spec
      unfold limbsMulCarryAux schoolbookColGadget
      sym =>
        vcgen [hih, hsb, hrbW, hrbC]
        · tactic => clear hih hsb hrbW hrbC; split_cmode; all_goals grind
        · tactic =>
            clear hih hsb hrbW hrbC; split_cmode
            case causal.true => grind
            case causal.false =>
              rename_i hpre _
              exact ⟨fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.1.2.1 i hi).mono (by omega)),
                fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.1.2.2 i hi).mono (by omega))⟩
        · tactic =>
            clear hih hsb hrbW hrbC; split_cmode
            case causal.true => grind
            case causal.false =>
              rename_i _ hprev hcol
              intro _ e1 e2 heq
              have h1 := Lin.eval_eq_of_agreeBelow heq ((Lin.wfBelow_false _ _).mp hcol)
              have h2 := Lin.eval_eq_of_agreeBelow heq (hprev.2.2.mono (by omega))
              dsimp only; rw [h1, h2]
        · tactic =>
            clear hih hsb hrbW hrbC; split_cmode
            case causal.true => grind
            case causal.false =>
              rename_i _ hprev hcol _
              intro _ e1 e2 heq
              have h1 := Lin.eval_eq_of_agreeBelow (heq.mono (by omega)) ((Lin.wfBelow_false _ _).mp hcol)
              have h2 := Lin.eval_eq_of_agreeBelow (heq.mono (by omega)) (hprev.2.2.mono (by omega))
              dsimp only; rw [h1, h2]
        · tactic => clear hih hsb hrbW hrbC; split_cmode; all_goals grind
        · tactic => clear hih hsb hrbW hrbC; split_cmode; all_goals grind
        · tactic => clear hih hsb hrbW hrbC; split_cmode; all_goals grind
        · tactic =>
            clear hih hsb hrbW hrbC; split_cmode
            case sound | complete | causal.true => grind
            case causal.false =>
              rename_i hpre hprev _ hp hc _ _ _
              refine hpre.2 _ _ (by omega) ⟨rfl, fun i hi => ?_, (Lin.wfBelow_false _ _).mp (hc.mono (by omega))⟩
              by_cases him : i < m
              · rw [Vector.getElem_push_lt him]; exact (hprev.2.1 i him).mono (by omega)
              · have hieq : i = m := by omega
                subst hieq; rw [Vector.getElem_push_eq]; exact (Lin.wfBelow_false _ _).mp (hp.mono (by omega))

theorem limbsMul_causal (w cw : Nat) {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := Both (Limbs k) (Limbs k)) (Out := Limbs (2 * k))
      (limbsMul w cw) := by
  let Sfalse : Spec F H (Both (Limbs k) (Limbs k)) (Limbs (2 * k)) :=
    { pre _ := False, post _ _ := True }
  have hv : Sfalse.Verified (limbsMul w cw) := by
    apply cwp_to_verified
    intro ab
    unfold limbsMul Sfalse
    have haux := limbsMulCarryAux_causal_triple (F := F) (H := H) w cw ab.1 ab.2 (2 * k) (Nat.le_refl _)
    vcgen [haux]
    all_goals (clear haux; split_cmode)
    all_goals grind
  exact hv.causal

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

private theorem evalShape_limbsZeroExtend_vec {k : Nat} (env : Env F) (v : Vector (Lin F) k) :
    ({ limbs := (limbsZeroExtend (⟨v⟩ : Limbs k (Lin F))).limbs.map (Lin.eval env) } : Limbs (2 * k) F) =
      limbsZeroExtend ({ limbs := v.map (Lin.eval env) } : Limbs k F) := by
  simpa only [evalShape_limbs] using evalShape_limbsZeroExtend env ⟨v⟩

theorem limbsMulModLazyWith_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : (limbsMulSpec (F := F) (H := H) w).RelocVerified mul')
    (hadd : (limbsAddSpec (F := F) (H := H) w).RelocVerified add') :
    (limbsMulModLazySpec (F := F) (H := H) w mLimbs).RelocVerified
      (limbsMulModLazyWith w mLimbs mul' add') := by
  apply cwp_to_relocVerified
  intro ⟨a, b⟩
  unfold limbsMulModLazyWith limbsMulModLazySpec
  dsimp only
  have hmAll := limbsBounded_all_eq_true hmBd
  have hmNe : (limbsToNat w mLimbs != 0) = true := by simp [bne_iff_ne, Nat.ne_of_gt hmPos]
  have hmNe0 : limbsToNat w mLimbs ≠ 0 := Nat.ne_of_gt hmPos
  have hmulS := hmul.spec
  have haddS := hadd.spec
  have hrb := assertLimbsRange_spec (F := F) (H := H) (k := k) hw
  sym =>
    vcgen [hmulS, haddS, hrb]
    · tactic => clear hmulS haddS hrb; split_cmode; simp [hmAll, hmNe]
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _
          exact genWf_of_limbs₂_map
            (fun _ av bv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else (limbsToNat w av * limbsToNat w bv) / limbsToNat w mLimbs)).limbs)
            (limbs_wfBelow_mono hpre.1 (by omega)) (limbs_wfBelow_mono hpre.2 (by omega))
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _ _
          exact genWf_of_limbs₂_map
            (fun _ av bv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else (limbsToNat w av * limbsToNat w bv) % limbsToNat w mLimbs)).limbs)
            (limbs_wfBelow_mono hpre.1 (by omega)) (limbs_wfBelow_mono hpre.2 (by omega))
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case complete =>
          rename_i hq _
          simp only [hq.2, hmNe0, ↓reduceIte]
          exact limbsBounded_natToLimbs hw _
        case causal.false | causal.true =>
          rename_i hq _
          exact limbs_wfBelow_mono hq (by omega)
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case complete =>
          rename_i hr _
          simp only [hr.2, hmNe0, ↓reduceIte]
          exact limbsBounded_natToLimbs hw _
        case causal.false | causal.true =>
          rename_i hr _
          exact limbs_wfBelow_mono hr (by omega)
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case sound => rename_i hpre _ _ _ _ _; exact hpre
        case complete => rename_i hpre _ _ _ _ _; exact ⟨hpre.1, trivial⟩
        case causal.false | causal.true =>
          rename_i hpre _ _ _ _ _
          exact ⟨limbs_wfBelow_mono hpre.1 (by omega), limbs_wfBelow_mono hpre.2 (by omega)⟩
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case sound => rename_i hqBd _ _; exact ⟨hqBd, by simpa [← evalShape_limbs, evalShape_limbsConst] using hmBd⟩
        case complete => rename_i hqBd _ _; exact ⟨⟨hqBd, by simpa [← evalShape_limbs, evalShape_limbsConst] using hmBd⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hq _ _ _ _
          exact ⟨limbs_wfBelow_mono hq (by omega), limbsConst_wfBelow mLimbs⟩
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case sound =>
          rename_i hrBd _ hQm
          simp only [limbsMulSpec] at hQm
          exact ⟨hQm.1, by rw [evalShape_limbsZeroExtend_vec]; exact limbsBounded_zeroExtend hrBd⟩
        case complete =>
          rename_i hrBd _ hQm
          simp only [limbsMulSpec] at hQm
          exact ⟨⟨hQm.1, by rw [evalShape_limbsZeroExtend_vec]; exact limbsBounded_zeroExtend hrBd⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hr _ _ _ hQm
          exact ⟨limbs_wfBelow_mono hQm (by omega), limbsZeroExtend_wfBelow (limbs_wfBelow_mono hr (by omega))⟩
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case complete =>
          rename_i hpre _ hq hr _ _ _ hQm hAdd
          let env : Env F := ‹Env F›
          simp only [limbsMulSpec, limbsAddSpec] at hQm hAdd
          have hqEval : evalShape (In := Limbs k) env ⟨qVec⟩ =
              natToLimbs k w ((limbsToNat w (evalShape (In := Limbs k) env a) *
                limbsToNat w (evalShape (In := Limbs k) env b)) / limbsToNat w mLimbs) := by
            simp only [env, evalShape_limbs, hq.2, hmNe0, ↓reduceIte]
          have hrEval : evalShape (In := Limbs k) env ⟨rVec⟩ =
              natToLimbs k w ((limbsToNat w (evalShape (In := Limbs k) env a) *
                limbsToNat w (evalShape (In := Limbs k) env b)) % limbsToNat w mLimbs) := by
            simp only [env, evalShape_limbs, hr.2, hmNe0, ↓reduceIte]
          have hqVal : limbsToNat w (evalShape (In := Limbs k) env ⟨qVec⟩) =
              (limbsToNat w (evalShape (In := Limbs k) env a) *
                limbsToNat w (evalShape (In := Limbs k) env b)) / limbsToNat w mLimbs := by
            rw [hqEval]; exact limbsToNat_natToLimbs hw hpre.2
          have hrVal : limbsToNat w (evalShape (In := Limbs k) env ⟨rVec⟩) =
              (limbsToNat w (evalShape (In := Limbs k) env a) *
                limbsToNat w (evalShape (In := Limbs k) env b)) % limbsToNat w mLimbs := by
            rw [hrEval]
            exact limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))
          have hSum := hAdd.2.2
          have hQm2 : limbsToNat w (evalShape (In := Limbs (2 * k)) env qmProd) =
              limbsToNat w (evalShape (In := Limbs k) env ⟨qVec⟩) * limbsToNat w mLimbs := by
            have h := hQm.2
            have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by
              simpa only [evalShape_limbs] using evalShape_limbsConst env mLimbs
            simpa only [env, evalShape_limbs, hmc] using h
          dsimp only [env] at hqVal hrVal hQm2
          simp only [evalShape_limbs] at hqVal hrVal hQm2
          rw [evalShape_limbsZeroExtend_vec, limbsToNat_zeroExtend, hQm2, hqVal, hrVal,
            Nat.mul_comm _ (limbsToNat w mLimbs), Nat.div_add_mod] at hSum
          have hProdLt : limbsToNat w (evalShape (In := Limbs k) env a) *
              limbsToNat w (evalShape (In := Limbs k) env b) < (2 ^ w) ^ (2 * k) := by
            have hpow : (2 ^ w) ^ (2 * k) = (2 ^ w) ^ k * (2 ^ w) ^ k := by rw [Nat.two_mul, Nat.pow_add]
            rw [hpow]; exact Nat.mul_lt_mul_of_lt_of_lt (limbsToNat_lt hpre.1.1) (limbsToNat_lt hpre.1.2)
          have hCarry0Nat : FieldModel.toNat (rhs.carry.eval env) = 0 := by
            by_contra hne
            have hge1 : 1 ≤ FieldModel.toNat (rhs.carry.eval env) := by omega
            have hbig : (2 ^ w) ^ (2 * k) ≤ FieldModel.toNat (rhs.carry.eval env) * (2 ^ w) ^ (2 * k) := by
              simpa using Nat.mul_le_mul_right ((2 ^ w) ^ (2 * k)) hge1
            dsimp only [env] at hProdLt hbig
            simp only [evalShape_limbs] at hProdLt
            omega
          simpa using FieldModel.toNat_eq_zero.mp hCarry0Nat
        case causal.true =>
          rename_i hAdd
          exact ⟨hAdd.2.1, by simp⟩
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case complete =>
          rename_i hpre _ hq hr _ _ hAb hQm hAdd hCarry0
          let env : Env F := ‹Env F›
          simp only [limbsMulSpec, limbsAddSpec, Lin.eval_zero] at hAb hQm hAdd hCarry0
          have hqEval : evalShape (In := Limbs k) env ⟨qVec⟩ =
              natToLimbs k w ((limbsToNat w (evalShape (In := Limbs k) env a) *
                limbsToNat w (evalShape (In := Limbs k) env b)) / limbsToNat w mLimbs) := by
            simp only [env, evalShape_limbs, hq.2, hmNe0, ↓reduceIte]
          have hrEval : evalShape (In := Limbs k) env ⟨rVec⟩ =
              natToLimbs k w ((limbsToNat w (evalShape (In := Limbs k) env a) *
                limbsToNat w (evalShape (In := Limbs k) env b)) % limbsToNat w mLimbs) := by
            simp only [env, evalShape_limbs, hr.2, hmNe0, ↓reduceIte]
          have hqVal : limbsToNat w (evalShape (In := Limbs k) env ⟨qVec⟩) =
              (limbsToNat w (evalShape (In := Limbs k) env a) *
                limbsToNat w (evalShape (In := Limbs k) env b)) / limbsToNat w mLimbs := by
            rw [hqEval]; exact limbsToNat_natToLimbs hw hpre.2
          have hrVal : limbsToNat w (evalShape (In := Limbs k) env ⟨rVec⟩) =
              (limbsToNat w (evalShape (In := Limbs k) env a) *
                limbsToNat w (evalShape (In := Limbs k) env b)) % limbsToNat w mLimbs := by
            rw [hrEval]
            exact limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))
          have hSum := hAdd.2.2
          have hQm2 : limbsToNat w (evalShape (In := Limbs (2 * k)) env qmProd) =
              limbsToNat w (evalShape (In := Limbs k) env ⟨qVec⟩) * limbsToNat w mLimbs := by
            have h := hQm.2
            have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by
              simpa only [evalShape_limbs] using evalShape_limbsConst env mLimbs
            simpa only [env, evalShape_limbs, hmc] using h
          dsimp only [env] at hqVal hrVal hQm2
          simp only [evalShape_limbs] at hqVal hrVal hQm2
          rw [hCarry0, FieldModel.toNat_zero, zero_mul, Nat.add_zero, evalShape_limbsZeroExtend_vec,
            limbsToNat_zeroExtend, hQm2, hqVal, hrVal, Nat.mul_comm _ (limbsToNat w mLimbs), Nat.div_add_mod] at hSum
          have hEq := (limbs_eq_natToLimbs hAb.1).trans
            ((congrArg (natToLimbs (2 * k) w) (hAb.2.trans hSum.symm)).trans (limbs_eq_natToLimbs hAdd.1).symm)
          simpa [evalShape_limbs] using congrArg Limbs.limbs hEq
        case causal.false | causal.true =>
          rename_i hAb _ hAdd _
          exact ⟨limbs_wfBelow_mono hAb (by omega), limbs_wfBelow_mono hAdd.1 (by omega)⟩
    · tactic =>
        clear hmulS haddS hrb; split_cmode
        case sound | complete =>
          rename_i hqBd hrBd hAb hQm hAdd hCarry0 hEq
          let env : Env F := ‹Env F›
          simp only [limbsMulSpec, limbsAddSpec, Lin.eval_zero] at hAb hQm hAdd hCarry0
          refine ⟨hqBd, hrBd, ?_⟩
          have hSum := hAdd.2.2
          rw [hCarry0, FieldModel.toNat_zero, zero_mul, Nat.add_zero, evalShape_limbsZeroExtend_vec,
            limbsToNat_zeroExtend] at hSum
          have hQm2 : limbsToNat w (evalShape (In := Limbs (2 * k)) env qmProd) =
              limbsToNat w (evalShape (In := Limbs k) env ⟨qVec⟩) * limbsToNat w mLimbs := by
            have h := hQm.2
            have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by
              simpa only [evalShape_limbs] using evalShape_limbsConst env mLimbs
            simpa only [env, evalShape_limbs, hmc] using h
          dsimp only [env] at hQm2
          simp only [evalShape_limbs] at hQm2
          rw [← hAb.2, hEq, hSum, hQm2]
        case causal.false | causal.true =>
          rename_i hq hr _ _ _ _ _ _ _
          exact ⟨limbs_wfBelow_mono hq (by omega), limbs_wfBelow_mono hr (by omega)⟩

theorem limbsMulModLazy_relocVerified {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsMulModLazySpec (F := F) (H := H) w mLimbs).RelocVerified
      (limbsMulModLazy (F := F) (H := H) (k := k) w cw mLimbs) := by
  have hw : 2 ^ w ≤ FieldModel.modulus F := by
    have : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ w); omega
  exact limbsMulModLazyWith_relocVerified hw hmBd hmPos
    (limbsMul_relocVerified hw1 hcw hmod) (limbsAdd_relocVerified hAddMod)
theorem limbsMulModWith_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : (limbsMulSpec (F := F) (H := H) w).RelocVerified mul')
    (hadd : (limbsAddSpec (F := F) (H := H) w).RelocVerified add') :
    (limbsMulModSpec (F := F) (H := H) w mLimbs).RelocVerified
      (limbsMulModWith w mLimbs mul' add') := by
  apply cwp_to_relocVerified
  intro ⟨a, b⟩
  unfold limbsMulModWith limbsMulModSpec
  dsimp only
  have hmAll := limbsBounded_all_eq_true hmBd
  have hmNe : (limbsToNat w mLimbs != 0) = true := by simp [bne_iff_ne, Nat.ne_of_gt hmPos]
  have hmNe0 : limbsToNat w mLimbs ≠ 0 := Nat.ne_of_gt hmPos
  have hmulS := hmul.spec
  have haddS := hadd.spec
  have hrb := assertLimbsRange_spec (F := F) (H := H) (k := k) hw
  have hlt := assertLimbsLessThanConst_spec (F := F) (H := H) hw hmBd
  sym =>
    vcgen [hmulS, haddS, hrb, hlt]
    · tactic => clear hmulS haddS hrb hlt; split_cmode; simp [hmAll, hmNe, hw]
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _
          exact genWf_of_limbs₂_map
            (fun _ av bv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else (limbsToNat w av * limbsToNat w bv) / limbsToNat w mLimbs)).limbs)
            (limbs_wfBelow_mono hpre.1 (by omega)) (limbs_wfBelow_mono hpre.2 (by omega))
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _ _
          exact genWf_of_limbs₂_map
            (fun _ av bv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else (limbsToNat w av * limbsToNat w bv) % limbsToNat w mLimbs)).limbs)
            (limbs_wfBelow_mono hpre.1 (by omega)) (limbs_wfBelow_mono hpre.2 (by omega))
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case complete =>
          rename_i hq _
          simp only [hq.2, hmNe0, ↓reduceIte]
          exact limbsBounded_natToLimbs hw _
        case causal.false | causal.true =>
          rename_i hq _
          exact limbs_wfBelow_mono hq (by omega)
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case complete =>
          rename_i hr _
          simp only [hr.2, hmNe0, ↓reduceIte]
          exact limbsBounded_natToLimbs hw _
        case causal.false | causal.true =>
          rename_i hr _
          exact limbs_wfBelow_mono hr (by omega)
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case sound => rename_i hrBd; exact hrBd
        case complete =>
          rename_i hr _ hrBd
          refine ⟨hrBd, ?_⟩
          simp only [hr.2, hmNe0, ↓reduceIte]
          rw [limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))]
          exact Nat.mod_lt _ hmPos
        case causal.false | causal.true =>
          rename_i hr _ _
          exact limbs_wfBelow_mono hr (by omega)
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case sound => rename_i hpre _ _ _ _ _ _; exact hpre
        case complete => rename_i hpre _ _ _ _ _ _; exact ⟨hpre.1, trivial⟩
        case causal.false | causal.true =>
          rename_i hpre _ _ _ _ _ _
          exact ⟨limbs_wfBelow_mono hpre.1 (by omega), limbs_wfBelow_mono hpre.2 (by omega)⟩
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case sound => rename_i hqBd _ _ _; exact ⟨hqBd, by simpa [← evalShape_limbs, evalShape_limbsConst] using hmBd⟩
        case complete => rename_i hqBd _ _ _; exact ⟨⟨hqBd, by simpa [← evalShape_limbs, evalShape_limbsConst] using hmBd⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hq _ _ _ _ _
          exact ⟨limbs_wfBelow_mono hq (by omega), limbsConst_wfBelow mLimbs⟩
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case sound =>
          rename_i hrBd _ _ hQm
          simp only [limbsMulSpec] at hQm
          exact ⟨hQm.1, by rw [evalShape_limbsZeroExtend_vec]; exact limbsBounded_zeroExtend hrBd⟩
        case complete =>
          rename_i hrBd _ _ hQm
          simp only [limbsMulSpec] at hQm
          exact ⟨⟨hQm.1, by rw [evalShape_limbsZeroExtend_vec]; exact limbsBounded_zeroExtend hrBd⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hr _ _ _ _ hQm
          exact ⟨limbs_wfBelow_mono hQm (by omega), limbsZeroExtend_wfBelow (limbs_wfBelow_mono hr (by omega))⟩
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case complete =>
          rename_i hpre _ hq hr _ _ _ _ hQm hAdd
          let env : Env F := ‹Env F›
          simp only [limbsMulSpec, limbsAddSpec] at hQm hAdd
          have hqEval : evalShape (In := Limbs k) env ⟨qVec⟩ =
              natToLimbs k w ((limbsToNat w (evalShape (In := Limbs k) env a) *
                limbsToNat w (evalShape (In := Limbs k) env b)) / limbsToNat w mLimbs) := by
            simp only [env, evalShape_limbs, hq.2, hmNe0, ↓reduceIte]
          have hrEval : evalShape (In := Limbs k) env ⟨rVec⟩ =
              natToLimbs k w ((limbsToNat w (evalShape (In := Limbs k) env a) *
                limbsToNat w (evalShape (In := Limbs k) env b)) % limbsToNat w mLimbs) := by
            simp only [env, evalShape_limbs, hr.2, hmNe0, ↓reduceIte]
          have hqVal : limbsToNat w (evalShape (In := Limbs k) env ⟨qVec⟩) =
              (limbsToNat w (evalShape (In := Limbs k) env a) *
                limbsToNat w (evalShape (In := Limbs k) env b)) / limbsToNat w mLimbs := by
            rw [hqEval]; exact limbsToNat_natToLimbs hw hpre.2
          have hrVal : limbsToNat w (evalShape (In := Limbs k) env ⟨rVec⟩) =
              (limbsToNat w (evalShape (In := Limbs k) env a) *
                limbsToNat w (evalShape (In := Limbs k) env b)) % limbsToNat w mLimbs := by
            rw [hrEval]
            exact limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))
          have hSum := hAdd.2.2
          have hQm2 : limbsToNat w (evalShape (In := Limbs (2 * k)) env qmProd) =
              limbsToNat w (evalShape (In := Limbs k) env ⟨qVec⟩) * limbsToNat w mLimbs := by
            have h := hQm.2
            have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by
              simpa only [evalShape_limbs] using evalShape_limbsConst env mLimbs
            simpa only [env, evalShape_limbs, hmc] using h
          dsimp only [env] at hqVal hrVal hQm2
          simp only [evalShape_limbs] at hqVal hrVal hQm2
          rw [evalShape_limbsZeroExtend_vec, limbsToNat_zeroExtend, hQm2, hqVal, hrVal,
            Nat.mul_comm _ (limbsToNat w mLimbs), Nat.div_add_mod] at hSum
          have hProdLt : limbsToNat w (evalShape (In := Limbs k) env a) *
              limbsToNat w (evalShape (In := Limbs k) env b) < (2 ^ w) ^ (2 * k) := by
            have hpow : (2 ^ w) ^ (2 * k) = (2 ^ w) ^ k * (2 ^ w) ^ k := by rw [Nat.two_mul, Nat.pow_add]
            rw [hpow]; exact Nat.mul_lt_mul_of_lt_of_lt (limbsToNat_lt hpre.1.1) (limbsToNat_lt hpre.1.2)
          have hCarry0Nat : FieldModel.toNat (rhs.carry.eval env) = 0 := by
            by_contra hne
            have hge1 : 1 ≤ FieldModel.toNat (rhs.carry.eval env) := by omega
            have hbig : (2 ^ w) ^ (2 * k) ≤ FieldModel.toNat (rhs.carry.eval env) * (2 ^ w) ^ (2 * k) := by
              simpa using Nat.mul_le_mul_right ((2 ^ w) ^ (2 * k)) hge1
            dsimp only [env] at hProdLt hbig
            simp only [evalShape_limbs] at hProdLt
            omega
          simpa using FieldModel.toNat_eq_zero.mp hCarry0Nat
        case causal.true =>
          rename_i hAdd
          exact ⟨hAdd.2.1, by simp⟩
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case complete =>
          rename_i hpre _ hq hr _ _ _ hAb hQm hAdd hCarry0
          let env : Env F := ‹Env F›
          simp only [limbsMulSpec, limbsAddSpec, Lin.eval_zero] at hAb hQm hAdd hCarry0
          have hqEval : evalShape (In := Limbs k) env ⟨qVec⟩ =
              natToLimbs k w ((limbsToNat w (evalShape (In := Limbs k) env a) *
                limbsToNat w (evalShape (In := Limbs k) env b)) / limbsToNat w mLimbs) := by
            simp only [env, evalShape_limbs, hq.2, hmNe0, ↓reduceIte]
          have hrEval : evalShape (In := Limbs k) env ⟨rVec⟩ =
              natToLimbs k w ((limbsToNat w (evalShape (In := Limbs k) env a) *
                limbsToNat w (evalShape (In := Limbs k) env b)) % limbsToNat w mLimbs) := by
            simp only [env, evalShape_limbs, hr.2, hmNe0, ↓reduceIte]
          have hqVal : limbsToNat w (evalShape (In := Limbs k) env ⟨qVec⟩) =
              (limbsToNat w (evalShape (In := Limbs k) env a) *
                limbsToNat w (evalShape (In := Limbs k) env b)) / limbsToNat w mLimbs := by
            rw [hqEval]; exact limbsToNat_natToLimbs hw hpre.2
          have hrVal : limbsToNat w (evalShape (In := Limbs k) env ⟨rVec⟩) =
              (limbsToNat w (evalShape (In := Limbs k) env a) *
                limbsToNat w (evalShape (In := Limbs k) env b)) % limbsToNat w mLimbs := by
            rw [hrEval]
            exact limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))
          have hSum := hAdd.2.2
          have hQm2 : limbsToNat w (evalShape (In := Limbs (2 * k)) env qmProd) =
              limbsToNat w (evalShape (In := Limbs k) env ⟨qVec⟩) * limbsToNat w mLimbs := by
            have h := hQm.2
            have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by
              simpa only [evalShape_limbs] using evalShape_limbsConst env mLimbs
            simpa only [env, evalShape_limbs, hmc] using h
          dsimp only [env] at hqVal hrVal hQm2
          simp only [evalShape_limbs] at hqVal hrVal hQm2
          rw [hCarry0, FieldModel.toNat_zero, zero_mul, Nat.add_zero, evalShape_limbsZeroExtend_vec,
            limbsToNat_zeroExtend, hQm2, hqVal, hrVal, Nat.mul_comm _ (limbsToNat w mLimbs), Nat.div_add_mod] at hSum
          have hEq := (limbs_eq_natToLimbs hAb.1).trans
            ((congrArg (natToLimbs (2 * k) w) (hAb.2.trans hSum.symm)).trans (limbs_eq_natToLimbs hAdd.1).symm)
          simpa [evalShape_limbs] using congrArg Limbs.limbs hEq
        case causal.false | causal.true =>
          rename_i hAb _ hAdd _
          exact ⟨limbs_wfBelow_mono hAb (by omega), limbs_wfBelow_mono hAdd.1 (by omega)⟩
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case sound | complete =>
          rename_i hqBd hrBd hrLt hAb hQm hAdd hCarry0 hEq
          let env : Env F := ‹Env F›
          simp only [limbsMulSpec, limbsAddSpec, Lin.eval_zero] at hAb hQm hAdd hCarry0
          have hSum := hAdd.2.2
          rw [hCarry0, FieldModel.toNat_zero, zero_mul, Nat.add_zero, evalShape_limbsZeroExtend_vec,
            limbsToNat_zeroExtend] at hSum
          have hQm2 : limbsToNat w (evalShape (In := Limbs (2 * k)) env qmProd) =
              limbsToNat w (evalShape (In := Limbs k) env ⟨qVec⟩) * limbsToNat w mLimbs := by
            have h := hQm.2
            have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by
              simpa only [evalShape_limbs] using evalShape_limbsConst env mLimbs
            simpa only [env, evalShape_limbs, hmc] using h
          have hEuc : limbsToNat w (evalShape (In := Limbs k) env a) * limbsToNat w (evalShape (In := Limbs k) env b) =
              limbsToNat w (evalShape (In := Limbs k) env ⟨qVec⟩) * limbsToNat w mLimbs +
              limbsToNat w (evalShape (In := Limbs k) env ⟨rVec⟩) := by
            dsimp only [env] at hQm2 ⊢
            simp only [evalShape_limbs] at hQm2 ⊢
            rw [← hAb.2, hEq, hSum, hQm2]
          dsimp only [env] at hEuc
          simp only [evalShape_limbs] at hEuc
          refine ⟨hqBd, hrBd, ?_, ?_⟩
          · rw [hEuc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrLt]
          · rw [hEuc, Nat.add_comm (_ * _), Nat.mul_comm (_ : Nat) (limbsToNat w mLimbs),
              Nat.add_mul_div_left _ _ hmPos, Nat.div_eq_of_lt hrLt, Nat.zero_add]
        case causal.false | causal.true =>
          rename_i hq hr _ _ _ _ _ _ _ _
          exact ⟨limbs_wfBelow_mono hq (by omega), limbs_wfBelow_mono hr (by omega)⟩

theorem limbsMulModWith_causal (w : Nat) {k : Nat} (mLimbs : Limbs k F)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : GadgetCausal (In := Both (Limbs k) (Limbs k)) (Out := Limbs (2 * k)) mul')
    (hadd : GadgetCausal (In := Both (Limbs (2 * k)) (Limbs (2 * k))) (Out := LimbsAddOut (2 * k)) add') :
    GadgetCausal (In := Both (Limbs k) (Limbs k)) (Out := LimbsMulModOut k)
      (limbsMulModWith w mLimbs mul' add') := by
  let Sfalse : Spec F H (Both (Limbs k) (Limbs k)) (LimbsMulModOut k) :=
    { pre _ := False, post _ _ := True }
  have hv : Sfalse.Verified (limbsMulModWith w mLimbs mul' add') := by
    have hVmul : (Spec.mk (F := F) (H := H) (In := Both (Limbs k) (Limbs k)) (Out := Limbs (2 * k))
        (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified mul' :=
      ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, hmul⟩
    have hVadd : (Spec.mk (F := F) (H := H) (In := Both (Limbs (2 * k)) (Limbs (2 * k)))
        (Out := LimbsAddOut (2 * k)) (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified add' :=
      ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, hadd⟩
    have hVrng : (Spec.mk (F := F) (H := H) (In := Limbs k) (Out := UnitShape)
        (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified (assertLimbsRange w) :=
      ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, assertLimbsRange_causal w⟩
    have hVlt : (Spec.mk (F := F) (H := H) (In := Limbs k) (Out := UnitShape)
        (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified (assertLimbsLessThanConst w mLimbs) :=
      ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, assertLimbsLessThanConst_causal w mLimbs⟩
    have hVeq (a b : Limbs (2 * k) (Lin F))
        (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
        Std.WP.Triple (assertLimbsEq a b) _ post eposts :=
      (assertLimbsEq_relocVerified (F := F) (H := H) (k := 2 * k)).spec (a, b) post eposts
    apply cwp_to_verified
    intro ⟨a, b⟩
    unfold limbsMulModWith Sfalse
    dsimp only
    have hMul := hVmul.spec
    have hAdd := hVadd.spec
    have hRng := hVrng.spec
    have hLt := hVlt.spec
    sym =>
      vcgen [hMul, hAdd, hRng, hLt, hVeq]
      · tactic => clear hMul hAdd hRng hLt hVeq hVmul hVadd hVrng hVlt; split_cmode; grind
      · tactic =>
          clear hMul hAdd hRng hLt hVeq hVmul hVadd hVrng hVlt; split_cmode
          case causal.true => grind
          case causal.false =>
            rename_i hpre _
            exact genWf_of_limbs₂_map
              (fun _ av bv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else (limbsToNat w av * limbsToNat w bv) / limbsToNat w mLimbs)).limbs)
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.1 i hi).mono (by omega)))
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.2 i hi).mono (by omega)))
      · tactic =>
          clear hMul hAdd hRng hLt hVeq hVmul hVadd hVrng hVlt; split_cmode
          case causal.true => grind
          case causal.false =>
            rename_i hpre _ _
            exact genWf_of_limbs₂_map
              (fun _ av bv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else (limbsToNat w av * limbsToNat w bv) % limbsToNat w mLimbs)).limbs)
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.1 i hi).mono (by omega)))
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.2 i hi).mono (by omega)))
      · tactic =>
          clear hMul hAdd hRng hLt hVeq hVmul hVadd hVrng hVlt; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hq _
            exact ⟨rfl, fun i hi => (Lin.wfBelow_false _ _).mp ((hq i hi).mono (by omega))⟩
      · tactic =>
          clear hMul hAdd hRng hLt hVeq hVmul hVadd hVrng hVlt; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hr _
            exact ⟨rfl, fun i hi => (Lin.wfBelow_false _ _).mp ((hr i hi).mono (by omega))⟩
      · tactic =>
          clear hMul hAdd hRng hLt hVeq hVmul hVadd hVrng hVlt; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hr _ _
            exact ⟨rfl, fun i hi => (Lin.wfBelow_false _ _).mp ((hr i hi).mono (by omega))⟩
      · tactic =>
          clear hMul hAdd hRng hLt hVeq hVmul hVadd hVrng hVlt; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hpre _ _ _ _ _ _
            exact ⟨rfl, fun i hi => (hpre.2.1 i hi).mono (by omega), fun i hi => (hpre.2.2 i hi).mono (by omega)⟩
      · tactic =>
          clear hMul hAdd hRng hLt hVeq hVmul hVadd hVrng hVlt; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hq _ _ _ _ _
            refine ⟨rfl, fun i hi => (Lin.wfBelow_false _ _).mp ((hq i hi).mono (by omega)), fun i hi => ?_⟩
            simp [limbsConst, Vector.getElem_map]
      · tactic =>
          clear hMul hAdd hRng hLt hVeq hVmul hVadd hVrng hVlt; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hr _ _ _ _ hqm
            refine ⟨rfl, hqm.2, fun i hi => ?_⟩
            simp only [limbsZeroExtend, Vector.getElem_ofFn]
            split_ifs with hlt
            · exact (Lin.wfBelow_false _ _).mp ((hr i hlt).mono (by omega))
            · trivial
      · tactic => clear hMul hAdd hRng hLt hVeq hVmul hVadd hVrng hVlt; split_cmode; all_goals grind
      · tactic =>
          clear hMul hAdd hRng hLt hVeq hVmul hVadd hVrng hVlt; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hAb _ hAdd _
            exact ⟨fun i hi => (Lin.wfBelow_false _ _).mpr ((hAb.2 i hi).mono (by omega)),
              fun i hi => (Lin.wfBelow_false _ _).mpr ((hAdd.2.1 i hi).mono (by omega))⟩
      · tactic =>
          clear hMul hAdd hRng hLt hVeq hVmul hVadd hVrng hVlt; split_cmode
          case causal.true => grind
          case causal.false =>
            rename_i hq hr _ _ _ _ _ _ _ _
            exact ⟨rfl, fun i hi => (Lin.wfBelow_false _ _).mp ((hq i hi).mono (by omega)),
              fun i hi => (Lin.wfBelow_false _ _).mp ((hr i hi).mono (by omega))⟩
  exact hv.causal

theorem limbsMulMod_relocVerified {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsMulModSpec (F := F) (H := H) w mLimbs).RelocVerified
      (limbsMulMod (F := F) (H := H) (k := k) w cw mLimbs) := by
  have hw : 2 ^ w ≤ FieldModel.modulus F := by
    have : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ w); omega
  exact limbsMulModWith_relocVerified hw hmBd hmPos
    (limbsMul_relocVerified hw1 hcw hmod) (limbsAdd_relocVerified hAddMod)
theorem limbsMulMod_causal (w cw : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Both (Limbs k) (Limbs k)) (Out := LimbsMulModOut k)
      (limbsMulMod w cw mLimbs) :=
  limbsMulModWith_causal w mLimbs (limbsMul_causal w cw) (limbsAdd_causal w)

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
  apply cwp_to_relocVerified
  intro bits
  unfold limbsOfBits limbsOfBitsSpec
  sym =>
    vcgen
    · tactic => split_cmode; exact decide_eq_true hw
    · tactic =>
        split_cmode
        case sound | complete =>
          rename_i env hpre _
          have hbool : ∀ i : Fin (k * w), IsBool (bits[i].eval env) := by
            intro i
            first
            | simpa using hpre i
            | simpa using hpre.1 i
          have hnat : limbsToNat w (evalShape (In := Limbs k) env (limbsOfBitsLin k w bits)) =
              bitsToNat (bits.map (Lin.eval env)) := by
            unfold limbsToNat; rw [evalShape_limbs]
            exact bitsPrefixNat_of_limbsOfBitsLin hw env bits hbool k (Nat.le_refl k)
          have hbd : limbsBounded w (evalShape (In := Limbs k) env (limbsOfBitsLin k w bits)) := by
            intro i hi
            simp only [evalShape_limbs, Vector.getElem_map, limbsOfBitsLin, Vector.getElem_ofFn,
              Lin.eval_compact, FieldModel.primeField_toNat]
            have hslice_bool : ∀ j : Fin w, IsBool ((limbBitsSlice k w bits ⟨i, hi⟩)[j].eval env) := by
              intro j; simpa [limbBitsSlice] using hbool ⟨i * w + j.val, limbSlice_idx_lt hi j.isLt⟩
            have heval := fromBitsLin_eval env (limbBitsSlice k w bits ⟨i, hi⟩) hslice_bool
            have hlt_pow : bitsToNat ((limbBitsSlice k w bits ⟨i, hi⟩).map (Lin.eval env)) < 2 ^ w :=
              bitsToNat_lt _
            rw [heval, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlt_pow hw)]
            exact hlt_pow
          refine ⟨hbd, hnat, ?_⟩
          simpa only [evalShape_limbs] using (limbs_eq_natToLimbs hbd).trans (congrArg (natToLimbs k w) hnat)
        case causal.false | causal.true =>
          rename_i hpre _
          intro i hi
          simp only [limbsOfBitsLin, Vector.getElem_ofFn]
          exact Lin.wfBelow_compact (fromBitsLin_wfBelow
            (limbBitsSlice_wfBelow (fun j hj => (hpre j hj).mono (by omega)) ⟨i, hi⟩))

@[spec] theorem limbsOfBits_spec (k w : Nat) (hw : 2 ^ w ≤ FieldModel.modulus F)
    (bits : Vector (Lin F) (k * w))
    (post : Limbs k (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (limbsOfBits (H := H) k w bits)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env => ∀ i : Fin (k * w), IsBool (bits[i].eval env)
          | .causal noPub => ∀ (i : Nat) (hi : i < k * w), bits[i].wfBelow noPub n) ∧
        ∀ (out : Limbs k (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                limbsBounded w (evalShape (In := Limbs k) env out) ∧
                limbsToNat w (evalShape (In := Limbs k) env out) = bitsToNat (bits.map (Lin.eval env)) ∧
                evalShape (In := Limbs k) env out = natToLimbs k w (bitsToNat (bits.map (Lin.eval env)))
            | .causal noPub => AllWires.all (Lin.wfBelow noPub m) out) →
          post out mode m)
      post eposts := by
  have ht := (limbsOfBits_relocVerified (F := F) (H := H) k w hw).spec bits post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨by simpa [limbsOfBitsSpec] using hpre,
      fun r m hnm hr => hcont r m hnm (by simpa [limbsOfBitsSpec] using hr)⟩
  | complete _ _ =>
      exact ⟨⟨by simpa [limbsOfBitsSpec] using hpre, trivial⟩,
        fun r m hnm hr => hcont r m hnm (by simpa [limbsOfBitsSpec] using hr)⟩
  | causal _ => exact ⟨hpre, hcont⟩

theorem limbsOfBits_causal (k w : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec (k * w)) (Out := Limbs k) (limbsOfBits k w) := by
  intro n bits hbits
  simp only [limbsOfBits, opsCausal_scope, output_scope, size_scope,
    opsCausal_bind_guard, output_bind_guard, size_bind_guard, opsCausal_pure,
    Circuit.output_pure, Circuit.size_pure, Nat.add_zero, true_and]
  intro i hi
  simp only [limbsOfBitsLin, Vector.getElem_ofFn]
  exact (Lin.wfBelow_compact (noPub := false) (fromBitsLin_wfBelow (noPub := false)
    (limbBitsSlice_wfBelow (noPub := false) (fun j hj => ⟨trivial, hbits j hj⟩) ⟨i, hi⟩))).2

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

theorem limbsToFieldGadget_relocVerified (w : Nat) {k : Nat} :
    (limbsToFieldSpec (F := F) (H := H) (k := k) w).RelocVerified (limbsToFieldGadget w) := by
  apply cwp_to_relocVerified
  intro x
  unfold limbsToFieldGadget limbsToFieldSpec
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

theorem fieldToLimbs_relocVerified (k w fullBits : Nat) (hle : fullBits ≤ k * w)
    (hFull : FieldModel.modulus F ≤ 2 ^ fullBits) (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (fieldToLimbsSpec (F := F) (H := H) k w).RelocVerified (fieldToLimbs k w fullBits hle) := by
  apply cwp_to_relocVerified
  intro x
  unfold fieldToLimbs fieldToLimbsSpec
  have htb := (toBitsCanonical_relocVerified (F := F) (H := H) fullBits hFull).spec x
  have hlob := limbsOfBits_spec (F := F) (H := H) k w hw
  sym =>
    vcgen [htb, hlob]
    · tactic => clear htb hlob; split_cmode; all_goals grind [toBitsStrictModulusSpec]
    · tactic =>
        clear htb hlob
        split_cmode
        case sound | complete =>
          rename_i env _ hbits
          simp only [toBitsStrictModulusSpec] at hbits
          intro i
          simp only [padded, Fin.getElem_fin, Vector.getElem_ofFn]
          split_ifs with hi
          · simpa using hbits.1 ⟨i.val, hi⟩
          · exact Or.inl (Lin.eval_zero env)
        case causal.false | causal.true =>
          rename_i _ hbits
          intro i hi
          dsimp only [padded]
          rw [Vector.getElem_ofFn]
          split_ifs with hlt
          · exact hbits i hlt
          · simp
    · tactic =>
        clear htb hlob
        split_cmode
        case sound | complete =>
          rename_i env _ hbits hof
          simp only [toBitsStrictModulusSpec] at hbits
          have hpad_map : padded.map (Lin.eval env) =
              Vector.ofFn fun i : Fin (k * w) =>
                if h : i.val < fullBits then (Vector.map (Lin.eval env) bits)[i.val] else 0 := by
            apply Vector.ext; intro i hi
            by_cases hi' : i < fullBits <;> simp [padded, hi']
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
  post x out :=
    limbsBounded w out ∧
    limbsToNat w out = limbsToNat w x % limbsToNat w mLimbs

theorem limbsReduceWith_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : (limbsMulSpec (F := F) (H := H) w).RelocVerified mul')
    (hadd : (limbsAddSpec (F := F) (H := H) w).RelocVerified add') :
    (limbsReduceSpec (F := F) (H := H) w mLimbs).RelocVerified
      (limbsReduceWith w mLimbs mul' add') := by
  apply cwp_to_relocVerified
  intro x
  unfold limbsReduceWith limbsReduceSpec
  have hmAll := limbsBounded_all_eq_true hmBd
  have hmNe : (limbsToNat w mLimbs != 0) = true := by simp [bne_iff_ne, Nat.ne_of_gt hmPos]
  have hmNe0 : limbsToNat w mLimbs ≠ 0 := Nat.ne_of_gt hmPos
  have hmulS := hmul.spec
  have haddS := hadd.spec
  have hrb := assertLimbsRange_spec (F := F) (H := H) (k := k) hw
  have hlt := assertLimbsLessThanConst_spec (F := F) (H := H) hw hmBd
  sym =>
    vcgen [hmulS, haddS, hrb, hlt]
    · tactic => clear hmulS haddS hrb hlt; split_cmode; simp [hmAll, hmNe, hw]
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _
          exact genWf_of_limbs_map
            (fun _ xv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else limbsToNat w xv / limbsToNat w mLimbs)).limbs)
            (limbs_wfBelow_mono hpre (by omega))
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _ _
          exact genWf_of_limbs_map
            (fun _ xv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else limbsToNat w xv % limbsToNat w mLimbs)).limbs)
            (limbs_wfBelow_mono hpre (by omega))
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case complete =>
          rename_i hq _
          dsimp only [q]
          simp only [hq.2, mNat, hmNe0, ↓reduceIte]
          exact limbsBounded_natToLimbs hw _
        case causal.false | causal.true =>
          rename_i hq _
          exact limbs_wfBelow_mono hq (by omega)
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case complete =>
          rename_i hr _
          dsimp only [r]
          simp only [hr.2, mNat, hmNe0, ↓reduceIte]
          exact limbsBounded_natToLimbs hw _
        case causal.false | causal.true =>
          rename_i hr _
          exact limbs_wfBelow_mono hr (by omega)
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case sound => rename_i hrBd; exact hrBd
        case complete =>
          rename_i hr _ hrBd
          refine ⟨hrBd, ?_⟩
          dsimp only [r]
          simp only [hr.2, mNat, hmNe0, ↓reduceIte]
          rw [limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))]
          exact Nat.mod_lt _ hmPos
        case causal.false | causal.true =>
          rename_i hr _ _
          exact limbs_wfBelow_mono hr (by omega)
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case sound => rename_i hqBd _ _; exact ⟨hqBd, by simpa [← evalShape_limbs, evalShape_limbsConst] using hmBd⟩
        case complete => rename_i hqBd _ _; exact ⟨⟨hqBd, by simpa [← evalShape_limbs, evalShape_limbsConst] using hmBd⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hq _ _ _ _
          exact ⟨limbs_wfBelow_mono hq (by omega), limbsConst_wfBelow mLimbs⟩
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case sound =>
          rename_i hrBd _ hQm
          simp only [limbsMulSpec] at hQm
          exact ⟨hQm.1, by rw [evalShape_limbsZeroExtend_vec]; exact limbsBounded_zeroExtend hrBd⟩
        case complete =>
          rename_i hrBd _ hQm
          simp only [limbsMulSpec] at hQm
          exact ⟨⟨hQm.1, by rw [evalShape_limbsZeroExtend_vec]; exact limbsBounded_zeroExtend hrBd⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hr _ _ _ hQm
          exact ⟨limbs_wfBelow_mono hQm (by omega), limbsZeroExtend_wfBelow (limbs_wfBelow_mono hr (by omega))⟩
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case complete =>
          rename_i hpre _ hq hr _ _ _ hQm hAdd
          let env : Env F := ‹Env F›
          simp only [limbsMulSpec, limbsAddSpec] at hQm hAdd
          have hqEval : evalShape (In := Limbs k) env ⟨qVec⟩ =
              natToLimbs k w (limbsToNat w (evalShape (In := Limbs k) env x) / limbsToNat w mLimbs) := by
            simp only [env, evalShape_limbs, hq.2, mNat, hmNe0, ↓reduceIte]
          have hrEval : evalShape (In := Limbs k) env ⟨rVec⟩ =
              natToLimbs k w (limbsToNat w (evalShape (In := Limbs k) env x) % limbsToNat w mLimbs) := by
            simp only [env, evalShape_limbs, hr.2, mNat, hmNe0, ↓reduceIte]
          have hxLt := limbsToNat_lt hpre.1
          have hqVal : limbsToNat w (evalShape (In := Limbs k) env ⟨qVec⟩) =
              limbsToNat w (evalShape (In := Limbs k) env x) / limbsToNat w mLimbs := by
            rw [hqEval]; exact limbsToNat_natToLimbs hw (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hxLt)
          have hrVal : limbsToNat w (evalShape (In := Limbs k) env ⟨rVec⟩) =
              limbsToNat w (evalShape (In := Limbs k) env x) % limbsToNat w mLimbs := by
            rw [hrEval]
            exact limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))
          have hSum := hAdd.2.2
          have hQm2 : limbsToNat w (evalShape (In := Limbs (2 * k)) env qmProd) =
              limbsToNat w (evalShape (In := Limbs k) env ⟨qVec⟩) * limbsToNat w mLimbs := by
            have h := hQm.2
            have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by
              simpa only [evalShape_limbs] using evalShape_limbsConst env mLimbs
            simpa only [env, evalShape_limbs, hmc] using h
          dsimp only [env] at hqVal hrVal hQm2
          simp only [evalShape_limbs] at hqVal hrVal hQm2
          rw [evalShape_limbsZeroExtend_vec, limbsToNat_zeroExtend, hQm2, hqVal, hrVal,
            Nat.mul_comm _ (limbsToNat w mLimbs), Nat.div_add_mod] at hSum
          have hxLt2k : limbsToNat w (evalShape (In := Limbs k) env x) < (2 ^ w) ^ (2 * k) :=
            Nat.lt_of_lt_of_le hxLt (Nat.pow_le_pow_right (Nat.two_pow_pos w) (by omega))
          have hCarry0Nat : FieldModel.toNat (rhs.carry.eval env) = 0 := by
            by_contra hne
            have hge1 : 1 ≤ FieldModel.toNat (rhs.carry.eval env) := by omega
            have hbig : (2 ^ w) ^ (2 * k) ≤ FieldModel.toNat (rhs.carry.eval env) * (2 ^ w) ^ (2 * k) := by
              simpa using Nat.mul_le_mul_right ((2 ^ w) ^ (2 * k)) hge1
            dsimp only [env] at hxLt2k hbig
            simp only [evalShape_limbs] at hxLt2k
            omega
          simpa using FieldModel.toNat_eq_zero.mp hCarry0Nat
        case causal.true =>
          rename_i hAdd
          exact ⟨hAdd.2.1, by simp⟩
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case complete =>
          rename_i hpre _ hq hr _ _ _ hQm hAdd hCarry0
          let env : Env F := ‹Env F›
          simp only [limbsMulSpec, limbsAddSpec, Lin.eval_zero] at hQm hAdd hCarry0
          have hqEval : evalShape (In := Limbs k) env ⟨qVec⟩ =
              natToLimbs k w (limbsToNat w (evalShape (In := Limbs k) env x) / limbsToNat w mLimbs) := by
            simp only [env, evalShape_limbs, hq.2, mNat, hmNe0, ↓reduceIte]
          have hrEval : evalShape (In := Limbs k) env ⟨rVec⟩ =
              natToLimbs k w (limbsToNat w (evalShape (In := Limbs k) env x) % limbsToNat w mLimbs) := by
            simp only [env, evalShape_limbs, hr.2, mNat, hmNe0, ↓reduceIte]
          have hxLt := limbsToNat_lt hpre.1
          have hqVal : limbsToNat w (evalShape (In := Limbs k) env ⟨qVec⟩) =
              limbsToNat w (evalShape (In := Limbs k) env x) / limbsToNat w mLimbs := by
            rw [hqEval]; exact limbsToNat_natToLimbs hw (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hxLt)
          have hrVal : limbsToNat w (evalShape (In := Limbs k) env ⟨rVec⟩) =
              limbsToNat w (evalShape (In := Limbs k) env x) % limbsToNat w mLimbs := by
            rw [hrEval]
            exact limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))
          have hSum := hAdd.2.2
          have hQm2 : limbsToNat w (evalShape (In := Limbs (2 * k)) env qmProd) =
              limbsToNat w (evalShape (In := Limbs k) env ⟨qVec⟩) * limbsToNat w mLimbs := by
            have h := hQm.2
            have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by
              simpa only [evalShape_limbs] using evalShape_limbsConst env mLimbs
            simpa only [env, evalShape_limbs, hmc] using h
          dsimp only [env] at hqVal hrVal hQm2
          simp only [evalShape_limbs] at hqVal hrVal hQm2
          rw [hCarry0, FieldModel.toNat_zero, zero_mul, Nat.add_zero, evalShape_limbsZeroExtend_vec,
            limbsToNat_zeroExtend, hQm2, hqVal, hrVal, Nat.mul_comm _ (limbsToNat w mLimbs), Nat.div_add_mod] at hSum
          have hxExtBd : limbsBounded w (evalShape (In := Limbs (2 * k)) env (limbsZeroExtend x)) := by
            rw [evalShape_limbsZeroExtend]; exact limbsBounded_zeroExtend hpre.1
          have hNatValEq : limbsToNat w (evalShape (In := Limbs (2 * k)) env (limbsZeroExtend x)) =
              limbsToNat w (evalShape (In := Limbs (2 * k)) env rhs.sum) := by
            dsimp only [env] at hSum ⊢
            simp only [evalShape_limbs] at hSum ⊢
            rw [evalShape_limbsZeroExtend_vec, limbsToNat_zeroExtend, hSum]
          have hEq := (limbs_eq_natToLimbs hxExtBd).trans
            ((congrArg (natToLimbs (2 * k) w) hNatValEq).trans (limbs_eq_natToLimbs hAdd.1).symm)
          simpa [evalShape_limbs] using congrArg Limbs.limbs hEq
        case causal.false | causal.true =>
          rename_i hpre _ _ _ _ _ _ _ hAdd _
          exact ⟨limbsZeroExtend_wfBelow (limbs_wfBelow_mono hpre (by omega)),
            limbs_wfBelow_mono hAdd.1 (by omega)⟩
    · tactic =>
        clear hmulS haddS hrb hlt; split_cmode
        case sound | complete =>
          rename_i hrBd hrLt hQm hAdd hCarry0 hEq
          let env : Env F := ‹Env F›
          simp only [limbsMulSpec, limbsAddSpec, Lin.eval_zero] at hQm hAdd hCarry0
          have hSum := hAdd.2.2
          rw [hCarry0, FieldModel.toNat_zero, zero_mul, Nat.add_zero, evalShape_limbsZeroExtend_vec,
            limbsToNat_zeroExtend] at hSum
          have hQm2 : limbsToNat w (evalShape (In := Limbs (2 * k)) env qmProd) =
              limbsToNat w (evalShape (In := Limbs k) env ⟨qVec⟩) * limbsToNat w mLimbs := by
            have h := hQm.2
            have hmc : ({ limbs := Vector.map (Lin.eval env) (limbsConst mLimbs).limbs } : Limbs k F) = mLimbs := by
              simpa only [evalShape_limbs] using evalShape_limbsConst env mLimbs
            simpa only [env, evalShape_limbs, hmc] using h
          have hEqNat := congrArg (limbsToNat w) hEq
          rw [evalShape_limbsZeroExtend_vec, limbsToNat_zeroExtend] at hEqNat
          dsimp only [env] at hQm2
          simp only [evalShape_limbs] at hQm2
          refine ⟨hrBd, ?_⟩
          rw [hEqNat, hSum, hQm2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrLt]
        case causal.false | causal.true =>
          rename_i hr _ _ _ _ _ _ _
          exact limbs_wfBelow_mono hr (by omega)

theorem limbsReduce_relocVerified {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsReduceSpec (F := F) (H := H) w mLimbs).RelocVerified
      (limbsReduce (F := F) (H := H) (k := k) w cw mLimbs) := by
  have hw : 2 ^ w ≤ FieldModel.modulus F := by
    have : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ w); omega
  exact limbsReduceWith_relocVerified hw hmBd hmPos
    (limbsMul_relocVerified hw1 hcw hmod) (limbsAdd_relocVerified hAddMod)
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

theorem limbsAddModWith_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {add' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsAddOut k (Lin F))}
    (hadd : (limbsAddSpec (F := F) (H := H) w).RelocVerified add') :
    (limbsAddModSpec (F := F) (H := H) w mLimbs).RelocVerified
      (limbsAddModWith w mLimbs add') := by
  apply cwp_to_relocVerified
  intro ⟨a, b⟩
  unfold limbsAddModWith limbsAddModSpec
  dsimp only
  have hmAll := limbsBounded_all_eq_true hmBd
  have hmNe : (limbsToNat w mLimbs != 0) = true := by simp [bne_iff_ne, Nat.ne_of_gt hmPos]
  have hmNe0 : limbsToNat w mLimbs ≠ 0 := Nat.ne_of_gt hmPos
  have haddS := hadd.spec
  have hrb := assertLimbsRange_spec (F := F) (H := H) (k := k) hw
  have hlt := assertLimbsLessThanConst_spec (F := F) (H := H) hw hmBd
  sym =>
    vcgen [haddS, hrb, hlt]
    · tactic => clear haddS hrb hlt; split_cmode; simp [hmAll, hmNe, hw]
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _
          exact genWf_of_limbs₂_map
            (fun _ av bv => if limbsToNat w av + limbsToNat w bv < limbsToNat w mLimbs then (0 : F) else 1)
            (limbs_wfBelow_mono hpre.1 (by omega)) (limbs_wfBelow_mono hpre.2 (by omega))
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _ _
          exact genWf_of_limbs₂_map
            (fun _ av bv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else (limbsToNat w av + limbsToNat w bv) % limbsToNat w mLimbs)).limbs)
            (limbs_wfBelow_mono hpre.1 (by omega)) (limbs_wfBelow_mono hpre.2 (by omega))
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case complete =>
          rename_i hq _
          let env : Env F := ‹Env F›
          rw [hq]
          by_cases hlt : limbsToNat w (evalShape (In := Limbs k) env a) +
              limbsToNat w (evalShape (In := Limbs k) env b) < limbsToNat w mLimbs
          · simp only [env, evalShape_limbs] at hlt
            simp only [hlt, ↓reduceIte, true_or]
          · simp only [env, evalShape_limbs] at hlt
            simp only [hlt, ↓reduceIte, or_true]
        case causal.true => rename_i hq _; exact hq.1
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case complete =>
          rename_i hr _
          simp only [hr.2, hmNe0, ↓reduceIte]
          exact limbsBounded_natToLimbs hw _
        case causal.false | causal.true =>
          rename_i hr _
          exact limbs_wfBelow_mono hr (by omega)
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case sound => rename_i hrBd; exact hrBd
        case complete =>
          rename_i hr _ hrBd
          refine ⟨hrBd, ?_⟩
          simp only [hr.2, hmNe0, ↓reduceIte]
          rw [limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))]
          exact Nat.mod_lt _ hmPos
        case causal.false | causal.true =>
          rename_i hr _ _
          exact limbs_wfBelow_mono hr (by omega)
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case sound => rename_i hpre _ _ _ _ _ _; exact hpre
        case complete => rename_i hpre _ _ _ _ _ _; exact ⟨hpre.1, trivial⟩
        case causal.false | causal.true =>
          rename_i hpre _ _ _ _ _ _
          exact ⟨limbs_wfBelow_mono hpre.1 (by omega), limbs_wfBelow_mono hpre.2 (by omega)⟩
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case sound =>
          rename_i hqBool hrBd _ _
          have ⟨hqmBd, _⟩ := qmLimbs_eval_prop _ qBit mLimbs hmBd hqBool
          exact ⟨hqmBd, hrBd⟩
        case complete =>
          rename_i hqBool hrBd _ _
          have ⟨hqmBd, _⟩ := qmLimbs_eval_prop _ qBit mLimbs hmBd hqBool
          exact ⟨⟨hqmBd, hrBd⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hq hr _ _ _ _
          exact ⟨fun i hi => by simp only [Vector.getElem_map, Lin.wfBelow_scale]; exact hq.mono (by omega),
            limbs_wfBelow_mono hr (by omega)⟩
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case complete =>
          rename_i hpre _ hq hr hqBool _ _ hLhs hRhs
          let env : Env F := ‹Env F›
          simp only [limbsAddSpec] at hLhs hRhs
          have ⟨_, hqmVal⟩ := qmLimbs_eval_prop env qBit mLimbs hmBd hqBool
          have hrEval : evalShape (In := Limbs k) env ⟨rVec⟩ =
              natToLimbs k w ((limbsToNat w (evalShape (In := Limbs k) env a) +
                limbsToNat w (evalShape (In := Limbs k) env b)) % limbsToNat w mLimbs) := by
            simp only [env, evalShape_limbs, hr.2, hmNe0, ↓reduceIte]
          have hrVal : limbsToNat w (evalShape (In := Limbs k) env ⟨rVec⟩) =
              (limbsToNat w (evalShape (In := Limbs k) env a) +
                limbsToNat w (evalShape (In := Limbs k) env b)) % limbsToNat w mLimbs := by
            rw [hrEval]
            exact limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))
          have hQmR_eq : FieldModel.toNat (qBit.eval env) * limbsToNat w mLimbs +
              limbsToNat w (evalShape (In := Limbs k) env ⟨rVec⟩) =
              limbsToNat w (evalShape (In := Limbs k) env a) +
                limbsToNat w (evalShape (In := Limbs k) env b) := by
            dsimp only [env] at hrVal ⊢
            rw [hq, hrVal]
            by_cases hlt : limbsToNat w (evalShape (In := Limbs k) env a) +
                limbsToNat w (evalShape (In := Limbs k) env b) < limbsToNat w mLimbs
            · simp only [env, evalShape_limbs] at hlt
              simp [hlt, Nat.mod_eq_of_lt hlt]
            · have hdiv1 : (limbsToNat w (evalShape (In := Limbs k) env a) +
                  limbsToNat w (evalShape (In := Limbs k) env b)) / limbsToNat w mLimbs = 1 := by
                have h1 : 1 ≤ (limbsToNat w (evalShape (In := Limbs k) env a) +
                    limbsToNat w (evalShape (In := Limbs k) env b)) / limbsToNat w mLimbs :=
                  (Nat.le_div_iff_mul_le hmPos).mpr (by omega)
                have h2 : (limbsToNat w (evalShape (In := Limbs k) env a) +
                    limbsToNat w (evalShape (In := Limbs k) env b)) / limbsToNat w mLimbs < 2 :=
                  (Nat.div_lt_iff_lt_mul hmPos).mpr (by
                    have hpre2 := hpre.2
                    dsimp only [env] at hpre2 ⊢
                    simp only [evalShape_limbs] at hpre2 ⊢
                    omega)
                omega
              have hdm := Nat.div_add_mod (limbsToNat w (evalShape (In := Limbs k) env a) +
                limbsToNat w (evalShape (In := Limbs k) env b)) (limbsToNat w mLimbs)
              rw [hdiv1, Nat.mul_one] at hdm
              simp only [env, evalShape_limbs] at hlt hdm
              simp [hlt, hdm]
          have hBothEq : limbsToNat w (evalShape (In := Limbs k) env lhs.sum) +
              FieldModel.toNat (lhs.carry.eval env) * (2 ^ w) ^ k =
              limbsToNat w (evalShape (In := Limbs k) env rhs.sum) +
              FieldModel.toNat (rhs.carry.eval env) * (2 ^ w) ^ k := by
            dsimp only [env] at hqmVal hQmR_eq ⊢
            simp only [evalShape_limbs] at hqmVal hQmR_eq ⊢
            rw [hLhs.2.2, hRhs.2.2, hqmVal]; exact hQmR_eq.symm
          have hLhsLt := limbsToNat_lt hLhs.1
          have hRhsLt := limbsToNat_lt hRhs.1
          have hCarryNatEq : FieldModel.toNat (lhs.carry.eval env) = FieldModel.toNat (rhs.carry.eval env) := by
            dsimp only [env] at hBothEq ⊢
            simp only [evalShape_limbs] at hBothEq
            rcases hLhs.2.1 with h1 | h1 <;> rcases hRhs.2.1 with h2 | h2 <;> simp [h1, h2] at hBothEq ⊢ <;> omega
          have hSumNatEq : limbsToNat w (evalShape (In := Limbs k) env lhs.sum) =
              limbsToNat w (evalShape (In := Limbs k) env rhs.sum) := by rw [hCarryNatEq] at hBothEq; omega
          have hEq := (limbs_eq_natToLimbs hLhs.1).trans
            ((congrArg (natToLimbs k w) (by simpa [env, evalShape_limbs] using hSumNatEq)).trans (limbs_eq_natToLimbs hRhs.1).symm)
          simpa [evalShape_limbs] using congrArg Limbs.limbs hEq
        case causal.false | causal.true =>
          rename_i hLhs hRhs
          exact ⟨limbs_wfBelow_mono hLhs.1 (by omega), limbs_wfBelow_mono hRhs.1 (by omega)⟩
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case complete =>
          rename_i hpre _ hq hr hqBool _ _ hLhs hRhs _
          let env : Env F := ‹Env F›
          simp only [limbsAddSpec] at hLhs hRhs
          have ⟨_, hqmVal⟩ := qmLimbs_eval_prop env qBit mLimbs hmBd hqBool
          have hrEval : evalShape (In := Limbs k) env ⟨rVec⟩ =
              natToLimbs k w ((limbsToNat w (evalShape (In := Limbs k) env a) +
                limbsToNat w (evalShape (In := Limbs k) env b)) % limbsToNat w mLimbs) := by
            simp only [env, evalShape_limbs, hr.2, hmNe0, ↓reduceIte]
          have hrVal : limbsToNat w (evalShape (In := Limbs k) env ⟨rVec⟩) =
              (limbsToNat w (evalShape (In := Limbs k) env a) +
                limbsToNat w (evalShape (In := Limbs k) env b)) % limbsToNat w mLimbs := by
            rw [hrEval]
            exact limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))
          have hQmR_eq : FieldModel.toNat (qBit.eval env) * limbsToNat w mLimbs +
              limbsToNat w (evalShape (In := Limbs k) env ⟨rVec⟩) =
              limbsToNat w (evalShape (In := Limbs k) env a) +
                limbsToNat w (evalShape (In := Limbs k) env b) := by
            dsimp only [env] at hrVal ⊢
            rw [hq, hrVal]
            by_cases hlt : limbsToNat w (evalShape (In := Limbs k) env a) +
                limbsToNat w (evalShape (In := Limbs k) env b) < limbsToNat w mLimbs
            · simp only [env, evalShape_limbs] at hlt
              simp [hlt, Nat.mod_eq_of_lt hlt]
            · have hdiv1 : (limbsToNat w (evalShape (In := Limbs k) env a) +
                  limbsToNat w (evalShape (In := Limbs k) env b)) / limbsToNat w mLimbs = 1 := by
                have h1 : 1 ≤ (limbsToNat w (evalShape (In := Limbs k) env a) +
                    limbsToNat w (evalShape (In := Limbs k) env b)) / limbsToNat w mLimbs :=
                  (Nat.le_div_iff_mul_le hmPos).mpr (by omega)
                have h2 : (limbsToNat w (evalShape (In := Limbs k) env a) +
                    limbsToNat w (evalShape (In := Limbs k) env b)) / limbsToNat w mLimbs < 2 :=
                  (Nat.div_lt_iff_lt_mul hmPos).mpr (by
                    have hpre2 := hpre.2
                    dsimp only [env] at hpre2 ⊢
                    simp only [evalShape_limbs] at hpre2 ⊢
                    omega)
                omega
              have hdm := Nat.div_add_mod (limbsToNat w (evalShape (In := Limbs k) env a) +
                limbsToNat w (evalShape (In := Limbs k) env b)) (limbsToNat w mLimbs)
              rw [hdiv1, Nat.mul_one] at hdm
              simp only [env, evalShape_limbs] at hlt hdm
              simp [hlt, hdm]
          have hBothEq : limbsToNat w (evalShape (In := Limbs k) env lhs.sum) +
              FieldModel.toNat (lhs.carry.eval env) * (2 ^ w) ^ k =
              limbsToNat w (evalShape (In := Limbs k) env rhs.sum) +
              FieldModel.toNat (rhs.carry.eval env) * (2 ^ w) ^ k := by
            dsimp only [env] at hqmVal hQmR_eq ⊢
            simp only [evalShape_limbs] at hqmVal hQmR_eq ⊢
            rw [hLhs.2.2, hRhs.2.2, hqmVal]; exact hQmR_eq.symm
          have hLhsLt := limbsToNat_lt hLhs.1
          have hRhsLt := limbsToNat_lt hRhs.1
          have hCarryNatEq : FieldModel.toNat (lhs.carry.eval env) = FieldModel.toNat (rhs.carry.eval env) := by
            dsimp only [env] at hBothEq ⊢
            simp only [evalShape_limbs] at hBothEq
            rcases hLhs.2.1 with h1 | h1 <;> rcases hRhs.2.1 with h2 | h2 <;> simp [h1, h2] at hBothEq ⊢ <;> omega
          exact FieldModel.toNat_injective hCarryNatEq
        case causal.true =>
          rename_i hLhs hRhs _
          exact ⟨hLhs.2.1, hRhs.2.1⟩
    · tactic =>
        clear haddS hrb hlt; split_cmode
        case sound | complete =>
          rename_i hqBool hrBd hrLt hLhs hRhs hSumEq hCarryEq
          let env : Env F := ‹Env F›
          simp only [limbsAddSpec] at hLhs hRhs
          have ⟨_, hqmVal⟩ := qmLimbs_eval_prop env qBit mLimbs hmBd hqBool
          have hSumEqL : evalShape (In := Limbs k) env lhs.sum = evalShape (In := Limbs k) env rhs.sum := by
            simp only [evalShape_limbs]; congr 1
          refine ⟨hrBd, ?_⟩
          have hAddEq : limbsToNat w (evalShape (In := Limbs k) env a) +
              limbsToNat w (evalShape (In := Limbs k) env b) =
              FieldModel.toNat (qBit.eval env) * limbsToNat w mLimbs +
              limbsToNat w (evalShape (In := Limbs k) env ⟨rVec⟩) := by
            dsimp only [env] at hqmVal hSumEqL ⊢
            simp only [evalShape_limbs] at hqmVal hSumEqL ⊢
            rw [← hLhs.2.2, hSumEqL, hCarryEq, hRhs.2.2, hqmVal]
          dsimp only [env] at hAddEq
          simp only [evalShape_limbs] at hAddEq
          rw [hAddEq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrLt]
        case causal.false | causal.true =>
          rename_i hr _ _ _ _ _ _ _
          exact limbs_wfBelow_mono hr (by omega)

theorem limbsAddModWith_causal (w : Nat) {k : Nat} (mLimbs : Limbs k F)
    {add' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsAddOut k (Lin F))}
    (hadd : GadgetCausal (In := Both (Limbs k) (Limbs k)) (Out := LimbsAddOut k) add') :
    GadgetCausal (In := Both (Limbs k) (Limbs k)) (Out := Limbs k)
      (limbsAddModWith w mLimbs add') := by
  let Sfalse : Spec F H (Both (Limbs k) (Limbs k)) (Limbs k) :=
    { pre _ := False, post _ _ := True }
  have hv : Sfalse.Verified (limbsAddModWith w mLimbs add') := by
    have hVadd : (Spec.mk (F := F) (H := H) (In := Both (Limbs k) (Limbs k))
        (Out := LimbsAddOut k) (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified add' :=
      ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, hadd⟩
    have hVrng : (Spec.mk (F := F) (H := H) (In := Limbs k) (Out := UnitShape)
        (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified (assertLimbsRange w) :=
      ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, assertLimbsRange_causal w⟩
    have hVlt : (Spec.mk (F := F) (H := H) (In := Limbs k) (Out := UnitShape)
        (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified (assertLimbsLessThanConst w mLimbs) :=
      ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, assertLimbsLessThanConst_causal w mLimbs⟩
    have hVeq (a b : Limbs k (Lin F))
        (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
        Std.WP.Triple (assertLimbsEq a b) _ post eposts :=
      (assertLimbsEq_relocVerified (F := F) (H := H) (k := k)).spec (a, b) post eposts
    apply cwp_to_verified
    intro ⟨a, b⟩
    unfold limbsAddModWith Sfalse
    dsimp only
    have hAdd := hVadd.spec
    have hRng := hVrng.spec
    have hLt := hVlt.spec
    sym =>
      vcgen [hAdd, hRng, hLt, hVeq]
      · tactic => clear hAdd hRng hLt hVeq hVadd hVrng hVlt; split_cmode; grind
      · tactic =>
          clear hAdd hRng hLt hVeq hVadd hVrng hVlt; split_cmode
          case causal.true => grind
          case causal.false =>
            rename_i hpre _
            exact genWf_of_limbs₂_map
              (fun _ av bv => if limbsToNat w av + limbsToNat w bv < limbsToNat w mLimbs then (0 : F) else 1)
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.1 i hi).mono (by omega)))
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.2 i hi).mono (by omega)))
      · tactic =>
          clear hAdd hRng hLt hVeq hVadd hVrng hVlt; split_cmode
          case causal.true => grind
          case causal.false =>
            rename_i hpre _ _
            exact genWf_of_limbs₂_map
              (fun _ av bv => (natToLimbs k w (if limbsToNat w mLimbs = 0 then 0 else (limbsToNat w av + limbsToNat w bv) % limbsToNat w mLimbs)).limbs)
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.1 i hi).mono (by omega)))
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.2 i hi).mono (by omega)))
      · tactic => clear hAdd hRng hLt hVeq hVadd hVrng hVlt; split_cmode; all_goals grind
      · tactic =>
          clear hAdd hRng hLt hVeq hVadd hVrng hVlt; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hr _
            exact ⟨rfl, fun i hi => (Lin.wfBelow_false _ _).mp ((hr i hi).mono (by omega))⟩
      · tactic =>
          clear hAdd hRng hLt hVeq hVadd hVrng hVlt; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hr _ _
            exact ⟨rfl, fun i hi => (Lin.wfBelow_false _ _).mp ((hr i hi).mono (by omega))⟩
      · tactic =>
          clear hAdd hRng hLt hVeq hVadd hVrng hVlt; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hpre _ _ _ _ _ _
            exact ⟨rfl, fun i hi => (hpre.2.1 i hi).mono (by omega), fun i hi => (hpre.2.2 i hi).mono (by omega)⟩
      · tactic =>
          clear hAdd hRng hLt hVeq hVadd hVrng hVlt; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hq hr _ _ _ _
            refine ⟨rfl, fun i hi => ?_, fun i hi => (Lin.wfBelow_false _ _).mp ((hr i hi).mono (by omega))⟩
            simp only [Vector.getElem_map]
            exact (Lin.wfBelow_false _ _).mp (hq.mono (by omega))
      · tactic =>
          clear hAdd hRng hLt hVeq hVadd hVrng hVlt; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hLhs hRhs
            exact ⟨fun i hi => (Lin.wfBelow_false _ _).mpr ((hLhs.2.1 i hi).mono (by omega)),
              fun i hi => (Lin.wfBelow_false _ _).mpr ((hRhs.2.1 i hi).mono (by omega))⟩
      · tactic => clear hAdd hRng hLt hVeq hVadd hVrng hVlt; split_cmode; all_goals grind
      · tactic =>
          clear hAdd hRng hLt hVeq hVadd hVrng hVlt; split_cmode
          case causal.true => grind
          case causal.false =>
            rename_i hr _ _ _ _ _ _ _
            exact ⟨rfl, fun i hi => (Lin.wfBelow_false _ _).mp ((hr i hi).mono (by omega))⟩
  exact hv.causal

theorem limbsAddMod_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs) :
    (limbsAddModSpec (F := F) (H := H) w mLimbs).RelocVerified
      (limbsAddMod (F := F) (H := H) (k := k) w mLimbs) := by
  have hw : 2 ^ w ≤ FieldModel.modulus F := by
    have : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ w); omega
  exact limbsAddModWith_relocVerified hw hmBd hmPos (limbsAdd_relocVerified hAddMod)
theorem limbsAddMod_causal (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Both (Limbs k) (Limbs k)) (Out := Limbs k)
      (limbsAddMod w mLimbs) :=
  limbsAddModWith_causal w mLimbs (limbsAdd_causal w)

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

theorem limbsMulAddModWith_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    {mulMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsMulModOut k (Lin F))}
    {addMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hmulMod : (limbsMulModSpec (F := F) (H := H) w mLimbs).RelocVerified mulMod')
    (haddMod : (limbsAddModSpec (F := F) (H := H) w mLimbs).RelocVerified addMod') :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified
      (fun inp => limbsMulAddModWith mulMod' addMod' inp.1 inp.2.1 inp.2.2) := by
  apply cwp_to_relocVerified
  intro ⟨x₁, r, x₂⟩
  unfold limbsMulAddModWith limbsMulAddModSpec
  dsimp only
  have hmS := hmulMod.spec
  have haS := haddMod.spec
  sym =>
    vcgen [hmS, haS]
    · tactic =>
        clear hmS haS
        split_cmode
        case sound => rename_i hpre; exact ⟨hpre.2.1, hpre.2.2⟩
        case complete => rename_i hpre; exact ⟨⟨hpre.1.2.1, hpre.1.2.2⟩, hpre.2.1⟩
        case causal.false | causal.true => rename_i hpre; exact ⟨hpre.2.1, hpre.2.2⟩
    · tactic =>
        clear hmS haS
        split_cmode
        case sound =>
          rename_i hpre hmul
          simp only [limbsMulModSpec] at hmul
          exact ⟨hpre.1, hmul.2.1⟩
        case complete =>
          rename_i hpre hmul
          simp only [limbsMulModSpec] at hmul
          exact ⟨⟨hpre.1.1, hmul.2.1⟩, by simpa [limbsAddModSpec, hmul.2.2.1] using hpre.2.2⟩
        case causal.false | causal.true =>
          rename_i hpre hmul
          exact ⟨limbs_wfBelow_mono hpre.1 (by omega), hmul.2⟩
    · tactic =>
        clear hmS haS
        split_cmode
        case sound | complete =>
          rename_i _ hmul hadd
          simp only [limbsMulModSpec, limbsAddModSpec] at hmul hadd
          exact ⟨hadd.1, by rw [hadd.2, hmul.2.2.1, Nat.add_mod_mod]⟩
        case causal.false | causal.true => exact ‹_›

omit [FieldModel F] in
theorem limbsMulAddModWith_causal {k : Nat}
    {mulMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsMulModOut k (Lin F))}
    {addMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hmulMod : GadgetCausal (In := Both (Limbs k) (Limbs k)) (Out := LimbsMulModOut k) mulMod')
    (haddMod : GadgetCausal (In := Both (Limbs k) (Limbs k)) (Out := Limbs k) addMod') :
    GadgetCausal (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k)
      (fun inp => limbsMulAddModWith mulMod' addMod' inp.1 inp.2.1 inp.2.2) := by
  intro n inp hinp
  simp only [limbsMulAddModWith, allWires_both, opsCausal_scope, output_scope, size_scope] at hinp ⊢
  refine causal_bind (P := fun m out => AllWires.all (Lin.auxBelow m) out)
    (Q := fun m out => AllWires.all (Lin.auxBelow m) out)
    (hmulMod n (inp.2.1, inp.2.2) ⟨hinp.2.1, hinp.2.2⟩) fun m1 prod hm01 hprod => ?_
  exact haddMod m1 (inp.1, prod.rem) ⟨fun i hi => (hinp.1 i hi).mono hm01, hprod.2⟩

theorem limbsMulAddMod_relocVerified {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified
      (fun inp => limbsMulAddMod w cw mLimbs inp.1 inp.2.1 inp.2.2) :=
  limbsMulAddModWith_relocVerified
    (limbsMulMod_relocVerified hw1 hcw hmod hmBd hmPos hAddMod)
    (limbsAddMod_relocVerified hAddMod hmBd hmPos)
theorem limbsMulAddMod_causal (w cw : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k)
      (fun inp => limbsMulAddMod w cw mLimbs inp.1 inp.2.1 inp.2.2) :=
  limbsMulAddModWith_causal (limbsMulMod_causal w cw mLimbs) (limbsAddMod_causal w mLimbs)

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

theorem assertLimbsCanonicalFast_relocVerified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) :
    (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).RelocVerified
      (assertLimbsCanonicalFast w mLimbs) := by
  apply cwp_to_assert_relocVerified
  intro x
  unfold assertLimbsCanonicalFast assertLimbsCanonicalSpec
  have hmBool : limbsBoundedBool w mLimbs = true := limbsBoundedBool_eq_true.mpr hmBd
  have hguard : (limbsBoundedBool w mLimbs && decide (2 ^ w ≤ FieldModel.modulus F)) = true := by
    simp [hmBool, hw]
  let Inv : Nat → List (Vector (Lin F) w) → CMode F H → Nat → Prop := fun i acc mode cur =>
    ∃ hlen : acc.length = i,
    match mode with
    | .sound env =>
        ∀ (j : Nat) (hj : j < i) (hjk : j < k),
          (∀ b : Fin w, IsBool (((acc[j]'(hlen ▸ hj)).map (Lin.eval env))[b])) ∧
          bitsToNat ((acc[j]'(hlen ▸ hj)).map (Lin.eval env)) = FieldModel.toNat (x.limbs[j].eval env) ∧
          FieldModel.toNat (x.limbs[j].eval env) < 2 ^ w
    | .complete _ env =>
        (limbsBounded w (evalShape (In := Limbs k) env x) ∧
          limbsToNat w (evalShape (In := Limbs k) env x) < limbsToNat w mLimbs) ∧
        ∀ (j : Nat) (hj : j < i) (hjk : j < k),
          (∀ b : Fin w, IsBool (((acc[j]'(hlen ▸ hj)).map (Lin.eval env))[b])) ∧
          bitsToNat ((acc[j]'(hlen ▸ hj)).map (Lin.eval env)) = FieldModel.toNat (x.limbs[j].eval env) ∧
          FieldModel.toNat (x.limbs[j].eval env) < 2 ^ w
    | .causal noPub =>
        AllWires.all (Lin.wfBelow noPub cur) x ∧
        ∀ (j : Nat) (hj : j < i) (b : Nat) (hb : b < w), (acc[j]'(hlen ▸ hj))[b].wfBelow noPub cur
  have hstep : ∀ (i : Nat) (hi : i < k) (acc : List (Vector (Lin F) w)),
      acc.length = i →
      Std.WP.Triple (toBits (H := H) w x.limbs[i])
        (Inv i acc) (fun y => Inv (i + 1) (acc ++ [y])) Std.WP.EStackEnd.mk := by
    intro i hi acc hlen
    have htb := (toBits_relocVerified_canonical (F := F) (H := H) w hw).spec x.limbs[i]
    sym =>
      vcgen [htb]
      · tactic =>
          clear htb
          split_cmode
          case sound => trivial
          case complete =>
            rename_i hinv
            exact ⟨trivial, by simpa [toBitsCanonicalSpec, limbsBounded, evalShape_limbs,
              Vector.getElem_map, FieldModel.primeField_toNat] using hinv.2.1.1 i hi⟩
          case causal.false | causal.true => rename_i hinv; exact hinv.2.1 i hi
      · tactic =>
          clear htb
          split_cmode
          case sound =>
            rename_i hinv hy
            simp only [toBitsCanonicalSpec] at hy
            refine ⟨by simp [hlen], fun j hj hjk => ?_⟩
            by_cases hji : j < i
            · simpa [List.getElem_append_left (by omega : j < acc.length)] using hinv.2 j hji hjk
            · have hjeq : j = i := by omega
              subst hjeq
              simp only [List.getElem_append_right (by omega : acc.length ≤ j), hlen, Nat.sub_self,
                List.getElem_cons_zero]
              exact ⟨fun b => by simpa [Vector.getElem_map] using hy.1 b, hy.2.2.1, hy.2.1⟩
          case complete =>
            rename_i hinv hy
            simp only [toBitsCanonicalSpec] at hy
            refine ⟨by simp [hlen], hinv.2.1, fun j hj hjk => ?_⟩
            by_cases hji : j < i
            · simpa [List.getElem_append_left (by omega : j < acc.length)] using hinv.2.2 j hji hjk
            · have hjeq : j = i := by omega
              subst hjeq
              simp only [List.getElem_append_right (by omega : acc.length ≤ j), hlen, Nat.sub_self,
                List.getElem_cons_zero]
              exact ⟨fun b => by simpa [Vector.getElem_map] using hy.1 b, hy.2.2.1, hy.2.1⟩
          case causal.false | causal.true =>
            rename_i hinv hy
            refine ⟨by simp [hlen], limbs_wfBelow_mono hinv.2.1 (by omega), fun j hj b hb => ?_⟩
            by_cases hji : j < i
            · simpa [List.getElem_append_left (by omega : j < acc.length)] using
                (hinv.2.2 j hji b hb).mono (by omega)
            · have hjeq : j = i := by omega
              subst hjeq
              simpa [List.getElem_append_right (by omega : acc.length ≤ j), hlen] using hy b hb
  have hmap := mapVec_spec x.limbs (toBits (H := H) w) Inv
    (fun ys mode cur =>
      match mode with
      | .sound env | .complete _ env =>
          (∀ j : Fin (k * w), IsBool (((flattenLimbBits ys).map (Lin.eval env))[j])) ∧
          limbsBounded w (evalShape (In := Limbs k) env x) ∧
          bitsToNat ((flattenLimbBits ys).map (Lin.eval env)) =
            limbsToNat w (evalShape (In := Limbs k) env x) ∧
          (match mode with
            | .complete _ _ => limbsToNat w (evalShape (In := Limbs k) env x) < limbsToNat w mLimbs
            | _ => True)
      | .causal noPub =>
          ∀ (j : Nat) (hj : j < k * w), (flattenLimbBits ys)[j].wfBelow noPub cur)
    Std.WP.EStackEnd.mk hstep
    (fun ys mode cur hinv => by
      cases mode with
      | sound env =>
          have hEach : ∀ i (hi : i < k),
              (∀ b : Fin w, IsBool ((ys[i].map (Lin.eval env))[b])) ∧
              bitsToNat (ys[i].map (Lin.eval env)) = FieldModel.toNat (x.limbs[i].eval env) ∧
              FieldModel.toNat (x.limbs[i].eval env) < 2 ^ w := fun i hi => by
            simpa using hinv.2 i hi hi
          refine ⟨fun j => ?_, fun i hi => by simpa [evalShape_limbs, Vector.getElem_map, FieldModel.primeField_toNat] using (hEach i hi).2.2, ?_, trivial⟩
          · simp only [flattenLimbBits]
            have hwPos : 0 < w := by
              rcases Nat.eq_zero_or_pos w with rfl | hp
              · exact absurd j.isLt (by simp)
              · exact hp
            simpa using (hEach (j.val / w) (Nat.div_lt_of_lt_mul (Nat.mul_comm k w ▸ j.isLt))).1 ⟨j.val % w, Nat.mod_lt j.val hwPos⟩
          · rw [flattenLimbBits_map, bitsToNat_flattenLimbBits (ys.map (Vector.map (Lin.eval env)))
              (evalShape (In := Limbs k) env x) (fun i hi => by simpa [evalShape_limbs] using (hEach i hi).2.1)]
      | complete _ env =>
          have hEach : ∀ i (hi : i < k),
              (∀ b : Fin w, IsBool ((ys[i].map (Lin.eval env))[b])) ∧
              bitsToNat (ys[i].map (Lin.eval env)) = FieldModel.toNat (x.limbs[i].eval env) ∧
              FieldModel.toNat (x.limbs[i].eval env) < 2 ^ w := fun i hi => by
            simpa using hinv.2.2 i hi hi
          refine ⟨fun j => ?_, hinv.2.1.1, ?_, hinv.2.1.2⟩
          · simp only [flattenLimbBits]
            have hwPos : 0 < w := by
              rcases Nat.eq_zero_or_pos w with rfl | hp
              · exact absurd j.isLt (by simp)
              · exact hp
            simpa using (hEach (j.val / w) (Nat.div_lt_of_lt_mul (Nat.mul_comm k w ▸ j.isLt))).1 ⟨j.val % w, Nat.mod_lt j.val hwPos⟩
          · rw [flattenLimbBits_map, bitsToNat_flattenLimbBits (ys.map (Vector.map (Lin.eval env)))
              (evalShape (In := Limbs k) env x) (fun i hi => by simpa [evalShape_limbs] using (hEach i hi).2.1)]
      | causal noPub =>
          intro j hj
          simp only [flattenLimbBits, Vector.getElem_ofFn]
          have hwPos : 0 < w := by
            rcases Nat.eq_zero_or_pos w with rfl | hp
            · omega
            · exact hp
          simpa using hinv.2.2 (j / w) (Nat.div_lt_of_lt_mul (Nat.mul_comm k w ▸ hj)) (j % w) (Nat.mod_lt j hwPos))
  have hbody : Std.WP.Triple
      (do
        let limbBits ← Circuit.mapVec x.limbs (toBits (H := H) w)
        assertLessThanConstFast (H := H) (k * w) (limbsToNat w mLimbs) (flattenLimbBits limbBits))
      (Inv 0 [])
      (fun _ mode _ =>
        match mode with
        | .sound env | .complete _ env =>
            limbsBounded w (evalShape (In := Limbs k) env x) ∧
            limbsToNat w (evalShape (In := Limbs k) env x) < limbsToNat w mLimbs
        | .causal _ => True)
      Std.WP.EStackEnd.mk := by
    refine Std.WP.Triple.intro (fun mode n hinv => ?_)
    rw [wp_circuit_eq]
    apply cwp_bind_le
    refine cwp_monotone _ (fun ys mode' m hys => ?_) mode n (by
      have hm := hmap.le_wp mode n hinv
      rwa [wp_circuit_eq] at hm)
    have hlt := (assertLessThanConstFast_relocVerified (F := F) (H := H) (k * w)
      (limbsToNat w mLimbs)).spec (flattenLimbBits ys)
      (fun _ mode _ =>
        match mode with
        | .sound env | .complete _ env =>
            limbsBounded w (evalShape (In := Limbs k) env x) ∧
            limbsToNat w (evalShape (In := Limbs k) env x) < limbsToNat w mLimbs
        | .causal _ => True)
      Std.WP.EStackEnd.mk
    rw [← wp_circuit_eq]
    apply hlt.le_wp mode' m
    cases mode' with
    | sound env =>
        refine ⟨by simpa [assertLessThanConstSpec, evalShape_vec] using hys.1, fun _ _ hlt_r => ?_⟩
        change bitsToNat ((flattenLimbBits ys).map (Lin.eval env)) < limbsToNat w mLimbs at hlt_r
        exact ⟨hys.2.1, hys.2.2.1 ▸ hlt_r⟩
    | complete _ env =>
        refine ⟨⟨by simpa [assertLessThanConstSpec, evalShape_vec] using hys.1, ?_, trivial⟩,
          fun _ _ _ => ⟨hys.2.1, hys.2.2.2⟩⟩
        change bitsToNat ((flattenLimbBits ys).map (Lin.eval env)) < limbsToNat w mLimbs
        exact hys.2.2.1.symm ▸ hys.2.2.2
    | causal _ => exact ⟨hys, fun _ _ _ => trivial⟩
  have hseq : Std.WP.Triple
      (do
        guard (limbsBoundedBool w mLimbs && decide (2 ^ w ≤ PrimeField.modulus F))
          s!"assertLimbsCanonicalFast: invalid modulus limbs or 2^{w} > modulus {PrimeField.modulus F}"
        let limbBits ← Circuit.mapVec x.limbs (toBits (H := H) w)
        assertLessThanConstFast (H := H) (k * w) (limbsToNat w mLimbs) (flattenLimbBits limbBits))
      (fun mode n =>
        match mode with
        | .sound _ => True
        | .complete _ env =>
            True ∧ (limbsBounded w (evalShape (In := Limbs k) env x) ∧
              limbsToNat w (evalShape (In := Limbs k) env x) < limbsToNat w mLimbs) ∧ True
        | .causal noPub => AllWires.all (Lin.wfBelow noPub n) x)
      (fun _ mode _ =>
        match mode with
        | .sound env | .complete _ env =>
            limbsBounded w (evalShape (In := Limbs k) env x) ∧
            limbsToNat w (evalShape (In := Limbs k) env x) < limbsToNat w mLimbs
        | .causal _ => True)
      Std.WP.EStackEnd.mk := by
    sym =>
      vcgen [hbody]
      · tactic => clear hbody hmap hstep; split_cmode; exact hguard
      · tactic =>
          clear hbody hmap hstep
          split_cmode
          case sound => exact ⟨rfl, fun j hj => by omega⟩
          case complete => rename_i hpre _; exact ⟨rfl, hpre.2.1, fun j hj => by omega⟩
          case causal.false | causal.true =>
            rename_i hpre _
            exact ⟨rfl, limbs_wfBelow_mono hpre (by omega), fun j hj => by omega⟩
  exact Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
    (scope_spec "assertLimbsCanonicalFast" _ _ Std.WP.EStackEnd.mk)
    (fun mode n hpre => hseq.le_wp mode n hpre))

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
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                limbsBounded w (evalShape (In := Limbs k) env x) ∧
                limbsToNat w (evalShape (In := Limbs k) env x) < limbsToNat w mLimbs
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  have ht := (assertLimbsCanonicalFast_relocVerified (F := F) (H := H) hw hmBd).spec x post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨trivial, fun m hnm hp => hcont m hnm (by simpa [assertLimbsCanonicalSpec] using hp)⟩
  | complete _ _ =>
      exact ⟨⟨trivial, by simpa [assertLimbsCanonicalSpec] using hpre, trivial⟩,
        fun m hnm hp => hcont m hnm (by simpa [assertLimbsCanonicalSpec] using hp)⟩
  | causal _ => exact ⟨hpre, hcont⟩

theorem assertLimbsCanonicalFast_implements {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) :
    (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).Implements
      (assertLimbsCanonicalFast w mLimbs) :=
  (assertLimbsCanonicalFast_relocVerified hw hmBd).implements
theorem assertLimbsCanonicalFast_causal (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Limbs k) (Out := UnitShape)
      (assertLimbsCanonicalFast w mLimbs) := by
  let Sfalse : Spec F H (Limbs k) UnitShape := { pre _ := False, post _ _ := True }
  have hv : Sfalse.Verified (assertLimbsCanonicalFast w mLimbs) := by
    have hVtb : (Spec.mk (F := F) (H := H) (In := Single) (Out := Vec w)
        (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified (toBits w) :=
      ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, toBits_causal w⟩
    have hVlt : (Spec.mk (F := F) (H := H) (In := Vec (k * w)) (Out := UnitShape)
        (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified
        (assertLessThanConstFast (k * w) (limbsToNat w mLimbs)) :=
      ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩,
        assertLessThanConstFast_causal (k * w) (limbsToNat w mLimbs)⟩
    apply cwp_to_verified
    intro x
    unfold assertLimbsCanonicalFast Sfalse
    have hMap (post : Vector (Vector (Lin F) w) k → CMode F H → Nat → Prop)
        (eposts : Std.WP.EStackEnd) :
        Std.WP.Triple (Circuit.mapVec x.limbs (toBits w))
          (fun mode n =>
            (match mode with
              | .sound _ | .complete _ _ => False
              | .causal b => b = false ∧ ∀ i (hi : i < k), x.limbs[i].auxBelow n) ∧
            ∀ out m, n ≤ m →
              (match mode with
                | .sound _ | .complete _ _ => True
                | .causal b =>
                    b = false ∧ ∀ i (hi : i < k) (j : Nat) (hj : j < w), out[i][j].auxBelow m) →
              post out mode m)
          post eposts := by
      constructor
      intro mode n ⟨hpre, hcont⟩
      let Inv : Nat → List (Vector (Lin F) w) → CMode F H → Nat → Prop := fun i acc mode' s =>
        mode' = mode ∧ n ≤ s ∧ acc.length = i ∧
        match mode with
        | .sound _ | .complete _ _ => False
        | .causal b =>
            b = false ∧ ∀ r (hr : r < acc.length) (j : Nat) (hj : j < w), acc[r][j].auxBelow s
      have hloop := mapVec_spec x.limbs (toBits (H := H) w) Inv post eposts
        (fun i hi acc hlen => by
          refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre (hVtb.spec x.limbs[i] _ eposts) ?_)
          intro mode' s hinv
          rcases hinv with ⟨rfl, hns, haccLen, hdone⟩
          cases mode' with
          | sound _ | complete _ _ => exact hdone.elim
          | causal b =>
              refine ⟨⟨hdone.1, (hpre.2 i hi).mono hns⟩, fun y s' hss' hy =>
                ⟨rfl, Nat.le_trans hns hss', by simp [haccLen], hdone.1, fun r hr j hj => ?_⟩⟩
              by_cases hri : r < acc.length
              · rw [List.getElem_append_left hri]; exact (hdone.2 r hri j hj).mono hss'
              · have hreq : r = acc.length := by simp at hr; omega
                subst hreq; rw [List.getElem_append_right (Nat.le_refl _)]
                simpa using hy.2 j hj)
        (fun ys mode' s hinv => by
          rcases hinv with ⟨rfl, hns, _, hdone⟩
          cases mode' with
          | sound _ | complete _ _ => exact hdone.elim
          | causal b =>
              apply hcont ys s hns ⟨hdone.1, fun r hr j hj => ?_⟩
              have hget : ys.toList[r]'(by simp [hr]) = ys[r] := by simp
              exact hget ▸ hdone.2 r (by simp [hr]) j hj)
      exact hloop.le_wp mode n ⟨rfl, Nat.le_refl n, rfl, by
        cases mode with
        | sound _ | complete _ _ => exact hpre.elim
        | causal b => exact ⟨hpre.1, fun _ hr => by simp at hr⟩⟩
    have hLt := hVlt.spec
    sym =>
      vcgen [hMap, hLt]
      · tactic => clear hMap hLt; split_cmode; grind
      · tactic =>
          clear hMap hLt; split_cmode
          case complete => grind
          case causal.true => rename_i h _; cases h.1
          case causal.false => rename_i h _; exact ⟨rfl, fun i hi => (h.2 i hi).mono (by omega)⟩
      · tactic =>
          clear hMap hLt; split_cmode
          case complete => grind
          case causal.true => rename_i h _ _; cases h.1
          case causal.false =>
            rename_i _ _ hbits
            refine ⟨rfl, fun t ht => ?_⟩
            by_cases hw0 : w = 0
            · subst hw0; simp at ht
            · have hq : t / w < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
              have hr : t % w < w := Nat.mod_lt t (Nat.pos_of_ne_zero hw0)
              simpa [flattenLimbBits, Vector.getElem_ofFn, hw0] using hbits.2 (t / w) hq (t % w) hr
      · tactic =>
          clear hMap hLt; split_cmode
          case causal.true => rename_i h _ _ _; cases h.1
          case causal.false => exact ⟨rfl, trivial⟩
  exact hv.causal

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

private theorem mulAddPosColGadget_triple {k : Nat}
    (x₁ r x₂ : Limbs k (Lin F)) (t : Nat)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (mulAddPosColGadget (H := H) x₁ r x₂ t)
      (fun mode n =>
        (match mode with
          | .sound _ | .complete _ _ => True
          | .causal noPub =>
              AllWires.all (Lin.wfBelow noPub n) x₁ ∧
              AllWires.all (Lin.wfBelow noPub n) r ∧
              AllWires.all (Lin.wfBelow noPub n) x₂) ∧
        ∀ (res : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                res.eval env =
                  ((mulAddPosColNat (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r)
                      (evalShape (In := Limbs k) env x₂) t : Nat) : F)
            | .causal noPub => res.wfBelow noPub m) →
          post res mode m)
      post eposts := by
  have hsb := schoolbookColGadgetAux_triple (F := F) (H := H) r x₂ t k (Nat.le_refl k)
  unfold mulAddPosColGadget schoolbookColGadget
  by_cases hlt : t < k
  · simp only [dite_eq_left hlt]
    sym =>
      vcgen [hsb]
      · tactic => clear hsb; split_cmode; all_goals grind
      · tactic =>
          clear hsb
          split_cmode
          case sound | complete =>
            rename_i env hpre hcol
            refine hpre.2 _ _ (by omega) ?_
            simp only [Lin.eval_compact, Lin.eval_add, hcol, mulAddPosColNat, dite_eq_left hlt,
              Vector.getElem_map, Nat.cast_add, FieldModel.cast_toNat, schoolbookColNat]
          case causal.false | causal.true =>
            rename_i hpre hcol
            exact hpre.2 _ _ (by omega)
              (Lin.wfBelow_compact (by rw [Lin.wfBelow_add]; exact ⟨hcol, (hpre.1.1 t hlt).mono (by omega)⟩))
  · simp only [dite_eq_right hlt]
    sym =>
      vcgen [hsb]
      · tactic => clear hsb; split_cmode; all_goals grind
      · tactic =>
          clear hsb
          split_cmode
          case sound | complete =>
            rename_i _ hpre hcol
            refine hpre.2 _ _ (by omega) ?_
            simp only [Lin.eval_compact, hcol, mulAddPosColNat, dite_eq_right hlt, Nat.add_zero,
              schoolbookColNat]
          case causal.false | causal.true =>
            rename_i hpre hcol
            exact hpre.2 _ _ (by omega) (Lin.wfBelow_compact hcol)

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
                IsBool (qHi.eval env) ∧
                limbsBounded w (evalShape (In := Limbs k) env rem)
            | .complete _ env =>
                limbsBounded w (evalShape (In := Limbs k) env x₁) ∧
                limbsBounded w (evalShape (In := Limbs k) env r) ∧
                limbsBounded w (evalShape (In := Limbs k) env x₂) ∧
                limbsBounded w (evalShape (In := Limbs k) env qLo) ∧
                IsBool (qHi.eval env) ∧
                limbsBounded w (evalShape (In := Limbs k) env rem) ∧
                posSupWeightedSum w (evalShape (In := Limbs k) env x₁)
                  (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) k =
                negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
                  (evalShape (In := Limbs k) env rem) k
            | .causal noPub =>
                AllWires.all (Lin.wfBelow noPub n) x₁ ∧
                AllWires.all (Lin.wfBelow noPub n) r ∧
                AllWires.all (Lin.wfBelow noPub n) x₂ ∧
                AllWires.all (Lin.wfBelow noPub n) qLo ∧
                qHi.wfBelow noPub n ∧
                AllWires.all (Lin.wfBelow noPub n) rem) ∧
          ∀ (cOut : Lin F) (m' : Nat), n ≤ m' →
            (match mode with
              | .sound env | .complete _ env =>
                  FieldModel.toNat (cOut.eval env) < 2 ^ (cw + 2) ∧
                  posSupWeightedSum w (evalShape (In := Limbs k) env x₁)
                    (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) m +
                    2 ^ (cw + 1) * (2 ^ (2 * w)) ^ m =
                  negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
                    (evalShape (In := Limbs k) env rem) m +
                    FieldModel.toNat (cOut.eval env) * (2 ^ (2 * w)) ^ m
              | .causal noPub => cOut.wfBelow noPub m') →
            post cOut mode m')
        post eposts
  | 0, _, post, eposts => by
      unfold mulAddSuperColCarryAux
      sym =>
        vcgen
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i hpre
              refine hpre.2 _ _ (Nat.le_refl _) ?_
              simp only [Lin.eval_const, posSupWeightedSum, negSupWeightedSum, pow_zero, mul_one, Nat.zero_add]
              have hO_lt : 2 ^ (cw + 1) < 2 ^ (cw + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
              have hO_mod : 2 ^ (cw + 1) < FieldModel.modulus F :=
                Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by omega)) hmod
              rw [FieldModel.toNat_natCast_of_lt hO_mod]
              exact ⟨hO_lt, rfl⟩
            case causal.false | causal.true =>
              rename_i hpre
              exact hpre.2 _ _ (Nat.le_refl _) (by simp)
  | m + 1, hm, post, eposts => by
      have hcw2_mod : 2 ^ (cw + 2) ≤ FieldModel.modulus F :=
        Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hmod
      have hih := mulAddSuperColCarryAux_triple hk1 hw1 hcw hmod mLimbs hmBd x₁ r x₂ qLo qHi rem m
        (Nat.le_of_succ_le hm)
      have hp0 := mulAddPosColGadget_triple (F := F) (H := H) x₁ r x₂ (2 * m)
      have hp1 := mulAddPosColGadget_triple (F := F) (H := H) x₁ r x₂ (2 * m + 1)
      have hrb := assertRangeBits_spec (F := F) (H := H) hcw2_mod
      unfold mulAddSuperColCarryAux
      sym =>
        vcgen [hih, hp0, hp1, hrb]
        · tactic => clear hih hp0 hp1 hrb; split_cmode; all_goals (rename_i hpre; exact hpre.1)
        · tactic =>
            clear hih hp0 hp1 hrb
            split_cmode
            case causal.false | causal.true =>
              rename_i hpre _
              exact ⟨limbs_wfBelow_mono hpre.1.1 (by omega),
                limbs_wfBelow_mono hpre.1.2.1 (by omega),
                limbs_wfBelow_mono hpre.1.2.2.1 (by omega)⟩
        · tactic =>
            clear hih hp0 hp1 hrb
            split_cmode
            case causal.false | causal.true =>
              rename_i hpre _ _
              exact ⟨limbs_wfBelow_mono hpre.1.1 (by omega),
                limbs_wfBelow_mono hpre.1.2.1 (by omega),
                limbs_wfBelow_mono hpre.1.2.2.1 (by omega)⟩
        · tactic =>
            clear hih hp0 hp1 hrb
            split_cmode
            case causal.false | causal.true =>
              rename_i hpre hcIn hp0W hp1W
              have hn0 := mulAddNegColLin_wfBelow mLimbs qLo qHi rem (2 * m)
                (limbs_wfBelow_mono hpre.1.2.2.2.1 (by omega))
                (hpre.1.2.2.2.2.1.mono (by omega))
                (limbs_wfBelow_mono hpre.1.2.2.2.2.2 (by omega))
              have hn1 := mulAddNegColLin_wfBelow mLimbs qLo qHi rem (2 * m + 1)
                (limbs_wfBelow_mono hpre.1.2.2.2.1 (by omega))
                (hpre.1.2.2.2.2.1.mono (by omega))
                (limbs_wfBelow_mono hpre.1.2.2.2.2.2 (by omega))
              exact GenWf.of_lin₃_map
                (fun _ pSup nSup cInV =>
                  (((PrimeField.toNat pSup + PrimeField.toNat cInV + 2 ^ (cw + 1) * 2 ^ (2 * w) -
                      (PrimeField.toNat nSup + 2 ^ (cw + 1))) / 2 ^ (2 * w) : Nat) : F))
                (by dsimp only [pSup]; apply Lin.wfBelow_compact; rw [Lin.wfBelow_add, Lin.wfBelow_scale]; exact ⟨hp0W.mono (by omega), hp1W⟩)
                (by dsimp only [nSup]; apply Lin.wfBelow_compact; rw [Lin.wfBelow_add, Lin.wfBelow_scale]; exact ⟨hn0.mono (by omega), hn1.mono (by omega)⟩)
                (hcIn.mono (by omega))
        · tactic =>
            clear hih hp0 hp1 hrb
            split_cmode
            case complete =>
              rename_i env hpre hPrevS hP0 hP1 hAlloc
              rcases hpre.1 with ⟨hx1, hr, hx2, hqLo, hqHi, hrem, htot⟩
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
              have hpSup_eval : Lin.eval env pos0 + ((2 ^ w : Nat) : F) * Lin.eval env pos1 = (P_m : F) := by
                simp only [hP0, hP1, P_m, evalShape_limbs, mulAddPosSupNat, Nat.cast_add, Nat.cast_mul]
              have hnSup_eval : (mulAddNegColLin mLimbs qLo qHi rem (2 * m)).eval env +
                  ((2 ^ w : Nat) : F) * (mulAddNegColLin mLimbs qLo qHi rem (2 * m + 1)).eval env =
                  (N_m : F) := by
                simp only [eval_mulAddNegColLin, N_m, mulAddNegSupNat, Nat.cast_add, Nat.cast_mul]
              set lhs := P_m + FieldModel.toNat (cIn.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w)
              set rhs := N_m + 2 ^ (cw + 1)
              have hdiff_lt : lhs - rhs < 2 ^ (cw + 2) * 2 ^ (2 * w) := by
                have h1 : FieldModel.toNat (cIn.eval env) < 2 ^ (cw + 2) := hPrevS.1
                have h2 : 2 ^ (cw + 2) = 2 * 2 ^ (cw + 1) := by
                  rw [show cw + 2 = (cw + 1) + 1 from rfl, Nat.pow_succ]; ring
                have h3 : 2 ^ (cw + 2) * 2 ^ (2 * w) = 2 * (2 ^ (cw + 1) * 2 ^ (2 * w)) := by
                  rw [show cw + 2 = (cw + 1) + 1 from rfl, Nat.pow_succ]; ring
                omega
              have hq_lt : (lhs - rhs) / 2 ^ (2 * w) < 2 ^ (cw + 2) :=
                Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hdiff_lt)
              have hq_mod : (lhs - rhs) / 2 ^ (2 * w) < FieldModel.modulus F :=
                Nat.lt_of_lt_of_le hq_lt hcw2_mod
              rw [hAlloc]
              dsimp only [pSup, nSup, oNat, b2Nat, baseF, baseNat]
              simp only [Lin.eval_compact, Lin.eval_add, Lin.eval_scale, hpSup_eval, hnSup_eval,
                FieldModel.primeField_toNat, FieldModel.toNat_natCast_of_lt hP_mod,
                FieldModel.toNat_natCast_of_lt hN_mod]
              rw [FieldModel.toNat_natCast_of_lt hq_mod]
              exact hq_lt
            case causal.false | causal.true => solve_wfBelow
        · tactic =>
            clear hih hp0 hp1 hrb
            split_cmode
            case complete =>
              rename_i env hpre hPrevS hP0 hP1 hAlloc _
              rcases hpre.1 with ⟨hx1, hr, hx2, hqLo, hqHi, hrem, htot⟩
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
              have hpSup_eval : Lin.eval env pos0 + ((2 ^ w : Nat) : F) * Lin.eval env pos1 = (P_m : F) := by
                simp only [hP0, hP1, P_m, evalShape_limbs, mulAddPosSupNat, Nat.cast_add, Nat.cast_mul]
              have hnSup_eval : (mulAddNegColLin mLimbs qLo qHi rem (2 * m)).eval env +
                  ((2 ^ w : Nat) : F) * (mulAddNegColLin mLimbs qLo qHi rem (2 * m + 1)).eval env =
                  (N_m : F) := by
                simp only [eval_mulAddNegColLin, N_m, mulAddNegSupNat, Nat.cast_add, Nat.cast_mul]
              obtain ⟨kp, hkp⟩ := weightedSum_sub_dvd (2 ^ (2 * w))
                (mulAddPosSupNat w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r)
                  (evalShape (In := Limbs k) env x₂))
                (posSupWeightedSum w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r)
                  (evalShape (In := Limbs k) env x₂)) (fun _ => rfl) (m + 1) k hm
              obtain ⟨kn, hkn⟩ := weightedSum_sub_dvd (2 ^ (2 * w))
                (mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
                  (evalShape (In := Limbs k) env rem))
                (negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
                  (evalShape (In := Limbs k) env rem)) (fun _ => rfl) (m + 1) k hm
              have hP_mono := weightedSum_mono (2 ^ (2 * w))
                (mulAddPosSupNat w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r)
                  (evalShape (In := Limbs k) env x₂))
                (posSupWeightedSum w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r)
                  (evalShape (In := Limbs k) env x₂)) (fun _ => rfl) (m + 1) k hm
              have hN_mono := weightedSum_mono (2 ^ (2 * w))
                (mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
                  (evalShape (In := Limbs k) env rem))
                (negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
                  (evalShape (In := Limbs k) env rem)) (fun _ => rfl) (m + 1) k hm
              set lhs := P_m + FieldModel.toNat (cIn.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w)
              set rhs := N_m + 2 ^ (cw + 1)
              have hrhs_le : rhs ≤ lhs := by omega
              have hdvd : 2 ^ (2 * w) ∣ (lhs - rhs) := by
                have hB2pos : 0 < (2 ^ (2 * w)) ^ m := Nat.pow_pos (Nat.pow_pos (by omega))
                have hmul_dvd : (2 ^ (2 * w)) ^ (m + 1) ∣ (lhs - rhs) * (2 ^ (2 * w)) ^ m := by
                  have hstep_eq :
                      posSupWeightedSum w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r)
                        (evalShape (In := Limbs k) env x₂) (m + 1) + 2 ^ (cw + 1) * (2 ^ (2 * w)) ^ (m + 1) +
                      rhs * (2 ^ (2 * w)) ^ m =
                      negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
                        (evalShape (In := Limbs k) env rem) (m + 1) + lhs * (2 ^ (2 * w)) ^ m := by
                    simp only [posSupWeightedSum, negSupWeightedSum, lhs, rhs, evalShape_limbs]
                    have hps : (2 ^ (2 * w)) ^ (m + 1) = (2 ^ (2 * w)) ^ m * 2 ^ (2 * w) := Nat.pow_succ _ _
                    have hih := hPrevS.2
                    have hE1 : (P_m + FieldModel.toNat (cIn.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w)) * (2 ^ (2 * w)) ^ m =
                        P_m * (2 ^ (2 * w)) ^ m + FieldModel.toNat (cIn.eval env) * (2 ^ (2 * w)) ^ m +
                        2 ^ (cw + 1) * ((2 ^ (2 * w)) ^ m * 2 ^ (2 * w)) := by ring
                    have hE2 : (N_m + 2 ^ (cw + 1)) * (2 ^ (2 * w)) ^ m =
                        N_m * (2 ^ (2 * w)) ^ m + 2 ^ (cw + 1) * (2 ^ (2 * w)) ^ m := by ring
                    rw [hps, hE1, hE2]; dsimp only [P_m, N_m]; simp only [evalShape_limbs]; omega
                  have hsum_eq :
                      posSupWeightedSum w (evalShape (In := Limbs k) env x₁) (evalShape (In := Limbs k) env r)
                        (evalShape (In := Limbs k) env x₂) (m + 1) + (2 ^ (2 * w)) ^ (m + 1) * kp =
                      negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
                        (evalShape (In := Limbs k) env rem) (m + 1) + (2 ^ (2 * w)) ^ (m + 1) * kn := by
                    simp only [evalShape_limbs] at hkp hkn hP_mono hN_mono htot ⊢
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
              have hnat_eq : P_m + FieldModel.toNat (cIn.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w) =
                  N_m + 2 ^ (cw + 1) + ((lhs - rhs) / 2 ^ (2 * w)) * 2 ^ (2 * w) := by
                have h1 : lhs = rhs + ((lhs - rhs) / 2 ^ (2 * w)) * 2 ^ (2 * w) := by
                  rw [Nat.div_mul_cancel hdvd, Nat.add_sub_of_le hrhs_le]
                exact h1
              have hcast_eq := congrArg (fun x : Nat => (x : F)) hnat_eq
              simp only [P_m, N_m, mulAddPosSupNat, mulAddNegSupNat, Nat.cast_add, Nat.cast_mul,
                FieldModel.cast_toNat] at hcast_eq
              dsimp only [pSup, nSup, oNat, b2Nat, baseF, baseNat, oF, ob2F, b2F]
              simp only [Lin.eval_compact, Lin.eval_add, Lin.eval_scale, Lin.eval_const]
              rw [hAlloc]
              dsimp only [pSup, nSup, oNat, b2Nat, baseF, baseNat]
              simp only [Lin.eval_compact, Lin.eval_add, Lin.eval_scale,
                hpSup_eval, hnSup_eval, FieldModel.primeField_toNat,
                FieldModel.toNat_natCast_of_lt hP_mod, FieldModel.toNat_natCast_of_lt hN_mod]
              simp only [P_m, N_m, lhs, rhs, mulAddPosSupNat, mulAddNegSupNat, Nat.cast_add, Nat.cast_mul] at hcast_eq ⊢
              linear_combination hcast_eq
            case causal.true =>
              rename_i hpre hcIn hp0W hp1W hcOutW _
              have hn0 := mulAddNegColLin_wfBelow mLimbs qLo qHi rem (2 * m)
                (limbs_wfBelow_mono hpre.1.2.2.2.1 (by omega))
                (hpre.1.2.2.2.2.1.mono (by omega))
                (limbs_wfBelow_mono hpre.1.2.2.2.2.2 (by omega))
              have hn1 := mulAddNegColLin_wfBelow mLimbs qLo qHi rem (2 * m + 1)
                (limbs_wfBelow_mono hpre.1.2.2.2.1 (by omega))
                (hpre.1.2.2.2.2.1.mono (by omega))
                (limbs_wfBelow_mono hpre.1.2.2.2.2.2 (by omega))
              dsimp only [pSup, nSup]
              exact ⟨⟨⟨Lin.noPub_compact ⟨hp0W.1, hp1W.1⟩, hcIn.1⟩, trivial⟩,
                ⟨Lin.noPub_compact ⟨hn0.1, hn1.1⟩, trivial⟩, hcOutW.1⟩
        · tactic =>
            clear hih hp0 hp1 hrb
            split_cmode
            case sound | complete =>
              rename_i env hpre ih hP0 hP1 _ hcOut_lt hEqF
              refine hpre.2 _ _ (by omega) ⟨hcOut_lt, ?_⟩
              have hx1 := hpre.1.1
              have hr := hpre.1.2.1
              have hx2 := hpre.1.2.2.1
              have hqLo := hpre.1.2.2.2.1
              have hqHi := hpre.1.2.2.2.2.1
              have hrem : limbsBounded w (evalShape (In := Limbs k) env rem) := by
                first | exact hpre.1.2.2.2.2.2 | exact hpre.1.2.2.2.2.2.1
              dsimp only [pSup, nSup] at hEqF
              simp only [Lin.eval_add, Lin.eval_scale, Lin.eval_const, Lin.eval_compact, hP0, hP1,
                eval_mulAddNegColLin] at hEqF
              set P_m := mulAddPosSupNat w (evalShape (In := Limbs k) env x₁)
                (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) m
              set N_m := mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env qLo) (qHi.eval env)
                (evalShape (In := Limbs k) env rem) m
              have hLhsCast :
                  ((P_m + FieldModel.toNat (Lin.eval env cIn) + 2 ^ (cw + 1) * 2 ^ (2 * w) : Nat) : F) =
                  ((N_m + 2 ^ (cw + 1) + FieldModel.toNat (Lin.eval env cOut) * 2 ^ (2 * w) : Nat) : F) := by
                simp only [P_m, N_m, mulAddPosSupNat, mulAddNegSupNat, Nat.cast_add, Nat.cast_mul,
                  FieldModel.cast_toNat, evalShape_limbs]
                dsimp only [baseF, b2F, oF, ob2F, baseNat, b2Nat, oNat] at hEqF
                simp only [evalShape_limbs, Nat.cast_mul] at hEqF
                linear_combination hEqF
              have hP_lt : P_m < 2 ^ (cw + 1) * 2 ^ (2 * w) := by
                have h := superCol_add_offset_lt hk1 hw1 hcw
                  (mulAddPosColNat_le hx1 hr hx2 (2 * m)) (mulAddPosColNat_le hx1 hr hx2 (2 * m + 1))
                dsimp only [P_m, mulAddPosSupNat]
                simp only [evalShape_limbs] at h ⊢
                omega
              have hN_lt : N_m + 2 ^ (cw + 1) < 2 ^ (cw + 1) * 2 ^ (2 * w) := by
                have h := superCol_add_offset_lt hk1 hw1 hcw
                  (mulAddNegColNat_le hmBd hqLo hqHi hrem (2 * m))
                  (mulAddNegColNat_le hmBd hqLo hqHi hrem (2 * m + 1))
                dsimp only [N_m, mulAddNegSupNat]
                simp only [evalShape_limbs] at h ⊢
                omega
              have hpow_eq : 2 ^ (cw + 2) * 2 ^ (2 * w) = 2 * (2 ^ (cw + 1) * 2 ^ (2 * w)) := by
                rw [show cw + 2 = (cw + 1) + 1 from rfl, Nat.pow_succ]; ring
              have hbound4 : 4 * (2 ^ (cw + 1) * 2 ^ (2 * w)) = 2 ^ (2 * w + cw + 3) := by
                rw [← Nat.pow_add]; have : 4 = 2 ^ 2 := by decide
                rw [this, ← Nat.pow_add]; congr 1; omega
              have hLhsLt : P_m + FieldModel.toNat (Lin.eval env cIn) + 2 ^ (cw + 1) * 2 ^ (2 * w) <
                  FieldModel.modulus F := by
                have h1 := ih.1
                have h2 : 2 ^ (cw + 2) ≤ 2 ^ (cw + 1) * 2 ^ (2 * w) := by
                  have hB2 : 2 ≤ 2 ^ (2 * w) := by
                    have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
                    simpa using this
                  rw [show cw + 2 = (cw + 1) + 1 from rfl, Nat.pow_succ]
                  exact Nat.mul_le_mul_left _ hB2
                omega
              have hRhsLt : N_m + 2 ^ (cw + 1) + FieldModel.toNat (Lin.eval env cOut) * 2 ^ (2 * w) <
                  FieldModel.modulus F := by
                have h1 : FieldModel.toNat (Lin.eval env cOut) * 2 ^ (2 * w) < 2 ^ (cw + 2) * 2 ^ (2 * w) :=
                  Nat.mul_lt_mul_of_pos_right hcOut_lt (Nat.pow_pos (by omega))
                omega
              have hEqNat : P_m + FieldModel.toNat (Lin.eval env cIn) + 2 ^ (cw + 1) * 2 ^ (2 * w) =
                  N_m + 2 ^ (cw + 1) + FieldModel.toNat (Lin.eval env cOut) * 2 ^ (2 * w) := by
                have := congrArg FieldModel.toNat hLhsCast
                rwa [FieldModel.toNat_natCast_of_lt hLhsLt, FieldModel.toNat_natCast_of_lt hRhsLt] at this
              simp only [posSupWeightedSum, negSupWeightedSum]
              have hpow_succ : (2 ^ (2 * w)) ^ (m + 1) = (2 ^ (2 * w)) ^ m * 2 ^ (2 * w) := Nat.pow_succ _ _
              have hih := ih.2
              have hmul_eq := congrArg (· * (2 ^ (2 * w)) ^ m) hEqNat
              rw [hpow_succ]
              have hE1 : (P_m + FieldModel.toNat (Lin.eval env cIn) + 2 ^ (cw + 1) * 2 ^ (2 * w)) * (2 ^ (2 * w)) ^ m =
                  P_m * (2 ^ (2 * w)) ^ m + FieldModel.toNat (Lin.eval env cIn) * (2 ^ (2 * w)) ^ m +
                  2 ^ (cw + 1) * ((2 ^ (2 * w)) ^ m * 2 ^ (2 * w)) := by ring
              have hE2 : (N_m + 2 ^ (cw + 1) + FieldModel.toNat (Lin.eval env cOut) * 2 ^ (2 * w)) * (2 ^ (2 * w)) ^ m =
                  N_m * (2 ^ (2 * w)) ^ m + 2 ^ (cw + 1) * (2 ^ (2 * w)) ^ m +
                  FieldModel.toNat (Lin.eval env cOut) * ((2 ^ (2 * w)) ^ m * 2 ^ (2 * w)) := by ring
              simp only [P_m, N_m, evalShape_limbs] at hE1 hE2 hmul_eq
              omega
            case causal.false | causal.true =>
              rename_i hpre _ _ _ hcOutW _ _
              exact hpre.2 _ _ (by omega) (hcOutW.mono (by omega))

theorem limbsMulAddModGrouped_relocVerified {w cw k : Nat} {mLimbs : Limbs k F}
    (hk1 : 1 ≤ k) (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw)
    (hmod : 2 ^ (2 * w + cw + 3) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs) :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified
      (fun inp => limbsMulAddModGrouped w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
  apply cwp_to_relocVerified
  intro ⟨x₁, r, x₂⟩
  unfold limbsMulAddModGrouped limbsMulAddModSpec
  dsimp only
  have hw : 2 ^ w ≤ FieldModel.modulus F :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hmod
  have hmBool : limbsBoundedBool w mLimbs = true := limbsBoundedBool_eq_true.mpr hmBd
  have hmNe0 : (limbsToNat w mLimbs != 0) = true := by simp [Nat.ne_of_gt hmPos]
  have hmNe : limbsToNat w mLimbs ≠ 0 := Nat.ne_of_gt hmPos
  have hguard : (decide (1 ≤ k) && decide (1 ≤ w) && decide (k * 2 ^ w ≤ 2 ^ cw) &&
      decide (2 ^ (2 * w + cw + 3) ≤ FieldModel.modulus F) &&
      limbsBoundedBool w mLimbs && (limbsToNat w mLimbs != 0)) = true := by
    simp [hk1, hw1, hcw, hmod, hmBool, hmNe0]
  have hrb := assertLimbsRange_spec (F := F) (H := H) (k := k) hw
  have hcf := assertLimbsCanonicalFast_spec (F := F) (H := H) hw hmBd
  have hcarry := mulAddSuperColCarryAux_triple (F := F) (H := H) hk1 hw1 hcw hmod mLimbs hmBd
    x₁ r x₂
  have hp0 := mulAddPosColGadget_triple (F := F) (H := H) x₁ r x₂ (2 * (k - 1))
  have hp1 := mulAddPosColGadget_triple (F := F) (H := H) x₁ r x₂ (2 * (k - 1) + 1)
  sym =>
    vcgen [hrb, hcf, hcarry, hp0, hp1]
    · tactic => clear hrb hcf hcarry hp0 hp1; split_cmode; exact hguard
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _
          exact genWf_of_limbs₃_map
            (fun _ av bv cv =>
              let mNat := limbsToNat w mLimbs
              let qVal := if mNat = 0 then 0 else (limbsToNat w av + limbsToNat w bv * limbsToNat w cv) / mNat
              (natToLimbs k w (qVal % (2 ^ w) ^ k)).limbs)
            (limbs_wfBelow_mono hpre.1 (by omega))
            (limbs_wfBelow_mono hpre.2.1 (by omega))
            (limbs_wfBelow_mono hpre.2.2 (by omega))
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _ _
          exact genWf_of_limbs₃_map
            (fun _ av bv cv =>
              let mNat := limbsToNat w mLimbs
              let qVal := if mNat = 0 then 0 else (limbsToNat w av + limbsToNat w bv * limbsToNat w cv) / mNat
              ((qVal / (2 ^ w) ^ k : Nat) : F))
            (limbs_wfBelow_mono hpre.1 (by omega))
            (limbs_wfBelow_mono hpre.2.1 (by omega))
            (limbs_wfBelow_mono hpre.2.2 (by omega))
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _ _ _
          exact genWf_of_limbs₃_map
            (fun _ av bv cv =>
              let mNat := limbsToNat w mLimbs
              let remVal := if mNat = 0 then 0 else (limbsToNat w av + limbsToNat w bv * limbsToNat w cv) % mNat
              (natToLimbs k w remVal).limbs)
            (limbs_wfBelow_mono hpre.1 (by omega))
            (limbs_wfBelow_mono hpre.2.1 (by omega))
            (limbs_wfBelow_mono hpre.2.2 (by omega))
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case complete =>
          rename_i hqLo _ _
          simp only [hqLo.2, hmNe, ↓reduceIte]
          exact limbsBounded_natToLimbs hw _
        case causal.false | causal.true =>
          rename_i hqLo _ _
          exact limbs_wfBelow_mono hqLo (by omega)
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case complete =>
          rename_i hpre _ _ hqHi _ _
          set x1Val := limbsToNat w (evalShape (In := Limbs k) _ x₁)
          set rVal := limbsToNat w (evalShape (In := Limbs k) _ r)
          set x2Val := limbsToNat w (evalShape (In := Limbs k) _ x₂)
          set mNat := limbsToNat w mLimbs
          set bkNat := (2 ^ w) ^ k
          set qVal := (x1Val + rVal * x2Val) / mNat
          have hqVal_le : qVal ≤ bkNat := by
            have hdm := Nat.div_add_mod (rVal * x2Val) mNat
            rw [Nat.mul_comm] at hdm
            have h1 : x1Val + (rVal * x2Val) % mNat < 2 * mNat := hpre.2.2
            have hlt_mul : x1Val + rVal * x2Val < mNat * ((rVal * x2Val) / mNat + 2) := by
              have : ((rVal * x2Val) / mNat) * mNat + 2 * mNat = mNat * ((rVal * x2Val) / mNat + 2) := by ring
              omega
            have hq_lt := Nat.div_lt_of_lt_mul hlt_mul
            have hqmul : (rVal * x2Val) / mNat < bkNat := hpre.2.1
            omega
          have hqHi_le : qVal / bkNat ≤ 1 := by
            have hbk_pos : 0 < bkNat := Nat.pow_pos (Nat.pow_pos (by omega))
            exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega : qVal < bkNat * 2))
          rw [hqHi]; simp only [hmNe, ↓reduceIte]
          change (((qVal / bkNat : Nat) : F) = 0 ∨ ((qVal / bkNat : Nat) : F) = 1)
          cases hq : qVal / bkNat with
          | zero => exact Or.inl Nat.cast_zero
          | succ d =>
              have hd0 : d = 0 := by omega
              subst hd0; exact Or.inr Nat.cast_one
        case causal.true =>
          rename_i hqHi _ _
          exact hqHi.1
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case complete =>
          rename_i hrem _ _
          let env : Env F := ‹Env F›
          have hRemValLt : (limbsToNat w (evalShape (In := Limbs k) env x₁) +
              limbsToNat w (evalShape (In := Limbs k) env r) *
              limbsToNat w (evalShape (In := Limbs k) env x₂)) % limbsToNat w mLimbs < (2 ^ w) ^ k :=
            Nat.lt_of_lt_of_le (Nat.mod_lt _ hmPos) (Nat.le_of_lt (limbsToNat_lt hmBd))
          simp only [env, evalShape_limbs] at hRemValLt
          simp only [hrem.2, hmNe, ↓reduceIte]
          exact ⟨limbsBounded_natToLimbs hw _, by rw [limbsToNat_natToLimbs hw hRemValLt]; exact Nat.mod_lt _ hmPos⟩
        case causal.false | causal.true =>
          rename_i hrem _ _
          exact limbs_wfBelow_mono hrem (by omega)
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case sound =>
          rename_i hpre _ _ _ _ hqLoBd hqHiBool hRemCanon
          exact ⟨hpre.1, hpre.2.1, hpre.2.2, hqLoBd, hqHiBool, hRemCanon.1⟩
        case complete =>
          rename_i hpre _ hqLo hqHi hrem hqLoBd hqHiBool hRemCanon
          let env : Env F := ‹Env F›
          set x1Val := limbsToNat w (evalShape (In := Limbs k) env x₁)
          set rVal := limbsToNat w (evalShape (In := Limbs k) env r)
          set x2Val := limbsToNat w (evalShape (In := Limbs k) env x₂)
          set mNat := limbsToNat w mLimbs
          set bkNat := (2 ^ w) ^ k
          set qVal := (x1Val + rVal * x2Val) / mNat
          set remVal := (x1Val + rVal * x2Val) % mNat
          have hqVal_le : qVal ≤ bkNat := by
            have hdm := Nat.div_add_mod (rVal * x2Val) mNat
            rw [Nat.mul_comm] at hdm
            have h1 : x1Val + (rVal * x2Val) % mNat < 2 * mNat := hpre.2.2
            have hlt_mul : x1Val + rVal * x2Val < mNat * ((rVal * x2Val) / mNat + 2) := by
              have : ((rVal * x2Val) / mNat) * mNat + 2 * mNat = mNat * ((rVal * x2Val) / mNat + 2) := by ring
              omega
            have hq_lt := Nat.div_lt_of_lt_mul hlt_mul
            have hqmul : (rVal * x2Val) / mNat < bkNat := hpre.2.1
            omega
          have hqHi_le : qVal / bkNat ≤ 1 := by
            have hbk_pos : 0 < bkNat := Nat.pow_pos (Nat.pow_pos (by omega))
            exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega : qVal < bkNat * 2))
          have hqLoNat : limbsToNat w (evalShape (In := Limbs k) env ⟨qLoVec⟩) = qVal % bkNat := by
            have hqLoEq : evalShape (In := Limbs k) env ⟨qLoVec⟩ = natToLimbs k w (qVal % bkNat) := by
              simp only [env, evalShape_limbs, hqLo.2, hmNe, ↓reduceIte, x1Val, rVal, x2Val, mNat, bkNat, qVal]
            rw [hqLoEq, limbsToNat_natToLimbs hw (Nat.mod_lt _ (Nat.pow_pos (Nat.pow_pos (by omega))))]
          have hqHiNat : FieldModel.toNat (qHi.eval env) = qVal / bkNat := by
            dsimp only [env]; rw [hqHi]; simp only [hmNe, ↓reduceIte]
            change FieldModel.toNat ((qVal / bkNat : Nat) : F) = qVal / bkNat
            rw [FieldModel.toNat_natCast_of_lt]
            have h2mod : 2 ≤ FieldModel.modulus F := by
              have : 2 ^ 1 ≤ 2 ^ (2 * w + cw + 3) := Nat.pow_le_pow_right (by omega) (by omega); omega
            omega
          have hRemNat : limbsToNat w (evalShape (In := Limbs k) env ⟨remVec⟩) = remVal := by
            have hRemEq : evalShape (In := Limbs k) env ⟨remVec⟩ = natToLimbs k w remVal := by
              simp only [env, evalShape_limbs, hrem.2, hmNe, ↓reduceIte, x1Val, rVal, x2Val, mNat, remVal]
            rw [hRemEq, limbsToNat_natToLimbs hw (Nat.lt_of_lt_of_le (Nat.mod_lt _ hmPos) (Nat.le_of_lt (limbsToNat_lt hmBd)))]
          refine ⟨hpre.1.1, hpre.1.2.1, hpre.1.2.2, hqLoBd, hqHiBool, hRemCanon.1, ?_⟩
          dsimp only [env] at hqLoNat hqHiNat hRemNat
          simp only [evalShape_limbs] at hqLoNat hqHiNat hRemNat
          rw [posSupWeightedSum_eq, negSupWeightedSum_eq, hqLoNat, hqHiNat, hRemNat]
          have hq_recomp : qVal % bkNat + qVal / bkNat * bkNat = qVal := by
            rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod qVal bkNat
          have hbk_eq : (2 ^ w) ^ k = bkNat := rfl
          rw [hbk_eq, hq_recomp]
          have hdivmod := Nat.div_add_mod (x1Val + rVal * x2Val) mNat
          rw [Nat.mul_comm] at hdivmod; exact hdivmod.symm
        case causal.false | causal.true =>
          rename_i hpre _ hqLo hqHi hrem _ _ _
          exact ⟨limbs_wfBelow_mono hpre.1 (by omega), limbs_wfBelow_mono hpre.2.1 (by omega),
            limbs_wfBelow_mono hpre.2.2 (by omega), limbs_wfBelow_mono hqLo (by omega),
            hqHi.mono (by omega), limbs_wfBelow_mono hrem (by omega)⟩
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _ _ _ _ _ _ _ _
          exact ⟨limbs_wfBelow_mono hpre.1 (by omega), limbs_wfBelow_mono hpre.2.1 (by omega),
            limbs_wfBelow_mono hpre.2.2 (by omega)⟩
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _ _ _ _ _ _ _ _ _
          exact ⟨limbs_wfBelow_mono hpre.1 (by omega), limbs_wfBelow_mono hpre.2.1 (by omega),
            limbs_wfBelow_mono hpre.2.2 (by omega)⟩
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case complete =>
          rename_i hpre _ hqLo hqHi hrem _ _ _ hCarryS hP0 hP1
          let env : Env F := ‹Env F›
          set x1Val := limbsToNat w (evalShape (In := Limbs k) env x₁)
          set rVal := limbsToNat w (evalShape (In := Limbs k) env r)
          set x2Val := limbsToNat w (evalShape (In := Limbs k) env x₂)
          set mNat := limbsToNat w mLimbs
          set bkNat := (2 ^ w) ^ k
          set qVal := (x1Val + rVal * x2Val) / mNat
          set remVal := (x1Val + rVal * x2Val) % mNat
          have hqVal_le : qVal ≤ bkNat := by
            have hdm := Nat.div_add_mod (rVal * x2Val) mNat
            rw [Nat.mul_comm] at hdm
            have h1 : x1Val + (rVal * x2Val) % mNat < 2 * mNat := hpre.2.2
            have hlt_mul : x1Val + rVal * x2Val < mNat * ((rVal * x2Val) / mNat + 2) := by
              have : ((rVal * x2Val) / mNat) * mNat + 2 * mNat = mNat * ((rVal * x2Val) / mNat + 2) := by ring
              omega
            have hq_lt := Nat.div_lt_of_lt_mul hlt_mul
            have hqmul : (rVal * x2Val) / mNat < bkNat := hpre.2.1
            omega
          have hqHi_le : qVal / bkNat ≤ 1 := by
            have hbk_pos : 0 < bkNat := Nat.pow_pos (Nat.pow_pos (by omega))
            exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega : qVal < bkNat * 2))
          have hqLoNat : limbsToNat w (evalShape (In := Limbs k) env ⟨qLoVec⟩) = qVal % bkNat := by
            have hqLoEq : evalShape (In := Limbs k) env ⟨qLoVec⟩ = natToLimbs k w (qVal % bkNat) := by
              simp only [env, evalShape_limbs, hqLo.2, hmNe, ↓reduceIte, x1Val, rVal, x2Val, mNat, bkNat, qVal]
            rw [hqLoEq, limbsToNat_natToLimbs hw (Nat.mod_lt _ (Nat.pow_pos (Nat.pow_pos (by omega))))]
          have hqHiNat : FieldModel.toNat (qHi.eval env) = qVal / bkNat := by
            dsimp only [env]; rw [hqHi]; simp only [hmNe, ↓reduceIte]
            change FieldModel.toNat ((qVal / bkNat : Nat) : F) = qVal / bkNat
            rw [FieldModel.toNat_natCast_of_lt]
            have h2mod : 2 ≤ FieldModel.modulus F := by
              have : 2 ^ 1 ≤ 2 ^ (2 * w + cw + 3) := Nat.pow_le_pow_right (by omega) (by omega); omega
            omega
          have hRemNat : limbsToNat w (evalShape (In := Limbs k) env ⟨remVec⟩) = remVal := by
            have hRemEq : evalShape (In := Limbs k) env ⟨remVec⟩ = natToLimbs k w remVal := by
              simp only [env, evalShape_limbs, hrem.2, hmNe, ↓reduceIte, x1Val, rVal, x2Val, mNat, remVal]
            rw [hRemEq, limbsToNat_natToLimbs hw (Nat.lt_of_lt_of_le (Nat.mod_lt _ hmPos) (Nat.le_of_lt (limbsToNat_lt hmBd)))]
          have htot :
              posSupWeightedSum w (evalShape (In := Limbs k) env x₁)
                (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) k =
              negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env ⟨qLoVec⟩) (qHi.eval env)
                (evalShape (In := Limbs k) env ⟨remVec⟩) k := by
            rw [posSupWeightedSum_eq, negSupWeightedSum_eq, hqLoNat, hqHiNat, hRemNat]
            have hq_recomp : qVal % bkNat + qVal / bkNat * bkNat = qVal := by
              rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod qVal bkNat
            have hbk_eq : (2 ^ w) ^ k = bkNat := rfl
            rw [hbk_eq, hq_recomp]
            have hdivmod := Nat.div_add_mod (x1Val + rVal * x2Val) mNat
            rw [Nat.mul_comm] at hdivmod; exact hdivmod.symm
          have hk_eq : k - 1 + 1 = k := by omega
          have htot' :
              posSupWeightedSum w (evalShape (In := Limbs k) env x₁)
                (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) (k - 1 + 1) =
              negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env ⟨qLoVec⟩) (qHi.eval env)
                (evalShape (In := Limbs k) env ⟨remVec⟩) (k - 1 + 1) := by
            simpa only [hk_eq] using htot
          simp only [posSupWeightedSum, negSupWeightedSum] at htot'
          have hB2pos : 0 < (2 ^ (2 * w)) ^ (k - 1) := Nat.pow_pos (Nat.pow_pos (by omega))
          set P_last := mulAddPosSupNat w (evalShape (In := Limbs k) env x₁)
            (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) (k - 1)
          set N_last := mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env ⟨qLoVec⟩) (qHi.eval env)
            (evalShape (In := Limbs k) env ⟨remVec⟩) (k - 1)
          have hFinalNat : P_last + FieldModel.toNat (cPrev.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w) =
              N_last + (2 ^ (cw + 1) + 2 ^ (cw + 1) * 2 ^ (2 * w)) := by
            have hih := hCarryS.2
            simp only [env, evalShape_limbs] at htot' P_last N_last
            have hmul : (P_last + FieldModel.toNat (cPrev.eval env)) * (2 ^ (2 * w)) ^ (k - 1) =
                (N_last + 2 ^ (cw + 1)) * (2 ^ (2 * w)) ^ (k - 1) := by
              have hE1 : (P_last + FieldModel.toNat (cPrev.eval env)) * (2 ^ (2 * w)) ^ (k - 1) =
                  P_last * (2 ^ (2 * w)) ^ (k - 1) + FieldModel.toNat (cPrev.eval env) * (2 ^ (2 * w)) ^ (k - 1) := by ring
              have hE2 : (N_last + 2 ^ (cw + 1)) * (2 ^ (2 * w)) ^ (k - 1) =
                  N_last * (2 ^ (2 * w)) ^ (k - 1) + 2 ^ (cw + 1) * (2 ^ (2 * w)) ^ (k - 1) := by ring
              dsimp only [env] at hE1 hE2 ⊢; omega
            have hcancel := Nat.eq_of_mul_eq_mul_right hB2pos hmul
            omega
          have hcast := congrArg (fun x : Nat => (x : F)) hFinalNat
          simp only [P_last, N_last, mulAddPosSupNat, mulAddNegSupNat, Nat.cast_add, Nat.cast_mul,
            FieldModel.cast_toNat, env, evalShape_limbs] at hcast
          simp only [Lin.eval_add, Lin.eval_scale, Lin.eval_const, Lin.eval_compact, hP0, hP1,
            eval_mulAddNegColLin, evalShape_limbs, Nat.cast_add, Nat.cast_mul]
          linear_combination hcast
        case causal.true =>
          rename_i hqLo hqHi hrem _ _ _ hcPrev hp0W hp1W
          have hn0 := mulAddNegColLin_wfBelow mLimbs ⟨qLoVec⟩ qHi ⟨remVec⟩ (2 * (k - 1))
            (limbs_wfBelow_mono hqLo (by omega)) (hqHi.mono (by omega)) hrem
          have hn1 := mulAddNegColLin_wfBelow mLimbs ⟨qLoVec⟩ qHi ⟨remVec⟩ (2 * (k - 1) + 1)
            (limbs_wfBelow_mono hqLo (by omega)) (hqHi.mono (by omega)) hrem
          exact ⟨⟨⟨Lin.noPub_compact ⟨hp0W.1, hp1W.1⟩, hcPrev.1⟩, trivial⟩,
            ⟨Lin.noPub_compact ⟨hn0.1, hn1.1⟩, trivial⟩⟩
    · tactic =>
        clear hrb hcf hcarry hp0 hp1; split_cmode
        case sound | complete =>
          rename_i hpre _ _ _ _ hqLoBd hqHiBool hRemCanon hCarry hP0 hP1 hcFinal
          let env : Env F := ‹Env F›
          have hx1 : limbsBounded w (evalShape (In := Limbs k) env x₁) := by first | exact hpre.1 | exact hpre.1.1
          have hr : limbsBounded w (evalShape (In := Limbs k) env r) := by first | exact hpre.2.1 | exact hpre.1.2.1
          have hx2 : limbsBounded w (evalShape (In := Limbs k) env x₂) := by first | exact hpre.2.2 | exact hpre.1.2.2
          set P_last := mulAddPosSupNat w (evalShape (In := Limbs k) env x₁)
            (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) (k - 1)
          set N_last := mulAddNegSupNat w mLimbs (evalShape (In := Limbs k) env ⟨qLoVec⟩) (qHi.eval env)
            (evalShape (In := Limbs k) env ⟨remVec⟩) (k - 1)
          have hFinalF :
              ((P_last + FieldModel.toNat (cPrev.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w) : Nat) : F) =
              ((N_last + (2 ^ (cw + 1) + 2 ^ (cw + 1) * 2 ^ (2 * w)) : Nat) : F) := by
            simp only [Lin.eval_add, Lin.eval_scale, Lin.eval_const, Lin.eval_compact, hP0, hP1,
              eval_mulAddNegColLin, Nat.cast_add, Nat.cast_mul] at hcFinal
            simp only [P_last, N_last, mulAddPosSupNat, mulAddNegSupNat, Nat.cast_add, Nat.cast_mul,
              FieldModel.cast_toNat, env, evalShape_limbs]
            simp only [evalShape_limbs] at hcFinal
            linear_combination hcFinal
          have hP_lt : P_last < 2 ^ (cw + 1) * 2 ^ (2 * w) := by
            have h := superCol_add_offset_lt hk1 hw1 hcw
              (mulAddPosColNat_le hx1 hr hx2 (2 * (k - 1)))
              (mulAddPosColNat_le hx1 hr hx2 (2 * (k - 1) + 1))
            dsimp only [P_last, mulAddPosSupNat]
            simp only [evalShape_limbs] at h ⊢
            omega
          have hN_lt : N_last + 2 ^ (cw + 1) < 2 ^ (cw + 1) * 2 ^ (2 * w) := by
            have h := superCol_add_offset_lt hk1 hw1 hcw
              (mulAddNegColNat_le hmBd hqLoBd hqHiBool hRemCanon.1 (2 * (k - 1)))
              (mulAddNegColNat_le hmBd hqLoBd hqHiBool hRemCanon.1 (2 * (k - 1) + 1))
            dsimp only [N_last, mulAddNegSupNat, env]
            simp only [evalShape_limbs] at h ⊢
            omega
          have hbound4 : 4 * (2 ^ (cw + 1) * 2 ^ (2 * w)) = 2 ^ (2 * w + cw + 3) := by
            rw [← Nat.pow_add]; have : 4 = 2 ^ 2 := by decide
            rw [this, ← Nat.pow_add]; congr 1; omega
          have hLhsLt : P_last + FieldModel.toNat (cPrev.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w) <
              FieldModel.modulus F := by
            have h1 := hCarry.1
            have h2 : 2 ^ (cw + 2) ≤ 2 ^ (cw + 1) * 2 ^ (2 * w) := by
              have hB2 : 2 ≤ 2 ^ (2 * w) := by
                have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
                simpa using this
              rw [show cw + 2 = (cw + 1) + 1 from rfl, Nat.pow_succ]
              exact Nat.mul_le_mul_left _ hB2
            dsimp only [env] at h1 ⊢
            omega
          have hRhsLt : N_last + (2 ^ (cw + 1) + 2 ^ (cw + 1) * 2 ^ (2 * w)) < FieldModel.modulus F := by omega
          have hFinalNat : P_last + FieldModel.toNat (cPrev.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w) =
              N_last + (2 ^ (cw + 1) + 2 ^ (cw + 1) * 2 ^ (2 * w)) := by
            have := congrArg FieldModel.toNat hFinalF
            rwa [FieldModel.toNat_natCast_of_lt hLhsLt, FieldModel.toNat_natCast_of_lt hRhsLt] at this
          have hk_eq : k - 1 + 1 = k := by omega
          have hFullEq' :
              posSupWeightedSum w (evalShape (In := Limbs k) env x₁)
                (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) (k - 1 + 1) =
              negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env ⟨qLoVec⟩) (qHi.eval env)
                (evalShape (In := Limbs k) env ⟨remVec⟩) (k - 1 + 1) := by
            simp only [posSupWeightedSum, negSupWeightedSum]
            have hih := hCarry.2
            have hmul := congrArg (· * (2 ^ (2 * w)) ^ (k - 1)) hFinalNat
            have hE1 : (P_last + FieldModel.toNat (cPrev.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w)) * (2 ^ (2 * w)) ^ (k - 1) =
                P_last * (2 ^ (2 * w)) ^ (k - 1) + FieldModel.toNat (cPrev.eval env) * (2 ^ (2 * w)) ^ (k - 1) +
                2 ^ (cw + 1) * 2 ^ (2 * w) * (2 ^ (2 * w)) ^ (k - 1) := by ring
            have hE2 : (N_last + (2 ^ (cw + 1) + 2 ^ (cw + 1) * 2 ^ (2 * w))) * (2 ^ (2 * w)) ^ (k - 1) =
                N_last * (2 ^ (2 * w)) ^ (k - 1) + 2 ^ (cw + 1) * (2 ^ (2 * w)) ^ (k - 1) +
                2 ^ (cw + 1) * 2 ^ (2 * w) * (2 ^ (2 * w)) ^ (k - 1) := by ring
            simp only [P_last, N_last, env, evalShape_limbs] at hih hE1 hE2 hmul ⊢
            omega
          have hFullEq :
              posSupWeightedSum w (evalShape (In := Limbs k) env x₁)
                (evalShape (In := Limbs k) env r) (evalShape (In := Limbs k) env x₂) k =
              negSupWeightedSum w mLimbs (evalShape (In := Limbs k) env ⟨qLoVec⟩) (qHi.eval env)
                (evalShape (In := Limbs k) env ⟨remVec⟩) k := by
            simpa only [hk_eq] using hFullEq'
          rw [posSupWeightedSum_eq, negSupWeightedSum_eq] at hFullEq
          refine ⟨hRemCanon.1, ?_⟩
          dsimp only [env] at hFullEq
          simp only [evalShape_limbs] at hFullEq
          rw [hFullEq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hRemCanon.2]
        case causal.false | causal.true =>
          rename_i hrem _ _ _ _ _ _ _
          exact limbs_wfBelow_mono hrem (by omega)
    · tactic => clear hrb hcf hcarry hp0 hp1; split_cmode; all_goals omega

private theorem mulAddSuperColCarryAux_causal_triple (w cw : Nat) {k : Nat} (mLimbs : Limbs k F)
    (x₁ r x₂ qLo : Limbs k (Lin F)) (qHi : Lin F) (rem : Limbs k (Lin F)) :
    ∀ (m : Nat) (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
    Std.WP.Triple (mulAddSuperColCarryAux (F := F) (H := H) w cw mLimbs x₁ r x₂ qLo qHi rem m)
      (fun mode n =>
        (match mode with
          | .sound _ | .complete _ _ => False
          | .causal noPub =>
              noPub = false ∧
              AllWires.all (Lin.auxBelow n) x₁ ∧
              AllWires.all (Lin.auxBelow n) r ∧
              AllWires.all (Lin.auxBelow n) x₂ ∧
              AllWires.all (Lin.auxBelow n) qLo ∧
              qHi.auxBelow n ∧
              AllWires.all (Lin.auxBelow n) rem) ∧
        ∀ (cOut : Lin F) (m' : Nat), n ≤ m' →
          (match mode with
            | .sound _ | .complete _ _ => True
            | .causal noPub => noPub = false ∧ cOut.auxBelow m') →
          post cOut mode m')
      post eposts
  | 0, post, _ => by
      constructor
      intro mode n ⟨hpre, hcont⟩
      rw [wp_circuit_eq]; dsimp only [mulAddSuperColCarryAux]; rw [cwp_pure_eq]
      cases mode with
      | sound _ | complete _ _ => exact hpre.elim
      | causal b => exact hcont _ n (Nat.le_refl n) ⟨hpre.1, trivial⟩
  | m + 1, post, eposts => by
      have hih := mulAddSuperColCarryAux_causal_triple w cw mLimbs x₁ r x₂ qLo qHi rem m
      have hp0 := mulAddPosColGadget_triple (F := F) (H := H) x₁ r x₂ (2 * m)
      have hp1 := mulAddPosColGadget_triple (F := F) (H := H) x₁ r x₂ (2 * m + 1)
      have hrb := (Verified.mk (S := { pre _ := False, post _ _ := True })
        ⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩
        (assertRangeBits_causal (F := F) (H := H) (cw + 2))).spec
      unfold mulAddSuperColCarryAux
      vcgen [hih, hp0, hp1, hrb]
      all_goals (clear hih hp0 hp1 hrb; split_cmode)
      all_goals first
        | grind
        | (rename_i hpre hcIn hp0W hp1W
           have hn0 := mulAddNegColLin_wfBelow mLimbs qLo qHi rem (2 * m)
             (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.1.2.2.2.2.1 i hi).mono (by omega)))
             ((Lin.wfBelow_false _ _).mpr (hpre.1.2.2.2.2.2.1.mono (by omega)))
             (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.1.2.2.2.2.2.2 i hi).mono (by omega)))
           have hn1 := mulAddNegColLin_wfBelow mLimbs qLo qHi rem (2 * m + 1)
             (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.1.2.2.2.2.1 i hi).mono (by omega)))
             ((Lin.wfBelow_false _ _).mpr (hpre.1.2.2.2.2.2.1.mono (by omega)))
             (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.1.2.2.2.2.2.2 i hi).mono (by omega)))
           exact GenWf.of_lin₃_map
             (fun _ pSup nSup cInV =>
               (((PrimeField.toNat pSup + PrimeField.toNat cInV + 2 ^ (cw + 1) * 2 ^ (2 * w) -
                   (PrimeField.toNat nSup + 2 ^ (cw + 1))) / 2 ^ (2 * w) : Nat) : F))
             (by apply Lin.wfBelow_compact; rw [Lin.wfBelow_add, Lin.wfBelow_scale]; exact ⟨hp0W.mono (by omega), hp1W⟩)
             (by apply Lin.wfBelow_compact; rw [Lin.wfBelow_add, Lin.wfBelow_scale]; exact ⟨hn0.mono (by omega), hn1.mono (by omega)⟩)
             ((Lin.wfBelow_false _ _).mpr (hcIn.2.mono (by omega))))

theorem limbsMulAddModGrouped_causal (w cw : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k)
      (fun inp => limbsMulAddModGrouped w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
  let Sfalse : Spec F H (Triple (Limbs k) (Limbs k) (Limbs k)) (Limbs k) :=
    { pre _ := False, post _ _ := True }
  have hv : Sfalse.Verified (fun inp => limbsMulAddModGrouped w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
    apply cwp_to_verified
    intro ⟨x₁, r, x₂⟩
    dsimp only
    have hrb := (Verified.mk (S := { pre _ := False, post _ _ := True })
      ⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩
      (assertLimbsRange_causal (F := F) (H := H) w (k := k))).spec
    have hcf := (Verified.mk (S := { pre _ := False, post _ _ := True })
      ⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩
      (assertLimbsCanonicalFast_causal (F := F) (H := H) w mLimbs)).spec
    have hcarry := mulAddSuperColCarryAux_causal_triple (F := F) (H := H) w cw mLimbs x₁ r x₂
    have hp0 := mulAddPosColGadget_triple (F := F) (H := H) x₁ r x₂ (2 * (k - 1))
    have hp1 := mulAddPosColGadget_triple (F := F) (H := H) x₁ r x₂ (2 * (k - 1) + 1)
    unfold limbsMulAddModGrouped Sfalse
    sym =>
      vcgen [hrb, hcf, hcarry, hp0, hp1]
      · tactic => clear hrb hcf hcarry hp0 hp1; split_cmode; grind
      · tactic =>
          clear hrb hcf hcarry hp0 hp1; split_cmode
          case causal.true => grind
          case causal.false =>
            rename_i hpre _
            exact genWf_of_limbs₃_map
              (fun _ av bv cv =>
                let mNat := limbsToNat w mLimbs
                let qVal := if mNat = 0 then 0 else (limbsToNat w av + limbsToNat w bv * limbsToNat w cv) / mNat
                (natToLimbs k w (qVal % (2 ^ w) ^ k)).limbs)
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.1 i hi).mono (by omega)))
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.2.1 i hi).mono (by omega)))
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.2.2 i hi).mono (by omega)))
      · tactic =>
          clear hrb hcf hcarry hp0 hp1; split_cmode
          case causal.true => grind
          case causal.false =>
            rename_i hpre _ _
            exact genWf_of_limbs₃_map
              (fun _ av bv cv =>
                let mNat := limbsToNat w mLimbs
                let qVal := if mNat = 0 then 0 else (limbsToNat w av + limbsToNat w bv * limbsToNat w cv) / mNat
                ((qVal / (2 ^ w) ^ k : Nat) : F))
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.1 i hi).mono (by omega)))
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.2.1 i hi).mono (by omega)))
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.2.2 i hi).mono (by omega)))
      · tactic =>
          clear hrb hcf hcarry hp0 hp1; split_cmode
          case causal.true => grind
          case causal.false =>
            rename_i hpre _ _ _
            exact genWf_of_limbs₃_map
              (fun _ av bv cv =>
                let mNat := limbsToNat w mLimbs
                let remVal := if mNat = 0 then 0 else (limbsToNat w av + limbsToNat w bv * limbsToNat w cv) % mNat
                (natToLimbs k w remVal).limbs)
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.1 i hi).mono (by omega)))
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.2.1 i hi).mono (by omega)))
              (fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.2.2 i hi).mono (by omega)))
      · tactic =>
          clear hrb hcf hcarry hp0 hp1; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hqLo _ _
            exact ⟨rfl, fun i hi => (Lin.wfBelow_false _ _).mp ((hqLo i hi).mono (by omega))⟩
      · tactic => clear hrb hcf hcarry hp0 hp1; split_cmode; all_goals grind
      · tactic =>
          clear hrb hcf hcarry hp0 hp1; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hrem _ _
            exact ⟨rfl, fun i hi => (Lin.wfBelow_false _ _).mp ((hrem i hi).mono (by omega))⟩
      · tactic =>
          clear hrb hcf hcarry hp0 hp1; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hpre _ hqLo hqHi hrem _ _ _
            exact ⟨rfl,
              fun i hi => (hpre.2.1 i hi).mono (by omega),
              fun i hi => (hpre.2.2.1 i hi).mono (by omega),
              fun i hi => (hpre.2.2.2 i hi).mono (by omega),
              fun i hi => (Lin.wfBelow_false _ _).mp ((hqLo i hi).mono (by omega)),
              (Lin.wfBelow_false _ _).mp (hqHi.mono (by omega)),
              fun i hi => (Lin.wfBelow_false _ _).mp ((hrem i hi).mono (by omega))⟩
      · tactic =>
          clear hrb hcf hcarry hp0 hp1; split_cmode
          case causal.true => grind
          case causal.false =>
            rename_i hpre _ _ _ _ _ _ _ _
            exact ⟨fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.1 i hi).mono (by omega)),
              fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.2.1 i hi).mono (by omega)),
              fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.2.2 i hi).mono (by omega))⟩
      · tactic =>
          clear hrb hcf hcarry hp0 hp1; split_cmode
          case causal.true => grind
          case causal.false =>
            rename_i hpre _ _ _ _ _ _ _ _ _
            exact ⟨fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.1 i hi).mono (by omega)),
              fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.2.1 i hi).mono (by omega)),
              fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.2.2 i hi).mono (by omega))⟩
      · tactic => clear hrb hcf hcarry hp0 hp1; split_cmode; all_goals grind
      · tactic =>
          clear hrb hcf hcarry hp0 hp1; split_cmode
          case causal.true => grind
          case causal.false =>
            rename_i hrem _ _ _ _ _ _ _
            exact ⟨rfl, fun i hi => (Lin.wfBelow_false _ _).mp ((hrem i hi).mono (by omega))⟩
  exact hv.causal

theorem limbsMulAddModFast_relocVerified {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified
      (fun inp => limbsMulAddModFast w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
  by_cases hfast : 1 ≤ k ∧ 1 ≤ w ∧ k * 2 ^ w ≤ 2 ^ cw ∧
      2 ^ (2 * w + cw + 3) ≤ FieldModel.modulus F
  · have hEq : (fun inp : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) =>
        limbsMulAddModFast (H := H) w cw mLimbs inp.1 inp.2.1 inp.2.2) =
      (fun inp => limbsMulAddModGrouped (H := H) w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
      funext inp
      rw [limbsMulAddModFast, FieldModel.primeField_modulus, ite_eq_left hfast]
    rw [hEq]
    exact limbsMulAddModGrouped_relocVerified hfast.1 hw1 hcw hfast.2.2.2 hmBd hmPos
  · have hEq : (fun inp : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) =>
        limbsMulAddModFast (H := H) w cw mLimbs inp.1 inp.2.1 inp.2.2) =
      (fun inp => limbsMulAddMod (H := H) w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
      funext inp
      rw [limbsMulAddModFast, FieldModel.primeField_modulus, ite_eq_right hfast]
    rw [hEq]
    exact limbsMulAddMod_relocVerified hw1 hcw hmod hmBd hmPos hAddMod

theorem limbsMulAddModFast_causal (w cw : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k)
      (fun inp => limbsMulAddModFast w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
  by_cases hfast : 1 ≤ k ∧ 1 ≤ w ∧ k * 2 ^ w ≤ 2 ^ cw ∧
      2 ^ (2 * w + cw + 3) ≤ PrimeField.modulus F
  · have hEq : (fun inp : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) =>
        limbsMulAddModFast (H := H) w cw mLimbs inp.1 inp.2.1 inp.2.2) =
      (fun inp => limbsMulAddModGrouped (H := H) w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
      funext inp
      rw [limbsMulAddModFast, ite_eq_left hfast]
    rw [hEq]
    exact limbsMulAddModGrouped_causal w cw mLimbs
  · have hEq : (fun inp : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) =>
        limbsMulAddModFast (H := H) w cw mLimbs inp.1 inp.2.1 inp.2.2) =
      (fun inp => limbsMulAddMod (H := H) w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
      funext inp
      rw [limbsMulAddModFast, ite_eq_right hfast]
    rw [hEq]
    exact limbsMulAddMod_causal w cw mLimbs

end FastMulAddModProofs

end NonNativeOpsProofs

end Lurk
