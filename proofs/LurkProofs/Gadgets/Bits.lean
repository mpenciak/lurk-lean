module

public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.Bool
public import Lurk.Gadgets.Bits

/-!
# Verification of bit decomposition, constant comparison, and field comparison gadgets

Verifies all gadgets in `Lurk/Gadgets/Bits.lean`:
- `fromBits`: zero-constraint linear recomposition.
- `toBits`: `k`-bit decomposition (both general modular spec for any `k`, and canonical unique-bit
  spec when `2 ^ k ≤ FieldModel.modulus F`).
- `lessThanConst` and `assertLessThanConst`: comparing a `k`-bit boolean vector against a
  compile-time constant `bound : Nat`.
- `toBitsStrict`: full-width bit decomposition with `< bound` range check (B6), including the
  total-completeness modulus specialization when `bound = FieldModel.modulus F ≤ 2 ^ k`.
- `lessThanUnchecked` & `lessThanChecked`: comparing two `k`-bit field elements when
  `2 ^ (k + 1) ≤ FieldModel.modulus F` (`lessThanUnchecked` assumes caller range bounds;
  `lessThanChecked` enforces them via `toBits`).
-/

@[expose] public section

namespace Lurk

attribute [lurk_circuit] evalShape_vec evalShape_vecOf evalShape_unit

variable {F H : Type} [FieldModel F]

/-! ## Binary arithmetic helpers on `Nat` and `Vector F k` -/

private theorem vector_getD_eq_getElem {α : Type} {k : Nat} (v : Vector α k) (i : Nat)
    (hi : i < k) (d : α) : v.getD i d = v[i] := by
  simp [Vector.getD, hi]

private theorem vector_map_getD {α β : Type} {k : Nat} (f : α → β) (v : Vector α k) (i : Nat)
    (hi : i < k) (d₁ : α) (d₂ : β) : (v.map f).getD i d₂ = f (v.getD i d₁) := by
  simp [Vector.getD, hi]

theorem bitsPrefixNat_lt {k : Nat} (bits : Vector F k) :
    ∀ m, bitsPrefixNat bits m < 2 ^ m
  | 0 => by simp [bitsPrefixNat]
  | m + 1 => by
    have ih := bitsPrefixNat_lt bits m
    simp only [bitsPrefixNat, Nat.pow_succ]
    split_ifs <;> omega

theorem bitsToNat_lt {k : Nat} (bits : Vector F k) : bitsToNat bits < 2 ^ k :=
  bitsPrefixNat_lt bits k

private theorem mod_pow2_succ (n m : Nat) :
    n % 2 ^ (m + 1) = n % 2 ^ m + (if n.testBit m then 1 else 0) * 2 ^ m := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have htb : n.testBit m = decide ((n / 2 ^ m) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : n = 2 ^ m * (n / 2 ^ m) + n % 2 ^ m := (Nat.div_add_mod n (2 ^ m)).symm
  have hq : n / 2 ^ m = 2 * ((n / 2 ^ m) / 2) + (n / 2 ^ m) % 2 :=
    (Nat.div_add_mod (n / 2 ^ m) 2).symm
  have hlt1 : n % 2 ^ m < 2 ^ m := Nat.mod_lt n hpos
  have hlt2 : (n / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hcomb : n = 2 ^ (m + 1) * ((n / 2 ^ m) / 2) +
      (n % 2 ^ m + ((n / 2 ^ m) % 2) * 2 ^ m) := by
    rw [Nat.pow_succ]
    calc
      n = 2 ^ m * (2 * ((n / 2 ^ m) / 2) + (n / 2 ^ m) % 2) + n % 2 ^ m := by
        conv_lhs => rw [hdiv, hq]
      _ = 2 ^ m * 2 * ((n / 2 ^ m) / 2) + (n % 2 ^ m + ((n / 2 ^ m) % 2) * 2 ^ m) := by ring
  have hrem_lt : n % 2 ^ m + ((n / 2 ^ m) % 2) * 2 ^ m < 2 ^ (m + 1) := by
    rw [Nat.pow_succ]
    have : (n / 2 ^ m) % 2 = 0 ∨ (n / 2 ^ m) % 2 = 1 := by omega
    rcases this with h | h <;> simp [h] <;> omega
  have hmod : n % 2 ^ (m + 1) = n % 2 ^ m + ((n / 2 ^ m) % 2) * 2 ^ m := by
    conv_lhs => rw [hcomb]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  rw [hmod, htb]
  have : (n / 2 ^ m) % 2 = 0 ∨ (n / 2 ^ m) % 2 = 1 := by omega
  rcases this with h | h <;> simp [h]

theorem bitsPrefixNat_testBit {k : Nat} (bits : Vector F k) :
    ∀ m i, i < m → (bitsPrefixNat bits m).testBit i = decide (bits.getD i 0 = 1)
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, i, hi => by
    have hN : bitsPrefixNat bits m < 2 ^ m := bitsPrefixNat_lt bits m
    simp only [bitsPrefixNat]
    by_cases him : i < m
    · have ih := bitsPrefixNat_testBit bits m i him
      rw [Nat.testBit_eq_decide_div_mod_eq, ← ih, Nat.testBit_eq_decide_div_mod_eq]
      have hdvd : 2 ^ i ∣ 2 ^ m := Nat.pow_dvd_pow 2 (Nat.le_of_lt him)
      obtain ⟨c, hc⟩ := hdvd
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      have hc_even : 2 ∣ c := by
        have h1 : 2 ^ (i + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 him
        rw [Nat.pow_succ, hc] at h1
        exact (Nat.mul_dvd_mul_iff_left hpos).mp h1
      obtain ⟨c', hc'⟩ := hc_even
      set b := if bits.getD m 0 = 1 then 1 else 0
      have hdiv : (bitsPrefixNat bits m + b * 2 ^ m) / 2 ^ i =
          bitsPrefixNat bits m / 2 ^ i + b * (2 * c') := by
        rw [hc, hc', show b * (2 ^ i * (2 * c')) = (b * (2 * c')) * 2 ^ i by ring,
          Nat.add_mul_div_right _ _ hpos]
      rw [hdiv]
      have hmod2 : (bitsPrefixNat bits m / 2 ^ i + b * (2 * c')) % 2 =
          (bitsPrefixNat bits m / 2 ^ i) % 2 := by
        rw [show b * (2 * c') = 2 * (b * c') by ring, Nat.add_mul_mod_self_left]
      rw [hmod2]
    · have heq : i = m := by omega
      rcases heq with rfl
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      set b := if bits.getD i 0 = 1 then 1 else 0
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hN, Nat.zero_add]
      change decide (b % 2 = 1) = decide (bits.getD i 0 = 1)
      by_cases hb : bits.getD i 0 = 1 <;> simp [b, hb]

theorem bitsToNat_testBit {k : Nat} (bits : Vector F k) (i : Fin k) :
    (bitsToNat bits).testBit i.val = decide (bits[i] = 1) := by
  have h := bitsPrefixNat_testBit bits k i.val i.isLt
  rw [vector_getD_eq_getElem bits i.val i.isLt 0] at h
  exact h

theorem bitsPrefixNat_of_testBit {k : Nat} (n : Nat) (bits : Vector F k)
    (hbits : ∀ i (hi : i < k), bits[i] = if n.testBit i then 1 else 0) :
    ∀ m, m ≤ k → bitsPrefixNat bits m = n % 2 ^ m
  | 0, _ => by simp [bitsPrefixNat, Nat.mod_one]
  | m + 1, hm => by
    have ih := bitsPrefixNat_of_testBit n bits hbits m (Nat.le_of_succ_le hm)
    simp only [bitsPrefixNat, ih]
    rw [vector_getD_eq_getElem bits m hm 0, hbits m hm, mod_pow2_succ]
    cases htb : n.testBit m <;> simp

theorem bitsToNat_of_testBit {k : Nat} (n : Nat) (hn : n < 2 ^ k) (bits : Vector F k)
    (hbits : ∀ i (hi : i < k), bits[i] = if n.testBit i then 1 else 0) :
    bitsToNat bits = n := by
  rw [bitsToNat, bitsPrefixNat_of_testBit n bits hbits k (Nat.le_refl k), Nat.mod_eq_of_lt hn]

theorem bits_eq_testBit_of_bitsToNat {k : Nat} (bits : Vector F k)
    (hbool : ∀ i : Fin k, IsBool bits[i]) (i : Fin k) :
    bits[i] = if (bitsToNat bits).testBit i.val then 1 else 0 := by
  rw [bitsToNat_testBit bits i]
  rcases hbool i with h | h <;> simp [h]

/-! ## `fromBitsLin` and `fromBits` -/

theorem fromBitsPrefix_eval {k : Nat} (env : Env F) (bits : Vector (Lin F) k) :
    ∀ m, m ≤ k →
      (∀ i, i < m → IsBool ((bits.getD i 0).eval env)) →
      (fromBitsPrefix bits m).eval env = ((bitsPrefixNat (bits.map (Lin.eval env)) m : Nat) : F)
  | 0, _, _ => by simp [fromBitsPrefix, bitsPrefixNat]
  | m + 1, hm, hbool => by
    have ih := fromBitsPrefix_eval env bits m (Nat.le_of_succ_le hm)
      (fun i hi => hbool i (Nat.lt_succ_of_lt hi))
    simp only [fromBitsPrefix, bitsPrefixNat, Lin.eval_add, Lin.eval_scale, ih, pow2]
    rw [vector_map_getD (Lin.eval env) bits m hm 0 0]
    rcases hbool m (Nat.lt_succ_self m) with h0 | h1
    · simp [h0]
    · simp [h1]

theorem fromBitsLin_eval {k : Nat} (env : Env F) (bits : Vector (Lin F) k)
    (hbool : ∀ i : Fin k, IsBool (bits[i].eval env)) :
    (fromBitsLin bits).eval env = ((bitsToNat (bits.map (Lin.eval env)) : Nat) : F) := by
  apply fromBitsPrefix_eval env bits k (Nat.le_refl k)
  intro i hi
  rw [vector_getD_eq_getElem bits i hi 0]
  exact hbool ⟨i, hi⟩

/-- Linear recomposition of a boolean `k`-bit vector produces the field cast of `bitsToNat`. -/
def fromBitsSpec (k : Nat) : Spec F H (Vec k) Single where
  pre bits := ∀ i : Fin k, IsBool bits[i]
  post bits out := out = ((bitsToNat bits : Nat) : F)

theorem fromBits_sound (k : Nat) :
    Sound (fromBits (F := F) (H := H) (k := k)) (fromBitsSpec k) := by
  intro n env bits hpre _
  simp only [fromBitsSpec, evalShape_vec] at hpre
  simp only [fromBitsSpec, fromBits, evalShape_vec, evalShape_single, Circuit.output_pure]
  exact fromBitsLin_eval env bits (fun i => by simpa using hpre i)

theorem fromBits_complete (k : Nat) :
    Complete (fromBits (F := F) (H := H) (k := k)) (fromBitsSpec k) := by
  circuit_complete [fromBits]

theorem fromBits_implements (k : Nat) :
    Implements (fromBits (F := F) (H := H) (k := k)) (fromBitsSpec k) :=
  ⟨fromBits_sound k, fromBits_complete k⟩

/-! ## `assertVecBool` -/

/-- Specification of `assertVecBool`: every entry of `bits` is boolean (`0` or `1`). -/
def assertVecBoolSpec (k : Nat) : AssertSpec F H (Vec k) where
  prop bits := ∀ i : Fin k, IsBool bits[i]

@[simp] theorem size_assertVecBool {k : Nat} (bits : Vector (Lin F) k) (n : Nat) :
    (assertVecBool (H := H) bits).size n = 0 := by
  circuit_simp [assertVecBool]
  exact Circuit.size_forVec_of_zero fun b _ m => by simp [assertBool]

theorem assertVecBool_sound (k : Nat) :
    (assertVecBoolSpec (F := F) (H := H) k).Sound (assertVecBool (H := H) (k := k)) := by
  intro n env bits _ hc
  circuit_simp [assertVecBool] at hc
  intro i
  obtain ⟨m, hm⟩ := Circuit.constraintsHold_forVec_get env n bits _ hc i.val i.isLt
  exact bool_constraint_iff.mp (by simpa [assertBool] using hm)

theorem assertVecBool_complete (k : Nat) :
    (assertVecBoolSpec (F := F) (H := H) k).Complete (assertVecBool (H := H) (k := k)) := by
  intro n h env bits _ hprop _ hh
  simp only [assertVecBoolSpec, evalShape_vec] at hprop
  circuit_simp [assertVecBool] at hh ⊢
  refine Circuit.constraintsHold_forVec_of_honest h env n bits _ hh fun i hi m _ => ?_
  have hb : IsBool (bits[i].eval env) := by simpa using hprop ⟨i, hi⟩
  simpa [assertBool] using bool_constraint_iff.mpr hb

theorem assertVecBool_implements (k : Nat) :
    (assertVecBoolSpec (F := F) (H := H) k).Implements (assertVecBool (H := H) (k := k)) :=
  ⟨assertVecBool_sound k, assertVecBool_complete k⟩

/-! ## `toBitsUnchecked` and `toBits` -/

/-- General (modular) spec of `toBitsUnchecked k` / `toBits k`: unconditionally enforces that the
`k` output wires are boolean and recompose modulo `p` to `x`. Completeness requires `toNat x < 2 ^ k`.

This modular spec holds for ANY width `k` on `toBitsUnchecked` (even when `2 ^ k > p`), allowing
`toBitsStrict` to compose over `toBitsUnchecked` before adding the `< bound` check. -/
def toBitsSpec (k : Nat) : Spec F H Single (Vec k) where
  advice _ x := FieldModel.toNat x < 2 ^ k
  post x bits := (∀ i : Fin k, IsBool bits[i]) ∧ ((bitsToNat bits : Nat) : F) = x

theorem toBitsUnchecked_sound (k : Nat) :
    Sound (Out := Vec k) (toBitsUnchecked (F := F) (H := H) k) (toBitsSpec k) := by
  intro n env x _ hc
  circuit_simp [toBitsUnchecked, assertEq, eq_constraint_iff] at hc
  rcases hc with ⟨hbitsBool, hrecomp⟩
  have hbool := assertVecBool_sound k (n + k) env _ trivial hbitsBool
  simp only [assertVecBoolSpec, evalShape_vec] at hbool
  circuit_simp [toBitsSpec, toBitsUnchecked]
  set rawBits : Vector (Lin F) k := Vector.ofFn fun i : Fin k => .var (.aux (n + i))
  have hbool' : ∀ i : Fin k, IsBool (rawBits[i].eval env) := fun i => by
    simpa [Vector.getElem_map] using hbool i
  refine ⟨hbool, ?_⟩
  rw [← fromBitsLin_eval env rawBits hbool']
  exact hrecomp

theorem toBitsUnchecked_complete (k : Nat) :
    Complete (Out := Vec k) (toBitsUnchecked (F := F) (H := H) k) (toBitsSpec k) := by
  intro n h env x _ hadv hh
  simp only [toBitsSpec, evalShape_single] at hadv
  circuit_simp [toBitsUnchecked] at hh
  rcases hh with ⟨hgen, hhVec, _⟩
  circuit_simp [toBitsUnchecked, assertEq, eq_constraint_iff]
  set rawBits : Vector (Lin F) k := Vector.ofFn fun i : Fin k => .var (.aux (n + i))
  have hbitVal : ∀ i (hi : i < k),
      (rawBits.map (Lin.eval env))[i] = if (FieldModel.toNat (x.eval env)).testBit i then 1 else 0 := by
    intro i hi
    simpa [rawBits] using hgen i hi
  have hbool : ∀ i : Fin k, IsBool (rawBits[i].eval env) := by
    intro i
    have hv := hbitVal i.val i.isLt
    simp only [Vector.getElem_map] at hv
    change IsBool (rawBits[i.val].eval env)
    rw [hv]
    exact IsBool.ite _
  refine ⟨assertVecBool_complete k (n + k) h env rawBits trivial
      (by simpa [assertVecBoolSpec, evalShape_vec] using hbool) trivial hhVec, ?_⟩
  rw [fromBitsLin_eval env rawBits hbool]
  rw [bitsToNat_of_testBit (FieldModel.toNat (x.eval env)) hadv (rawBits.map (Lin.eval env)) hbitVal]
  exact FieldModel.cast_toNat (x.eval env)

theorem toBitsUnchecked_implements (k : Nat) :
    Implements (Out := Vec k) (toBitsUnchecked (F := F) (H := H) k) (toBitsSpec k) :=
  ⟨toBitsUnchecked_sound k, toBitsUnchecked_complete k⟩

theorem toBits_sound (k : Nat) :
    Sound (Out := Vec k) (toBits (F := F) (H := H) k) (toBitsSpec k) := by
  intro n env x _ hc
  by_cases hk : 2 ^ k ≤ FieldModel.modulus F
  · circuit_simp [toBits, decide_eq_true hk] at hc ⊢
    exact toBitsUnchecked_sound k n env x trivial hc
  · circuit_simp [toBits, decide_eq_false hk] at hc

theorem toBits_complete (k : Nat) (hk : 2 ^ k ≤ FieldModel.modulus F) :
    Complete (Out := Vec k) (toBits (F := F) (H := H) k) (toBitsSpec k) := by
  intro n h env x _ hadv hh
  circuit_simp [toBits, decide_eq_true hk] at hh ⊢
  exact toBitsUnchecked_complete k n h env x trivial hadv hh

theorem toBits_implements (k : Nat) (hk : 2 ^ k ≤ FieldModel.modulus F) :
    Implements (Out := Vec k) (toBits (F := F) (H := H) k) (toBitsSpec k) :=
  ⟨toBits_sound k, toBits_complete k hk⟩

/-- Canonical bit-decomposition spec for `toBits k` when `2 ^ k ≤ p`: guarantees range check
`toNat x < 2 ^ k`, exact integer recovery `bitsToNat bits = toNat x`, and unique canonical bits. -/
def toBitsCanonicalSpec (k : Nat) : Spec F H Single (Vec k) where
  advice _ x := FieldModel.toNat x < 2 ^ k
  post x bits :=
    (∀ i : Fin k, IsBool bits[i]) ∧
    FieldModel.toNat x < 2 ^ k ∧
    bitsToNat bits = FieldModel.toNat x ∧
    (∀ i : Fin k, bits[i] = if (FieldModel.toNat x).testBit i.val then 1 else 0)

theorem toBits_sound_canonical (k : Nat) (hk : 2 ^ k ≤ FieldModel.modulus F) :
    Sound (Out := Vec k) (toBits (F := F) (H := H) k) (toBitsCanonicalSpec k) := by
  intro n env x _ hc
  have hmod := toBits_sound (H := H) k n env x trivial hc
  simp only [toBitsSpec, evalShape_single, evalShape_vec] at hmod
  rcases hmod with ⟨hbool, hcast⟩
  set outBits := ((toBits (H := H) k x).output n).map (Lin.eval env)
  have hlt_pow : bitsToNat outBits < 2 ^ k := bitsToNat_lt outBits
  have hlt_p : bitsToNat outBits < FieldModel.modulus F := Nat.lt_of_lt_of_le hlt_pow hk
  have hnat : bitsToNat outBits = FieldModel.toNat (x.eval env) := by
    rw [← hcast, FieldModel.toNat_natCast_of_lt hlt_p]
  simp only [toBitsCanonicalSpec, evalShape_single, evalShape_vec]
  refine ⟨hbool, hnat ▸ hlt_pow, hnat, fun i => ?_⟩
  rw [← hnat]
  exact bits_eq_testBit_of_bitsToNat outBits hbool i

theorem toBits_implements_canonical (k : Nat) (hk : 2 ^ k ≤ FieldModel.modulus F) :
    Implements (Out := Vec k) (toBits (F := F) (H := H) k) (toBitsCanonicalSpec k) :=
  ⟨toBits_sound_canonical k hk, toBits_complete k hk⟩

/-! ## `lessThanConst` and `assertLessThanConst` -/

private theorem lt_mod_pow2_succ (x bound m : Nat) (hx : x < 2 ^ m) (b : Nat)
    (hb : b = 0 ∨ b = 1) :
    x + b * 2 ^ m < bound % 2 ^ (m + 1) ↔
      if bound.testBit m then b = 0 ∨ x < bound % 2 ^ m else b = 0 ∧ x < bound % 2 ^ m := by
  rw [mod_pow2_succ bound m]
  have hbm : bound % 2 ^ m < 2 ^ m := Nat.mod_lt bound (Nat.two_pow_pos m)
  cases bound.testBit m <;> rcases hb with rfl | rfl <;> simp <;> omega

private theorem lessThanConstAux_sound {k : Nat} (bound : Nat) (bits : Vector (Lin F) k)
    (env : Env F) :
    ∀ m, m ≤ k → ∀ n,
      (∀ i, i < m → IsBool ((bits.getD i 0).eval env)) →
      ConstraintsHold env ((lessThanConstAux (H := H) bound bits m).ops n) →
      match (lessThanConstAux (H := H) bound bits m).output n with
      | none => ¬ (bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m)
      | some w =>
          w.eval env = if bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m then 1 else 0
  | 0, _, _, _, _ => by simp [lessThanConstAux, bitsPrefixNat, Nat.mod_one]
  | m + 1, hm, n, hbool, hc => by
    have hm_le : m ≤ k := Nat.le_of_succ_le hm
    have hbool_prev : ∀ i, i < m → IsBool ((bits.getD i 0).eval env) :=
      fun i hi => hbool i (Nat.lt_succ_of_lt hi)
    have hbm : IsBool ((bits.getD m 0).eval env) := hbool m (Nat.lt_succ_self m)
    circuit_simp [lessThanConstAux] at hc
    rcases hc with ⟨hc_prev, hc_step⟩
    have ih := lessThanConstAux_sound bound bits env m hm_le n hbool_prev hc_prev
    set x_m := bitsPrefixNat (bits.map (Lin.eval env)) m
    have hx_lt : x_m < 2 ^ m := bitsPrefixNat_lt _ m
    set b_nat := if (bits.map (Lin.eval env)).getD m 0 = 1 then 1 else 0
    have hb_nat : b_nat = 0 ∨ b_nat = 1 := by
      by_cases h : (bits.map (Lin.eval env)).getD m 0 = 1 <;> simp [b_nat, h]
    have hrec := lt_mod_pow2_succ x_m bound m hx_lt b_nat hb_nat
    have hbit_eq : (bits.map (Lin.eval env)).getD m 0 = (bits.getD m 0).eval env :=
      vector_map_getD (Lin.eval env) bits m hm 0 0
    have h1sub_bool : IsBool ((1 - bits.getD m 0).eval env) := by
      rcases hbm with h | h <;> simp [IsBool, h]
    circuit_simp [lessThanConstAux]
    cases htb : bound.testBit m
    · rw [htb] at hrec
      simp only [htb, Bool.false_eq_true, ↓reduceIte] at hc_step hrec ⊢
      cases hout : (lessThanConstAux (H := H) bound bits m).output n with
      | none =>
        rw [hout] at ih
        circuit_simp [hout]
        intro hlt
        exact ih (hrec.mp (by simpa [bitsPrefixNat, x_m, b_nat] using hlt)).2
      | some w =>
        rw [hout] at ih
        circuit_simp [hout] at hc_step
        have hw_bool : IsBool (w.eval env) := ih ▸ IsBool.ite _
        have hand := boolAnd_sound (H := H) _ env (1 - bits.getD m 0, w) ⟨h1sub_bool, hw_bool⟩
          hc_step
        simp only [boolAndSpec, evalShape_both, evalShape_single] at hand
        circuit_simp [hout]
        rw [hand]
        dsimp only at ih
        have hlt_eq : (bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1)) ↔
            (b_nat = 0 ∧ x_m < bound % 2 ^ m) := by
          simpa [bitsPrefixNat, x_m, b_nat] using hrec
        rcases hbm with h | h <;> by_cases hlt : x_m < bound % 2 ^ m <;>
          simp [b_nat, hbit_eq, ih, hlt_eq, h, hlt]
    · rw [htb] at hrec
      simp only [htb, ↓reduceIte] at hc_step hrec ⊢
      cases hout : (lessThanConstAux (H := H) bound bits m).output n with
      | none =>
        rw [hout] at ih
        circuit_simp [hout]
        have hlt_iff : bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) ↔
            b_nat = 0 := by
          change x_m + b_nat * 2 ^ m < bound % 2 ^ (m + 1) ↔ b_nat = 0
          rw [hrec]
          exact ⟨fun h => h.resolve_right ih, Or.inl⟩
        rcases hbm with h | h <;> simp [hlt_iff, b_nat, hbit_eq, h]
      | some w =>
        rw [hout] at ih
        circuit_simp [hout] at hc_step
        have hw_bool : IsBool (w.eval env) := ih ▸ IsBool.ite _
        have hor := boolOr_sound (H := H) _ env (1 - bits.getD m 0, w) ⟨h1sub_bool, hw_bool⟩
          hc_step
        simp only [boolOrSpec, evalShape_both, evalShape_single] at hor
        circuit_simp [hout]
        rw [hor]
        dsimp only at ih
        have hlt_eq : (bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1)) ↔
            (b_nat = 0 ∨ x_m < bound % 2 ^ m) := by
          simpa [bitsPrefixNat, x_m, b_nat] using hrec
        rcases hbm with h | h <;> by_cases hlt : x_m < bound % 2 ^ m <;>
          simp [b_nat, hbit_eq, ih, hlt_eq, h, hlt]

private theorem lessThanConstAux_complete {k : Nat} (bound : Nat) (bits : Vector (Lin F) k)
    (h : H) (env : Env F) :
    ∀ m, m ≤ k → ∀ n,
      (∀ i, i < m → IsBool ((bits.getD i 0).eval env)) →
      Honest h env n ((lessThanConstAux (H := H) bound bits m).ops n) →
      ConstraintsHold env ((lessThanConstAux (H := H) bound bits m).ops n)
  | 0, _, _, _, _ => by simp [lessThanConstAux]
  | m + 1, hm, n, hbool, hh => by
    have hm_le : m ≤ k := Nat.le_of_succ_le hm
    have hbool_prev : ∀ i, i < m → IsBool ((bits.getD i 0).eval env) :=
      fun i hi => hbool i (Nat.lt_succ_of_lt hi)
    have hbm : IsBool ((bits.getD m 0).eval env) := hbool m (Nat.lt_succ_self m)
    have h1sub_bool : IsBool ((1 - bits.getD m 0).eval env) := by
      rcases hbm with h | h <;> simp [IsBool, h]
    circuit_simp [lessThanConstAux] at hh ⊢
    rcases hh with ⟨hh_prev, hh_step⟩
    have hc_prev := lessThanConstAux_complete bound bits h env m hm_le n hbool_prev hh_prev
    have hsound_prev := lessThanConstAux_sound bound bits env m hm_le n hbool_prev hc_prev
    refine ⟨hc_prev, ?_⟩
    set outPrev := (lessThanConstAux (H := H) bound bits m).output n
    cases htb : bound.testBit m <;> cases hout : outPrev with
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte, Circuit.ops_pure_eq, constraintsHold_nil]
    | some w =>
      rw [hout] at hsound_prev
      have hw_bool : IsBool (w.eval env) := hsound_prev ▸ IsBool.ite _
      circuit_simp [htb, hout, Bool.false_eq_true, ↓reduceIte] at hh_step ⊢
      first
        | exact boolAnd_complete (H := H) _ h env (1 - bits.getD m 0, w) ⟨h1sub_bool, hw_bool⟩
            trivial hh_step
        | exact boolOr_complete (H := H) _ h env (1 - bits.getD m 0, w) ⟨h1sub_bool, hw_bool⟩
            trivial hh_step

/-- Spec of `lessThanConst k bound`: on a boolean `k`-bit vector, returns `1` iff
`bitsToNat bits < bound` and `0` otherwise. -/
def lessThanConstSpec (k bound : Nat) : Spec F H (Vec k) Single where
  pre bits := ∀ i : Fin k, IsBool bits[i]
  post bits out := out = if bitsToNat bits < bound then 1 else 0

theorem lessThanConst_sound (k bound : Nat) :
    Sound (lessThanConst (F := F) (H := H) k bound) (lessThanConstSpec k bound) := by
  intro n env bits hpre hc
  simp only [lessThanConstSpec, evalShape_vec] at hpre
  circuit_simp [lessThanConstSpec, lessThanConst] at hc ⊢
  by_cases hge : 2 ^ k ≤ bound
  · simp only [hge, ↓reduceIte, Circuit.output_pure_eq, Lin.eval_one]
    have hlt : bitsToNat (bits.map (Lin.eval env)) < bound :=
      Nat.lt_of_lt_of_le (bitsToNat_lt _) hge
    simp [hlt]
  · circuit_simp [hge, ↓reduceIte] at hc ⊢
    have hbool : ∀ i, i < k → IsBool ((bits.getD i 0).eval env) := by
      intro i hi
      rw [vector_getD_eq_getElem bits i hi 0]
      simpa using hpre ⟨i, hi⟩
    have haux := lessThanConstAux_sound (H := H) bound bits env k (Nat.le_refl k) n hbool hc.1
    have hmod : bound % 2 ^ k = bound := Nat.mod_eq_of_lt (Nat.lt_of_not_ge hge)
    rw [hmod] at haux
    cases hout : (lessThanConstAux (H := H) bound bits k).output n with
    | none =>
      rw [hout] at haux
      dsimp only at haux
      simp [bitsToNat, haux]
    | some w =>
      rw [hout] at haux
      dsimp only at haux
      simp only [bitsToNat, Circuit.output_pure]
      exact haux

theorem lessThanConst_complete (k bound : Nat) :
    Complete (lessThanConst (F := F) (H := H) k bound) (lessThanConstSpec k bound) := by
  intro n h env bits hpre _ hh
  simp only [lessThanConstSpec, evalShape_vec] at hpre
  circuit_simp [lessThanConst] at hh ⊢
  by_cases hge : 2 ^ k ≤ bound
  · simp [hge]
  · circuit_simp [hge, ↓reduceIte] at hh ⊢
    have hbool : ∀ i, i < k → IsBool ((bits.getD i 0).eval env) := by
      intro i hi
      rw [vector_getD_eq_getElem bits i hi 0]
      simpa using hpre ⟨i, hi⟩
    refine ⟨lessThanConstAux_complete bound bits h env k (Nat.le_refl k) n hbool hh.1, ?_⟩
    cases (lessThanConstAux (H := H) bound bits k).output n <;> simp

theorem lessThanConst_implements (k bound : Nat) :
    Implements (lessThanConst (F := F) (H := H) k bound) (lessThanConstSpec k bound) :=
  ⟨lessThanConst_sound k bound, lessThanConst_complete k bound⟩

/-- Spec of `assertLessThanConst k bound`: on a boolean `k`-bit vector, unconditionally enforces
`bitsToNat bits < bound`; completeness assumes `bitsToNat bits < bound`. -/
def assertLessThanConstSpec (k bound : Nat) : AssertSpec F H (Vec k) where
  pre bits := ∀ i : Fin k, IsBool bits[i]
  prop bits := bitsToNat bits < bound

theorem assertLessThanConst_sound (k bound : Nat) :
    (assertLessThanConstSpec (F := F) (H := H) k bound).Sound
      (assertLessThanConst (F := F) (H := H) k bound) := by
  intro n env bits hpre hc
  simp only [assertLessThanConstSpec, evalShape_vec] at hpre ⊢
  circuit_simp [assertLessThanConst, assertEq, eq_constraint_iff] at hc
  have hlt := lessThanConst_sound (H := H) k bound n env bits hpre hc.1
  simp only [lessThanConstSpec, evalShape_vec, evalShape_single] at hlt
  rw [hlt] at hc
  by_contra hnot
  simp only [hnot, ↓reduceIte] at hc
  exact zero_ne_one hc.2

theorem assertLessThanConst_complete (k bound : Nat) :
    (assertLessThanConstSpec (F := F) (H := H) k bound).Complete
      (assertLessThanConst (F := F) (H := H) k bound) := by
  intro n h env bits hpre hprop _ hh
  simp only [assertLessThanConstSpec, evalShape_vec] at hpre hprop
  circuit_simp [assertLessThanConst, assertEq, eq_constraint_iff] at hh ⊢
  have hc_lt := lessThanConst_complete (H := H) k bound n h env bits hpre trivial hh
  have hlt := lessThanConst_sound (H := H) k bound n env bits hpre hc_lt
  simp only [lessThanConstSpec, evalShape_vec, evalShape_single] at hlt
  exact ⟨hc_lt, by simp [hlt, hprop]⟩

theorem assertLessThanConst_implements (k bound : Nat) :
    (assertLessThanConstSpec (F := F) (H := H) k bound).Implements
      (assertLessThanConst (F := F) (H := H) k bound) :=
  ⟨assertLessThanConst_sound k bound, assertLessThanConst_complete k bound⟩

/-! ## `toBitsStrict` (B6: full-width canonical bit decomposition with `< bound` check) -/

/-- General spec of `toBitsStrict k bound` when `bound ≤ FieldModel.modulus F`: unconditionally
enforces canonical bit decomposition strictly below `bound`. -/
def toBitsStrictSpec (k bound : Nat) : Spec F H Single (Vec k) where
  advice _ x := FieldModel.toNat x < bound ∧ FieldModel.toNat x < 2 ^ k
  post x bits :=
    (∀ i : Fin k, IsBool bits[i]) ∧
    bitsToNat bits < bound ∧
    bitsToNat bits = FieldModel.toNat x ∧
    (∀ i : Fin k, bits[i] = if (FieldModel.toNat x).testBit i.val then 1 else 0)

theorem toBitsStrict_sound (k bound : Nat) (hbound : bound ≤ FieldModel.modulus F) :
    Sound (Out := Vec k) (toBitsStrict (F := F) (H := H) k bound)
      (toBitsStrictSpec k bound) := by
  intro n env x _ hc
  circuit_simp [toBitsStrict, decide_eq_true hbound] at hc ⊢
  rcases hc with ⟨hc_bits, hc_lt⟩
  have hbits := toBitsUnchecked_sound (H := H) k n env x trivial hc_bits
  simp only [toBitsSpec, evalShape_single, evalShape_vec] at hbits
  rcases hbits with ⟨hbool, hcast⟩
  set outBits := (toBitsUnchecked (H := H) k x).output n
  have hlt := assertLessThanConst_sound (H := H) k bound
    (n + (toBitsUnchecked (H := H) k x).size n) env outBits hbool hc_lt
  simp only [assertLessThanConstSpec, evalShape_vec] at hlt
  have hlt_p : bitsToNat (outBits.map (Lin.eval env)) < FieldModel.modulus F :=
    Nat.lt_of_lt_of_le hlt hbound
  have hnat : bitsToNat (outBits.map (Lin.eval env)) = FieldModel.toNat (x.eval env) := by
    rw [← hcast, FieldModel.toNat_natCast_of_lt hlt_p]
  circuit_simp [toBitsStrictSpec]
  refine ⟨hbool, hlt, hnat, fun i => ?_⟩
  rw [← hnat]
  exact bits_eq_testBit_of_bitsToNat (outBits.map (Lin.eval env)) hbool i

theorem toBitsStrict_complete (k bound : Nat) (hbound : bound ≤ FieldModel.modulus F) :
    Complete (Out := Vec k) (toBitsStrict (F := F) (H := H) k bound)
      (toBitsStrictSpec k bound) := by
  intro n h env x _ hadv hh
  simp only [toBitsStrictSpec, evalShape_single] at hadv
  circuit_simp [toBitsStrict, decide_eq_true hbound] at hh ⊢
  rcases hh with ⟨hh_bits, hh_lt⟩
  have hc_bits := toBitsUnchecked_complete (H := H) k n h env x trivial hadv.2 hh_bits
  have hbits_sound := toBitsUnchecked_sound (H := H) k n env x trivial hc_bits
  simp only [toBitsSpec, evalShape_single, evalShape_vec] at hbits_sound
  set outBits := (toBitsUnchecked (H := H) k x).output n
  have hnat : bitsToNat (outBits.map (Lin.eval env)) = FieldModel.toNat (x.eval env) := by
    circuit_simp [toBitsUnchecked] at hh_bits
    have hbitVal : ∀ i (hi : i < k),
        (outBits.map (Lin.eval env))[i] = if (FieldModel.toNat (x.eval env)).testBit i then 1 else 0 := by
      intro i hi
      simpa [outBits, toBitsUnchecked] using hh_bits.1 i hi
    exact bitsToNat_of_testBit (FieldModel.toNat (x.eval env)) hadv.2 _ hbitVal
  have hadv_lt : bitsToNat (outBits.map (Lin.eval env)) < bound := hnat ▸ hadv.1
  have hc_lt := assertLessThanConst_complete (H := H) k bound _ h env outBits
    hbits_sound.1 hadv_lt trivial hh_lt
  exact ⟨hc_bits, hc_lt⟩

theorem toBitsStrict_implements (k bound : Nat) (hbound : bound ≤ FieldModel.modulus F) :
    Implements (Out := Vec k) (toBitsStrict (F := F) (H := H) k bound)
      (toBitsStrictSpec k bound) :=
  ⟨toBitsStrict_sound k bound hbound, toBitsStrict_complete k bound hbound⟩

/-- Full-width modulus spec for `toBitsStrict k (FieldModel.modulus F)` and `toBitsCanonical k`
when `FieldModel.modulus F ≤ 2 ^ k`: total completeness (`advice := True`) for EVERY field element
`x`, and unconditional soundness guaranteeing unique canonical bits strictly below `modulus`. -/
def toBitsStrictModulusSpec (k : Nat) : Spec F H Single (Vec k) where
  post x bits :=
    (∀ i : Fin k, IsBool bits[i]) ∧
    bitsToNat bits < FieldModel.modulus F ∧
    bitsToNat bits = FieldModel.toNat x ∧
    (∀ i : Fin k, bits[i] = if (FieldModel.toNat x).testBit i.val then 1 else 0)

theorem toBitsStrict_implements_modulus (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    Implements (Out := Vec k) (toBitsStrict (F := F) (H := H) k (FieldModel.modulus F))
      (toBitsStrictModulusSpec k) where
  sound := by
    intro n env x _ hc
    exact toBitsStrict_sound (H := H) k (FieldModel.modulus F) (Nat.le_refl _) n env x trivial hc
  complete := by
    intro n h env x _ _ hh
    have hlt_p : FieldModel.toNat (x.eval env) < FieldModel.modulus F :=
      FieldModel.toNat_lt (x.eval env)
    exact toBitsStrict_complete (H := H) k (FieldModel.modulus F) (Nat.le_refl _) n h env x
      trivial ⟨hlt_p, Nat.lt_of_lt_of_le hlt_p hk⟩ hh

theorem toBitsCanonical_sound (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    Sound (Out := Vec k) (toBitsCanonical (F := F) (H := H) k) (toBitsStrictModulusSpec k) := by
  intro n env x hpre hc
  circuit_simp [toBitsCanonical, decide_eq_true hk] at hc ⊢
  exact (toBitsStrict_implements_modulus k hk).sound n env x hpre hc

theorem toBitsCanonical_complete (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    Complete (Out := Vec k) (toBitsCanonical (F := F) (H := H) k) (toBitsStrictModulusSpec k) := by
  intro n h env x hpre hadv hh
  circuit_simp [toBitsCanonical, decide_eq_true hk] at hh ⊢
  exact (toBitsStrict_implements_modulus k hk).complete n h env x hpre hadv hh

theorem toBitsCanonical_implements (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    Implements (Out := Vec k) (toBitsCanonical (F := F) (H := H) k) (toBitsStrictModulusSpec k) :=
  ⟨toBitsCanonical_sound k hk, toBitsCanonical_complete k hk⟩

/-! ## `lessThanUnchecked` and `lessThanChecked` (comparing two `k`-bit field elements) -/

/-- Spec of `lessThanUnchecked k`: on two `k`-bit field elements (`toNat x < 2 ^ k` and
`toNat y < 2 ^ k`), returns `1` if `toNat x < toNat y` and `0` otherwise. -/
def lessThanUncheckedSpec (k : Nat) : Spec F H (Both Single Single) Single where
  pre xy := FieldModel.toNat xy.1 < 2 ^ k ∧ FieldModel.toNat xy.2 < 2 ^ k
  post xy out := out = if FieldModel.toNat xy.1 < FieldModel.toNat xy.2 then 1 else 0

private theorem lessThanUnchecked_diff_toNat (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F)
    {x y : F} (hx : FieldModel.toNat x < 2 ^ k) (hy : FieldModel.toNat y < 2 ^ k) :
    FieldModel.toNat (x + pow2 k - y) = FieldModel.toNat x + 2 ^ k - FieldModel.toNat y ∧
    FieldModel.toNat x + 2 ^ k - FieldModel.toNat y < 2 ^ (k + 1) := by
  set D := FieldModel.toNat x + 2 ^ k - FieldModel.toNat y
  have hD_lt : D < 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    omega
  have hD_add : D + FieldModel.toNat y = FieldModel.toNat x + 2 ^ k := by omega
  have hcast : ((D : Nat) : F) = x + pow2 k - y := by
    have h1 : ((D + FieldModel.toNat y : Nat) : F) = ((FieldModel.toNat x + 2 ^ k : Nat) : F) :=
      congrArg (Nat.cast (R := F)) hD_add
    simp only [Nat.cast_add, FieldModel.cast_toNat] at h1
    change ((D : Nat) : F) + y = x + pow2 k at h1
    linear_combination h1
  have htoNat : FieldModel.toNat (x + pow2 k - y) = D := by
    rw [← hcast, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hD_lt hk)]
  exact ⟨htoNat, hD_lt⟩

theorem lessThanUnchecked_sound (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F) :
    Sound (fun (xy : Both Single Single (Lin F)) => lessThanUnchecked (H := H) k xy.1 xy.2)
      (lessThanUncheckedSpec k) := by
  intro n env xy hpre hc
  simp only [lessThanUncheckedSpec, evalShape_both, evalShape_single] at hpre
  set d : Lin F := xy.1 + .const (pow2 k) - xy.2
  have hc' : ConstraintsHold env ((toBits (H := H) (k + 1) d).ops n) := by
    simpa [lessThanUnchecked, d, decide_eq_true hk, lurk_circuit] using hc
  have hbits := toBits_sound_canonical (H := H) (k + 1) hk n env d trivial hc'
  simp only [toBitsCanonicalSpec, evalShape_single, evalShape_vec] at hbits
  have ⟨hD_toNat, hD_lt⟩ := lessThanUnchecked_diff_toNat k hk hpre.1 hpre.2
  have hd_toNat : FieldModel.toNat (d.eval env) =
      FieldModel.toNat (xy.1.eval env) + 2 ^ k - FieldModel.toNat (xy.2.eval env) := by
    simp only [d, Lin.eval_sub, Lin.eval_add, Lin.eval_const]
    exact hD_toNat
  have hbitk : ((toBits (H := H) (k + 1) d).output n)[k].eval env =
      if (FieldModel.toNat (xy.1.eval env) + 2 ^ k - FieldModel.toNat (xy.2.eval env)).testBit k then 1 else 0 := by
    simpa [hd_toNat] using hbits.2.2.2 ⟨k, Nat.lt_succ_self k⟩
  have htb : (FieldModel.toNat (xy.1.eval env) + 2 ^ k - FieldModel.toNat (xy.2.eval env)).testBit k =
      decide (¬ (FieldModel.toNat (xy.1.eval env) < FieldModel.toNat (xy.2.eval env))) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    set D := FieldModel.toNat (xy.1.eval env) + 2 ^ k - FieldModel.toNat (xy.2.eval env)
    by_cases hlt : FieldModel.toNat (xy.1.eval env) < FieldModel.toNat (xy.2.eval env)
    · have hD_small : D < 2 ^ k := by omega
      simp [hlt, Nat.div_eq_of_lt hD_small]
    · have hD_ge : 2 ^ k ≤ D := by omega
      have hD_ub : D < 2 * 2 ^ k := by rw [Nat.pow_succ] at hD_lt; omega
      have hdiv1 : D / 2 ^ k = 1 := by
        have h1 : 1 ≤ D / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
        have h2 : D / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
        omega
      simp [hlt, hdiv1]
  have hout : ((lessThanUnchecked (H := H) k xy.1 xy.2).output n).eval env =
      1 - ((toBits (H := H) (k + 1) d).output n)[k].eval env := by
    simp [lessThanUnchecked, d, decide_eq_true hk, lurk_circuit]
  simp only [lessThanUncheckedSpec, evalShape_both, evalShape_single]
  rw [hout, hbitk, htb]
  by_cases hlt : FieldModel.toNat (xy.1.eval env) < FieldModel.toNat (xy.2.eval env) <;>
    simp [hlt]

theorem lessThanUnchecked_complete (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F) :
    Complete (fun (xy : Both Single Single (Lin F)) => lessThanUnchecked (H := H) k xy.1 xy.2)
      (lessThanUncheckedSpec k) := by
  intro n h env xy hpre _ hh
  simp only [lessThanUncheckedSpec, evalShape_both, evalShape_single] at hpre
  set d : Lin F := xy.1 + .const (pow2 k) - xy.2
  have hh' : Honest h env n ((toBits (H := H) (k + 1) d).ops n) := by
    simpa [lessThanUnchecked, d, decide_eq_true hk, lurk_circuit] using hh
  have ⟨hD_toNat, hD_lt⟩ := lessThanUnchecked_diff_toNat k hk hpre.1 hpre.2
  have hadv : FieldModel.toNat (d.eval env) < 2 ^ (k + 1) := by
    simp only [d, Lin.eval_sub, Lin.eval_add, Lin.eval_const]
    rw [hD_toNat]
    exact hD_lt
  have hc' := toBits_complete (H := H) (k + 1) hk n h env d trivial hadv hh'
  simpa [lessThanUnchecked, d, decide_eq_true hk, lurk_circuit] using hc'

theorem lessThanUnchecked_implements (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F) :
    Implements (fun (xy : Both Single Single (Lin F)) => lessThanUnchecked (H := H) k xy.1 xy.2)
      (lessThanUncheckedSpec k) :=
  ⟨lessThanUnchecked_sound k hk, lessThanUnchecked_complete k hk⟩

/-- Spec of `lessThanChecked k`: unconditionally enforces `toNat x < 2 ^ k` and
`toNat y < 2 ^ k`, returning `1` if `toNat x < toNat y` and `0` otherwise. Completeness uses
the same range bounds via `advice` (excluded from `Sound`). -/
def lessThanCheckedSpec (k : Nat) : Spec F H (Both Single Single) Single where
  pre _ := True
  advice _ xy := FieldModel.toNat xy.1 < 2 ^ k ∧ FieldModel.toNat xy.2 < 2 ^ k
  post xy out :=
    FieldModel.toNat xy.1 < 2 ^ k ∧ FieldModel.toNat xy.2 < 2 ^ k ∧
    out = if FieldModel.toNat xy.1 < FieldModel.toNat xy.2 then 1 else 0

theorem lessThanChecked_sound (k : Nat) :
    Sound (fun (xy : Both Single Single (Lin F)) => lessThanChecked (H := H) k xy.1 xy.2)
      (lessThanCheckedSpec k) := by
  intro n env xy _ hc
  by_cases hk : 2 ^ (k + 1) ≤ FieldModel.modulus F
  · have hk_le : 2 ^ k ≤ FieldModel.modulus F :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)) hk
    circuit_simp [lessThanChecked, decide_eq_true hk] at hc ⊢
    rcases hc with ⟨hc_x, hc_y, hc_lt⟩
    have hx := toBits_sound_canonical (H := H) k hk_le n env xy.1 trivial hc_x
    have hy := toBits_sound_canonical (H := H) k hk_le
      (n + (toBits (H := H) k xy.1).size n) env xy.2 trivial hc_y
    simp only [toBitsCanonicalSpec, evalShape_single, evalShape_vec] at hx hy
    have hlt := lessThanUnchecked_sound k hk
      (n + (toBits (H := H) k xy.1).size n +
        (toBits (H := H) k xy.2).size (n + (toBits (H := H) k xy.1).size n))
      env xy ⟨hx.2.1, hy.2.1⟩ hc_lt
    simp only [lessThanUncheckedSpec, evalShape_both, evalShape_single] at hlt
    exact ⟨hx.2.1, hy.2.1, hlt⟩
  · circuit_simp [lessThanChecked, decide_eq_false hk] at hc

theorem lessThanChecked_complete (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F) :
    Complete (fun (xy : Both Single Single (Lin F)) => lessThanChecked (H := H) k xy.1 xy.2)
      (lessThanCheckedSpec k) := by
  intro n h env xy _ hadv hh
  have hk_le : 2 ^ k ≤ FieldModel.modulus F :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)) hk
  simp only [lessThanCheckedSpec, evalShape_both, evalShape_single] at hadv
  circuit_simp [lessThanChecked, decide_eq_true hk] at hh ⊢
  rcases hh with ⟨hh_x, hh_y, hh_lt⟩
  exact ⟨toBits_complete (H := H) k hk_le n h env xy.1 trivial hadv.1 hh_x,
    toBits_complete (H := H) k hk_le _ h env xy.2 trivial hadv.2 hh_y,
    lessThanUnchecked_complete k hk _ h env xy hadv trivial hh_lt⟩

theorem lessThanChecked_implements (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F) :
    Implements (fun (xy : Both Single Single (Lin F)) => lessThanChecked (H := H) k xy.1 xy.2)
      (lessThanCheckedSpec k) :=
  ⟨lessThanChecked_sound k, lessThanChecked_complete k hk⟩

end Lurk
