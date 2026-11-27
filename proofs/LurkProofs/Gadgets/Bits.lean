module

public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.Bool
public import LurkProofs.Causality.Helpers
public import Lurk.Gadgets.Bits

/-!
# Single-pass 4-mode verification of bit decomposition and comparison gadgets

Verifies all gadgets in `Lurk/Gadgets/Bits.lean` via single-pass `Std.WP.Triple` / `RelocVerified`
(D85): `fromBits`, `assertVecBool`, `toBitsUnchecked`, `toBits`, `lessThanConst`,
`assertLessThanConst`, `toBitsStrict`, `toBitsCanonical`, `lessThanUnchecked`, `lessThanChecked`,
`lessThanConstFast`, `assertLessThanConstFast`, `toBitsStrictFast`, and `toBitsCanonicalFast`.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk

open scoped Std.WP

attribute [lurk_circuit] evalShape_vec evalShape_vecOf evalShape_unit

/-! ## `[PrimeField F]` causality projections (for downstream callers without `[FieldModel F]`) -/

section PrimeFieldCausality

variable {F H : Type} [PrimeField F]

private theorem fromBitsPrefix_auxBelow {k m n : Nat} {bits : Vector (Lin F) k}
    (hb : ∀ (i : Nat) (hi : i < k), bits[i].auxBelow n) :
    (fromBitsPrefix bits m).auxBelow n := by
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨ih, vec_getD_auxBelow hb m⟩

theorem fromBits_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec k) (Out := Single) fromBits := by
  intro n bits hb
  simp only [fromBits, fromBitsLin, allWires_vecOf, allWires_single] at hb ⊢
  simpa using fromBitsPrefix_auxBelow hb

theorem assertVecBool_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec k) (Out := UnitShape)
      (assertVecBool (H := H) (k := k)) := by
  intro n bits _
  refine ⟨?_, trivial⟩
  simp only [assertVecBool, opsCausal_scope]
  exact opsCausal_forVec n bits (fun b => assertBool b "bit is boolean")
    fun _ _ _ _ => by simp [assertBool]

theorem toBitsUnchecked_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBitsUnchecked k) := by
  intro n x hx
  simp only [toBitsUnchecked, allWires_single, allWires_vecOf] at hx ⊢
  have hsz : ∀ v : Vector (Lin F) k, (assertVecBool (H := H) v).size (n + k) = 0 := fun v => by
    simp only [assertVecBool, size_scope]
    exact Circuit.size_forVec_of_zero fun b _ m => by simp [assertBool]
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_scope, opsCausal_bind, opsCausal_allocN_circuit, size_allocN,
      assertEq, opsCausal_enforce_circuit, opsCausal_pure, hsz, and_true]
    refine ⟨?_, (assertVecBool_causal (F := F) (H := H) k (n + k) _ (by
      intro i hi; simp [Lin.auxBelow_var_aux]; omega)).1⟩
    exact GenCausal.of_lin_map
      (fun _ v => Vector.ofFn fun i : Fin k => if (PrimeField.toNat v).testBit i then 1 else 0) hx
  · intro i hi
    simp only [output_scope, size_scope, Circuit.output_bind, Circuit.size_bind,
      output_allocN, size_allocN, assertEq, size_enforce, Circuit.output_pure,
      Circuit.size_pure, hsz, Nat.add_zero, Vector.getElem_ofFn, Lin.auxBelow_var_aux]
    omega

theorem toBits_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBits k) := by
  intro n x hx
  simp only [toBits, opsCausal_bind_guard, output_bind_guard, size_bind_guard]
  exact toBitsUnchecked_causal k n x hx

private theorem boolOr_causal_pf :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun ab => boolOr ab.1 ab.2) := by
  intro n ab hab
  simp only [boolOr, allWires_both, allWires_single, opsCausal_scope, output_scope,
    size_scope, opsCausal_bind, opsCausal_alloc_circuit, opsCausal_enforce_circuit,
    opsCausal_pure, Circuit.output_bind, output_alloc, Circuit.output_pure,
    Circuit.size_bind, size_alloc, size_enforce, Circuit.size_pure, and_true, Nat.add_zero,
    Lin.auxBelow_var_aux] at hab ⊢
  exact ⟨GenCausal.of_lin₂_map (fun _ a b => a + b - a * b) hab.1 hab.2, Nat.lt_succ_self n⟩

private theorem lessThanConstAux_causal_pf {k : Nat} (bound : Nat) (bits : Vector (Lin F) k)
    (m n : Nat) (hb : ∀ (i : Nat) (hi : i < k), bits[i].auxBelow n) :
    OpsCausal n ((lessThanConstAux (H := H) bound bits m).ops n) ∧
      ∀ (w : Lin F), (lessThanConstAux (H := H) bound bits m).output n = some w →
        w.auxBelow (n + (lessThanConstAux (H := H) bound bits m).size n) := by
  induction m generalizing n with
  | zero => simp [lessThanConstAux]
  | succ m ih =>
      have hprev := ih n hb
      simp only [lessThanConstAux]
      let Popt : Nat → Option (Lin F) → Prop :=
        fun s res => ∀ (w : Lin F), res = some w → w.auxBelow s
      refine causal_bind (P := Popt) (Q := Popt) hprev fun s prev hns hres => ?_
      have hbm : (bits.getD m 0).auxBelow s := (vec_getD_auxBelow hb m).mono hns
      by_cases hbit : bound.testBit m = true
      · simp only [hbit, ↓reduceIte]
        cases prev with
        | none =>
            refine ⟨by simp, fun w hw => ?_⟩
            simp only [Circuit.output_pure, Option.some.injEq] at hw
            subst hw; simpa using hbm
        | some w0 =>
            refine causal_bind_lin (Q := Popt)
              (boolOr_causal_pf (F := F) (H := H) s (1 - bits.getD m 0, w0) ⟨⟨trivial, hbm⟩, hres w0 rfl⟩)
              fun s' r _ hr => ⟨by simp, fun w hw => by
                simp only [Circuit.output_pure, Option.some.injEq] at hw; subst hw; simpa using hr⟩
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
        cases prev with
        | none => exact ⟨by simp, fun _ hw => by simp at hw⟩
        | some w0 =>
            refine causal_bind_lin (Q := Popt)
              (boolAnd_causal (F := F) (H := H) s (1 - bits.getD m 0, w0) ⟨⟨trivial, hbm⟩, hres w0 rfl⟩)
              fun s' r _ hr => ⟨by simp, fun w hw => by
                simp only [Circuit.output_pure, Option.some.injEq] at hw; subst hw; simpa using hr⟩

theorem lessThanConst_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec k) (Out := Single) (lessThanConst k bound) := by
  intro n bits hb
  simp only [lessThanConst, allWires_vecOf, allWires_single] at hb ⊢
  by_cases hle : 2 ^ k ≤ bound
  · simp [hle]
  · simp only [hle, ↓reduceIte, opsCausal_scope, output_scope, size_scope]
    refine causal_bind
      (P := fun s (res : Option (Lin F)) => ∀ (w : Lin F), res = some w → w.auxBelow s)
      (Q := fun s (w : Lin F) => w.auxBelow s)
      (lessThanConstAux_causal_pf (F := F) (H := H) bound bits k n hb) fun s res _ hres => ?_
    cases res with
    | none => simp
    | some w => simpa using hres w rfl

theorem assertLessThanConst_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec k) (Out := UnitShape)
      (assertLessThanConst k bound) := by
  intro n bits hb
  simp only [assertLessThanConst, allWires_vecOf, allWires_const] at hb ⊢
  exact ⟨by simp [assertEq, (lessThanConst_causal (F := F) (H := H) k bound n bits hb).1], trivial⟩

theorem toBitsStrict_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBitsStrict k bound) := by
  intro n x hx
  simp only [toBitsStrict, allWires_single, allWires_vecOf, opsCausal_scope, output_scope,
    size_scope, opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hx ⊢
  refine causal_bind_vec (Q := fun m (v : Vector (Lin F) k) => ∀ (i : Nat) (hi : i < k), v[i].auxBelow m)
    (toBitsUnchecked_causal (F := F) (H := H) k n x hx) fun m bits _ hbits => ?_
  refine causal_seq (Q := fun m' (v : Vector (Lin F) k) => ∀ (i : Nat) (hi : i < k), v[i].auxBelow m')
    (assertLessThanConst_causal (F := F) (H := H) k bound m bits hbits).1 fun m' hmm' => ?_
  simpa using fun i hi => (hbits i hi).mono hmm'

theorem toBitsCanonical_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBitsCanonical k) := by
  intro n x hx
  simp only [toBitsCanonical, opsCausal_bind_guard, output_bind_guard, size_bind_guard]
  exact toBitsStrict_causal k (PrimeField.modulus F) n x hx

end PrimeFieldCausality

variable {F H : Type} [FieldModel F]

/-! ## Binary arithmetic helpers on `Nat` and `Vector F k` -/

private theorem vector_getD_eq_getElem {α : Type} {k : Nat} (v : Vector α k) (i : Nat)
    (hi : i < k) (d : α) : v.getD i d = v[i] := by
  simp [Vector.getD, hi]

private theorem vector_map_getD {α β : Type} {k : Nat} (f : α → β) (v : Vector α k) (i : Nat)
    (hi : i < k) (d₁ : α) (d₂ : β) : (v.map f).getD i d₂ = f (v.getD i d₁) := by
  simp [Vector.getD, hi]

private theorem vec_getD_wfBelow {k : Nat} {noPub : Bool} {n : Nat} {bits : Vector (Lin F) k}
    (hb : ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) (m : Nat) :
    (bits.getD m 0).wfBelow noPub n := by
  by_cases hm : m < k
  · rw [vector_getD_eq_getElem bits m hm 0]; exact hb m hm
  · simp [Vector.getD, Array.getD, hm]

private theorem fromBitsPrefix_wfBelow {k : Nat} {noPub : Bool} {n : Nat} {bits : Vector (Lin F) k}
    (hb : ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) :
    ∀ m, (fromBitsPrefix bits m).wfBelow noPub n
  | 0 => by simp [fromBitsPrefix]
  | m + 1 => by
      simp only [fromBitsPrefix]
      have ih := fromBitsPrefix_wfBelow hb m
      have hbm := vec_getD_wfBelow hb m
      grind

private theorem sumBitsRange_wfBelow {k : Nat} {noPub : Bool} {n : Nat}
    (bits : Vector (Lin F) k) (start : Nat)
    (hb : ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) :
    ∀ len, (sumBitsRange bits start len).wfBelow noPub n
  | 0 => by simp [sumBitsRange]
  | j + 1 => by
      simp only [sumBitsRange]
      have ih := sumBitsRange_wfBelow bits start hb j
      have hbj := vec_getD_wfBelow hb (start + j)
      grind

private theorem evalShape_vec_eq_map_eval {k : Nat} (env : Env F) (bits : Vector (Lin F) k) :
    evalShape (In := Vec k) env bits = bits.map (Lin.eval env) := rfl

private theorem map_evalShape_eq {k : Nat} (env : Env F) (bits : Vector (Lin F) k) :
    bits.map (evalShape (In := Single) env) = bits.map (Lin.eval env) := rfl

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

theorem fromBits_relocVerified (k : Nat) :
    (fromBitsSpec (F := F) (H := H) k).RelocVerified (fromBits (F := F) (H := H) (k := k)) := by
  apply cwp_to_relocVerified
  intro bits
  unfold fromBits fromBitsSpec
  sym =>
    vcgen
    · tactic =>
        split_cmode
        · rename_i hpre
          exact fromBitsLin_eval _ bits (fun i => by simpa [evalShape_single] using hpre i)
        · rename_i hpre
          exact fromBitsLin_eval _ bits (fun i => by simpa [evalShape_single] using hpre.1 i)
        · exact fromBitsPrefix_wfBelow ‹_› k
        · exact fromBitsPrefix_wfBelow ‹_› k

theorem fromBits_sound (k : Nat) :
    Sound (fromBits (F := F) (H := H) (k := k)) (fromBitsSpec k) :=
  (fromBits_relocVerified k).sound
theorem fromBits_complete (k : Nat) :
    Complete (fromBits (F := F) (H := H) (k := k)) (fromBitsSpec k) :=
  (fromBits_relocVerified k).complete

/-! ## `assertVecBool` -/

/-- Specification of `assertVecBool`: every entry of `bits` is boolean (`0` or `1`). -/
def assertVecBoolSpec (k : Nat) : AssertSpec F H (Vec k) where
  prop bits := ∀ i : Fin k, IsBool bits[i]

@[simp] theorem size_assertVecBool {k : Nat} (bits : Vector (Lin F) k) (n : Nat) :
    (assertVecBool (H := H) bits).size n = 0 := by
  circuit_simp [assertVecBool]
  exact Circuit.size_forVec_of_zero fun b _ m => by simp [assertBool]

theorem assertVecBool_relocVerified (k : Nat) :
    (assertVecBoolSpec (F := F) (H := H) k).RelocVerified (assertVecBool (H := H) (k := k)) := by
  apply cwp_to_assert_relocVerified
  intro bits
  unfold assertVecBool assertVecBoolSpec
  let Inv : Nat → CMode F H → Nat → Prop := fun i mode m =>
    match mode with
    | .sound env => ∀ (j : Nat) (hj : j < i) (hjk : j < k), IsBool (bits[j].eval env)
    | .complete _ env => ∀ j : Fin k, IsBool (bits[j].eval env)
    | .causal noPub => ∀ (j : Nat) (hj : j < k), bits[j].wfBelow noPub m
  have hloop := forVec_spec bits (fun b => assertBool (H := H) b "bit is boolean") Inv
    (fun _ mode _ =>
      match mode with
      | .sound env | .complete _ env => ∀ i : Fin k, IsBool ((bits.map (Lin.eval env))[i])
      | .causal _ => True)
    Std.WP.EStackEnd.mk
    (fun i hi => by
      sym =>
        vcgen
        · tactic =>
            split_cmode
            case complete =>
              rename_i hinv
              simpa [Inv, IsBool] using hinv ⟨i, hi⟩
            case causal.true =>
              rename_i hinv
              exact (hinv i hi).1
        · tactic =>
            split_cmode
            case sound =>
              rename_i hinv hb
              intro j hj hjk
              by_cases hji : j < i
              · exact hinv j hji hjk
              · have : j = i := by omega
                subst this; exact hb
            case complete =>
              rename_i hinv _
              exact hinv
            case causal.false =>
              rename_i hle hinv _
              intro j hj; exact (hinv j hj).mono hle
            case causal.true =>
              rename_i hle hinv _
              intro j hj; exact (hinv j hj).mono hle)
    (fun mode _ hinv => by
      cases mode with
      | sound env => intro i; simpa using hinv i.1 i.2 i.2
      | complete _ env => intro i; simpa using hinv i
      | causal _ => trivial)
  sym =>
    vcgen [hloop]
    · tactic =>
        split_cmode
        case sound => intro j hj; omega
        case complete => rename_i hpre; intro i; simpa [evalShape_vec_eq_map_eval] using hpre.2.1 i
        case causal.false => exact ‹_›
        case causal.true => exact ‹_›
    · tactic =>
        split_cmode
        all_goals assumption

@[spec] theorem assertVecBool_spec {k : Nat} (bits : Vector (Lin F) k)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertVecBool (H := H) bits)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => ∀ i : Fin k, IsBool (bits[i].eval env)
          | .causal noPub => ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => ∀ i : Fin k, IsBool (bits[i].eval env)
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  have ht := (assertVecBool_relocVerified (F := F) (H := H) k).spec bits post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ =>
      exact ⟨trivial, fun m hnm hp =>
        hcont m hnm (fun i => by simpa [assertVecBoolSpec, evalShape_single] using hp i)⟩
  | complete _ _ =>
      exact ⟨⟨trivial, fun i => by simpa [assertVecBoolSpec, evalShape_single] using hpre i, trivial⟩,
        fun m hnm hp =>
          hcont m hnm (fun i => by simpa [assertVecBoolSpec, evalShape_single] using hp i)⟩
  | causal _ => exact ⟨hpre, hcont⟩

/-! ## `toBitsUnchecked` and `toBits` -/

/-- General (modular) spec of `toBitsUnchecked k` / `toBits k`: unconditionally enforces that the
`k` output wires are boolean and recompose modulo `p` to `x`. Completeness requires `toNat x < 2 ^ k`. -/
def toBitsSpec (k : Nat) : Spec F H Single (Vec k) where
  advice _ x := FieldModel.toNat x < 2 ^ k
  post x bits := (∀ i : Fin k, IsBool bits[i]) ∧ ((bitsToNat bits : Nat) : F) = x

@[spec] theorem toBitsUnchecked_spec (k : Nat) (x : Lin F)
    (post : Vector (Lin F) k → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (toBitsUnchecked (H := H) k x)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => FieldModel.toNat (x.eval env) < 2 ^ k
          | .causal noPub => x.wfBelow noPub n) ∧
        ∀ (bits : Vector (Lin F) k) (m : Nat), n ≤ m →
          (match mode with
            | .sound env =>
                (∀ i : Fin k, IsBool (bits[i].eval env)) ∧
                ((bitsToNat (bits.map (Lin.eval env)) : Nat) : F) = x.eval env
            | .complete _ env =>
                (∀ i : Fin k, IsBool (bits[i].eval env)) ∧
                ((bitsToNat (bits.map (Lin.eval env)) : Nat) : F) = x.eval env ∧
                bitsToNat (bits.map (Lin.eval env)) = FieldModel.toNat (x.eval env)
            | .causal noPub => ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub m) →
          post bits mode m)
      post eposts := by
  unfold toBitsUnchecked
  sym =>
    vcgen
    · tactic =>
        split_cmode
        case causal.false =>
          rename_i hpre
          exact GenWf.of_lin_map
            (fun _ v => Vector.ofFn fun i : Fin k => if (FieldModel.toNat v).testBit i then 1 else 0) hpre.1
        case causal.true =>
          rename_i hpre
          exact GenWf.of_lin_map
            (fun _ v => Vector.ofFn fun i : Fin k => if (FieldModel.toNat v).testBit i then 1 else 0) hpre.1
    · tactic =>
        split_cmode
        case complete =>
          rename_i env _ hgen
          intro i
          have hv := hgen.1 i.1 i.2
          simp only [Vector.getElem_ofFn] at hv
          change IsBool (Lin.eval env bits[i.1])
          rw [hv]; exact IsBool.ite _
        case causal.false => exact ‹_›
        case causal.true => exact ‹_›
    · tactic =>
        split_cmode
        case complete =>
          rename_i env hpre hgen hbool
          rw [fromBitsLin_eval env bits hbool]
          have hbitVal : ∀ i (hi : i < k),
              (bits.map (Lin.eval env))[i] = if (FieldModel.toNat (x.eval env)).testBit i then 1 else 0 := by
            intro i hi; simpa [Vector.getElem_map] using hgen.1 i hi
          rw [bitsToNat_of_testBit (FieldModel.toNat (x.eval env)) hpre.1 _ hbitVal]
          exact FieldModel.cast_toNat _
        case causal.true =>
          rename_i n0 bits m1 h1 m2 h2 hpre hbits _
          exact ⟨(fromBitsPrefix_wfBelow (fun i hi => (hbits i hi).mono h2) k).1,
            (hpre.1.mono (Nat.le_trans h1 h2)).1⟩
    · tactic =>
        split_cmode
        case sound =>
          rename_i bits _ _ _ _ _ _ env hpre _ hbool hrecomp
          exact hpre.2 bits _ (by omega) ⟨hbool, by simpa [fromBitsLin_eval env bits hbool] using hrecomp⟩
        case complete =>
          rename_i bits _ _ _ _ _ _ h env hpre hgen hbool hrecomp
          have hbitVal : ∀ i (hi : i < k),
              (bits.map (Lin.eval env))[i] = if (FieldModel.toNat (x.eval env)).testBit i then 1 else 0 := by
            intro i hi; simpa [Vector.getElem_map] using hgen.1 i hi
          have hnat := bitsToNat_of_testBit (FieldModel.toNat (x.eval env)) hpre.1 _ hbitVal
          exact hpre.2 bits _ (by omega) ⟨hbool, by simpa [fromBitsLin_eval env bits hbool] using hrecomp, hnat⟩
        case causal.false =>
          rename_i hpre hbits _ _
          exact hpre.2 _ _ (by omega) (fun i hi => (hbits i hi).mono (by omega))
        case causal.true =>
          rename_i hpre hbits _ _
          exact hpre.2 _ _ (by omega) (fun i hi => (hbits i hi).mono (by omega))

theorem toBitsUnchecked_relocVerified (k : Nat) :
    (toBitsSpec (F := F) (H := H) k).RelocVerified (Out := Vec k)
      (toBitsUnchecked (F := F) (H := H) k) := by
  apply cwp_to_relocVerified
  intro x
  unfold toBitsSpec
  sym =>
    vcgen
    · tactic =>
        split_cmode
        case complete => rename_i hpre; exact hpre.2
        case causal.false => exact ‹_›
        case causal.true => exact ‹_›
    · tactic =>
        split_cmode
        case sound => rename_i hbits; simpa [evalShape_vec_eq_map_eval] using hbits
        case complete => rename_i hbits; simpa [evalShape_vec_eq_map_eval] using ⟨hbits.1, hbits.2.1⟩
        case causal.false => exact ‹_›
        case causal.true => exact ‹_›

theorem toBits_relocVerified (k : Nat) (hk : 2 ^ k ≤ FieldModel.modulus F) :
    (toBitsSpec (F := F) (H := H) k).RelocVerified (Out := Vec k)
      (toBits (F := F) (H := H) k) := by
  apply cwp_to_relocVerified
  intro x
  unfold toBits toBitsSpec
  sym =>
    vcgen
    · tactic =>
        split_cmode
        case complete => exact decide_eq_true hk
    · tactic =>
        split_cmode
        case complete => rename_i hpre _; exact hpre.2
        case causal.false => rename_i hle hpre _; exact hpre.mono hle
        case causal.true => rename_i hle hpre _; exact hpre.mono hle
    · tactic =>
        split_cmode
        case sound => rename_i hbits; simpa [evalShape_vec_eq_map_eval] using hbits
        case complete => rename_i hbits; simpa [evalShape_vec_eq_map_eval] using ⟨hbits.1, hbits.2.1⟩
        case causal.false => exact ‹_›
        case causal.true => exact ‹_›

theorem toBits_complete (k : Nat) (hk : 2 ^ k ≤ FieldModel.modulus F) :
    Complete (Out := Vec k) (toBits (F := F) (H := H) k) (toBitsSpec k) :=
  (toBits_relocVerified k hk).complete

/-- Canonical bit-decomposition spec for `toBits k` when `2 ^ k ≤ p`: guarantees range check
`toNat x < 2 ^ k`, exact integer recovery `bitsToNat bits = toNat x`, and unique canonical bits. -/
def toBitsCanonicalSpec (k : Nat) : Spec F H Single (Vec k) where
  advice _ x := FieldModel.toNat x < 2 ^ k
  post x bits :=
    (∀ i : Fin k, IsBool bits[i]) ∧
    FieldModel.toNat x < 2 ^ k ∧
    bitsToNat bits = FieldModel.toNat x ∧
    (∀ i : Fin k, bits[i] = if (FieldModel.toNat x).testBit i.val then 1 else 0)

private theorem toBits_canonical_post {k : Nat} (hk : 2 ^ k ≤ FieldModel.modulus F)
    {x : F} {bits : Vector F k}
    (hbool : ∀ i : Fin k, IsBool bits[i])
    (hcast : ((bitsToNat bits : Nat) : F) = x) :
    (∀ i : Fin k, IsBool bits[i]) ∧
    FieldModel.toNat x < 2 ^ k ∧
    bitsToNat bits = FieldModel.toNat x ∧
    (∀ i : Fin k, bits[i] = if (FieldModel.toNat x).testBit i.val then 1 else 0) := by
  have hlt_pow : bitsToNat bits < 2 ^ k := bitsToNat_lt bits
  have hnat : bitsToNat bits = FieldModel.toNat x := by
    rw [← hcast, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlt_pow hk)]
  refine ⟨hbool, hnat ▸ hlt_pow, hnat, fun i => ?_⟩
  rw [← hnat]
  exact bits_eq_testBit_of_bitsToNat bits hbool i

theorem toBits_relocVerified_canonical (k : Nat) (hk : 2 ^ k ≤ FieldModel.modulus F) :
    (toBitsCanonicalSpec (F := F) (H := H) k).RelocVerified (Out := Vec k)
      (toBits (F := F) (H := H) k) := by
  apply cwp_to_relocVerified
  intro x
  unfold toBits toBitsCanonicalSpec
  sym =>
    vcgen
    · tactic =>
        split_cmode
        case complete => exact decide_eq_true hk
    · tactic =>
        split_cmode
        case complete => rename_i hpre _; exact hpre.2
        case causal.false => rename_i hle hpre _; exact hpre.mono hle
        case causal.true => rename_i hle hpre _; exact hpre.mono hle
    · tactic =>
        split_cmode
        case sound =>
          rename_i hbits
          simpa [evalShape_vec_eq_map_eval] using
            toBits_canonical_post hk (by simpa using hbits.1) hbits.2
        case complete =>
          rename_i hbits
          simpa [evalShape_vec_eq_map_eval] using
            toBits_canonical_post hk (by simpa using hbits.1) hbits.2.1
        case causal.false => exact ‹_›
        case causal.true => exact ‹_›

@[spec] theorem toBits_spec (k : Nat) (x : Lin F)
    (post : Vector (Lin F) k → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (toBits (H := H) k x)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => 2 ^ k ≤ FieldModel.modulus F ∧ FieldModel.toNat (x.eval env) < 2 ^ k
          | .causal noPub => x.wfBelow noPub n) ∧
        ∀ (bits : Vector (Lin F) k) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                2 ^ k ≤ FieldModel.modulus F ∧
                (∀ i : Fin k, IsBool (bits[i].eval env)) ∧
                FieldModel.toNat (x.eval env) < 2 ^ k ∧
                bitsToNat (bits.map (Lin.eval env)) = FieldModel.toNat (x.eval env) ∧
                (∀ i : Fin k, bits[i].eval env =
                  if (FieldModel.toNat (x.eval env)).testBit i.val then 1 else 0)
            | .causal noPub => ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub m) →
          post bits mode m)
      post eposts := by
  by_cases hk : 2 ^ k ≤ FieldModel.modulus F
  · have ht := (toBits_relocVerified_canonical (F := F) (H := H) k hk).spec x post eposts
    refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
    intro mode n ⟨hpre, hcont⟩
    cases mode with
    | sound _ =>
        exact ⟨trivial, fun b m hnm hp =>
          hcont b m hnm ⟨hk, by simpa [toBitsCanonicalSpec, map_evalShape_eq] using hp⟩⟩
    | complete _ _ =>
        exact ⟨⟨trivial, hpre.2⟩, fun b m hnm hp =>
          hcont b m hnm ⟨hk, by simpa [toBitsCanonicalSpec, map_evalShape_eq] using hp⟩⟩
    | causal _ => exact ⟨hpre, hcont⟩
  · unfold toBits
    sym =>
      vcgen
      · tactic =>
          split_cmode
          case complete => rename_i hpre; exact decide_eq_true hpre.1.1
      · tactic =>
          split_cmode
          case complete => rename_i hpre _; exact hpre.1.2
          case causal.false => rename_i hle hpre _; exact hpre.1.mono hle
          case causal.true => rename_i hle hpre _; exact hpre.1.mono hle
      · tactic =>
          split_cmode
          case sound => rename_i hguard _; exfalso; exact hk (by simpa [decide_eq_true_iff] using hguard)
          case complete => rename_i hpre _ _; exfalso; exact hk hpre.1.1
          case causal.false => rename_i hpre _ hbits; exact hpre.2 _ _ (by omega) hbits
          case causal.true => rename_i hpre _ hbits; exact hpre.2 _ _ (by omega) hbits

theorem toBits_verified_canonical (k : Nat) (hk : 2 ^ k ≤ FieldModel.modulus F) :
    (toBitsCanonicalSpec (F := F) (H := H) k).Verified (Out := Vec k)
      (toBits (F := F) (H := H) k) :=
  (toBits_relocVerified_canonical k hk).verified
theorem toBits_implements_canonical (k : Nat) (hk : 2 ^ k ≤ FieldModel.modulus F) :
    Implements (Out := Vec k) (toBits (F := F) (H := H) k) (toBitsCanonicalSpec k) :=
  (toBits_relocVerified_canonical k hk).implements
theorem toBits_sound_canonical (k : Nat) (hk : 2 ^ k ≤ FieldModel.modulus F) :
    Sound (Out := Vec k) (toBits (F := F) (H := H) k) (toBitsCanonicalSpec k) :=
  (toBits_relocVerified_canonical k hk).sound

/-! ## `lessThanConst` and `assertLessThanConst` -/

private theorem lt_mod_pow2_succ (x bound m : Nat) (hx : x < 2 ^ m) (b : Nat)
    (hb : b = 0 ∨ b = 1) :
    x + b * 2 ^ m < bound % 2 ^ (m + 1) ↔
      if bound.testBit m then b = 0 ∨ x < bound % 2 ^ m else b = 0 ∧ x < bound % 2 ^ m := by
  rw [mod_pow2_succ bound m]
  have hbm : bound % 2 ^ m < 2 ^ m := Nat.mod_lt bound (Nat.two_pow_pos m)
  cases bound.testBit m <;> rcases hb with rfl | rfl <;> simp <;> omega

private theorem step_false_none {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) (env : Env F)
    (m : Nat) (htb : bound.testBit m = false)
    (hprev : ¬ (bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m)) :
    ¬ (bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1)) := by
  have hx_lt := bitsPrefixNat_lt (bits.map (Lin.eval env)) m
  set b_nat := if (bits.map (Lin.eval env)).getD m 0 = 1 then 1 else 0
  have hb_nat : b_nat = 0 ∨ b_nat = 1 := by
    by_cases h : (bits.map (Lin.eval env)).getD m 0 = 1 <;> simp [b_nat, h]
  have hrec := lt_mod_pow2_succ (bitsPrefixNat (bits.map (Lin.eval env)) m) bound m hx_lt b_nat hb_nat
  simp only [htb, Bool.false_eq_true, ↓reduceIte] at hrec
  intro hlt
  exact hprev (hrec.mp (by simpa [bitsPrefixNat, b_nat] using hlt)).2

private theorem step_true_none {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) (env : Env F)
    (m : Nat) (hm : m + 1 ≤ k) (htb : bound.testBit m = true)
    (hbm : IsBool ((bits.getD m 0).eval env))
    (hprev : ¬ (bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m)) :
    (1 - bits.getD m 0).eval env =
      if bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) then 1 else 0 := by
  have hx_lt := bitsPrefixNat_lt (bits.map (Lin.eval env)) m
  have hbit_eq := vector_map_getD (Lin.eval env) bits m hm 0 0
  set b_nat := if (bits.map (Lin.eval env)).getD m 0 = 1 then 1 else 0
  have hb_nat : b_nat = 0 ∨ b_nat = 1 := by
    by_cases h : (bits.map (Lin.eval env)).getD m 0 = 1 <;> simp [b_nat, h]
  have hrec := lt_mod_pow2_succ (bitsPrefixNat (bits.map (Lin.eval env)) m) bound m hx_lt b_nat hb_nat
  simp only [htb, ↓reduceIte] at hrec
  have hlt_iff : bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) ↔ b_nat = 0 := by
    change bitsPrefixNat (bits.map (Lin.eval env)) m + b_nat * 2 ^ m < bound % 2 ^ (m + 1) ↔ b_nat = 0
    rw [hrec]; exact ⟨fun h => h.resolve_right hprev, Or.inl⟩
  rcases hbm with h | h <;> simp [hlt_iff, b_nat, hbit_eq, h]

private theorem step_false_some {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) (env : Env F)
    (m : Nat) (hm : m + 1 ≤ k) (htb : bound.testBit m = false)
    (hbm : IsBool ((bits.getD m 0).eval env)) {w r : Lin F}
    (hprev : w.eval env = if bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m then 1 else 0)
    (hr : r.eval env = if (1 - bits.getD m 0).eval env = 1 ∧ w.eval env = 1 then 1 else 0) :
    r.eval env =
      if bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) then 1 else 0 := by
  have hx_lt := bitsPrefixNat_lt (bits.map (Lin.eval env)) m
  have hbit_eq := vector_map_getD (Lin.eval env) bits m hm 0 0
  set b_nat := if (bits.map (Lin.eval env)).getD m 0 = 1 then 1 else 0
  have hb_nat : b_nat = 0 ∨ b_nat = 1 := by
    by_cases h : (bits.map (Lin.eval env)).getD m 0 = 1 <;> simp [b_nat, h]
  have hrec := lt_mod_pow2_succ (bitsPrefixNat (bits.map (Lin.eval env)) m) bound m hx_lt b_nat hb_nat
  simp only [htb, Bool.false_eq_true, ↓reduceIte] at hrec
  have hlt_eq : (bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1)) ↔
      (b_nat = 0 ∧ bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m) := by
    simpa [bitsPrefixNat, b_nat] using hrec
  rw [hr]
  rcases hbm with h | h <;>
    by_cases hlt : bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m <;>
    simp [b_nat, hbit_eq, hprev, hlt_eq, h, hlt]

private theorem step_true_some {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) (env : Env F)
    (m : Nat) (hm : m + 1 ≤ k) (htb : bound.testBit m = true)
    (hbm : IsBool ((bits.getD m 0).eval env)) {w r : Lin F}
    (hprev : w.eval env = if bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m then 1 else 0)
    (hr : r.eval env = if (1 - bits.getD m 0).eval env = 1 ∨ w.eval env = 1 then 1 else 0) :
    r.eval env =
      if bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) then 1 else 0 := by
  have hx_lt := bitsPrefixNat_lt (bits.map (Lin.eval env)) m
  have hbit_eq := vector_map_getD (Lin.eval env) bits m hm 0 0
  set b_nat := if (bits.map (Lin.eval env)).getD m 0 = 1 then 1 else 0
  have hb_nat : b_nat = 0 ∨ b_nat = 1 := by
    by_cases h : (bits.map (Lin.eval env)).getD m 0 = 1 <;> simp [b_nat, h]
  have hrec := lt_mod_pow2_succ (bitsPrefixNat (bits.map (Lin.eval env)) m) bound m hx_lt b_nat hb_nat
  simp only [htb, ↓reduceIte] at hrec
  have hlt_eq : (bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1)) ↔
      (b_nat = 0 ∨ bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m) := by
    simpa [bitsPrefixNat, b_nat] using hrec
  rw [hr]
  rcases hbm with h | h <;>
    by_cases hlt : bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m <;>
    simp [b_nat, hbit_eq, hprev, hlt_eq, h, hlt]

private theorem lessThanConstAux_triple {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) :
    ∀ m, m ≤ k →
      ∀ (post : Option (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (lessThanConstAux (H := H) bound bits m)
        (fun mode n =>
          (match mode with
            | .sound env | .complete _ env => ∀ i, i < m → IsBool ((bits.getD i 0).eval env)
            | .causal noPub => ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) ∧
          ∀ (res : Option (Lin F)) (s : Nat), n ≤ s →
            (match mode with
              | .sound env | .complete _ env =>
                  match res with
                  | none => ¬ (bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m)
                  | some w =>
                      w.eval env =
                        if bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m then 1 else 0
              | .causal noPub => ∀ w, res = some w → w.wfBelow noPub s) →
            post res mode s)
        post eposts
  | 0, _, post, eposts => by
      unfold lessThanConstAux
      sym =>
        vcgen
        · tactic =>
            split_cmode
            case sound => rename_i hpre; exact hpre.2 none _ (Nat.le_refl _) (by simp [bitsPrefixNat, Nat.mod_one])
            case complete => rename_i hpre; exact hpre.2 none _ (Nat.le_refl _) (by simp [bitsPrefixNat, Nat.mod_one])
            case causal.false => rename_i hpre; exact hpre.2 none _ (Nat.le_refl _) (fun _ h => by cases h)
            case causal.true => rename_i hpre; exact hpre.2 none _ (Nat.le_refl _) (fun _ h => by cases h)
  | m + 1, hm, post, eposts => by
      have hih := lessThanConstAux_triple bound bits m (Nat.le_of_succ_le hm)
      unfold lessThanConstAux
      cases htb : bound.testBit m
      · simp only [Bool.false_eq_true, ↓reduceIte]
        sym =>
          vcgen [hih]
          · tactic =>
              split_cmode
              case sound => rename_i hpre; exact fun i hi => hpre.1 i (Nat.lt_succ_of_lt hi)
              case complete => rename_i hpre; exact fun i hi => hpre.1 i (Nat.lt_succ_of_lt hi)
              case causal.false => rename_i hpre; exact hpre.1
              case causal.true => rename_i hpre; exact hpre.1
          · tactic =>
              split_cmode <;> subst_vars
              case sound => rename_i hpre hprev; exact hpre.2 none _ ‹_› (step_false_none bound bits _ m htb hprev)
              case complete => rename_i hpre hprev; exact hpre.2 none _ ‹_› (step_false_none bound bits _ m htb hprev)
              case causal.false => rename_i hpre _; exact hpre.2 none _ ‹_› (fun _ h => by cases h)
              case causal.true => rename_i hpre _; exact hpre.2 none _ ‹_› (fun _ h => by cases h)
          · tactic =>
              split_cmode <;> subst_vars
              case sound => rename_i hpre hprev; have hbm := hpre.1 m (Nat.lt_succ_self m); grind
              case complete => rename_i hpre hprev; have hbm := hpre.1 m (Nat.lt_succ_self m); grind
              case causal.false => rename_i hle _ hpre hprev; have hbm := (vec_getD_wfBelow hpre.1 m).mono hle; grind
              case causal.true => rename_i hle _ hpre hprev; have hbm := (vec_getD_wfBelow hpre.1 m).mono hle; grind
          · tactic =>
              split_cmode <;> subst_vars
              case sound => rename_i hpre hr hprev; exact hpre.2 _ _ (by omega) (step_false_some bound bits _ m hm htb (hpre.1 m (Nat.lt_succ_self m)) hprev hr)
              case complete => rename_i hpre hr hprev; exact hpre.2 _ _ (by omega) (step_false_some bound bits _ m hm htb (hpre.1 m (Nat.lt_succ_self m)) hprev hr)
              case causal.false => rename_i hpre hr _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; exact hr)
              case causal.true => rename_i hpre hr _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; exact hr)
      · simp only [↓reduceIte]
        sym =>
          vcgen [hih]
          · tactic =>
              split_cmode
              case sound => rename_i hpre; exact fun i hi => hpre.1 i (Nat.lt_succ_of_lt hi)
              case complete => rename_i hpre; exact fun i hi => hpre.1 i (Nat.lt_succ_of_lt hi)
              case causal.false => rename_i hpre; exact hpre.1
              case causal.true => rename_i hpre; exact hpre.1
          · tactic =>
              split_cmode <;> subst_vars
              case sound => rename_i hpre hprev; exact hpre.2 _ _ ‹_› (step_true_none bound bits _ m hm htb (hpre.1 m (Nat.lt_succ_self m)) hprev)
              case complete => rename_i hpre hprev; exact hpre.2 _ _ ‹_› (step_true_none bound bits _ m hm htb (hpre.1 m (Nat.lt_succ_self m)) hprev)
              case causal.false => rename_i hle hpre _; exact hpre.2 _ _ hle (fun _ h => by cases h; have hbm := (vec_getD_wfBelow hpre.1 m).mono hle; grind)
              case causal.true => rename_i hle hpre _; exact hpre.2 _ _ hle (fun _ h => by cases h; have hbm := (vec_getD_wfBelow hpre.1 m).mono hle; grind)
          · tactic =>
              split_cmode <;> subst_vars
              case sound => rename_i hpre hprev; have hbm := hpre.1 m (Nat.lt_succ_self m); grind
              case complete => rename_i hpre hprev; have hbm := hpre.1 m (Nat.lt_succ_self m); grind
              case causal.false => rename_i hle _ hpre hprev; have hbm := (vec_getD_wfBelow hpre.1 m).mono hle; grind
              case causal.true => rename_i hle _ hpre hprev; have hbm := (vec_getD_wfBelow hpre.1 m).mono hle; grind
          · tactic =>
              split_cmode <;> subst_vars
              case sound => rename_i hpre hr hprev; exact hpre.2 _ _ (by omega) (step_true_some bound bits _ m hm htb (hpre.1 m (Nat.lt_succ_self m)) hprev hr)
              case complete => rename_i hpre hr hprev; exact hpre.2 _ _ (by omega) (step_true_some bound bits _ m hm htb (hpre.1 m (Nat.lt_succ_self m)) hprev hr)
              case causal.false => rename_i hpre hr _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; exact hr)
              case causal.true => rename_i hpre hr _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; exact hr)

/-- Spec of `lessThanConst k bound`: on a boolean `k`-bit vector, returns `1` iff
`bitsToNat bits < bound` and `0` otherwise. -/
def lessThanConstSpec (k bound : Nat) : Spec F H (Vec k) Single where
  pre bits := ∀ i : Fin k, IsBool bits[i]
  post bits out := out = if bitsToNat bits < bound then 1 else 0

theorem lessThanConst_relocVerified (k bound : Nat) :
    (lessThanConstSpec (F := F) (H := H) k bound).RelocVerified
      (lessThanConst (F := F) (H := H) k bound) := by
  apply cwp_to_relocVerified
  intro bits
  unfold lessThanConst lessThanConstSpec
  by_cases hge : 2 ^ k ≤ bound
  · simp only [hge, ↓reduceIte]
    sym =>
      vcgen
      · tactic =>
          split_cmode
          case sound =>
            rename_i env _
            have hlt : bitsToNat (bits.map (Lin.eval env)) < bound :=
              Nat.lt_of_lt_of_le (bitsToNat_lt _) hge
            simp [hlt]
          case complete =>
            rename_i _ env _
            have hlt : bitsToNat (bits.map (Lin.eval env)) < bound :=
              Nat.lt_of_lt_of_le (bitsToNat_lt _) hge
            simp [hlt]
          case causal.false => grind
          case causal.true => grind
  · simp only [hge, ↓reduceIte]
    have hmod : bound % 2 ^ k = bound := Nat.mod_eq_of_lt (Nat.lt_of_not_ge hge)
    have haux := lessThanConstAux_triple (H := H) bound bits k (Nat.le_refl k)
    sym =>
      vcgen [haux]
      · tactic =>
          split_cmode
          case sound => rename_i hpre; intro i hi; rw [vector_getD_eq_getElem bits i hi 0]; simpa [evalShape_vec_eq_map_eval] using hpre ⟨i, hi⟩
          case complete => rename_i hpre; intro i hi; rw [vector_getD_eq_getElem bits i hi 0]; simpa [evalShape_vec_eq_map_eval] using hpre.1 ⟨i, hi⟩
          case causal.false => exact ‹_›
          case causal.true => exact ‹_›
      · tactic =>
          split_cmode <;> subst_vars
          case sound => rename_i hres; rw [hmod] at hres; simp [bitsToNat, hres]
          case complete => rename_i hres; rw [hmod] at hres; simp [bitsToNat, hres]
          case causal.false => grind
          case causal.true => grind
      · tactic =>
          split_cmode <;> subst_vars
          case sound => rename_i hres; rw [hmod] at hres; exact hres
          case complete => rename_i hres; rw [hmod] at hres; exact hres
          case causal.false => rename_i hres; exact hres _ rfl
          case causal.true => rename_i hres; exact hres _ rfl

@[spec] theorem lessThanConst_spec (k bound : Nat) (bits : Vector (Lin F) k)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lessThanConst (H := H) k bound bits)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env => ∀ i : Fin k, IsBool (bits[i].eval env)
          | .causal noPub => ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) ∧
        ∀ (r : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                r.eval env = if bitsToNat (bits.map (Lin.eval env)) < bound then 1 else 0
            | .causal noPub => r.wfBelow noPub m) →
          post r mode m)
      post eposts := by
  have ht := (lessThanConst_relocVerified (F := F) (H := H) k bound).spec bits post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ =>
      exact ⟨by simpa [lessThanConstSpec, evalShape_vec_eq_map_eval] using hpre,
        by simpa [lessThanConstSpec, evalShape_vec_eq_map_eval] using hcont⟩
  | complete _ _ =>
      exact ⟨⟨by simpa [lessThanConstSpec, evalShape_vec_eq_map_eval] using hpre, trivial⟩,
        by simpa [lessThanConstSpec, evalShape_vec_eq_map_eval] using hcont⟩
  | causal _ => exact ⟨hpre, hcont⟩

/-- Spec of `assertLessThanConst k bound`: on a boolean `k`-bit vector, unconditionally enforces
`bitsToNat bits < bound`; completeness assumes `bitsToNat bits < bound`. -/
def assertLessThanConstSpec (k bound : Nat) : AssertSpec F H (Vec k) where
  pre bits := ∀ i : Fin k, IsBool bits[i]
  prop bits := bitsToNat bits < bound

theorem assertLessThanConst_relocVerified (k bound : Nat) :
    (assertLessThanConstSpec (F := F) (H := H) k bound).RelocVerified
      (assertLessThanConst (F := F) (H := H) k bound) := by
  apply cwp_to_assert_relocVerified
  intro bits
  unfold assertLessThanConst assertLessThanConstSpec
  sym =>
    vcgen
    · tactic =>
        split_cmode
        case sound => rename_i hpre; intro i; simpa [evalShape_vec_eq_map_eval] using hpre i
        case complete => rename_i hpre; intro i; simpa [evalShape_vec_eq_map_eval] using hpre.1 i
        case causal.false => exact ‹_›
        case causal.true => exact ‹_›
    · tactic =>
        split_cmode
        case complete => rename_i hpre hr; rw [hr]; exact ite_eq_left hpre.2.1
        case causal.true => grind
    · tactic =>
        split_cmode
        case sound =>
          rename_i hr heq
          by_contra hnot
          simp only [hnot, ↓reduceIte] at hr
          exact zero_ne_one (hr.symm.trans heq)
        case complete => rename_i hpre _ _; exact hpre.2.1

@[spec] theorem assertLessThanConst_spec (k bound : Nat) (bits : Vector (Lin F) k)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertLessThanConst (H := H) k bound bits)
      (fun mode n =>
        (match mode with
          | .sound env => ∀ i : Fin k, IsBool (bits[i].eval env)
          | .complete _ env =>
              (∀ i : Fin k, IsBool (bits[i].eval env)) ∧
              bitsToNat (bits.map (Lin.eval env)) < bound
          | .causal noPub => ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => bitsToNat (bits.map (Lin.eval env)) < bound
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  have ht := (assertLessThanConst_relocVerified (F := F) (H := H) k bound).spec bits post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ =>
      exact ⟨by simpa [assertLessThanConstSpec, evalShape_vec_eq_map_eval] using hpre,
        fun m hnm hp => hcont m hnm (by simpa [assertLessThanConstSpec, evalShape_vec_eq_map_eval] using hp)⟩
  | complete _ _ =>
      exact ⟨⟨by simpa [assertLessThanConstSpec, evalShape_vec_eq_map_eval] using hpre.1,
          by simpa [assertLessThanConstSpec, evalShape_vec_eq_map_eval] using hpre.2, trivial⟩,
        fun m hnm hp => hcont m hnm (by simpa [assertLessThanConstSpec, evalShape_vec_eq_map_eval] using hp)⟩
  | causal _ => exact ⟨hpre, hcont⟩

/-! ## `toBitsStrict` and `toBitsCanonical` -/

/-- General spec of `toBitsStrict k bound` when `bound ≤ FieldModel.modulus F`: unconditionally
enforces canonical bit decomposition strictly below `bound`. -/
def toBitsStrictSpec (k bound : Nat) : Spec F H Single (Vec k) where
  advice _ x := FieldModel.toNat x < bound ∧ FieldModel.toNat x < 2 ^ k
  post x bits :=
    (∀ i : Fin k, IsBool bits[i]) ∧
    bitsToNat bits < bound ∧
    bitsToNat bits = FieldModel.toNat x ∧
    (∀ i : Fin k, bits[i] = if (FieldModel.toNat x).testBit i.val then 1 else 0)

private theorem toBitsStrict_post_of_lt {k bound : Nat} (hbound : bound ≤ FieldModel.modulus F)
    {x : F} {bits : Vector F k}
    (hbool : ∀ i : Fin k, IsBool bits[i])
    (hcast : ((bitsToNat bits : Nat) : F) = x)
    (hlt : bitsToNat bits < bound) :
    (∀ i : Fin k, IsBool bits[i]) ∧
    bitsToNat bits < bound ∧
    bitsToNat bits = FieldModel.toNat x ∧
    (∀ i : Fin k, bits[i] = if (FieldModel.toNat x).testBit i.val then 1 else 0) := by
  have hnat : bitsToNat bits = FieldModel.toNat x := by
    rw [← hcast, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlt hbound)]
  refine ⟨hbool, hlt, hnat, fun i => ?_⟩
  rw [← hnat]
  exact bits_eq_testBit_of_bitsToNat bits hbool i

theorem toBitsStrict_relocVerified (k bound : Nat) (hbound : bound ≤ FieldModel.modulus F) :
    (toBitsStrictSpec (F := F) (H := H) k bound).RelocVerified (Out := Vec k)
      (toBitsStrict (F := F) (H := H) k bound) := by
  apply cwp_to_relocVerified
  intro x
  unfold toBitsStrict toBitsStrictSpec
  sym =>
    vcgen
    · tactic =>
        split_cmode
        case complete => exact decide_eq_true hbound
    · tactic =>
        split_cmode
        case complete => rename_i hpre _; exact hpre.2.2
        case causal.false => rename_i hle hpre _; exact hpre.mono hle
        case causal.true => rename_i hle hpre _; exact hpre.mono hle
    · tactic =>
        split_cmode
        case sound => rename_i hbits; exact hbits.1
        case complete => rename_i hpre _ hbits; exact ⟨hbits.1, hbits.2.2 ▸ hpre.2.1⟩
        case causal.false => exact ‹_›
        case causal.true => exact ‹_›
    · tactic =>
        split_cmode
        case sound =>
          rename_i hbits hlt
          simpa [evalShape_vec_eq_map_eval] using
            toBitsStrict_post_of_lt hbound (by simpa using hbits.1) hbits.2 hlt
        case complete =>
          rename_i hbits hlt
          simpa [evalShape_vec_eq_map_eval] using
            toBitsStrict_post_of_lt hbound (by simpa using hbits.1) hbits.2.1 hlt
        case causal.false => rename_i hle _ _ hbits _; intro i hi; exact (hbits i hi).mono hle
        case causal.true => rename_i hle _ _ hbits _; intro i hi; exact (hbits i hi).mono hle

/-- Full-width modulus spec for `toBitsStrict k (FieldModel.modulus F)` and `toBitsCanonical k`
when `FieldModel.modulus F ≤ 2 ^ k`: total completeness (`advice := True`) for EVERY field element
`x`, and unconditional soundness guaranteeing unique canonical bits strictly below `modulus`. -/
def toBitsStrictModulusSpec (k : Nat) : Spec F H Single (Vec k) where
  post x bits :=
    (∀ i : Fin k, IsBool bits[i]) ∧
    bitsToNat bits < FieldModel.modulus F ∧
    bitsToNat bits = FieldModel.toNat x ∧
    (∀ i : Fin k, bits[i] = if (FieldModel.toNat x).testBit i.val then 1 else 0)

theorem toBitsStrict_relocVerified_modulus (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    (toBitsStrictModulusSpec (F := F) (H := H) k).RelocVerified (Out := Vec k)
      (toBitsStrict (F := F) (H := H) k (FieldModel.modulus F)) := by
  have hv := toBitsStrict_relocVerified (F := F) (H := H) k (FieldModel.modulus F) (Nat.le_refl _)
  refine ⟨⟨⟨hv.sound, fun n h env x _ _ hh => ?_⟩, hv.causal⟩,
    hv.noPub_ops, hv.auxOnlyCausal, hv.out_wfBelow⟩
  have hlt_p := FieldModel.toNat_lt (x.eval env)
  exact hv.complete n h env x trivial ⟨hlt_p, Nat.lt_of_lt_of_le hlt_p hk⟩ hh

theorem toBitsStrict_verified_modulus (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    (toBitsStrictModulusSpec (F := F) (H := H) k).Verified (Out := Vec k)
      (toBitsStrict (F := F) (H := H) k (FieldModel.modulus F)) :=
  (toBitsStrict_relocVerified_modulus k hk).verified
theorem toBitsStrict_implements_modulus (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    Implements (Out := Vec k) (toBitsStrict (F := F) (H := H) k (FieldModel.modulus F))
      (toBitsStrictModulusSpec k) :=
  (toBitsStrict_relocVerified_modulus k hk).implements

theorem toBitsCanonical_relocVerified (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    (toBitsStrictModulusSpec (F := F) (H := H) k).RelocVerified (Out := Vec k)
      (toBitsCanonical (F := F) (H := H) k) := by
  have hs := (toBitsStrict_relocVerified_modulus (F := F) (H := H) k hk).spec
  rw [← FieldModel.primeField_modulus (F := F)] at hs
  apply cwp_to_relocVerified
  intro x
  unfold toBitsCanonical toBitsStrictModulusSpec
  sym =>
    vcgen [hs]
    · tactic => clear hs; split_cmode; case complete => exact decide_eq_true hk
    · tactic =>
        clear hs; split_cmode
        case sound => trivial
        case complete => exact ⟨trivial, trivial⟩
        case causal.false | causal.true => rename_i hle hpre _; exact hpre.mono hle
    · tactic =>
        clear hs; split_cmode
        case sound | complete => rename_i hbits; simpa [toBitsStrictModulusSpec] using hbits
        case causal.false | causal.true => exact ‹_›

theorem toBitsCanonical_implements (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    Implements (Out := Vec k) (toBitsCanonical (F := F) (H := H) k) (toBitsStrictModulusSpec k) :=
  (toBitsCanonical_relocVerified k hk).implements
theorem toBitsCanonical_sound (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    Sound (Out := Vec k) (toBitsCanonical (F := F) (H := H) k) (toBitsStrictModulusSpec k) :=
  (toBitsCanonical_relocVerified k hk).sound
/-! ## `lessThanUnchecked` and `lessThanChecked` -/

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
  have hD_lt : D < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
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

private theorem lessThanUnchecked_bitk_eq (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F)
    {x y b : F} (hx : FieldModel.toNat x < 2 ^ k) (hy : FieldModel.toNat y < 2 ^ k)
    (hb : b = if (FieldModel.toNat (x + pow2 k - y)).testBit k then 1 else 0) :
    1 - b = if FieldModel.toNat x < FieldModel.toNat y then 1 else 0 := by
  have ⟨hD_toNat, hD_lt⟩ := lessThanUnchecked_diff_toNat k hk hx hy
  rw [hb, hD_toNat, Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  set D := FieldModel.toNat x + 2 ^ k - FieldModel.toNat y
  by_cases hlt : FieldModel.toNat x < FieldModel.toNat y
  · have hD_small : D < 2 ^ k := by omega
    simp [hlt, Nat.div_eq_of_lt hD_small]
  · have hD_ge : 2 ^ k ≤ D := by omega
    have hD_ub : D < 2 * 2 ^ k := by rw [Nat.pow_succ] at hD_lt; omega
    have hdiv1 : D / 2 ^ k = 1 := by
      have h1 : 1 ≤ D / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have h2 : D / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      omega
    simp [hlt, hdiv1]

theorem lessThanUnchecked_relocVerified (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F) :
    (lessThanUncheckedSpec (F := F) (H := H) k).RelocVerified
      (fun (xy : Both Single Single (Lin F)) => lessThanUnchecked (H := H) k xy.1 xy.2) := by
  apply cwp_to_relocVerified
  intro xy
  unfold lessThanUnchecked lessThanUncheckedSpec
  sym =>
    vcgen
    · tactic =>
        split_cmode
        case complete => exact decide_eq_true hk
    · tactic =>
        split_cmode
        case complete =>
          rename_i hpre _
          have ⟨hD_toNat, hD_lt⟩ := lessThanUnchecked_diff_toNat k hk hpre.1.1 hpre.1.2
          exact ⟨hk, by simpa [Lin.eval_add, Lin.eval_sub, Lin.eval_const, hD_toNat] using hD_lt⟩
        case causal.false => grind
        case causal.true => grind
    · tactic =>
        split_cmode
        case sound =>
          rename_i env hpre _ hbits
          have hbk := hbits.2.2.2.2 ⟨k, Nat.lt_succ_self k⟩
          simp only [Lin.eval_add, Lin.eval_sub, Lin.eval_const] at hbk
          simpa [Lin.eval_sub, Lin.eval_one] using lessThanUnchecked_bitk_eq k hk hpre.1 hpre.2 hbk
        case complete =>
          rename_i env hpre _ hbits
          have hbk := hbits.2.2.2.2 ⟨k, Nat.lt_succ_self k⟩
          simp only [Lin.eval_add, Lin.eval_sub, Lin.eval_const] at hbk
          simpa [Lin.eval_sub, Lin.eval_one] using lessThanUnchecked_bitk_eq k hk hpre.1.1 hpre.1.2 hbk
        case causal.false => grind
        case causal.true => grind

/-- Spec of `lessThanChecked k`: unconditionally enforces `toNat x < 2 ^ k` and
`toNat y < 2 ^ k`, returning `1` if `toNat x < toNat y` and `0` otherwise. -/
def lessThanCheckedSpec (k : Nat) : Spec F H (Both Single Single) Single where
  pre _ := True
  advice _ xy := FieldModel.toNat xy.1 < 2 ^ k ∧ FieldModel.toNat xy.2 < 2 ^ k
  post xy out :=
    FieldModel.toNat xy.1 < 2 ^ k ∧ FieldModel.toNat xy.2 < 2 ^ k ∧
    out = if FieldModel.toNat xy.1 < FieldModel.toNat xy.2 then 1 else 0

theorem lessThanChecked_relocVerified (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F) :
    (lessThanCheckedSpec (F := F) (H := H) k).RelocVerified
      (fun (xy : Both Single Single (Lin F)) => lessThanChecked (H := H) k xy.1 xy.2) := by
  have hk_le : 2 ^ k ≤ FieldModel.modulus F :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)) hk
  have hlt (a b : Lin F) (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple (lessThanUnchecked (H := H) k a b) _ post eposts :=
    (lessThanUnchecked_relocVerified (F := F) (H := H) k hk).spec (a, b) post eposts
  apply cwp_to_relocVerified
  intro xy
  unfold lessThanUncheckedSpec at hlt
  unfold lessThanChecked lessThanCheckedSpec
  sym =>
    vcgen [hlt]
    all_goals tactic =>
      clear hlt
      split_cmode
      all_goals try exact decide_eq_true hk
      all_goals grind

/-! ## `lessThanConstFast`, `assertLessThanConstFast`, `toBitsStrictFast`, `toBitsCanonicalFast` -/

section LessThanConstFast

variable {F H : Type} [FieldModel F]

private theorem natCast_eq_zero_iff_of_lt {a : Nat} (ha : a < FieldModel.modulus F) :
    ((a : Nat) : F) = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := congrArg FieldModel.toNat h
    rw [FieldModel.toNat_natCast_of_lt ha, FieldModel.toNat_zero] at h1
    exact h1
  · rintro rfl; simp

private theorem constBitRunLen_le (bound : Nat) (bit : Bool) :
    ∀ m, constBitRunLen bound bit m ≤ m
  | 0 => by simp [constBitRunLen]
  | m + 1 => by
    simp only [constBitRunLen]
    split
    · have := constBitRunLen_le bound bit m; omega
    · omega

private theorem constBitRunLen_testBit (bound : Nat) (bit : Bool) :
    ∀ m i, m - constBitRunLen bound bit m ≤ i → i < m → bound.testBit i = bit
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, i, hlo, hhi => by
    simp only [constBitRunLen] at hlo
    split at hlo
    · rename_i hEq
      have htb : bound.testBit m = bit := beq_iff_eq.mp hEq
      by_cases him : i = m
      · exact him ▸ htb
      · have hilt : i < m := by omega
        have hlo' : m - constBitRunLen bound bit m ≤ i := by
          have := constBitRunLen_le bound bit m; omega
        exact constBitRunLen_testBit bound bit m i hlo' hilt
    · omega

/-- Natural number count of 1-bits in `[start, start + len)`. -/
private def countBitsRange {k : Nat} (bits : Vector F k) (start : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => countBitsRange bits start j + (if bits.getD (start + j) 0 = 1 then 1 else 0)

private theorem countBitsRange_le {k : Nat} (bits : Vector F k) (start : Nat) :
    ∀ len, countBitsRange bits start len ≤ len
  | 0 => by simp [countBitsRange]
  | j + 1 => by
    have ih := countBitsRange_le bits start j
    simp only [countBitsRange]
    split <;> omega

private theorem countBitsRange_eq_zero_iff {k : Nat} (bits : Vector F k) (start : Nat) :
    ∀ len, countBitsRange bits start len = 0 ↔
      ∀ j, j < len → bits.getD (start + j) 0 ≠ 1
  | 0 => by simp [countBitsRange]
  | j + 1 => by
    simp only [countBitsRange]
    constructor
    · intro h i hi
      have h1 : countBitsRange bits start j = 0 := by omega
      have h2 : (if bits.getD (start + j) 0 = 1 then 1 else 0) = 0 := by omega
      by_cases hij : i = j
      · subst hij; intro heq; simp [heq] at h2
      · exact (countBitsRange_eq_zero_iff bits start j).mp h1 i (by omega)
    · intro h
      have h1 : countBitsRange bits start j = 0 :=
        (countBitsRange_eq_zero_iff bits start j).mpr fun i hi => h i (Nat.lt_succ_of_lt hi)
      have h2 : bits.getD (start + j) 0 ≠ 1 := h j (Nat.lt_succ_self j)
      simp [h1, h2]

private theorem countBitsRange_eq_len_iff {k : Nat} (bits : Vector F k) (start : Nat) :
    ∀ len, countBitsRange bits start len = len ↔
      ∀ j, j < len → bits.getD (start + j) 0 = 1
  | 0 => by simp [countBitsRange]
  | j + 1 => by
    simp only [countBitsRange]
    have hle := countBitsRange_le bits start j
    constructor
    · intro h i hi
      have h1 : countBitsRange bits start j = j := by
        by_cases hb : bits.getD (start + j) 0 = 1 <;> simp [hb] at h <;> omega
      have h2 : (if bits.getD (start + j) 0 = 1 then 1 else 0) = 1 := by
        by_cases hb : bits.getD (start + j) 0 = 1
        · simp [hb]
        · simp [hb] at h; omega
      by_cases hij : i = j
      · subst hij; by_contra hne; simp [hne] at h2
      · exact (countBitsRange_eq_len_iff bits start j).mp h1 i (by omega)
    · intro h
      have h1 : countBitsRange bits start j = j :=
        (countBitsRange_eq_len_iff bits start j).mpr fun i hi => h i (Nat.lt_succ_of_lt hi)
      have h2 : bits.getD (start + j) 0 = 1 := h j (Nat.lt_succ_self j)
      simp [h1, h2]

private theorem eval_sumBitsRange {k : Nat} (bits : Vector (Lin F) k) (env : Env F) (start : Nat) :
    ∀ len, start + len ≤ k →
      (∀ i, i < start + len → IsBool ((bits.getD i 0).eval env)) →
      (sumBitsRange bits start len).eval env =
        ((countBitsRange (bits.map (Lin.eval env)) start len : Nat) : F)
  | 0, _, _ => by simp [sumBitsRange, countBitsRange]
  | j + 1, hle, hbool => by
    have ih := eval_sumBitsRange bits env start j (by omega) (fun i hi => hbool i (by omega))
    have hbj : IsBool ((bits.getD (start + j) 0).eval env) := hbool (start + j) (by omega)
    have hget : (bits.map (Lin.eval env)).getD (start + j) 0 =
        (bits.getD (start + j) 0).eval env :=
      vector_map_getD (Lin.eval env) bits (start + j) (by omega) 0 0
    simp only [sumBitsRange, countBitsRange, Lin.eval_add, Nat.cast_add, ih, hget]
    rcases hbj with h | h <;> simp [h]

private theorem lt_mod_pow2_run_false {k : Nat} (bits : Vector F k) (bound start : Nat) :
    ∀ len,
      (∀ j, j < len → bound.testBit (start + j) = false) →
      (bitsPrefixNat bits (start + len) < bound % 2 ^ (start + len) ↔
        (∀ j, j < len → bits.getD (start + j) 0 ≠ 1) ∧
          bitsPrefixNat bits start < bound % 2 ^ start)
  | 0, _ => by simp
  | j + 1, hzero => by
    have ih := lt_mod_pow2_run_false bits bound start j (fun i hi => hzero i (Nat.lt_succ_of_lt hi))
    have htb : bound.testBit (start + j) = false := hzero j (Nat.lt_succ_self j)
    have hx_lt : bitsPrefixNat bits (start + j) < 2 ^ (start + j) := bitsPrefixNat_lt _ _
    set b_nat := if bits.getD (start + j) 0 = 1 then 1 else 0
    have hb_nat : b_nat = 0 ∨ b_nat = 1 := by
      by_cases h : bits.getD (start + j) 0 = 1 <;> simp [b_nat, h]
    have hrec := lt_mod_pow2_succ (bitsPrefixNat bits (start + j)) bound (start + j) hx_lt b_nat hb_nat
    simp only [htb, Bool.false_eq_true, ↓reduceIte] at hrec
    have hstep : bitsPrefixNat bits (start + (j + 1)) < bound % 2 ^ (start + (j + 1)) ↔
        b_nat = 0 ∧ bitsPrefixNat bits (start + j) < bound % 2 ^ (start + j) := by
      simpa [Nat.add_assoc, bitsPrefixNat, b_nat] using hrec
    rw [hstep, ih]
    constructor
    · rintro ⟨hb0, hall, hlt⟩
      refine ⟨fun i hi => ?_, hlt⟩
      by_cases hij : i = j
      · subst hij; intro heq; simp [b_nat, heq] at hb0
      · exact hall i (by omega)
    · rintro ⟨hall, hlt⟩
      refine ⟨?_, fun i hi => hall i (Nat.lt_succ_of_lt hi), hlt⟩
      have hne : bits.getD (start + j) 0 ≠ 1 := hall j (Nat.lt_succ_self j)
      simp [b_nat, hne]

private theorem lt_mod_pow2_run_true {k : Nat} (bits : Vector F k) (bound start : Nat) :
    ∀ len,
      (∀ j, j < len → bound.testBit (start + j) = true) →
      (bitsPrefixNat bits (start + len) < bound % 2 ^ (start + len) ↔
        (∃ j, j < len ∧ bits.getD (start + j) 0 ≠ 1) ∨
          bitsPrefixNat bits start < bound % 2 ^ start)
  | 0, _ => by simp
  | j + 1, hone => by
    have ih := lt_mod_pow2_run_true bits bound start j (fun i hi => hone i (Nat.lt_succ_of_lt hi))
    have htb : bound.testBit (start + j) = true := hone j (Nat.lt_succ_self j)
    have hx_lt : bitsPrefixNat bits (start + j) < 2 ^ (start + j) := bitsPrefixNat_lt _ _
    set b_nat := if bits.getD (start + j) 0 = 1 then 1 else 0
    have hb_nat : b_nat = 0 ∨ b_nat = 1 := by
      by_cases h : bits.getD (start + j) 0 = 1 <;> simp [b_nat, h]
    have hrec := lt_mod_pow2_succ (bitsPrefixNat bits (start + j)) bound (start + j) hx_lt b_nat hb_nat
    simp only [htb, ↓reduceIte] at hrec
    have hstep : bitsPrefixNat bits (start + (j + 1)) < bound % 2 ^ (start + (j + 1)) ↔
        b_nat = 0 ∨ bitsPrefixNat bits (start + j) < bound % 2 ^ (start + j) := by
      simpa [Nat.add_assoc, bitsPrefixNat, b_nat] using hrec
    rw [hstep, ih]
    constructor
    · rintro (hb0 | ⟨⟨i, hi, hne⟩ | hlt⟩)
      · left; exact ⟨j, Nat.lt_succ_self j, fun heq => by simp [b_nat, heq] at hb0⟩
      · left; exact ⟨i, Nat.lt_succ_of_lt hi, hne⟩
      · right; exact hlt
    · rintro (⟨i, hi, hne⟩ | hlt)
      · by_cases hij : i = j
        · subst hij; left; simp [b_nat, hne]
        · right; left; exact ⟨i, by omega, hne⟩
      · right; right; exact hlt

private theorem run_true_none_eval {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) (env : Env F)
    (m r : Nat) (hm : m + 1 ≤ k) (hr_le : r ≤ m + 1) (hrun_mod : r + 1 < FieldModel.modulus F)
    (hr_eq : r = constBitRunLen bound true (m + 1))
    (hbool : ∀ i, i < m + 1 → IsBool ((bits.getD i 0).eval env))
    (hprev : ¬ (bitsPrefixNat (bits.map (Lin.eval env)) (m + 1 - r) < bound % 2 ^ (m + 1 - r)))
    {z : F}
    (hz : z = if (Lin.compact (Lin.const (r : F) - Lin.compact (sumBitsRange bits (m + 1 - r) r))).eval env = 0
      then 1 else 0) :
    1 - z = if bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) then 1 else 0 := by
  set start := m + 1 - r
  have hstart_add : start + r = m + 1 := by omega
  have hsum := eval_sumBitsRange bits env start r (by omega) (fun i hi => hbool i (by omega))
  set cnt := countBitsRange (bits.map (Lin.eval env)) start r
  have hcnt_le : cnt ≤ r := countBitsRange_le _ _ _
  have hrun_bits : ∀ j, j < r → bound.testBit (start + j) = true := fun j hj =>
    constBitRunLen_testBit bound true (m + 1) (start + j) (by omega) (by omega)
  have hlt_iff := lt_mod_pow2_run_true (bits.map (Lin.eval env)) bound start r hrun_bits
  rw [hstart_add] at hlt_iff
  have hinv_eval : ((r : F) - (cnt : F)) = ((r - cnt : Nat) : F) := by rw [Nat.cast_sub hcnt_le]
  have hex_iff : r - cnt = 0 ↔ ¬ ∃ j, j < r ∧ (bits.map (Lin.eval env)).getD (start + j) 0 ≠ 1 := by
    have h1 : r - cnt = 0 ↔ cnt = r := by omega
    rw [h1, countBitsRange_eq_len_iff]; push Not; rfl
  simp only [Lin.eval_compact, Lin.eval_sub, Lin.eval_const, hsum, hinv_eval] at hz
  rw [hz]
  have hzero_iff : (((r - cnt : Nat) : F) = 0) ↔
      ¬ (bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1)) := by
    rw [natCast_eq_zero_iff_of_lt (by omega), hex_iff, hlt_iff]
    simp only [hprev, or_false]
  by_cases h : bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) <;>
    simp [h, hzero_iff]

private theorem run_true_some_eval {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) (env : Env F)
    (m r : Nat) (hm : m + 1 ≤ k) (hr_le : r ≤ m + 1) (hrun_mod : r + 1 < FieldModel.modulus F)
    (hr_eq : r = constBitRunLen bound true (m + 1))
    (hbool : ∀ i, i < m + 1 → IsBool ((bits.getD i 0).eval env))
    {w : Lin F}
    (hprev : w.eval env = if bitsPrefixNat (bits.map (Lin.eval env)) (m + 1 - r) < bound % 2 ^ (m + 1 - r) then 1 else 0)
    {z : F}
    (hz : z = if (Lin.compact (Lin.compact (Lin.const (r : F) - Lin.compact (sumBitsRange bits (m + 1 - r) r)) + w)).eval env = 0
      then 1 else 0) :
    1 - z = if bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) then 1 else 0 := by
  set start := m + 1 - r
  have hstart_add : start + r = m + 1 := by omega
  have hsum := eval_sumBitsRange bits env start r (by omega) (fun i hi => hbool i (by omega))
  set cnt := countBitsRange (bits.map (Lin.eval env)) start r
  have hcnt_le : cnt ≤ r := countBitsRange_le _ _ _
  have hrun_bits : ∀ j, j < r → bound.testBit (start + j) = true := fun j hj =>
    constBitRunLen_testBit bound true (m + 1) (start + j) (by omega) (by omega)
  have hlt_iff := lt_mod_pow2_run_true (bits.map (Lin.eval env)) bound start r hrun_bits
  rw [hstart_add] at hlt_iff
  have hinv_eval : ((r : F) - (cnt : F)) = ((r - cnt : Nat) : F) := by rw [Nat.cast_sub hcnt_le]
  have hex_iff : r - cnt = 0 ↔ ¬ ∃ j, j < r ∧ (bits.map (Lin.eval env)).getD (start + j) 0 ≠ 1 := by
    have h1 : r - cnt = 0 ↔ cnt = r := by omega
    rw [h1, countBitsRange_eq_len_iff]; push Not; rfl
  have hw_bool : IsBool (w.eval env) := hprev ▸ IsBool.ite _
  simp only [Lin.eval_compact, Lin.eval_add, Lin.eval_sub, Lin.eval_const, hsum, hinv_eval] at hz
  rw [hz]
  set wn := if w.eval env = 1 then 1 else 0
  have hwn_eval : w.eval env = (wn : F) := by rcases hw_bool with hw | hw <;> simp [wn, hw]
  have htot_eq : ((r - cnt : Nat) : F) + w.eval env = (((r - cnt) + wn : Nat) : F) := by
    rw [hwn_eval, Nat.cast_add]
  have htot_lt : (r - cnt) + wn < FieldModel.modulus F := by
    have : wn ≤ 1 := by simp [wn]; split <;> omega
    omega
  have hw0 : w.eval env = 0 ↔ ¬ (bitsPrefixNat (bits.map (Lin.eval env)) start < bound % 2 ^ start) := by
    rw [hprev]; split <;> simp_all [one_ne_zero]
  have hzero_iff : (((r - cnt : Nat) : F) + w.eval env = 0) ↔
      ¬ (bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1)) := by
    rw [htot_eq, natCast_eq_zero_iff_of_lt htot_lt]
    have hwn0 : wn = 0 ↔ w.eval env = 0 := by rcases hw_bool with hw | hw <;> simp [wn, hw]
    rw [Nat.add_eq_zero_iff, hex_iff, hwn0, hw0, hlt_iff]
    simp only [not_or]
  by_cases h : bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) <;>
    simp [h, hzero_iff]

private theorem run_false_none_eval {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) (env : Env F)
    (m r : Nat) (hr_le : r ≤ m + 1) (hr_eq : r = constBitRunLen bound false (m + 1))
    (hprev : ¬ (bitsPrefixNat (bits.map (Lin.eval env)) (m + 1 - r) < bound % 2 ^ (m + 1 - r))) :
    ¬ (bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1)) := by
  have hrun_bits : ∀ j, j < r → bound.testBit (m + 1 - r + j) = false := fun j hj =>
    constBitRunLen_testBit bound false (m + 1) (m + 1 - r + j) (by omega) (by omega)
  have hlt_iff := lt_mod_pow2_run_false (bits.map (Lin.eval env)) bound (m + 1 - r) r hrun_bits
  have hadd : m + 1 - r + r = m + 1 := by omega
  rw [hadd] at hlt_iff
  intro hlt; exact hprev (hlt_iff.mp hlt).2

private theorem run_false_some_eval {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) (env : Env F)
    (m r : Nat) (hm : m + 1 ≤ k) (hr_le : r ≤ m + 1) (hrun_mod : r + 1 < FieldModel.modulus F)
    (hr_eq : r = constBitRunLen bound false (m + 1))
    (hbool : ∀ i, i < m + 1 → IsBool ((bits.getD i 0).eval env))
    {w : Lin F}
    (hprev : w.eval env = if bitsPrefixNat (bits.map (Lin.eval env)) (m + 1 - r) < bound % 2 ^ (m + 1 - r) then 1 else 0)
    {z : F}
    (hz : z = if (Lin.compact (Lin.compact (sumBitsRange bits (m + 1 - r) r) + (1 - w))).eval env = 0
      then 1 else 0) :
    z = if bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) then 1 else 0 := by
  set start := m + 1 - r
  have hstart_add : start + r = m + 1 := by omega
  have hsum := eval_sumBitsRange bits env start r (by omega) (fun i hi => hbool i (by omega))
  set cnt := countBitsRange (bits.map (Lin.eval env)) start r
  have hcnt_le : cnt ≤ r := countBitsRange_le _ _ _
  have hrun_bits : ∀ j, j < r → bound.testBit (start + j) = false := fun j hj =>
    constBitRunLen_testBit bound false (m + 1) (start + j) (by omega) (by omega)
  have hlt_iff := lt_mod_pow2_run_false (bits.map (Lin.eval env)) bound start r hrun_bits
  rw [hstart_add] at hlt_iff
  have hw_bool : IsBool (w.eval env) := hprev ▸ IsBool.ite _
  simp only [Lin.eval_compact, Lin.eval_add, Lin.eval_sub, Lin.eval_one, hsum] at hz
  rw [hz]
  set wn := if w.eval env = 1 then 0 else 1
  have hwn_eval : (1 : F) - w.eval env = (wn : F) := by rcases hw_bool with hw | hw <;> simp [wn, hw]
  have htot_eq : (cnt : F) + (1 - w.eval env) = ((cnt + wn : Nat) : F) := by
    rw [hwn_eval, Nat.cast_add]
  have htot_lt : cnt + wn < FieldModel.modulus F := by
    have : wn ≤ 1 := by simp [wn]; split <;> omega
    omega
  have hzero_iff : ((cnt : F) + (1 - w.eval env) = 0) ↔ (cnt = 0 ∧ w.eval env = 1) := by
    rw [htot_eq, natCast_eq_zero_iff_of_lt htot_lt]
    rcases hw_bool with hw | hw <;> simp [wn, hw]
  have hcnt0 : cnt = 0 ↔ ∀ j, j < r → (bits.map (Lin.eval env)).getD (start + j) 0 ≠ 1 :=
    countBitsRange_eq_zero_iff _ _ _
  have hw1 : w.eval env = 1 ↔
      bitsPrefixNat (bits.map (Lin.eval env)) start < bound % 2 ^ start := by
    by_cases hlt : bitsPrefixNat (bits.map (Lin.eval env)) start < bound % 2 ^ start <;>
      simp [hprev, hlt, zero_ne_one]
  have hcond : ((cnt : F) + (1 - w.eval env) = 0) ↔
      bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) := by
    rw [hzero_iff, hcnt0, hw1, ← hlt_iff]
  by_cases h : bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) <;>
    simp [h, hcond]

private theorem lessThanConstFastAux_triple {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) :
    ∀ m, m ≤ k →
      ∀ (post : Option (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (lessThanConstFastAux (H := H) bound bits m)
        (fun mode n =>
          (match mode with
            | .sound env | .complete _ env => ∀ i, i < m → IsBool ((bits.getD i 0).eval env)
            | .causal noPub => ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) ∧
          ∀ (res : Option (Lin F)) (s : Nat), n ≤ s →
            (match mode with
              | .sound env | .complete _ env =>
                  match res with
                  | none => ¬ (bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m)
                  | some w =>
                      w.eval env =
                        if bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m then 1 else 0
              | .causal noPub => ∀ w, res = some w → w.wfBelow noPub s) →
            post res mode s)
        post eposts := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih_strong =>
    cases m with
    | zero =>
        intro _ post eposts
        unfold lessThanConstFastAux
        sym =>
          vcgen
          · tactic =>
              split_cmode
              case sound => rename_i hpre; exact hpre.2 none _ (Nat.le_refl _) (by simp [bitsPrefixNat, Nat.mod_one])
              case complete => rename_i hpre; exact hpre.2 none _ (Nat.le_refl _) (by simp [bitsPrefixNat, Nat.mod_one])
              case causal.false => rename_i hpre; exact hpre.2 none _ (Nat.le_refl _) (fun _ h => by cases h)
              case causal.true => rename_i hpre; exact hpre.2 none _ (Nat.le_refl _) (fun _ h => by cases h)
    | succ m =>
        intro hm post eposts
        set bit := bound.testBit m
        set r := constBitRunLen bound bit (m + 1)
        have hr_le : r ≤ m + 1 := constBitRunLen_le bound bit (m + 1)
        by_cases hrun : 3 ≤ r ∧ r + 1 < PrimeField.modulus F
        · have hlt_m : m + 1 - r < m + 1 := by omega
          have hih := ih_strong (m + 1 - r) hlt_m (by omega)
          rw [lessThanConstFastAux,
            dite_eq_left (show 3 ≤ constBitRunLen bound (bound.testBit m) (m + 1) ∧
              constBitRunLen bound (bound.testBit m) (m + 1) + 1 < PrimeField.modulus F from hrun)]
          by_cases htb : bound.testBit m = true
          · have hr_eq : constBitRunLen bound true (m + 1) = r := by simp [r, bit, htb]
            simp only [htb, hr_eq, ↓reduceIte]
            sym =>
              vcgen [hih]
              · tactic =>
                  split_cmode
                  case sound => rename_i hpre; exact fun i hi => hpre.1 i (by omega)
                  case complete => rename_i hpre; exact fun i hi => hpre.1 i (by omega)
                  case causal.false => rename_i hpre; exact hpre.1
                  case causal.true => rename_i hpre; exact hpre.1
              · tactic =>
                  split_cmode <;> subst_vars
                  case causal.false =>
                    rename_i hle hpre _
                    have hs := sumBitsRange_wfBelow bits (m + 1 - r) (fun i hi => (hpre.1 i hi).mono hle) r
                    grind
                  case causal.true =>
                    rename_i hle hpre _
                    have hs := sumBitsRange_wfBelow bits (m + 1 - r) (fun i hi => (hpre.1 i hi).mono hle) r
                    grind
              · tactic =>
                  split_cmode <;> subst_vars
                  case sound =>
                    rename_i hpre hprev hz
                    exact hpre.2 _ _ (by omega) (by
                      simpa [Lin.eval_sub, Lin.eval_one] using
                        run_true_none_eval bound bits _ m r hm hr_le hrun.2 hr_eq.symm hpre.1 hprev hz)
                  case complete =>
                    rename_i hpre hprev hz
                    exact hpre.2 _ _ (by omega) (by
                      simpa [Lin.eval_sub, Lin.eval_one] using
                        run_true_none_eval bound bits _ m r hm hr_le hrun.2 hr_eq.symm hpre.1 hprev hz)
                  case causal.false => rename_i hpre hz _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; grind)
                  case causal.true => rename_i hpre hz _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; grind)
              · tactic =>
                  split_cmode <;> subst_vars
                  case causal.false =>
                    rename_i hle _ hpre hprev
                    have hs := sumBitsRange_wfBelow bits (m + 1 - r) (fun i hi => (hpre.1 i hi).mono hle) r
                    have hw := hprev _ rfl; grind
                  case causal.true =>
                    rename_i hle _ hpre hprev
                    have hs := sumBitsRange_wfBelow bits (m + 1 - r) (fun i hi => (hpre.1 i hi).mono hle) r
                    have hw := hprev _ rfl; grind
              · tactic =>
                  split_cmode <;> subst_vars
                  case sound =>
                    rename_i hpre hprev hz
                    exact hpre.2 _ _ (by omega) (by
                      simpa [Lin.eval_sub, Lin.eval_one] using
                        run_true_some_eval bound bits _ m r hm hr_le hrun.2 hr_eq.symm hpre.1 hprev hz)
                  case complete =>
                    rename_i hpre hprev hz
                    exact hpre.2 _ _ (by omega) (by
                      simpa [Lin.eval_sub, Lin.eval_one] using
                        run_true_some_eval bound bits _ m r hm hr_le hrun.2 hr_eq.symm hpre.1 hprev hz)
                  case causal.false => rename_i hpre hz _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; grind)
                  case causal.true => rename_i hpre hz _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; grind)
          · have htb_f : bound.testBit m = false := Bool.eq_false_iff.mpr htb
            have hr_eq : constBitRunLen bound false (m + 1) = r := by simp [r, bit, htb_f]
            simp only [htb_f, hr_eq, Bool.false_eq_true, ↓reduceIte]
            sym =>
              vcgen [hih]
              · tactic =>
                  split_cmode
                  case sound => rename_i hpre; exact fun i hi => hpre.1 i (by omega)
                  case complete => rename_i hpre; exact fun i hi => hpre.1 i (by omega)
                  case causal.false => rename_i hpre; exact hpre.1
                  case causal.true => rename_i hpre; exact hpre.1
              · tactic =>
                  split_cmode <;> subst_vars
                  case sound => rename_i hpre hprev; exact hpre.2 none _ ‹_› (run_false_none_eval bound bits _ m r hr_le hr_eq.symm hprev)
                  case complete => rename_i hpre hprev; exact hpre.2 none _ ‹_› (run_false_none_eval bound bits _ m r hr_le hr_eq.symm hprev)
                  case causal.false => rename_i hpre _; exact hpre.2 none _ ‹_› (fun _ h => by cases h)
                  case causal.true => rename_i hpre _; exact hpre.2 none _ ‹_› (fun _ h => by cases h)
              · tactic =>
                  split_cmode <;> subst_vars
                  case causal.false =>
                    rename_i hle _ hpre hprev
                    have hs := sumBitsRange_wfBelow bits (m + 1 - r) (fun i hi => (hpre.1 i hi).mono hle) r
                    have hw := hprev _ rfl; grind
                  case causal.true =>
                    rename_i hle _ hpre hprev
                    have hs := sumBitsRange_wfBelow bits (m + 1 - r) (fun i hi => (hpre.1 i hi).mono hle) r
                    have hw := hprev _ rfl; grind
              · tactic =>
                  split_cmode <;> subst_vars
                  case sound => rename_i hpre hz hprev; exact hpre.2 _ _ (by omega) (run_false_some_eval bound bits _ m r hm hr_le hrun.2 hr_eq.symm hpre.1 hprev hz)
                  case complete => rename_i hpre hz hprev; exact hpre.2 _ _ (by omega) (run_false_some_eval bound bits _ m r hm hr_le hrun.2 hr_eq.symm hpre.1 hprev hz)
                  case causal.false => rename_i hpre hz _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; exact hz)
                  case causal.true => rename_i hpre hz _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; exact hz)
        · have hih := ih_strong m (Nat.lt_succ_self m) (Nat.le_of_succ_le hm)
          rw [lessThanConstFastAux,
            dite_eq_right (show ¬ (3 ≤ constBitRunLen bound (bound.testBit m) (m + 1) ∧
              constBitRunLen bound (bound.testBit m) (m + 1) + 1 < PrimeField.modulus F) from hrun)]
          cases htb : bound.testBit m
          · simp only [Bool.false_eq_true, ↓reduceIte]
            sym =>
              vcgen [hih]
              · tactic =>
                  split_cmode
                  case sound => rename_i hpre; exact fun i hi => hpre.1 i (Nat.lt_succ_of_lt hi)
                  case complete => rename_i hpre; exact fun i hi => hpre.1 i (Nat.lt_succ_of_lt hi)
                  case causal.false => rename_i hpre; exact hpre.1
                  case causal.true => rename_i hpre; exact hpre.1
              · tactic =>
                  split_cmode <;> subst_vars
                  case sound => rename_i hpre hprev; exact hpre.2 none _ ‹_› (step_false_none bound bits _ m htb hprev)
                  case complete => rename_i hpre hprev; exact hpre.2 none _ ‹_› (step_false_none bound bits _ m htb hprev)
                  case causal.false => rename_i hpre _; exact hpre.2 none _ ‹_› (fun _ h => by cases h)
                  case causal.true => rename_i hpre _; exact hpre.2 none _ ‹_› (fun _ h => by cases h)
              · tactic =>
                  split_cmode <;> subst_vars
                  case sound => rename_i hpre hprev; have hbm := hpre.1 m (Nat.lt_succ_self m); grind
                  case complete => rename_i hpre hprev; have hbm := hpre.1 m (Nat.lt_succ_self m); grind
                  case causal.false => rename_i hle _ hpre hprev; have hbm := (vec_getD_wfBelow hpre.1 m).mono hle; grind
                  case causal.true => rename_i hle _ hpre hprev; have hbm := (vec_getD_wfBelow hpre.1 m).mono hle; grind
              · tactic =>
                  split_cmode <;> subst_vars
                  case sound => rename_i hpre hr hprev; exact hpre.2 _ _ (by omega) (step_false_some bound bits _ m hm htb (hpre.1 m (Nat.lt_succ_self m)) hprev hr)
                  case complete => rename_i hpre hr hprev; exact hpre.2 _ _ (by omega) (step_false_some bound bits _ m hm htb (hpre.1 m (Nat.lt_succ_self m)) hprev hr)
                  case causal.false => rename_i hpre hr _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; exact hr)
                  case causal.true => rename_i hpre hr _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; exact hr)
          · simp only [↓reduceIte]
            sym =>
              vcgen [hih]
              · tactic =>
                  split_cmode
                  case sound => rename_i hpre; exact fun i hi => hpre.1 i (Nat.lt_succ_of_lt hi)
                  case complete => rename_i hpre; exact fun i hi => hpre.1 i (Nat.lt_succ_of_lt hi)
                  case causal.false => rename_i hpre; exact hpre.1
                  case causal.true => rename_i hpre; exact hpre.1
              · tactic =>
                  split_cmode <;> subst_vars
                  case sound => rename_i hpre hprev; exact hpre.2 _ _ ‹_› (step_true_none bound bits _ m hm htb (hpre.1 m (Nat.lt_succ_self m)) hprev)
                  case complete => rename_i hpre hprev; exact hpre.2 _ _ ‹_› (step_true_none bound bits _ m hm htb (hpre.1 m (Nat.lt_succ_self m)) hprev)
                  case causal.false => rename_i hle hpre _; exact hpre.2 _ _ hle (fun _ h => by cases h; have hbm := (vec_getD_wfBelow hpre.1 m).mono hle; grind)
                  case causal.true => rename_i hle hpre _; exact hpre.2 _ _ hle (fun _ h => by cases h; have hbm := (vec_getD_wfBelow hpre.1 m).mono hle; grind)
              · tactic =>
                  split_cmode <;> subst_vars
                  case sound => rename_i hpre hprev; have hbm := hpre.1 m (Nat.lt_succ_self m); grind
                  case complete => rename_i hpre hprev; have hbm := hpre.1 m (Nat.lt_succ_self m); grind
                  case causal.false => rename_i hle _ hpre hprev; have hbm := (vec_getD_wfBelow hpre.1 m).mono hle; grind
                  case causal.true => rename_i hle _ hpre hprev; have hbm := (vec_getD_wfBelow hpre.1 m).mono hle; grind
              · tactic =>
                  split_cmode <;> subst_vars
                  case sound => rename_i hpre hr hprev; exact hpre.2 _ _ (by omega) (step_true_some bound bits _ m hm htb (hpre.1 m (Nat.lt_succ_self m)) hprev hr)
                  case complete => rename_i hpre hr hprev; exact hpre.2 _ _ (by omega) (step_true_some bound bits _ m hm htb (hpre.1 m (Nat.lt_succ_self m)) hprev hr)
                  case causal.false => rename_i hpre hr _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; exact hr)
                  case causal.true => rename_i hpre hr _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; exact hr)

theorem lessThanConstFast_relocVerified (k bound : Nat) :
    (lessThanConstSpec (F := F) (H := H) k bound).RelocVerified
      (lessThanConstFast (F := F) (H := H) k bound) := by
  apply cwp_to_relocVerified
  intro bits
  unfold lessThanConstFast lessThanConstSpec
  by_cases hge : 2 ^ k ≤ bound
  · simp only [hge, ↓reduceIte]
    sym =>
      vcgen
      · tactic =>
          split_cmode
          case sound =>
            rename_i env _
            have hlt : bitsToNat (bits.map (Lin.eval env)) < bound :=
              Nat.lt_of_lt_of_le (bitsToNat_lt _) hge
            simp [hlt]
          case complete =>
            rename_i _ env _
            have hlt : bitsToNat (bits.map (Lin.eval env)) < bound :=
              Nat.lt_of_lt_of_le (bitsToNat_lt _) hge
            simp [hlt]
          case causal.false => grind
          case causal.true => grind
  · simp only [hge, ↓reduceIte]
    have hmod : bound % 2 ^ k = bound := Nat.mod_eq_of_lt (Nat.lt_of_not_ge hge)
    have haux := lessThanConstFastAux_triple (H := H) bound bits k (Nat.le_refl k)
    sym =>
      vcgen [haux]
      · tactic =>
          split_cmode
          case sound => rename_i hpre; intro i hi; rw [vector_getD_eq_getElem bits i hi 0]; simpa [evalShape_vec_eq_map_eval] using hpre ⟨i, hi⟩
          case complete => rename_i hpre; intro i hi; rw [vector_getD_eq_getElem bits i hi 0]; simpa [evalShape_vec_eq_map_eval] using hpre.1 ⟨i, hi⟩
          case causal.false => exact ‹_›
          case causal.true => exact ‹_›
      · tactic =>
          split_cmode <;> subst_vars
          case sound => rename_i hres; rw [hmod] at hres; simp [bitsToNat, hres]
          case complete => rename_i hres; rw [hmod] at hres; simp [bitsToNat, hres]
          case causal.false => grind
          case causal.true => grind
      · tactic =>
          split_cmode <;> subst_vars
          case sound => rename_i hres; rw [hmod] at hres; exact hres
          case complete => rename_i hres; rw [hmod] at hres; exact hres
          case causal.false => rename_i hres; exact hres _ rfl
          case causal.true => rename_i hres; exact hres _ rfl

@[spec] theorem lessThanConstFast_spec (k bound : Nat) (bits : Vector (Lin F) k)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lessThanConstFast (H := H) k bound bits)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env => ∀ i : Fin k, IsBool (bits[i].eval env)
          | .causal noPub => ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) ∧
        ∀ (r : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                r.eval env = if bitsToNat (bits.map (Lin.eval env)) < bound then 1 else 0
            | .causal noPub => r.wfBelow noPub m) →
          post r mode m)
      post eposts := by
  have ht := (lessThanConstFast_relocVerified (F := F) (H := H) k bound).spec bits post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ =>
      exact ⟨by simpa [lessThanConstSpec, evalShape_vec_eq_map_eval] using hpre,
        by simpa [lessThanConstSpec, evalShape_vec_eq_map_eval] using hcont⟩
  | complete _ _ =>
      exact ⟨⟨by simpa [lessThanConstSpec, evalShape_vec_eq_map_eval] using hpre, trivial⟩,
        by simpa [lessThanConstSpec, evalShape_vec_eq_map_eval] using hcont⟩
  | causal _ => exact ⟨hpre, hcont⟩

theorem assertLessThanConstFast_relocVerified (k bound : Nat) :
    (assertLessThanConstSpec (F := F) (H := H) k bound).RelocVerified
      (assertLessThanConstFast (F := F) (H := H) k bound) := by
  apply cwp_to_assert_relocVerified
  intro bits
  unfold assertLessThanConstFast assertLessThanConstSpec
  sym =>
    vcgen
    · tactic =>
        split_cmode
        case sound => rename_i hpre; intro i; simpa [evalShape_vec_eq_map_eval] using hpre i
        case complete => rename_i hpre; intro i; simpa [evalShape_vec_eq_map_eval] using hpre.1 i
        case causal.false => exact ‹_›
        case causal.true => exact ‹_›
    · tactic =>
        split_cmode
        case complete => rename_i hpre hr; rw [hr]; exact ite_eq_left hpre.2.1
        case causal.true => grind
    · tactic =>
        split_cmode
        case sound =>
          rename_i hr heq
          by_contra hnot
          simp only [hnot, ↓reduceIte] at hr
          exact zero_ne_one (hr.symm.trans heq)
        case complete => rename_i hpre _ _; exact hpre.2.1

@[spec] theorem assertLessThanConstFast_spec (k bound : Nat) (bits : Vector (Lin F) k)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertLessThanConstFast (H := H) k bound bits)
      (fun mode n =>
        (match mode with
          | .sound env => ∀ i : Fin k, IsBool (bits[i].eval env)
          | .complete _ env =>
              (∀ i : Fin k, IsBool (bits[i].eval env)) ∧
              bitsToNat (bits.map (Lin.eval env)) < bound
          | .causal noPub => ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => bitsToNat (bits.map (Lin.eval env)) < bound
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  have ht := (assertLessThanConstFast_relocVerified (F := F) (H := H) k bound).spec bits post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ =>
      exact ⟨by simpa [assertLessThanConstSpec, evalShape_vec_eq_map_eval] using hpre,
        fun m hnm hp => hcont m hnm (by simpa [assertLessThanConstSpec, evalShape_vec_eq_map_eval] using hp)⟩
  | complete _ _ =>
      exact ⟨⟨by simpa [assertLessThanConstSpec, evalShape_vec_eq_map_eval] using hpre.1,
          by simpa [assertLessThanConstSpec, evalShape_vec_eq_map_eval] using hpre.2, trivial⟩,
        fun m hnm hp => hcont m hnm (by simpa [assertLessThanConstSpec, evalShape_vec_eq_map_eval] using hp)⟩
  | causal _ => exact ⟨hpre, hcont⟩

theorem assertLessThanConstFast_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec k) (Out := UnitShape)
      (assertLessThanConstFast k bound) :=
  (assertLessThanConstFast_relocVerified k bound).causal

theorem toBitsStrictFast_relocVerified (k bound : Nat) (hbound : bound ≤ FieldModel.modulus F) :
    (toBitsStrictSpec (F := F) (H := H) k bound).RelocVerified (Out := Vec k)
      (toBitsStrictFast (F := F) (H := H) k bound) := by
  apply cwp_to_relocVerified
  intro x
  unfold toBitsStrictFast toBitsStrictSpec
  sym =>
    vcgen
    · tactic =>
        split_cmode
        case complete => exact decide_eq_true hbound
    · tactic =>
        split_cmode
        case complete => rename_i hpre _; exact hpre.2.2
        case causal.false => rename_i hle hpre _; exact hpre.mono hle
        case causal.true => rename_i hle hpre _; exact hpre.mono hle
    · tactic =>
        split_cmode
        case sound => rename_i hbits; exact hbits.1
        case complete => rename_i hpre _ hbits; exact ⟨hbits.1, hbits.2.2 ▸ hpre.2.1⟩
        case causal.false => exact ‹_›
        case causal.true => exact ‹_›
    · tactic =>
        split_cmode
        case sound =>
          rename_i hbits hlt
          simpa [evalShape_vec_eq_map_eval] using
            toBitsStrict_post_of_lt hbound (by simpa using hbits.1) hbits.2 hlt
        case complete =>
          rename_i hbits hlt
          simpa [evalShape_vec_eq_map_eval] using
            toBitsStrict_post_of_lt hbound (by simpa using hbits.1) hbits.2.1 hlt
        case causal.false => rename_i hle _ _ hbits _; intro i hi; exact (hbits i hi).mono hle
        case causal.true => rename_i hle _ _ hbits _; intro i hi; exact (hbits i hi).mono hle

theorem toBitsStrictFast_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBitsStrictFast k bound) := by
  intro n x hx
  simp only [toBitsStrictFast, allWires_single, allWires_vecOf, opsCausal_scope, output_scope,
    size_scope, opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hx ⊢
  refine causal_bind_vec (Q := fun m (v : Vector (Lin F) k) => ∀ (i : Nat) (hi : i < k), v[i].auxBelow m)
    (toBitsUnchecked_causal (F := F) (H := H) k n x hx) fun m bits _ hbits => ?_
  refine causal_seq (Q := fun m' (v : Vector (Lin F) k) => ∀ (i : Nat) (hi : i < k), v[i].auxBelow m')
    (assertLessThanConstFast_causal (F := F) (H := H) k bound m bits hbits).1 fun m' hmm' => ?_
  simpa using fun i hi => (hbits i hi).mono hmm'

theorem toBitsStrictFast_relocVerified_modulus (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    (toBitsStrictModulusSpec (F := F) (H := H) k).RelocVerified (Out := Vec k)
      (toBitsStrictFast (F := F) (H := H) k (FieldModel.modulus F)) := by
  have hv := toBitsStrictFast_relocVerified (F := F) (H := H) k (FieldModel.modulus F) (Nat.le_refl _)
  refine ⟨⟨⟨hv.sound, fun n h env x _ _ hh => ?_⟩, hv.causal⟩,
    hv.noPub_ops, hv.auxOnlyCausal, hv.out_wfBelow⟩
  have hlt_p := FieldModel.toNat_lt (x.eval env)
  exact hv.complete n h env x trivial ⟨hlt_p, Nat.lt_of_lt_of_le hlt_p hk⟩ hh

theorem toBitsStrictFast_verified_modulus (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    (toBitsStrictModulusSpec (F := F) (H := H) k).Verified (Out := Vec k)
      (toBitsStrictFast (F := F) (H := H) k (FieldModel.modulus F)) :=
  (toBitsStrictFast_relocVerified_modulus k hk).verified
theorem toBitsStrictFast_implements_modulus (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    Implements (Out := Vec k) (toBitsStrictFast (F := F) (H := H) k (FieldModel.modulus F))
      (toBitsStrictModulusSpec k) :=
  (toBitsStrictFast_relocVerified_modulus k hk).implements

theorem toBitsCanonicalFast_relocVerified (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    (toBitsStrictModulusSpec (F := F) (H := H) k).RelocVerified (Out := Vec k)
      (toBitsCanonicalFast (F := F) (H := H) k) := by
  have hs := (toBitsStrictFast_relocVerified_modulus (F := F) (H := H) k hk).spec
  rw [← FieldModel.primeField_modulus (F := F)] at hs
  apply cwp_to_relocVerified
  intro x
  unfold toBitsCanonicalFast toBitsStrictModulusSpec
  sym =>
    vcgen [hs]
    · tactic => clear hs; split_cmode; case complete => exact decide_eq_true hk
    · tactic =>
        clear hs; split_cmode
        case sound => trivial
        case complete => exact ⟨trivial, trivial⟩
        case causal.false | causal.true => rename_i hle hpre _; exact hpre.mono hle
    · tactic =>
        clear hs; split_cmode
        case sound | complete => rename_i hbits; simpa [toBitsStrictModulusSpec] using hbits
        case causal.false | causal.true => exact ‹_›

theorem toBitsCanonicalFast_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBitsCanonicalFast k) := by
  intro n x hx
  simp only [toBitsCanonicalFast, opsCausal_bind_guard, output_bind_guard, size_bind_guard]
  exact toBitsStrictFast_causal k (PrimeField.modulus F) n x hx

end LessThanConstFast

end Lurk
