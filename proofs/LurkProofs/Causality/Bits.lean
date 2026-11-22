module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Causality.Bool
public import LurkProofs.Gadgets.Bits

/-!
# Witness causality and `Verified` bundles for bit gadgets (`Lurk/Gadgets/Bits.lean`)

Proves `GadgetCausal` and `Verified` / `AssertSpec.Verified` for:
`fromBits`, `assertVecBool`, `toBitsUnchecked`, `toBits`, `lessThanConst`, `assertLessThanConst`,
`toBitsStrict`, `toBitsCanonical`, `lessThanUnchecked`, and `lessThanChecked`.
-/

@[expose] public section

namespace Lurk

/-! ## Causality (`GadgetCausal`) -/

section Causality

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
      intro i hi
      simp [Lin.auxBelow_var_aux]; omega)).1⟩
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

private theorem lessThanConstAux_causal {k : Nat} (bound : Nat) (bits : Vector (Lin F) k)
    (m n : Nat) (hb : ∀ (i : Nat) (hi : i < k), bits[i].auxBelow n) :
    OpsCausal n ((lessThanConstAux (H := H) bound bits m).ops n) ∧
      ∀ (w : Lin F), (lessThanConstAux (H := H) bound bits m).output n = some w →
        w.auxBelow (n + (lessThanConstAux (H := H) bound bits m).size n) := by
  induction m generalizing n with
  | zero =>
      simp [lessThanConstAux]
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
            subst hw
            simpa using hbm
        | some w0 =>
            have hw0 : w0.auxBelow s := hres w0 rfl
            have hor := boolOr_causal (F := F) (H := H) s (1 - bits.getD m 0, w0) ⟨⟨trivial, hbm⟩, hw0⟩
            refine causal_bind_lin (Q := Popt) hor fun s' r _ hr => ?_
            refine ⟨by simp, fun w hw => ?_⟩
            simp only [Circuit.output_pure, Option.some.injEq] at hw
            subst hw
            simpa using hr
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
        cases prev with
        | none =>
            refine ⟨by simp, fun w hw => ?_⟩
            simp at hw
        | some w0 =>
            have hw0 : w0.auxBelow s := hres w0 rfl
            have hand := boolAnd_causal (F := F) (H := H) s (1 - bits.getD m 0, w0) ⟨⟨trivial, hbm⟩, hw0⟩
            refine causal_bind_lin (Q := Popt) hand fun s' r _ hr => ?_
            refine ⟨by simp, fun w hw => ?_⟩
            simp only [Circuit.output_pure, Option.some.injEq] at hw
            subst hw
            simpa using hr

theorem lessThanConst_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec k) (Out := Single) (lessThanConst k bound) := by
  intro n bits hb
  simp only [lessThanConst, allWires_vecOf, allWires_single] at hb ⊢
  by_cases hle : 2 ^ k ≤ bound
  · simp [hle]
  · simp only [hle, ↓reduceIte, opsCausal_scope, output_scope, size_scope]
    have haux := lessThanConstAux_causal (F := F) (H := H) bound bits k n hb
    refine causal_bind
      (P := fun s (res : Option (Lin F)) => ∀ (w : Lin F), res = some w → w.auxBelow s)
      (Q := fun s (w : Lin F) => w.auxBelow s) haux fun s res _ hres => ?_
    cases res with
    | none => simp
    | some w => simpa using hres w rfl

theorem assertLessThanConst_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec k) (Out := UnitShape)
      (assertLessThanConst k bound) := by
  intro n bits hb
  simp only [assertLessThanConst, allWires_vecOf, allWires_const] at hb ⊢
  have hlt := lessThanConst_causal (F := F) (H := H) k bound n bits hb
  refine ⟨?_, trivial⟩
  simp [assertEq, hlt.1]

theorem toBitsStrict_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBitsStrict k bound) := by
  intro n x hx
  simp only [toBitsStrict, allWires_single, allWires_vecOf, opsCausal_scope, output_scope,
    size_scope, opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hx ⊢
  have htb := toBitsUnchecked_causal (F := F) (H := H) k n x hx
  refine causal_bind_vec (Q := fun m (v : Vector (Lin F) k) => ∀ (i : Nat) (hi : i < k), v[i].auxBelow m)
    htb fun m bits _ hbits => ?_
  have hlt := assertLessThanConst_causal (F := F) (H := H) k bound m bits hbits
  refine causal_seq (Q := fun m' (v : Vector (Lin F) k) => ∀ (i : Nat) (hi : i < k), v[i].auxBelow m')
    hlt.1 fun m' hmm' => ?_
  simpa using fun i hi => (hbits i hi).mono hmm'

theorem toBitsCanonical_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBitsCanonical k) := by
  intro n x hx
  simp only [toBitsCanonical, opsCausal_bind_guard, output_bind_guard, size_bind_guard]
  exact toBitsStrict_causal k (PrimeField.modulus F) n x hx

theorem lessThanUnchecked_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => lessThanUnchecked k xy.1 xy.2) := by
  intro n xy hxy
  simp only [lessThanUnchecked, allWires_both, allWires_single, opsCausal_scope, output_scope,
    size_scope, opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hxy ⊢
  have harg : (xy.1 + Lin.const (pow2 k) - xy.2).auxBelow n := ⟨⟨hxy.1, trivial⟩, hxy.2⟩
  have htb := toBits_causal (F := F) (H := H) (k + 1) n _ harg
  refine causal_bind_vec (Q := fun m (w : Lin F) => w.auxBelow m) htb fun m bits _ hbits => ?_
  simpa using hbits k (by omega)

theorem lessThanChecked_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => lessThanChecked k xy.1 xy.2) := by
  intro n xy hxy
  simp only [lessThanChecked, allWires_both, allWires_single, opsCausal_scope, output_scope,
    size_scope, opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hxy ⊢
  refine causal_bind_vec (Q := fun m (w : Lin F) => w.auxBelow m)
    (toBits_causal (F := F) (H := H) k n xy.1 hxy.1) fun m1 _ hm1 _ => ?_
  refine causal_bind_vec (Q := fun m (w : Lin F) => w.auxBelow m)
    (toBits_causal (F := F) (H := H) k m1 xy.2 (hxy.2.mono hm1)) fun m2 _ hm2 _ => ?_
  exact lessThanUnchecked_causal (F := F) (H := H) k m2 (xy.1, xy.2)
    ⟨(hxy.1.mono hm1).mono hm2, hxy.2.mono (Nat.le_trans hm1 hm2)⟩

end Causality

/-! ## Bundled verification (`Verified` / `AssertSpec.Verified`) -/

section Verified

variable {F H : Type} [FieldModel F]

theorem fromBits_verified (k : Nat) :
    (fromBitsSpec (F := F) (H := H) k).Verified (fromBits (F := F) (H := H) (k := k)) :=
  ⟨fromBits_implements k, fromBits_causal k⟩

theorem assertVecBool_verified (k : Nat) :
    (assertVecBoolSpec (F := F) (H := H) k).Verified (assertVecBool (H := H) (k := k)) :=
  ⟨assertVecBool_implements k, assertVecBool_causal k⟩

theorem toBitsUnchecked_verified (k : Nat) :
    (toBitsSpec (F := F) (H := H) k).Verified (Out := Vec k) (toBitsUnchecked (F := F) (H := H) k) :=
  ⟨toBitsUnchecked_implements k, toBitsUnchecked_causal k⟩

theorem toBits_verified (k : Nat) (hk : 2 ^ k ≤ FieldModel.modulus F) :
    (toBitsSpec (F := F) (H := H) k).Verified (Out := Vec k) (toBits (F := F) (H := H) k) :=
  ⟨toBits_implements k hk, toBits_causal k⟩

theorem toBits_verified_canonical (k : Nat) (hk : 2 ^ k ≤ FieldModel.modulus F) :
    (toBitsCanonicalSpec (F := F) (H := H) k).Verified (Out := Vec k)
      (toBits (F := F) (H := H) k) :=
  ⟨toBits_implements_canonical k hk, toBits_causal k⟩

theorem lessThanConst_verified (k bound : Nat) :
    (lessThanConstSpec (F := F) (H := H) k bound).Verified
      (lessThanConst (F := F) (H := H) k bound) :=
  ⟨lessThanConst_implements k bound, lessThanConst_causal k bound⟩

theorem assertLessThanConst_verified (k bound : Nat) :
    (assertLessThanConstSpec (F := F) (H := H) k bound).Verified
      (assertLessThanConst (F := F) (H := H) k bound) :=
  ⟨assertLessThanConst_implements k bound, assertLessThanConst_causal k bound⟩

theorem toBitsStrict_verified (k bound : Nat) (hbound : bound ≤ FieldModel.modulus F) :
    (toBitsStrictSpec (F := F) (H := H) k bound).Verified (Out := Vec k)
      (toBitsStrict (F := F) (H := H) k bound) :=
  ⟨toBitsStrict_implements k bound hbound, toBitsStrict_causal k bound⟩

theorem toBitsStrict_verified_modulus (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    (toBitsStrictModulusSpec (F := F) (H := H) k).Verified (Out := Vec k)
      (toBitsStrict (F := F) (H := H) k (FieldModel.modulus F)) :=
  ⟨toBitsStrict_implements_modulus k hk, toBitsStrict_causal k (FieldModel.modulus F)⟩

theorem toBitsCanonical_verified (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    (toBitsStrictModulusSpec (F := F) (H := H) k).Verified (Out := Vec k)
      (toBitsCanonical (F := F) (H := H) k) :=
  ⟨toBitsCanonical_implements k hk, toBitsCanonical_causal k⟩

theorem lessThanUnchecked_verified (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F) :
    (lessThanUncheckedSpec (F := F) (H := H) k).Verified
      (fun (xy : Both Single Single (Lin F)) => lessThanUnchecked (H := H) k xy.1 xy.2) :=
  ⟨lessThanUnchecked_implements k hk, lessThanUnchecked_causal k⟩

theorem lessThanChecked_verified (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F) :
    (lessThanCheckedSpec (F := F) (H := H) k).Verified
      (fun (xy : Both Single Single (Lin F)) => lessThanChecked (H := H) k xy.1 xy.2) :=
  ⟨lessThanChecked_implements k hk, lessThanChecked_causal k⟩

end Verified

end Lurk
