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

section LessThanConstFastCausal

variable {F H : Type} [PrimeField F]

omit [PrimeField F] in
private def bitsTermAuxBelow (k : Nat) : Option Var × F → Prop
  | (none, _) => True
  | (some (.pub _), _) => True
  | (some (.aux i), _) => i < k

private theorem bitsFlattenTerms_auxBelow (k : Nat) (l : Lin F) (coef : F)
    (acc : List (Option Var × F))
    (hl : l.auxBelow k) (hacc : ∀ t ∈ acc, bitsTermAuxBelow k t) :
    ∀ t ∈ l.flattenTerms coef acc, bitsTermAuxBelow k t := by
  induction l generalizing coef acc with
  | var v =>
    intro t ht
    simp only [Lin.flattenTerms, List.mem_cons] at ht
    rcases ht with rfl | ht
    · cases v with
      | pub _ => trivial
      | aux _ => exact hl
    · exact hacc t ht
  | const _ =>
    intro t ht
    simp only [Lin.flattenTerms, List.mem_cons] at ht
    rcases ht with rfl | ht
    · trivial
    · exact hacc t ht
  | add a b iha ihb => exact iha coef _ hl.1 (ihb coef acc hl.2 hacc)
  | sub a b iha ihb => exact iha coef _ hl.1 (ihb (-coef) acc hl.2 hacc)
  | neg a iha => exact iha (-coef) acc hl hacc
  | scale c a iha => exact iha (coef * c) acc hl hacc

private theorem bitsMergeSortedAux_auxBelow (k : Nat) (rest acc : List (Option Var × F))
    (hacc : ∀ t ∈ acc, bitsTermAuxBelow k t) (hrest : ∀ t ∈ rest, bitsTermAuxBelow k t) :
    ∀ t ∈ Lin.mergeSortedAux acc rest, bitsTermAuxBelow k t := by
  induction rest generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    rcases hd with ⟨key, c⟩
    have hhd : bitsTermAuxBelow k (key, c) := hrest (key, c) (List.mem_cons_self ..)
    have htl : ∀ t ∈ tl, bitsTermAuxBelow k t := fun t ht => hrest t (List.mem_cons_of_mem _ ht)
    cases acc with
    | nil =>
      simp only [Lin.mergeSortedAux]
      split_ifs
      · exact ih [] hacc htl
      · exact ih [(key, c)] (by simpa using hhd) htl
    | cons hd' tail =>
      rcases hd' with ⟨key', c'⟩
      have hhd' : bitsTermAuxBelow k (key', c') := hacc (key', c') (List.mem_cons_self ..)
      have htail : ∀ t ∈ tail, bitsTermAuxBelow k t :=
        fun t ht => hacc t (List.mem_cons_of_mem _ ht)
      simp only [Lin.mergeSortedAux]
      split_ifs
      · exact ih tail htail htl
      · refine ih ((key', c' + c) :: tail) ?_ htl
        intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · cases key' with
          | none => trivial
          | some v => cases v <;> exact hhd'
        · exact htail t ht
      · exact ih ((key', c') :: tail) hacc htl
      · refine ih ((key, c) :: (key', c') :: tail) ?_ htl
        intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact hhd
        · exact hacc t (List.mem_cons.mpr ht)

private theorem bitsTermToLin_auxBelow (k : Nat) (t : Option Var × F) (ht : bitsTermAuxBelow k t) :
    (Lin.termToLin t).auxBelow k := by
  rcases t with ⟨key, c⟩
  cases key with
  | none => trivial
  | some v =>
    simp only [Lin.termToLin]
    split_ifs <;> cases v <;> exact ht

private theorem bitsOfTerms_auxBelow (k : Nat) (ts : List (Option Var × F))
    (hts : ∀ t ∈ ts, bitsTermAuxBelow k t) :
    (Lin.ofTerms ts).auxBelow k := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    have ht := bitsTermToLin_auxBelow k t (hts t (List.mem_cons_self ..))
    cases ts with
    | nil => exact ht
    | cons t' ts' => exact ⟨ht, ih fun x hx => hts x (List.mem_cons_of_mem _ hx)⟩

private theorem bits_auxBelow_compact (k : Nat) {l : Lin F} (hl : l.auxBelow k) :
    l.compact.auxBelow k := by
  unfold Lin.compact
  apply bitsOfTerms_auxBelow
  apply bitsMergeSortedAux_auxBelow
  · intro t ht; cases ht
  · intro t ht
    have hmem := (List.mergeSort_perm _ _).subset ht
    exact bitsFlattenTerms_auxBelow k l 1 [] hl (fun _ h => by cases h) t hmem

private theorem sumBitsRange_auxBelow {k : Nat} (bits : Vector (Lin F) k) (start : Nat) (n : Nat)
    (hb : ∀ i (hi : i < k), bits[i].auxBelow n) :
    ∀ len, (sumBitsRange bits start len).auxBelow n
  | 0 => trivial
  | j + 1 => by
    refine ⟨sumBitsRange_auxBelow bits start n hb j, ?_⟩
    by_cases hlt : start + j < k
    · simpa [Vector.getD, Array.getD, hlt] using hb (start + j) hlt
    · simp [Vector.getD, Array.getD, hlt]

private theorem lessThanConstFastAux_causal {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) :
    ∀ m n, (∀ i (hi : i < k), bits[i].auxBelow n) →
      let c := lessThanConstFastAux (H := H) bound bits m
      OpsCausal n (c.ops n) ∧
        ∀ (w : Lin F), c.output n = some w → w.auxBelow (n + c.size n) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih_strong =>
    cases m with
    | zero =>
      intro n _
      simp [lessThanConstFastAux]
    | succ m =>
      intro n hb
      let Popt : Nat → Option (Lin F) → Prop :=
        fun s res => ∀ (w : Lin F), res = some w → w.auxBelow s
      set bit := bound.testBit m
      set r := constBitRunLen bound bit (m + 1)
      by_cases hrun : 3 ≤ r ∧ r + 1 < PrimeField.modulus F
      · have hlt_m : m + 1 - r < m + 1 := by omega
        dsimp only
        rw [lessThanConstFastAux]
        rw [dite_eq_left (show 3 ≤ constBitRunLen bound (bound.testBit m) (m + 1) ∧
            constBitRunLen bound (bound.testBit m) (m + 1) + 1 < PrimeField.modulus F from hrun)]
        have hprev := ih_strong (m + 1 - r) hlt_m n hb
        refine causal_bind (P := Popt) (Q := Popt) hprev fun s res hns hres => ?_
        have hbs : ∀ i (hi : i < k), bits[i].auxBelow s := fun i hi => (hb i hi).mono hns
        by_cases hbit : bound.testBit m = true
        · simp only [hbit, ↓reduceIte]
          set rt := constBitRunLen bound true (m + 1)
          have hsum' : (Lin.compact (sumBitsRange bits (m + 1 - rt) rt)).auxBelow s :=
            bits_auxBelow_compact s (sumBitsRange_auxBelow bits (m + 1 - rt) s hbs rt)
          cases res with
          | none =>
            have harg : (Lin.compact (Lin.const ((rt : Nat) : F) -
                Lin.compact (sumBitsRange bits (m + 1 - rt) rt))).auxBelow s :=
              bits_auxBelow_compact s (l := Lin.const ((rt : Nat) : F) -
                Lin.compact (sumBitsRange bits (m + 1 - rt) rt)) ⟨trivial, hsum'⟩
            have hiz := isZero_causal (F := F) (H := H) s _ harg
            refine causal_bind_lin (Q := Popt) hiz fun s' z _ hz => ?_
            refine ⟨by simp, fun w hw => ?_⟩
            simp only [Circuit.output_pure, Option.some.injEq] at hw
            subst hw
            simpa using (⟨trivial, hz⟩ : (1 - z).auxBelow s')
          | some w0 =>
            have hw0 : w0.auxBelow s := hres w0 rfl
            have harg : (Lin.compact (Lin.compact (Lin.const ((rt : Nat) : F) -
                Lin.compact (sumBitsRange bits (m + 1 - rt) rt)) + w0)).auxBelow s :=
              bits_auxBelow_compact s (l := Lin.compact (Lin.const ((rt : Nat) : F) -
                Lin.compact (sumBitsRange bits (m + 1 - rt) rt)) + w0)
                ⟨bits_auxBelow_compact s (l := Lin.const ((rt : Nat) : F) -
                  Lin.compact (sumBitsRange bits (m + 1 - rt) rt)) ⟨trivial, hsum'⟩, hw0⟩
            have hiz := isZero_causal (F := F) (H := H) s _ harg
            refine causal_bind_lin (Q := Popt) hiz fun s' z _ hz => ?_
            refine ⟨by simp, fun w hw => ?_⟩
            simp only [Circuit.output_pure, Option.some.injEq] at hw
            subst hw
            simpa using (⟨trivial, hz⟩ : (1 - z).auxBelow s')
        · have hbit_f : bound.testBit m = false := Bool.eq_false_iff.mpr hbit
          simp only [hbit_f, Bool.false_eq_true, ↓reduceIte]
          set rf := constBitRunLen bound false (m + 1)
          have hsum' : (Lin.compact (sumBitsRange bits (m + 1 - rf) rf)).auxBelow s :=
            bits_auxBelow_compact s (sumBitsRange_auxBelow bits (m + 1 - rf) s hbs rf)
          cases res with
          | none =>
            refine ⟨by simp, fun w hw => ?_⟩
            simp at hw
          | some w0 =>
            have hw0 : w0.auxBelow s := hres w0 rfl
            have harg : (Lin.compact (Lin.compact (sumBitsRange bits (m + 1 - rf) rf) + (1 - w0))).auxBelow s :=
              bits_auxBelow_compact s (l := Lin.compact (sumBitsRange bits (m + 1 - rf) rf) + (1 - w0))
                ⟨hsum', ⟨trivial, hw0⟩⟩
            have hiz := isZero_causal (F := F) (H := H) s _ harg
            refine causal_bind_lin (Q := Popt) hiz fun s' z _ hz => ?_
            refine ⟨by simp, fun w hw => ?_⟩
            simp only [Circuit.output_pure, Option.some.injEq] at hw
            subst hw
            simpa using hz
      · dsimp only
        rw [lessThanConstFastAux]
        rw [dite_eq_right (show ¬ (3 ≤ constBitRunLen bound (bound.testBit m) (m + 1) ∧
            constBitRunLen bound (bound.testBit m) (m + 1) + 1 < PrimeField.modulus F) from hrun)]
        have hprev := ih_strong m (Nat.lt_succ_self m) n hb
        refine causal_bind (P := Popt) (Q := Popt) hprev fun s res hns hres => ?_
        have hbm : (bits.getD m 0).auxBelow s := by
          by_cases hm : m < k
          · simpa [Vector.getD, Array.getD, hm] using (hb m hm).mono hns
          · simp [Vector.getD, Array.getD, hm]
        cases bound.testBit m with
        | true =>
          simp only [↓reduceIte]
          cases res with
          | none =>
            refine ⟨by simp, fun w hw => ?_⟩
            simp only [Circuit.output_pure, Option.some.injEq] at hw
            subst hw
            simpa using (⟨trivial, hbm⟩ : (1 - bits.getD m 0).auxBelow s)
          | some w0 =>
            have hw0 : w0.auxBelow s := hres w0 rfl
            have hor := boolOr_causal (F := F) (H := H) s (1 - bits.getD m 0, w0) ⟨⟨trivial, hbm⟩, hw0⟩
            refine causal_bind_lin (Q := Popt) hor fun s' res' _ hres' => ?_
            refine ⟨by simp, fun w hw => ?_⟩
            simp only [Circuit.output_pure, Option.some.injEq] at hw
            subst hw
            simpa using hres'
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases res with
          | none =>
            refine ⟨by simp, fun w hw => ?_⟩
            simp at hw
          | some w0 =>
            have hw0 : w0.auxBelow s := hres w0 rfl
            have hand := boolAnd_causal (F := F) (H := H) s (1 - bits.getD m 0, w0) ⟨⟨trivial, hbm⟩, hw0⟩
            refine causal_bind_lin (Q := Popt) hand fun s' res' _ hres' => ?_
            refine ⟨by simp, fun w hw => ?_⟩
            simp only [Circuit.output_pure, Option.some.injEq] at hw
            subst hw
            simpa using hres'

theorem lessThanConstFast_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec k) (Out := Single) (lessThanConstFast k bound) := by
  intro n bits hb
  simp only [lessThanConstFast, allWires_vecOf, allWires_single] at hb ⊢
  by_cases hle : 2 ^ k ≤ bound
  · simp [hle]
  · simp only [hle, ↓reduceIte, opsCausal_scope, output_scope, size_scope]
    have haux := lessThanConstFastAux_causal (F := F) (H := H) bound bits k n hb
    refine causal_bind
      (P := fun s (res : Option (Lin F)) => ∀ (w : Lin F), res = some w → w.auxBelow s)
      (Q := fun s (w : Lin F) => w.auxBelow s) haux fun s res _ hres => ?_
    cases res with
    | none => simp
    | some w => simpa using hres w rfl

theorem assertLessThanConstFast_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec k) (Out := UnitShape)
      (assertLessThanConstFast k bound) := by
  intro n bits hb
  simp only [assertLessThanConstFast, allWires_vecOf, allWires_const] at hb ⊢
  have hlt := lessThanConstFast_causal (F := F) (H := H) k bound n bits hb
  refine ⟨?_, trivial⟩
  simp [assertEq, hlt.1]

theorem toBitsStrictFast_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBitsStrictFast k bound) := by
  intro n x hx
  simp only [toBitsStrictFast, allWires_single, allWires_vecOf, opsCausal_scope, output_scope,
    size_scope, opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hx ⊢
  have htb := toBitsUnchecked_causal (F := F) (H := H) k n x hx
  refine causal_bind_vec (Q := fun m (v : Vector (Lin F) k) => ∀ (i : Nat) (hi : i < k), v[i].auxBelow m)
    htb fun m bits _ hbits => ?_
  have hlt := assertLessThanConstFast_causal (F := F) (H := H) k bound m bits hbits
  refine causal_seq (Q := fun m' (v : Vector (Lin F) k) => ∀ (i : Nat) (hi : i < k), v[i].auxBelow m')
    hlt.1 fun m' hmm' => ?_
  simpa using fun i hi => (hbits i hi).mono hmm'

theorem toBitsCanonicalFast_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBitsCanonicalFast k) := by
  intro n x hx
  simp only [toBitsCanonicalFast, opsCausal_bind_guard, output_bind_guard, size_bind_guard]
  exact toBitsStrictFast_causal k (PrimeField.modulus F) n x hx

end LessThanConstFastCausal

section VerifiedFast

variable {F H : Type} [FieldModel F]

theorem lessThanConstFast_verified (k bound : Nat) :
    (lessThanConstSpec (F := F) (H := H) k bound).Verified (lessThanConstFast k bound) :=
  ⟨lessThanConstFast_implements k bound, lessThanConstFast_causal k bound⟩

theorem assertLessThanConstFast_verified (k bound : Nat) :
    (assertLessThanConstSpec (F := F) (H := H) k bound).Verified (assertLessThanConstFast k bound) :=
  ⟨assertLessThanConstFast_implements k bound, assertLessThanConstFast_causal k bound⟩

theorem toBitsStrictFast_verified (k bound : Nat) (hbound : bound ≤ FieldModel.modulus F) :
    (toBitsStrictSpec (F := F) (H := H) k bound).Verified (Out := Vec k)
      (toBitsStrictFast (F := F) (H := H) k bound) :=
  ⟨toBitsStrictFast_implements k bound hbound, toBitsStrictFast_causal k bound⟩

theorem toBitsCanonicalFast_verified (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    (toBitsStrictModulusSpec (F := F) (H := H) k).Verified (Out := Vec k)
      (toBitsCanonicalFast (F := F) (H := H) k) :=
  ⟨toBitsCanonicalFast_implements k hk, toBitsCanonicalFast_causal k⟩

end VerifiedFast

end Lurk
