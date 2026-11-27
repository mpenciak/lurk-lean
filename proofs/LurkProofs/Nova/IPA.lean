module

public import Lurk.Nova.IPA
public import LurkProofs.Nova.PedersenBridge
public import LurkProofs.Util.Parallel

/-!
# Formal Verification of Blinded Schnorr ZK-IPA (`Lurk/Nova/IPA.lean`)

Formally verifies `Lurk/Nova/IPA.lean` across both sides of the Pasta cycle (`Pallas.IPA` over
`VestaFp` and `Vesta.IPA` over `PallasFp`) against Mathlib's `PallasCurve` / `VestaCurve`
through the unified `[LawfulCommitmentCurve]` interface (`D87`), with zero `sorry` and standard
Lean axioms only:

1. **Montgomery `batchInvert` (`batchInvert_size`, `batchInvert_getElem`, `batchInvert_spec`)**.
2. **MSB-first scalar/evaluation folding (`foldGenScalars_*`, `computeFinalB_*`)**.
3. **Unified generic `IPACore` verification over `[LawfulCommitmentCurve]`**:
   - `foldGenHalves_size` & `foldGenHalves_spec` via `Lurk.Util.parallelMap_eq_ofFn`,
   - `replayRoundsLoop_spec`, `replayVerifyTranscript_spec` (referencing `IPACore.initTranscript`),
   - `verifyLhsLoop_spec`, `proveRoundsLoop_round_step`, `proveRoundsLoop_spec`, `proveWith_complete`,
   - Named `Prop` spec `structure IPAVerifySpec` + `verifyWith_spec_iff` via `Std.WP` `vcgen`.
4. **Thin `Pallas.IPA` & `Vesta.IPA` specializations** preserving all concrete verifier and
   prover completeness theorems (including `*_of_generators` and `*_of_valid`).
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk.Nova

open Lurk
open scoped Std.WP

/-! ## Section 1: Generic Array, `EqPoly.evalsFrom`, and `MLE.innerProd` Helpers -/

section Helpers

private theorem getD_of_lt_ipa {α : Type} (a : Array α) (d : α) {i : Nat} (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, h]

private theorem getD_of_ge_ipa {α : Type} (a : Array α) (d : α) {i : Nat} (h : a.size ≤ i) :
    a.getD i d = d := by
  simp [Array.getD, Nat.not_lt.mpr h]

private theorem evalsFrom_size_ipa {F : Type} [FieldModel F] (r : Array F) (j : Nat) :
    (EqPoly.evalsFrom r j).size = 2 ^ (r.size - j) := by
  generalize hn : r.size - j = n
  induction n generalizing j with
  | zero =>
      have hj : ¬ j < r.size := by omega
      unfold EqPoly.evalsFrom
      simp [hj]
  | succ n ih =>
      have hj : j < r.size := by omega
      rw [EqPoly.evalsFrom]
      simp only [hj, ↓reduceDIte, Array.size_append, Array.size_map]
      rw [ih (j + 1) (by omega), Nat.pow_succ']
      omega

private theorem evalsFrom_extract_left_ipa {F : Type} [FieldModel F] (r : Array F) {j : Nat}
    (hj : j < r.size) :
    (EqPoly.evalsFrom r j).extract 0 (2 ^ (r.size - (j + 1))) =
      (EqPoly.evalsFrom r (j + 1)).map ((1 - r[j]) * ·) := by
  have hsz : (EqPoly.evalsFrom r (j + 1)).size = 2 ^ (r.size - (j + 1)) :=
    evalsFrom_size_ipa r (j + 1)
  rw [EqPoly.evalsFrom]
  simp only [hj, ↓reduceDIte]
  apply Array.ext
  · simp [hsz]
  · intro i hi1 hi2
    rw [Array.getElem_extract, Array.getElem_append_left (by
      rw [Nat.zero_add]; simpa only [Array.size_map, hsz] using hi2)]
    simp only [Nat.zero_add, Array.getElem_map]

private theorem evalsFrom_extract_right_ipa {F : Type} [FieldModel F] (r : Array F) {j : Nat}
    (hj : j < r.size) :
    (EqPoly.evalsFrom r j).extract (2 ^ (r.size - (j + 1))) (2 * 2 ^ (r.size - (j + 1))) =
      (EqPoly.evalsFrom r (j + 1)).map (r[j] * ·) := by
  have hsz : (EqPoly.evalsFrom r (j + 1)).size = 2 ^ (r.size - (j + 1)) :=
    evalsFrom_size_ipa r (j + 1)
  rw [EqPoly.evalsFrom]
  simp only [hj, ↓reduceDIte]
  apply Array.ext
  · simp [hsz]; omega
  · intro i hi1 hi2
    rw [Array.getElem_extract, Array.getElem_append_right]
    · simp only [Array.size_map, hsz]
      have hidx : 2 ^ (r.size - (j + 1)) + i - 2 ^ (r.size - (j + 1)) = i := by omega
      simp [hidx]
    · simp [Array.size_map, hsz]

private theorem innerProdLoop_acc_ipa {F : Type} [FieldModel F] (a b : Array F) (i : Nat)
    (acc : F) :
    MLE.innerProdLoop a b i acc = acc + MLE.innerProdLoop a b i 0 := by
  generalize hn : min a.size b.size - i = n
  induction n generalizing i acc with
  | zero =>
      have hi : ¬ i < min a.size b.size := by omega
      unfold MLE.innerProdLoop
      simp only [hi, ↓reduceDIte, add_zero]
  | succ n ih =>
      have hi : i < min a.size b.size := by omega
      rw [MLE.innerProdLoop, MLE.innerProdLoop]
      simp only [hi, ↓reduceDIte]
      have hstep : ∀ s : F,
          (if a[i] == 0 || b[i] == 0 then s else s + a[i] * b[i]) = s + a[i] * b[i] := by
        intro s
        by_cases ha : a[i] = 0
        · simp [ha]
        · by_cases hb : b[i] = 0
          · simp [hb]
          · have hab : (a[i] == 0 || b[i] == 0) = false := by
              simp [beq_false_of_ne ha, beq_false_of_ne hb]
            simp [hab]
      rw [hstep acc, hstep 0, zero_add, ih (i + 1) (acc + a[i] * b[i]) (by omega),
        ih (i + 1) (a[i] * b[i]) (by omega), add_assoc]

private theorem innerProdLoop_eq_sum_ico_ipa {F : Type} [FieldModel F] (a b : Array F) (i : Nat) :
    MLE.innerProdLoop a b i 0 =
      ∑ j ∈ Finset.Ico i (min a.size b.size), a.getD j 0 * b.getD j 0 := by
  generalize hn : min a.size b.size - i = n
  induction n generalizing i with
  | zero =>
      have hi : min a.size b.size ≤ i := by omega
      have hnot : ¬ i < min a.size b.size := by omega
      unfold MLE.innerProdLoop
      simp [hnot, Finset.Ico_eq_empty_of_le hi]
  | succ n ih =>
      have hi : i < min a.size b.size := by omega
      rw [MLE.innerProdLoop]
      simp only [hi, ↓reduceDIte]
      have hstep :
          (if a[i] == 0 || b[i] == 0 then (0 : F) else 0 + a[i] * b[i]) = a[i] * b[i] := by
        by_cases ha : a[i] = 0
        · simp [ha]
        · by_cases hb : b[i] = 0
          · simp [hb]
          · have hab : (a[i] == 0 || b[i] == 0) = false := by
              simp [beq_false_of_ne ha, beq_false_of_ne hb]
            simp [hab]
      rw [hstep, innerProdLoop_acc_ipa, ih (i + 1) (by omega),
        Finset.sum_eq_sum_Ico_succ_bot hi, getD_of_lt_ipa a 0 (by omega),
        getD_of_lt_ipa b 0 (by omega)]

private theorem innerProd_eq_sum_range_ipa {F : Type} [FieldModel F] (a b : Array F) :
    MLE.innerProd a b = ∑ i ∈ Finset.range (min a.size b.size), a.getD i 0 * b.getD i 0 := by
  unfold MLE.innerProd
  rw [innerProdLoop_eq_sum_ico_ipa, Nat.Ico_zero_eq_range]

private theorem innerProd_eq_sum_ipa {F : Type} [FieldModel F] {n : Nat} {a b : Array F}
    (ha : a.size = n) (hb : b.size = n) :
    MLE.innerProd a b = ∑ i : Fin n, a[i.val]'(ha ▸ i.isLt) * b[i.val]'(hb ▸ i.isLt) := by
  rw [innerProd_eq_sum_range_ipa]
  have hmin : min a.size b.size = n := by omega
  rw [hmin, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getD_of_lt_ipa a 0 (ha ▸ i.isLt), getD_of_lt_ipa b 0 (hb ▸ i.isLt)]

private theorem innerProd_append_ipa {F : Type} [FieldModel F] {a1 a2 b1 b2 : Array F}
    (h1 : a1.size = b1.size) (h2 : a2.size = b2.size) :
    MLE.innerProd (a1 ++ a2) (b1 ++ b2) = MLE.innerProd a1 b1 + MLE.innerProd a2 b2 := by
  have ha : (a1 ++ a2).size = a1.size + a2.size := Array.size_append ..
  have hb : (b1 ++ b2).size = a1.size + a2.size := by rw [Array.size_append, h1, h2]
  rw [innerProd_eq_sum_ipa ha hb, innerProd_eq_sum_ipa rfl h1.symm, innerProd_eq_sum_ipa rfl h2.symm,
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    change (a1 ++ a2)[i.val] * (b1 ++ b2)[i.val] = a1[i.val] * b1[i.val]
    rw [Array.getElem_append_left i.isLt, Array.getElem_append_left (by omega)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hge1 : a1.size ≤ a1.size + i.val := Nat.le_add_right _ _
    have hge2 : b1.size ≤ a1.size + i.val := by omega
    have hsub1 : a1.size + i.val - a1.size = i.val := by omega
    have hsub2 : a1.size + i.val - b1.size = i.val := by omega
    change (a1 ++ a2)[a1.size + i.val] * (b1 ++ b2)[a1.size + i.val] = a2[i.val] * b2[i.val]
    rw [Array.getElem_append_right hge1, Array.getElem_append_right hge2]
    simp only [hsub1, hsub2]

private theorem innerProd_map_left_ipa {F : Type} [FieldModel F] (c : F) (a b : Array F) :
    MLE.innerProd (a.map (c * ·)) b = c * MLE.innerProd a b := by
  rw [innerProd_eq_sum_range_ipa, innerProd_eq_sum_range_ipa, Array.size_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < min a.size b.size := Finset.mem_range.mp hi
  rw [getD_of_lt_ipa _ 0 (by simp; omega), getD_of_lt_ipa a 0 (by omega),
    getD_of_lt_ipa b 0 (by omega), Array.getElem_map, mul_assoc]

private theorem innerProd_map_right_ipa {F : Type} [FieldModel F] (c : F) (a b : Array F) :
    MLE.innerProd a (b.map (c * ·)) = c * MLE.innerProd a b := by
  rw [innerProd_eq_sum_range_ipa, innerProd_eq_sum_range_ipa, Array.size_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < min a.size b.size := Finset.mem_range.mp hi
  rw [getD_of_lt_ipa a 0 (by omega), getD_of_lt_ipa _ 0 (by simp; omega),
    getD_of_lt_ipa b 0 (by omega), Array.getElem_map]
  ring

end Helpers

namespace IPACore

theorem foldScalarHalves_size {F : Type} [PrimeField F] (left right : Array F) (cL cR : F) :
    (foldScalarHalves left right cL cR).size = min left.size right.size := by
  unfold foldScalarHalves
  simp

theorem foldScalarHalves_getElem {F : Type} [PrimeField F] (left right : Array F) (cL cR : F)
    {i : Nat} (hi : i < (foldScalarHalves left right cL cR).size) :
    (foldScalarHalves left right cL cR)[i] =
      cL * left[i]'(by rw [foldScalarHalves_size] at hi; omega) +
      cR * right[i]'(by rw [foldScalarHalves_size] at hi; omega) := by
  simp only [foldScalarHalves, Array.getElem_ofFn]

end IPACore

section HalvingAlgebra

private theorem innerProd_foldScalarHalves_ipa {F : Type} [FieldModel F]
    {a b : Array F} {m : Nat} (ha : a.size = 2 * m) (hb : b.size = 2 * m)
    {u : F} (hu : u ≠ 0) :
    let uInv := u⁻¹
    let aL := a.extract 0 m
    let aR := a.extract m (2 * m)
    let bL := b.extract 0 m
    let bR := b.extract m (2 * m)
    let aNext := IPACore.foldScalarHalves aL aR u uInv
    let bNext := IPACore.foldScalarHalves bL bR uInv u
    MLE.innerProd aNext bNext =
      MLE.innerProd a b + (u * u) * MLE.innerProd aL bR + (uInv * uInv) * MLE.innerProd aR bL := by
  intro uInv aL aR bL bR aNext bNext
  have haL : aL.size = m := by simp [aL, Array.size_extract, ha]; omega
  have haR : aR.size = m := by simp [aR, Array.size_extract, ha]; omega
  have hbL : bL.size = m := by simp [bL, Array.size_extract, hb]; omega
  have hbR : bR.size = m := by simp [bR, Array.size_extract, hb]; omega
  have haN : aNext.size = m := by rw [IPACore.foldScalarHalves_size, haL, haR, min_self]
  have hbN : bNext.size = m := by rw [IPACore.foldScalarHalves_size, hbL, hbR, min_self]
  rw [innerProd_eq_sum_ipa haN hbN, innerProd_eq_sum_ipa ha hb,
    innerProd_eq_sum_ipa haL hbR, innerProd_eq_sum_ipa haR hbL]
  have hab_split :
      (∑ i : Fin (2 * m), a[i.val]'(by omega) * b[i.val]'(by omega)) =
        (∑ i : Fin m, a[i.val]'(by omega) * b[i.val]'(by omega)) +
        (∑ i : Fin m, a[m + i.val]'(by omega) * b[m + i.val]'(by omega)) := by
    have h2 : 2 * m = m + m := by omega
    let f : Fin (m + m) → F := fun i => a[i.val]'(by omega) * b[i.val]'(by omega)
    have hcast :
        (∑ i : Fin (2 * m), a[i.val]'(by omega) * b[i.val]'(by omega)) =
          ∑ i : Fin (m + m), f i :=
      Fintype.sum_equiv (finCongr h2) _ _ fun _ => rfl
    rw [hcast, Fin.sum_univ_add]
    rfl
  rw [hab_split, Finset.mul_sum, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi_a : i.val < aNext.size := by omega
  have hi_b : i.val < bNext.size := by omega
  change aNext[i.val]'hi_a * bNext[i.val]'hi_b = _
  rw [IPACore.foldScalarHalves_getElem aL aR u uInv hi_a,
    IPACore.foldScalarHalves_getElem bL bR uInv u hi_b]
  simp only [aL, aR, bL, bR, Array.getElem_extract, Nat.zero_add]
  have huinv : u * uInv = 1 := mul_inv_cancel₀ hu
  have huinv' : uInv * u = 1 := inv_mul_cancel₀ hu
  calc
    (u * a[i.val]'(by omega) + uInv * a[m + i.val]'(by omega)) *
        (uInv * b[i.val]'(by omega) + u * b[m + i.val]'(by omega))
        = (u * uInv) * (a[i.val]'(by omega) * b[i.val]'(by omega)) +
          (uInv * u) * (a[m + i.val]'(by omega) * b[m + i.val]'(by omega)) +
          (u * u) * (a[i.val]'(by omega) * b[m + i.val]'(by omega)) +
          (uInv * uInv) * (a[m + i.val]'(by omega) * b[i.val]'(by omega)) := by ring
    _ = a[i.val]'(by omega) * b[i.val]'(by omega) +
        a[m + i.val]'(by omega) * b[m + i.val]'(by omega) +
        u * u * (a[i.val]'(by omega) * b[m + i.val]'(by omega)) +
        uInv * uInv * (a[m + i.val]'(by omega) * b[i.val]'(by omega)) := by
          rw [huinv, huinv', one_mul, one_mul]

private theorem foldScalarHalves_evalsFrom_ipa {F : Type} [FieldModel F]
    (r : Array F) {j : Nat} (hj : j < r.size) (bScale uInvj uj : F) :
    let bCur := (EqPoly.evalsFrom r j).map (bScale * ·)
    let half := 2 ^ (r.size - (j + 1))
    IPACore.foldScalarHalves (bCur.extract 0 half) (bCur.extract half (2 * half)) uInvj uj =
      (EqPoly.evalsFrom r (j + 1)).map ((bScale * (uInvj * (1 - r[j]) + uj * r[j])) * ·) := by
  intro bCur half
  have hsub_sz : (EqPoly.evalsFrom r (j + 1)).size = half := evalsFrom_size_ipa r (j + 1)
  have hb_sz : bCur.size = 2 * half := by
    simp only [bCur, Array.size_map, evalsFrom_size_ipa r j]
    have hpow : r.size - j = (r.size - (j + 1)) + 1 := by omega
    rw [hpow, Nat.pow_succ']
  have hl_sz : (bCur.extract 0 half).size = half := by simp [Array.size_extract, hb_sz]; omega
  have hr_sz : (bCur.extract half (2 * half)).size = half := by
    simp [Array.size_extract, hb_sz]; omega
  apply Array.ext
  · rw [IPACore.foldScalarHalves_size, hl_sz, hr_sz, min_self, Array.size_map, hsub_sz]
  · intro i hi1 hi2
    rw [IPACore.foldScalarHalves_getElem _ _ _ _ hi1]
    simp only [bCur, Array.getElem_extract, Array.getElem_map, Nat.zero_add]
    have hleft_ex := evalsFrom_extract_left_ipa r hj
    have hright_ex := evalsFrom_extract_right_ipa r hj
    have hi_sub : i < half := by simpa [Array.size_map, hsub_sz] using hi2
    have hhalf_lt : half + i < (EqPoly.evalsFrom r j).size := by
      rw [evalsFrom_size_ipa r j]
      have hpow : r.size - j = (r.size - (j + 1)) + 1 := by omega
      rw [hpow, Nat.pow_succ']; omega
    have hi_lt : i < (EqPoly.evalsFrom r j).size := by omega
    have hl_get : (EqPoly.evalsFrom r j)[i]'hi_lt =
        (1 - r[j]) * (EqPoly.evalsFrom r (j + 1))[i]'(by omega) := by
      have hcon := congrArg (fun a : Array F => a.getD i 0) hleft_ex
      rw [getD_of_lt_ipa _ 0 (by simp only [Array.size_extract]; omega),
        getD_of_lt_ipa _ 0 (by simp only [Array.size_map, hsub_sz]; exact hi_sub)] at hcon
      simpa only [Array.getElem_extract, Nat.zero_add, Array.getElem_map] using hcon
    have hr_get : (EqPoly.evalsFrom r j)[half + i]'hhalf_lt =
        r[j] * (EqPoly.evalsFrom r (j + 1))[i]'(by omega) := by
      have hcon := congrArg (fun a : Array F => a.getD i 0) hright_ex
      rw [getD_of_lt_ipa _ 0 (by
          simp only [Array.size_extract, evalsFrom_size_ipa r j]
          have hpow : r.size - j = (r.size - (j + 1)) + 1 := by omega
          rw [hpow, Nat.pow_succ']; omega),
        getD_of_lt_ipa _ 0 (by simp only [Array.size_map, hsub_sz]; exact hi_sub)] at hcon
      simpa only [Array.getElem_extract, Array.getElem_map] using hcon
    change uInvj * (bScale * (EqPoly.evalsFrom r j)[i]'hi_lt) +
        uj * (bScale * (EqPoly.evalsFrom r j)[half + i]'hhalf_lt) = _
    rw [hl_get, hr_get]
    ring

end HalvingAlgebra

/-! ## Section 2: Montgomery `batchInvert` Verification -/

section BatchInvert

private def batchPrefixProd {F : Type} [FieldModel F] (xs : Array F) : Nat → F
  | 0 => 1
  | i + 1 =>
    let xi := xs.getD i 0
    if xi == 0 then batchPrefixProd xs i else batchPrefixProd xs i * xi

private theorem batchPrefixProd_ne_zero {F : Type} [FieldModel F] (xs : Array F) (k : Nat) :
    batchPrefixProd xs k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih =>
      unfold batchPrefixProd
      dsimp only
      split_ifs with h
      · exact ih
      · have hk : xs.getD k 0 ≠ 0 := fun hz => h (by rw [hz]; exact beq_self_eq_true (0 : F))
        exact mul_ne_zero ih hk

private theorem batchInvertPrefix_spec {F : Type} [FieldModel F] (xs : Array F) (i : Nat)
    (hi_le : i ≤ xs.size) (prefixes : Array F)
    (hpsz : prefixes.size = i)
    (hpget : ∀ j (hj : j < i), prefixes[j]'(hpsz ▸ hj) = batchPrefixProd xs j) :
    let res := batchInvertPrefix xs i (batchPrefixProd xs i) prefixes
    res.1 = batchPrefixProd xs xs.size ∧
    ∃ hsz : res.2.size = xs.size,
      ∀ j (hj : j < xs.size), res.2[j]'(hsz ▸ hj) = batchPrefixProd xs j := by
  generalize hn : xs.size - i = n
  induction n generalizing i prefixes with
  | zero =>
      have heq : i = xs.size := by omega
      subst heq
      have hnot : ¬ xs.size < xs.size := lt_irrefl _
      unfold batchInvertPrefix
      simp only [hnot, ↓reduceDIte]
      exact ⟨trivial, hpsz, hpget⟩
  | succ n ih =>
      have hilt : i < xs.size := by omega
      rw [batchInvertPrefix]
      simp only [hilt, ↓reduceDIte]
      have hget : xs[i] = xs.getD i 0 := (getD_of_lt_ipa xs 0 hilt).symm
      have hpsz' : (prefixes.push (batchPrefixProd xs i)).size = i + 1 := by simp [hpsz]
      have hpget' : ∀ j (hj : j < i + 1),
          (prefixes.push (batchPrefixProd xs i))[j]'(hpsz' ▸ hj) = batchPrefixProd xs j := by
        intro j hj
        by_cases hji : j < i
        · rw [Array.getElem_push_lt (hpsz ▸ hji)]
          exact hpget j hji
        · have hjeq : j = i := by omega
          subst j
          rw [Array.getElem_push]
          split_ifs with hlt
          · omega
          · rfl
      have hacc :
          (if xs[i] == 0 then batchPrefixProd xs i else batchPrefixProd xs i * xs[i]) =
            batchPrefixProd xs (i + 1) := by
        rw [hget]; rfl
      have hstep :
          batchInvertPrefix xs (i + 1)
            (if xs[i] == 0 then batchPrefixProd xs i else batchPrefixProd xs i * xs[i])
            (prefixes.push (batchPrefixProd xs i)) =
          batchInvertPrefix xs (i + 1) (batchPrefixProd xs (i + 1))
            (prefixes.push (batchPrefixProd xs i)) := by rw [hacc]
      have hrec := ih (i + 1) (by omega) (prefixes.push (batchPrefixProd xs i)) hpsz' hpget' (by omega)
      dsimp only at hrec
      rcases hrec with ⟨h1, h2, h3⟩
      refine ⟨by rw [hstep]; exact h1, by rw [hstep]; exact h2, fun j hj => ?_⟩
      rw [← getD_of_lt_ipa _ 0 (by rw [hstep]; exact h2 ▸ hj), hstep,
        getD_of_lt_ipa _ 0 (h2 ▸ hj)]
      exact h3 j hj

private theorem batchInvertSuffix_spec {F : Type} [FieldModel F] (xs prefixes : Array F)
    (hpsz : prefixes.size = xs.size)
    (hpget : ∀ j (hj : j < xs.size), prefixes[j]'(hpsz ▸ hj) = batchPrefixProd xs j)
    (rem : Nat) (hrem : rem ≤ xs.size) (out : Array F)
    (hosz : out.size = xs.size)
    (holo : ∀ j (hj : j < rem), out[j]'(by omega) = 0)
    (hohi : ∀ j (hj : j < xs.size), rem ≤ j → out[j]'(by omega) = (xs[j])⁻¹) :
    let res := batchInvertSuffix xs prefixes rem (batchPrefixProd xs rem)⁻¹ out
    ∃ hsz : res.size = xs.size,
      ∀ j (hj : j < xs.size), res[j]'(by omega) = (xs[j])⁻¹ := by
  induction rem generalizing out with
  | zero =>
      dsimp only
      have hbase : batchInvertSuffix xs prefixes 0 (batchPrefixProd xs 0)⁻¹ out = out := by
        rw [batchInvertSuffix.eq_1]
      refine ⟨by rw [hbase]; exact hosz, fun j hj => ?_⟩
      rw [← getD_of_lt_ipa _ 0 (by rw [hbase]; omega), hbase,
        getD_of_lt_ipa _ 0 (by omega)]
      exact hohi j hj (Nat.zero_le j)
  | succ i ih =>
      have hilt : i < xs.size := by omega
      have hxi : xs.getD i 0 = xs[i] := getD_of_lt_ipa xs 0 hilt
      by_cases hz : xs[i] = 0
      · have hzb : (xs.getD i 0 == 0) = true := by rw [hxi, hz]; exact beq_self_eq_true (0 : F)
        have hstep : batchPrefixProd xs (i + 1) = batchPrefixProd xs i := by
          rw [batchPrefixProd.eq_2]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hzb)]
        have hrec_eq :
            batchInvertSuffix xs prefixes (i + 1) (batchPrefixProd xs (i + 1))⁻¹ out =
            batchInvertSuffix xs prefixes i (batchPrefixProd xs i)⁻¹ out := by
          rw [batchInvertSuffix.eq_2]
          dsimp only
          rw [ite_eq_left_of_eq_true _ _ (eq_true hzb), hstep]
        obtain ⟨hsz, hget⟩ := ih (by omega) out hosz (fun j hj => holo j (by omega))
          (fun j hj hge => by
            by_cases hji : j = i
            · subst j
              rw [holo _ (by omega), hz, inv_zero]
            · exact hohi j hj (by omega))
        refine ⟨by rw [hrec_eq]; exact hsz, fun j hj => ?_⟩
        rw [← getD_of_lt_ipa _ 0 (by rw [hrec_eq]; omega), hrec_eq, getD_of_lt_ipa _ 0 (by omega)]
        exact hget j hj
      · have hzb : (xs.getD i 0 == 0) = false := by rw [hxi]; exact beq_false_of_ne hz
        have hpi : prefixes.getD i 0 = batchPrefixProd xs i := by
          rw [getD_of_lt_ipa prefixes 0 (hpsz ▸ hilt)]
          exact hpget i hilt
        have hstep : batchPrefixProd xs (i + 1) = batchPrefixProd xs i * xs[i] := by
          rw [batchPrefixProd.eq_2]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hzb]; decide)), hxi]
        have hneP : batchPrefixProd xs i ≠ 0 := batchPrefixProd_ne_zero xs i
        have hinvXi : (batchPrefixProd xs (i + 1))⁻¹ * prefixes.getD i 0 = (xs[i])⁻¹ := by
          rw [hstep, hpi, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hneP, mul_one]
        have hinvAcc : (batchPrefixProd xs (i + 1))⁻¹ * xs.getD i 0 = (batchPrefixProd xs i)⁻¹ := by
          rw [hstep, hxi, mul_inv_rev, mul_comm (xs[i])⁻¹, mul_assoc, inv_mul_cancel₀ hz, mul_one]
        have hi_out : i < out.size := hosz ▸ hilt
        have hosz' : (out.set i (xs[i])⁻¹).size = xs.size := by simp [hosz]
        have hrec_eq :
            batchInvertSuffix xs prefixes (i + 1) (batchPrefixProd xs (i + 1))⁻¹ out =
            batchInvertSuffix xs prefixes i (batchPrefixProd xs i)⁻¹ (out.set i (xs[i])⁻¹) := by
          rw [batchInvertSuffix.eq_2]
          dsimp only
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hzb]; decide))]
          simp only [hi_out, ↓reduceDIte, hinvXi, hinvAcc]
        obtain ⟨hsz, hget⟩ := ih (by omega) (out.set i (xs[i])⁻¹) hosz'
          (fun j hj => by
            rw [Array.getElem_set_ne hi_out (by omega) (by omega)]
            exact holo j (by omega))
          (fun j hj hge => by
            by_cases hji : j = i
            · subst j; simp
            · rw [Array.getElem_set_ne hi_out (by omega) (Ne.symm hji)]
              exact hohi j hj (by omega))
        refine ⟨by rw [hrec_eq]; exact hsz, fun j hj => ?_⟩
        rw [← getD_of_lt_ipa _ 0 (by rw [hrec_eq]; omega), hrec_eq, getD_of_lt_ipa _ 0 (by omega)]
        exact hget j hj

/-- Output array of `batchInvert` has the exact same length as `xs`. -/
theorem batchInvert_size {F : Type} [FieldModel F] (xs : Array F) :
    (batchInvert xs).size = xs.size := by
  unfold batchInvert
  have hpref := batchInvertPrefix_spec xs 0 (Nat.zero_le _) (Array.emptyWithCapacity xs.size)
    rfl (fun j hj => by omega)
  dsimp only at hpref
  obtain ⟨htot, hpsz, hpget⟩ := hpref
  set p := batchInvertPrefix xs 0 (batchPrefixProd xs 0) (Array.emptyWithCapacity xs.size)
  have hsuf := batchInvertSuffix_spec xs p.2 hpsz hpget xs.size (le_refl _)
    (Array.replicate xs.size 0) (Array.size_replicate ..)
    (fun j hj => Array.getElem_replicate ..)
    (fun j hj hge => by omega)
  obtain ⟨hsz, _⟩ := hsuf
  change (batchInvertSuffix xs p.2 xs.size p.1⁻¹ (Array.replicate xs.size 0)).size = xs.size
  rw [htot]
  exact hsz

/-- Every entry `(batchInvert xs)[i]` equals `(xs[i])⁻¹` (mapping `0 ↦ 0`). -/
theorem batchInvert_getElem {F : Type} [FieldModel F] (xs : Array F) {i : Nat} (hi : i < xs.size) :
    (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) = (xs[i])⁻¹ := by
  unfold batchInvert
  have hpref := batchInvertPrefix_spec xs 0 (Nat.zero_le _) (Array.emptyWithCapacity xs.size)
    rfl (fun j hj => by omega)
  dsimp only at hpref
  obtain ⟨htot, hpsz, hpget⟩ := hpref
  set p := batchInvertPrefix xs 0 (batchPrefixProd xs 0) (Array.emptyWithCapacity xs.size)
  have hsuf := batchInvertSuffix_spec xs p.2 hpsz hpget xs.size (le_refl _)
    (Array.replicate xs.size 0) (Array.size_replicate ..)
    (fun j hj => Array.getElem_replicate ..)
    (fun j hj hge => by omega)
  obtain ⟨hsz, hget⟩ := hsuf
  have hget' := hget i hi
  change (batchInvertSuffix xs p.2 xs.size p.1⁻¹ (Array.replicate xs.size 0))[i]'_ = (xs[i])⁻¹
  simp_rw [htot]
  exact hget'

/-- Complete specification of Montgomery `batchInvert`: preserves length and computes `(xs[i])⁻¹`
for every element (with `0 ↦ 0`). -/
theorem batchInvert_spec {F : Type} [FieldModel F] (xs : Array F) :
    (batchInvert xs).size = xs.size ∧
    (∀ i (hi : i < xs.size),
      (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) = (xs[i])⁻¹) ∧
    (∀ i (hi : i < xs.size), xs[i] = 0 →
      (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) = 0) :=
  ⟨batchInvert_size xs,
   fun i hi => batchInvert_getElem xs hi,
   fun i hi hz => by rw [batchInvert_getElem xs hi, hz, inv_zero]⟩

theorem batchInvert_getElem_ne_zero {F : Type} [FieldModel F] {xs : Array F} {i : Nat}
    (hi : i < xs.size) (hne : xs[i] ≠ 0) :
    (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) ≠ 0 := by
  rw [batchInvert_getElem xs hi]
  exact inv_ne_zero hne

theorem batchInvert_mul_cancel {F : Type} [FieldModel F] {xs : Array F} {i : Nat}
    (hi : i < xs.size) (hne : xs[i] ≠ 0) :
    xs[i] * (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) = 1 := by
  rw [batchInvert_getElem xs hi]
  exact mul_inv_cancel₀ hne

end BatchInvert

/-! ## Section 3: `foldGenScalars` and `computeFinalB` Verification -/

section ScalarFolding

private def foldGenStep {F : Type} [PrimeField F] (uInvj uj : F) (acc : Array F) : Array F :=
  acc.foldl (init := Array.emptyWithCapacity (acc.size * 2)) fun out x =>
    (out.push (x * uInvj)).push (x * uj)

private theorem foldGenStep_toList {F : Type} [FieldModel F] (uInvj uj : F) (acc : Array F) :
    (foldGenStep uInvj uj acc).toList =
      acc.toList.flatMap (fun x => [x * uInvj, x * uj]) := by
  have hfold : ∀ (l : List F) (init : Array F),
      (l.foldl (fun out x => (out.push (x * uInvj)).push (x * uj)) init).toList =
        init.toList ++ l.flatMap (fun x => [x * uInvj, x * uj]) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, List.flatMap_cons]
        rw [ih ((init.push (x * uInvj)).push (x * uj)), Array.toList_push, Array.toList_push,
          List.append_assoc, List.append_assoc]
        simp
  unfold foldGenStep
  rw [← Array.foldl_toList, hfold]
  simp

private theorem foldGenStep_size {F : Type} [FieldModel F] (uInvj uj : F) (acc : Array F) :
    (foldGenStep uInvj uj acc).size = 2 * acc.size := by
  have hlen := congrArg List.length (foldGenStep_toList uInvj uj acc)
  simp only [Array.length_toList] at hlen
  rw [hlen, List.length_flatMap]
  have h2 : acc.toList.map (fun x => ([x * uInvj, x * uj] : List F).length) =
      List.replicate acc.toList.length 2 := by
    induction acc.toList with
    | nil => simp
    | cons x xs ih =>
        rw [List.map_cons, show ([x * uInvj, x * uj] : List F).length = 2 from rfl, ih]
        rfl
  rw [h2, List.sum_replicate, smul_eq_mul, Array.length_toList, Nat.mul_comm]

private theorem foldGenStep_getElem_even {F : Type} [FieldModel F] (uInvj uj : F) (acc : Array F)
    {p : Nat} (hp : p < acc.size) :
    (foldGenStep uInvj uj acc)[2 * p]'(by rw [foldGenStep_size]; omega) = acc[p] * uInvj := by
  have hget : ∀ (l : List F) (p : Nat) (hp : p < l.length),
      (l.flatMap (fun x => [x * uInvj, x * uj]))[2 * p]'(by
        have hlen : (l.flatMap (fun x => [x * uInvj, x * uj])).length = 2 * l.length := by
          induction l with
          | nil => simp
          | cons _ _ ih => simp [List.flatMap_cons]; omega
        omega) = l[p] * uInvj := by
    intro l
    induction l with
    | nil => intro p hp; simp at hp
    | cons x xs ih =>
        intro p hp
        cases p with
        | zero => simp
        | succ p =>
            simp only [List.flatMap_cons, List.cons_append, List.getElem_cons_succ,
              show 2 * (p + 1) = (2 * p + 1) + 1 by omega]
            exact ih p (by simpa using hp)
  have h1 := hget acc.toList p (by simpa using hp)
  have hl : (foldGenStep uInvj uj acc)[2 * p]'(by rw [foldGenStep_size]; omega) =
      (foldGenStep uInvj uj acc).toList[2 * p]'(by
        rw [Array.length_toList, foldGenStep_size]; omega) := rfl
  have hopt := congrArg (fun l : List F => l[2 * p]?) (foldGenStep_toList uInvj uj acc)
  have hlt1 : 2 * p < (foldGenStep uInvj uj acc).toList.length := by
    rw [Array.length_toList, foldGenStep_size]; omega
  have hlt2 : 2 * p < (acc.toList.flatMap (fun x => [x * uInvj, x * uj])).length := by
    rw [← foldGenStep_toList]; exact hlt1
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hopt
  exact hl.trans ((Option.some.inj hopt).trans h1)

private theorem foldGenStep_getElem_odd {F : Type} [FieldModel F] (uInvj uj : F) (acc : Array F)
    {p : Nat} (hp : p < acc.size) :
    (foldGenStep uInvj uj acc)[2 * p + 1]'(by rw [foldGenStep_size]; omega) = acc[p] * uj := by
  have hget : ∀ (l : List F) (p : Nat) (hp : p < l.length),
      (l.flatMap (fun x => [x * uInvj, x * uj]))[2 * p + 1]'(by
        have hlen : (l.flatMap (fun x => [x * uInvj, x * uj])).length = 2 * l.length := by
          induction l with
          | nil => simp
          | cons _ _ ih => simp [List.flatMap_cons]; omega
        omega) = l[p] * uj := by
    intro l
    induction l with
    | nil => intro p hp; simp at hp
    | cons x xs ih =>
        intro p hp
        cases p with
        | zero => simp
        | succ p =>
            simp only [List.flatMap_cons, List.cons_append, List.getElem_cons_succ,
              show 2 * (p + 1) + 1 = (2 * p + 1 + 1) + 1 by omega]
            exact ih p (by simpa using hp)
  have h1 := hget acc.toList p (by simpa using hp)
  have hl : (foldGenStep uInvj uj acc)[2 * p + 1]'(by rw [foldGenStep_size]; omega) =
      (foldGenStep uInvj uj acc).toList[2 * p + 1]'(by
        rw [Array.length_toList, foldGenStep_size]; omega) := rfl
  have hopt := congrArg (fun l : List F => l[2 * p + 1]?) (foldGenStep_toList uInvj uj acc)
  have hlt1 : 2 * p + 1 < (foldGenStep uInvj uj acc).toList.length := by
    rw [Array.length_toList, foldGenStep_size]; omega
  have hlt2 : 2 * p + 1 < (acc.toList.flatMap (fun x => [x * uInvj, x * uj])).length := by
    rw [← foldGenStep_toList]; exact hlt1
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hopt
  exact hl.trans ((Option.some.inj hopt).trans h1)

private theorem foldGenStep_map_mul {F : Type} [FieldModel F] (c uInvj uj : F) (acc : Array F) :
    foldGenStep uInvj uj (acc.map (c * ·)) = (foldGenStep uInvj uj acc).map (c * ·) := by
  apply Array.toList_inj.mp
  rw [foldGenStep_toList, Array.toList_map, Array.toList_map, foldGenStep_toList,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext x
  simp [mul_assoc]

private theorem foldGenStep_append {F : Type} [FieldModel F] (uInvj uj : F) (a b : Array F) :
    foldGenStep uInvj uj (a ++ b) = foldGenStep uInvj uj a ++ foldGenStep uInvj uj b := by
  apply Array.toList_inj.mp
  rw [Array.toList_append, foldGenStep_toList, foldGenStep_toList, foldGenStep_toList,
    Array.toList_append, List.flatMap_append]

private theorem foldGenScalarsLoop_eq_step {F : Type} [FieldModel F] (u uInv : Array F) (j : Nat)
    (hj : j < min u.size uInv.size) (acc : Array F) :
    foldGenScalarsLoop u uInv j acc =
      foldGenScalarsLoop u uInv (j + 1) (foldGenStep uInv[j] u[j] acc) := by
  rw [foldGenScalarsLoop]
  simp only [hj, ↓reduceDIte]
  rfl

theorem foldGenScalarsLoop_size {F : Type} [FieldModel F] (u uInv : Array F) (j : Nat)
    (hj : j ≤ min u.size uInv.size) (acc : Array F) :
    (foldGenScalarsLoop u uInv j acc).size = acc.size * 2 ^ (min u.size uInv.size - j) := by
  generalize hn : min u.size uInv.size - j = n
  induction n generalizing j acc with
  | zero =>
      have hnot : ¬ j < min u.size uInv.size := by omega
      unfold foldGenScalarsLoop
      simp [hnot]
  | succ n ih =>
      have hlt : j < min u.size uInv.size := by omega
      rw [foldGenScalarsLoop_eq_step u uInv j hlt acc,
        ih (j + 1) (by omega) (foldGenStep uInv[j] u[j] acc) (by omega),
        foldGenStep_size, Nat.pow_succ']
      ring

/-- Output of `foldGenScalars` has length `2 ^ min u.size uInv.size`. -/
theorem foldGenScalars_size {F : Type} [FieldModel F] (z1 : F) (u uInv : Array F) :
    (foldGenScalars z1 u uInv).size = 2 ^ min u.size uInv.size := by
  unfold foldGenScalars
  rw [foldGenScalarsLoop_size u uInv 0 (Nat.zero_le _) #[z1]]
  simp

theorem foldGenScalars_size_of_eq {F : Type} [FieldModel F] (z1 : F) {u uInv : Array F}
    (hsz : u.size = uInv.size) :
    (foldGenScalars z1 u uInv).size = 2 ^ u.size := by
  rw [foldGenScalars_size, hsz, min_self]

private theorem foldGenScalarsLoop_map_mul {F : Type} [FieldModel F] (c : F)
    (u uInv : Array F) (j : Nat) (acc : Array F) :
    foldGenScalarsLoop u uInv j (acc.map (c * ·)) =
      (foldGenScalarsLoop u uInv j acc).map (c * ·) := by
  generalize hn : min u.size uInv.size - j = n
  induction n generalizing j acc with
  | zero =>
      have hnot : ¬ j < min u.size uInv.size := by omega
      unfold foldGenScalarsLoop
      simp [hnot]
  | succ n ih =>
      have hlt : j < min u.size uInv.size := by omega
      rw [foldGenScalarsLoop_eq_step u uInv j hlt, foldGenScalarsLoop_eq_step u uInv j hlt,
        foldGenStep_map_mul, ih (j + 1) _ (by omega)]

theorem foldGenScalars_map_mul {F : Type} [FieldModel F] (z1 c : F) (u uInv : Array F) :
    foldGenScalars (c * z1) u uInv = (foldGenScalars z1 u uInv).map (c * ·) := by
  unfold foldGenScalars
  have hmap : #[c * z1] = (#[z1] : Array F).map (c * ·) := by simp
  rw [hmap, foldGenScalarsLoop_map_mul]

private theorem foldGenScalarsLoop_append {F : Type} [FieldModel F] (u uInv : Array F) (j : Nat)
    (a b : Array F) :
    foldGenScalarsLoop u uInv j (a ++ b) =
      foldGenScalarsLoop u uInv j a ++ foldGenScalarsLoop u uInv j b := by
  generalize hn : min u.size uInv.size - j = n
  induction n generalizing j a b with
  | zero =>
      have hnot : ¬ j < min u.size uInv.size := by omega
      unfold foldGenScalarsLoop
      simp [hnot]
  | succ n ih =>
      have hlt : j < min u.size uInv.size := by omega
      rw [foldGenScalarsLoop_eq_step u uInv j hlt, foldGenScalarsLoop_eq_step u uInv j hlt,
        foldGenScalarsLoop_eq_step u uInv j hlt, foldGenStep_append, ih (j + 1) _ _ (by omega)]

private theorem foldGenScalarsLoop_shift {F : Type} [FieldModel F]
    (u0 uInv0 : F) (u uInv : Array F) (j : Nat) (acc : Array F) :
    foldGenScalarsLoop (#[u0] ++ u) (#[uInv0] ++ uInv) (j + 1) acc =
      foldGenScalarsLoop u uInv j acc := by
  generalize hn : min u.size uInv.size - j = n
  induction n generalizing j acc with
  | zero =>
      have hnot1 : ¬ j + 1 < min (#[u0] ++ u).size (#[uInv0] ++ uInv).size := by
        simp only [Array.size_append, List.size_toArray, List.length_singleton]; omega
      have hnot2 : ¬ j < min u.size uInv.size := by omega
      rw [foldGenScalarsLoop, foldGenScalarsLoop]
      simp only [hnot1, hnot2, ↓reduceDIte]
  | succ n ih =>
      have hlt2 : j < min u.size uInv.size := by omega
      have hlt1 : j + 1 < min (#[u0] ++ u).size (#[uInv0] ++ uInv).size := by
        simp only [Array.size_append, List.size_toArray, List.length_singleton]; omega
      rw [foldGenScalarsLoop_eq_step _ _ (j + 1) hlt1, foldGenScalarsLoop_eq_step _ _ j hlt2]
      have hu : (#[u0] ++ u)[j + 1] = u[j] := by
        rw [Array.getElem_append_right (by simp)]
        simp
      have huInv : (#[uInv0] ++ uInv)[j + 1] = uInv[j] := by
        rw [Array.getElem_append_right (by simp)]
        simp
      rw [hu, huInv]
      exact ih (j + 1) _ (by omega)

theorem foldGenScalars_cons {F : Type} [FieldModel F] (z1 u0 uInv0 : F) (u uInv : Array F) :
    foldGenScalars z1 (#[u0] ++ u) (#[uInv0] ++ uInv) =
      foldGenScalars (z1 * uInv0) u uInv ++ foldGenScalars (z1 * u0) u uInv := by
  unfold foldGenScalars
  have hlt : 0 < min (#[u0] ++ u).size (#[uInv0] ++ uInv).size := by
    simp only [Array.size_append, List.size_toArray, List.length_singleton]; omega
  rw [foldGenScalarsLoop_eq_step _ _ 0 hlt #[z1]]
  have hstep : foldGenStep (#[uInv0] ++ uInv)[0] (#[u0] ++ u)[0] #[z1] =
      #[z1 * uInv0] ++ #[z1 * u0] := by
    apply Array.toList_inj.mp
    rw [foldGenStep_toList]
    simp
  rw [hstep, foldGenScalarsLoop_append,
    foldGenScalarsLoop_shift u0 uInv0 u uInv 0 #[z1 * uInv0],
    foldGenScalarsLoop_shift u0 uInv0 u uInv 0 #[z1 * u0]]

private theorem foldGenScalarsLoop_getElem_aux {F : Type} [FieldModel F] (z1 : F)
    (u uInv : Array F) (k : Nat) (hk : k ≤ min u.size uInv.size)
    (acc : Array F) (hacc_sz : acc.size = 2 ^ k)
    (hacc_get : ∀ p (hp : p < 2 ^ k), acc[p]'(hacc_sz ▸ hp) =
      z1 * ∏ t : Fin k, (if p.testBit (k - 1 - t.val) then u[t.val]'(by omega)
        else uInv[t.val]'(by omega)))
    {idx : Nat} (hidx : idx < 2 ^ min u.size uInv.size) :
    (foldGenScalarsLoop u uInv k acc)[idx]'(by
      rw [foldGenScalarsLoop_size u uInv k hk acc, hacc_sz, ← Nat.pow_add,
        Nat.add_sub_cancel' hk]; exact hidx) =
      z1 * ∏ t : Fin (min u.size uInv.size),
        (if idx.testBit (min u.size uInv.size - 1 - t.val) then u[t.val]'(by omega)
          else uInv[t.val]'(by omega)) := by
  have aux : ∀ n k (hk : k ≤ min u.size uInv.size) (_hn : min u.size uInv.size - k = n)
      (acc : Array F) (hacc_sz : acc.size = 2 ^ k)
      (_hacc_get : ∀ p (hp : p < 2 ^ k), acc[p]'(by omega) =
        z1 * ∏ t : Fin k, (if p.testBit (k - 1 - t.val) then u[t.val]'(by omega)
          else uInv[t.val]'(by omega))),
      (foldGenScalarsLoop u uInv k acc)[idx]'(by
        rw [foldGenScalarsLoop_size u uInv k hk acc, hacc_sz, ← Nat.pow_add,
          Nat.add_sub_cancel' hk]; exact hidx) =
        z1 * ∏ t : Fin (min u.size uInv.size),
          (if idx.testBit (min u.size uInv.size - 1 - t.val) then u[t.val]'(by omega)
            else uInv[t.val]'(by omega)) := by
    intro n
    induction n with
    | zero =>
        intro k hk hn acc hacc_sz hacc_get
        have hkeq : k = min u.size uInv.size := by omega
        have hnot : ¬ k < min u.size uInv.size := by omega
        have hloop : foldGenScalarsLoop u uInv k acc = acc := by
          rw [foldGenScalarsLoop]; simp only [hnot, ↓reduceDIte]
        rw [← getD_of_lt_ipa _ 0 (by rw [foldGenScalarsLoop_size u uInv k hk acc, hacc_sz, ← Nat.pow_add, Nat.add_sub_cancel' hk]; exact hidx),
          hloop, getD_of_lt_ipa _ 0 (by simpa [hacc_sz, hkeq] using hidx)]
        rw [hacc_get idx (by simpa [hkeq] using hidx)]
        congr 1
        exact Fintype.prod_equiv (finCongr hkeq) _ _ fun x => by simp only [hkeq]; rfl
    | succ n ih =>
        intro k hk hn acc hacc_sz hacc_get
        have hlt : k < min u.size uInv.size := by omega
        have hstep := foldGenScalarsLoop_eq_step u uInv k hlt acc
        have hnext_sz : (foldGenStep uInv[k] u[k] acc).size = 2 ^ (k + 1) := by
          rw [foldGenStep_size, hacc_sz, Nat.pow_succ']
        have hrec := ih (k + 1) (by omega) (by omega) (foldGenStep uInv[k] u[k] acc) hnext_sz (by
          intro p hp
          have hp_half : p / 2 < 2 ^ k := by rw [Nat.pow_succ'] at hp; omega
          have hdiv_bit : ∀ t : Nat, (p / 2).testBit t = p.testBit (t + 1) := by
            intro t
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
              Nat.div_div_eq_div_mul, Nat.pow_succ']
          have hprod_split :
              (∏ t : Fin (k + 1),
                if p.testBit (k + 1 - 1 - t.val) then u[t.val]'(by omega) else uInv[t.val]'(by omega)) =
              (∏ t : Fin k,
                if (p / 2).testBit (k - 1 - t.val) then u[t.val]'(by omega) else uInv[t.val]'(by omega)) *
                (if p.testBit 0 then u[k] else uInv[k]) := by
            rw [Fin.prod_univ_castSucc]
            congr 1
            · refine Finset.prod_congr rfl fun t _ => ?_
              simp only [Fin.val_castSucc]
              have hsub : k + 1 - 1 - t.val = (k - 1 - t.val) + 1 := by omega
              rw [hsub, ← hdiv_bit]
            · simp [Fin.val_last]
          have hsz_step : (foldGenStep uInv[k] u[k] acc).size = 2 ^ (k + 1) := hnext_sz
          by_cases hmod : p % 2 = 0
          · have hpeq : p = 2 * (p / 2) := by omega
            have hbit0 : p.testBit 0 = false := by
              rw [Nat.testBit_zero]; simp [hmod]
            have hget_even : (foldGenStep uInv[k] u[k] acc)[p]'(by rw [hsz_step]; exact hp) =
                acc[p / 2]'(hacc_sz ▸ hp_half) * uInv[k] := by
              rw [← getD_of_lt_ipa _ 0 (by rw [hsz_step]; exact hp),
                congrArg (fun idx => (foldGenStep uInv[k] u[k] acc).getD idx 0) hpeq,
                getD_of_lt_ipa _ 0 (by rw [hsz_step, Nat.pow_succ'] at ⊢; rw [Nat.pow_succ'] at hp; omega)]
              exact foldGenStep_getElem_even uInv[k] u[k] acc (hacc_sz ▸ hp_half)
            rw [hget_even, hacc_get (p / 2) hp_half, mul_assoc, hprod_split, hbit0]
            simp only [Bool.false_eq_true, ↓reduceIte]
          · have hmod1 : p % 2 = 1 := by omega
            have hpeq : p = 2 * (p / 2) + 1 := by omega
            have hbit0 : p.testBit 0 = true := by
              rw [Nat.testBit_zero]; simp [hmod1]
            have hget_odd : (foldGenStep uInv[k] u[k] acc)[p]'(by rw [hsz_step]; exact hp) =
                acc[p / 2]'(hacc_sz ▸ hp_half) * u[k] := by
              rw [← getD_of_lt_ipa _ 0 (by rw [hsz_step]; exact hp),
                congrArg (fun idx => (foldGenStep uInv[k] u[k] acc).getD idx 0) hpeq,
                getD_of_lt_ipa _ 0 (by rw [hsz_step, Nat.pow_succ'] at ⊢; rw [Nat.pow_succ'] at hp; omega)]
              exact foldGenStep_getElem_odd uInv[k] u[k] acc (hacc_sz ▸ hp_half)
            rw [hget_odd, hacc_get (p / 2) hp_half, mul_assoc, hprod_split, hbit0]
            simp only [↓reduceIte])
        rw [← getD_of_lt_ipa _ 0 (by rw [foldGenScalarsLoop_size u uInv k hk acc, hacc_sz, ← Nat.pow_add, Nat.add_sub_cancel' hk]; exact hidx),
          hstep,
          getD_of_lt_ipa _ 0 (by rw [foldGenScalarsLoop_size u uInv (k + 1) (by omega), hnext_sz, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]; exact hidx)]
        exact hrec
  exact aux (min u.size uInv.size - k) k hk rfl acc hacc_sz (fun p hp => hacc_get p hp)

/-- Exact MSB-first generator scalar formula for `foldGenScalars`:
`(foldGenScalars z1 u uInv)[idx] = z1 * ∏_{t < k} (if idx.testBit (k - 1 - t) then u[t] else uInv[t])`. -/
theorem foldGenScalars_getElem {F : Type} [FieldModel F] (z1 : F)
    {u uInv : Array F} {k : Nat} (hu : u.size = k) (huInv : uInv.size = k)
    {idx : Nat} (hidx : idx < 2 ^ k) :
    (foldGenScalars z1 u uInv)[idx]'(by rw [foldGenScalars_size, hu, huInv, min_self]; exact hidx) =
      z1 * ∏ t : Fin k, (if idx.testBit (k - 1 - t.val) then u[t.val] else uInv[t.val]) := by
  have hmin : min u.size uInv.size = k := by omega
  have h := foldGenScalarsLoop_getElem_aux z1 u uInv 0 (Nat.zero_le _) #[z1] rfl
    (fun p hp => by
      have hp0 : p = 0 := by omega
      subst hp0; simp)
    (hmin ▸ hidx)
  rw [← getD_of_lt_ipa (foldGenScalars z1 u uInv) 0 (by rw [foldGenScalars_size, hu, huInv, min_self]; exact hidx),
    show foldGenScalars z1 u uInv = foldGenScalarsLoop u uInv 0 #[z1] from rfl,
    getD_of_lt_ipa _ 0 (by rw [foldGenScalarsLoop_size u uInv 0 (Nat.zero_le _) #[z1]]; simpa [hmin] using hidx),
    h]
  congr 1
  exact Fintype.prod_equiv (finCongr hmin) _ _ fun x => by simp only [hmin]; rfl

private theorem computeFinalBLoop_acc {F : Type} [FieldModel F]
    (rPoint u uInv : Array F) (j : Nat) (acc s : F) :
    computeFinalBLoop rPoint u uInv j (acc * s) =
      acc * computeFinalBLoop rPoint u uInv j s := by
  generalize hn : min rPoint.size (min u.size uInv.size) - j = n
  induction n generalizing j s with
  | zero =>
      have hnot : ¬ j < min rPoint.size (min u.size uInv.size) := by omega
      unfold computeFinalBLoop
      simp [hnot]
  | succ n ih =>
      have hlt : j < min rPoint.size (min u.size uInv.size) := by omega
      rw [computeFinalBLoop, computeFinalBLoop]
      simp only [hlt, ↓reduceDIte]
      rw [mul_assoc, ih (j + 1) (s * (uInv[j] * (1 - rPoint[j]) + u[j] * rPoint[j])) (by omega)]

private theorem computeFinalBLoop_eq_prod_ico {F : Type} [FieldModel F]
    (rPoint u uInv : Array F) (j : Nat) :
    computeFinalBLoop rPoint u uInv j 1 =
      ∏ t ∈ Finset.Ico j (min rPoint.size (min u.size uInv.size)),
        (uInv.getD t 0 * (1 - rPoint.getD t 0) + u.getD t 0 * rPoint.getD t 0) := by
  generalize hn : min rPoint.size (min u.size uInv.size) - j = n
  induction n generalizing j with
  | zero =>
      have hle : min rPoint.size (min u.size uInv.size) ≤ j := by omega
      have hnot : ¬ j < min rPoint.size (min u.size uInv.size) := by omega
      unfold computeFinalBLoop
      simp [hnot, Finset.Ico_eq_empty_of_le hle]
  | succ n ih =>
      have hlt : j < min rPoint.size (min u.size uInv.size) := by omega
      rw [computeFinalBLoop]
      simp only [hlt, ↓reduceDIte, one_mul]
      rw [← mul_one (uInv[j] * (1 - rPoint[j]) + u[j] * rPoint[j]),
        computeFinalBLoop_acc, ih (j + 1) (by omega),
        Finset.prod_eq_prod_Ico_succ_bot hlt,
        getD_of_lt_ipa uInv 0 (by omega),
        getD_of_lt_ipa u 0 (by omega),
        getD_of_lt_ipa rPoint 0 (by omega)]

/-- Exact product formula for `computeFinalB`:
`computeFinalB rPoint u uInv = ∏_{j < min |r| (min |u| |uInv|)} (uInv[j]*(1 - r[j]) + u[j]*r[j])`. -/
theorem computeFinalB_eq {F : Type} [FieldModel F] (rPoint u uInv : Array F) :
    computeFinalB rPoint u uInv =
      ∏ j : Fin (min rPoint.size (min u.size uInv.size)),
        (uInv[j.val]'(by omega) * (1 - rPoint[j.val]'(by omega)) +
          u[j.val]'(by omega) * rPoint[j.val]'(by omega)) := by
  unfold computeFinalB
  rw [computeFinalBLoop_eq_prod_ico, Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [getD_of_lt_ipa uInv 0 (by omega), getD_of_lt_ipa rPoint 0 (by omega),
    getD_of_lt_ipa u 0 (by omega)]

theorem computeFinalB_eq_of_eq {F : Type} [FieldModel F] {k : Nat}
    {rPoint u uInv : Array F} (hr : rPoint.size = k) (hu : u.size = k) (huInv : uInv.size = k) :
    computeFinalB rPoint u uInv =
      ∏ j : Fin k,
        (uInv[j.val]'(huInv ▸ j.isLt) * (1 - rPoint[j.val]'(hr ▸ j.isLt)) +
          u[j.val]'(hu ▸ j.isLt) * rPoint[j.val]'(hr ▸ j.isLt)) := by
  rw [computeFinalB_eq]
  have hm : min rPoint.size (min u.size uInv.size) = k := by omega
  exact Fintype.prod_equiv (finCongr hm) _ _ fun _ => rfl

private theorem computeFinalBLoop_eq_innerProd_evalsFrom {F : Type} [FieldModel F]
    {k : Nat} {rPoint u uInv : Array F} (hr : rPoint.size = k) (hu : u.size = k)
    (huInv : uInv.size = k) (j : Nat) (hj : j ≤ k) :
    MLE.innerProd (foldGenScalars 1 (u.extract j k) (uInv.extract j k))
        (EqPoly.evalsFrom rPoint j) =
      computeFinalBLoop rPoint u uInv j 1 := by
  generalize hn : k - j = n
  induction n generalizing j with
  | zero =>
      have hjeq : j = k := by omega
      subst j
      have hnot1 : ¬ k < rPoint.size := by omega
      have hnot2 : ¬ k < min rPoint.size (min u.size uInv.size) := by omega
      have hue : u.extract k k = #[] := by apply Array.ext <;> simp
      have huInve : uInv.extract k k = #[] := by apply Array.ext <;> simp
      rw [hue, huInve]
      have hfold : foldGenScalars (1 : F) #[] #[] = #[1] := by
        unfold foldGenScalars foldGenScalarsLoop; simp
      have heval : EqPoly.evalsFrom rPoint k = #[1] := by
        unfold EqPoly.evalsFrom; simp [hnot1]
      have hloop : computeFinalBLoop rPoint u uInv k 1 = 1 := by
        unfold computeFinalBLoop; simp [hnot2]
      rw [hfold, heval, hloop]
      rw [innerProd_eq_sum_ipa (n := 1) rfl rfl]
      simp
  | succ n ih =>
      have hjlt : j < k := by omega
      have hjr : j < rPoint.size := hr ▸ hjlt
      have hjm : j < min rPoint.size (min u.size uInv.size) := by omega
      have hu_ex : u.extract j k = #[u[j]'(hu ▸ hjlt)] ++ u.extract (j + 1) k := by
        apply Array.ext
        · simp [Array.size_extract]; omega
        · intro i hi1 hi2
          rw [Array.getElem_extract]
          cases i with
          | zero => simp
          | succ i =>
              rw [Array.getElem_append_right (by simp), Array.getElem_extract]
              simp only [List.size_toArray, List.length_singleton, Nat.add_sub_cancel]
              congr 1; omega
      have huInv_ex : uInv.extract j k = #[uInv[j]'(huInv ▸ hjlt)] ++ uInv.extract (j + 1) k := by
        apply Array.ext
        · simp [Array.size_extract]; omega
        · intro i hi1 hi2
          rw [Array.getElem_extract]
          cases i with
          | zero => simp
          | succ i =>
              rw [Array.getElem_append_right (by simp), Array.getElem_extract]
              simp only [List.size_toArray, List.length_singleton, Nat.add_sub_cancel]
              congr 1; omega
      rw [hu_ex, huInv_ex, foldGenScalars_cons, one_mul, one_mul]
      rw [show foldGenScalars (uInv[j]'(huInv ▸ hjlt)) (u.extract (j + 1) k)
          (uInv.extract (j + 1) k) =
          (foldGenScalars (1 : F) (u.extract (j + 1) k) (uInv.extract (j + 1) k)).map
            (uInv[j]'(huInv ▸ hjlt) * ·) by
          conv_lhs => rw [← mul_one (uInv[j]'(huInv ▸ hjlt)), foldGenScalars_map_mul],
        show foldGenScalars (u[j]'(hu ▸ hjlt)) (u.extract (j + 1) k)
          (uInv.extract (j + 1) k) =
          (foldGenScalars (1 : F) (u.extract (j + 1) k) (uInv.extract (j + 1) k)).map
            (u[j]'(hu ▸ hjlt) * ·) by
          conv_lhs => rw [← mul_one (u[j]'(hu ▸ hjlt)), foldGenScalars_map_mul]]
      have hev : EqPoly.evalsFrom rPoint j =
          (EqPoly.evalsFrom rPoint (j + 1)).map ((1 - rPoint[j]'hjr) * ·) ++
          (EqPoly.evalsFrom rPoint (j + 1)).map (rPoint[j]'hjr * ·) := by
        rw [EqPoly.evalsFrom]; simp [hjr]
      rw [hev]
      have hsz1 : ((foldGenScalars (1 : F) (u.extract (j + 1) k) (uInv.extract (j + 1) k)).map
          (uInv[j]'(huInv ▸ hjlt) * ·)).size =
          ((EqPoly.evalsFrom rPoint (j + 1)).map ((1 - rPoint[j]'hjr) * ·)).size := by
        simp [foldGenScalars_size, evalsFrom_size_ipa, Array.size_extract, hu, huInv, hr]
      have hsz2 : ((foldGenScalars (1 : F) (u.extract (j + 1) k) (uInv.extract (j + 1) k)).map
          (u[j]'(hu ▸ hjlt) * ·)).size =
          ((EqPoly.evalsFrom rPoint (j + 1)).map (rPoint[j]'hjr * ·)).size := by
        simp [foldGenScalars_size, evalsFrom_size_ipa, Array.size_extract, hu, huInv, hr]
      rw [innerProd_append_ipa hsz1 hsz2, innerProd_map_left_ipa, innerProd_map_right_ipa,
        innerProd_map_left_ipa, innerProd_map_right_ipa, ih (j + 1) (by omega) (by omega)]
      conv_rhs =>
        rw [computeFinalBLoop]
        simp only [hjm, ↓reduceDIte, one_mul]
        rw [← mul_one (uInv[j] * (1 - rPoint[j]) + u[j] * rPoint[j]),
          computeFinalBLoop_acc]
      ring

/-- `computeFinalB rPoint u uInv` equals the inner product `⟨foldGenScalars 1 u uInv, EqPoly.evals rPoint⟩`. -/
theorem computeFinalB_eq_innerProd_evals {F : Type} [FieldModel F]
    {rPoint u uInv : Array F} (hu : u.size = rPoint.size) (huInv : uInv.size = rPoint.size) :
    MLE.innerProd (foldGenScalars 1 u uInv) (EqPoly.evals rPoint) =
      computeFinalB rPoint u uInv := by
  have hu_ex : u.extract 0 rPoint.size = u := by
    apply Array.ext <;> simp [hu]
  have huInv_ex : uInv.extract 0 rPoint.size = uInv := by
    apply Array.ext <;> simp [huInv]
  have h := computeFinalBLoop_eq_innerProd_evalsFrom rfl hu huInv 0 (Nat.zero_le _)
  rw [hu_ex, huInv_ex] at h
  exact h

end ScalarFolding


/-! ## Section 4: Unified Generic `IPACore` Verification over `[LawfulCommitmentCurve]` (`D87`) -/

section GenericIPA

variable {Scalar Affine Jacobian CK StdInst RelInst G : Type}
  [FieldModel Scalar] [TranscriptField Scalar] [AddCommGroup G]
  [C : LawfulCommitmentCurve Scalar Affine Jacobian CK StdInst RelInst G]

private theorem batchToAffine_onCurve (js : Array Jacobian) (i : Nat) (hi : i < js.size)
    (hon : C.isOnJac js[i]) :
    C.ipaOps.affineIsOnCurve
      ((C.ipaOps.batchToAffine js)[i]'(C.batchToAffine_size js ▸ hi)) = true := by
  rw [C.batchToAffine_getElem js i hi]
  exact C.jacToAffine_onCurve js[i] hon

private theorem batchToAffine_toG (js : Array Jacobian) (i : Nat) (hi : i < js.size)
    (hon : C.isOnJac js[i]) :
    C.toG ((C.ipaOps.batchToAffine js)[i]'(C.batchToAffine_size js ▸ hi)) = C.toGJ js[i] := by
  rw [C.batchToAffine_getElem js i hi]
  exact C.jacToAffine_toG js[i] hon

theorem foldGenHalves_size (gL gR : Array Affine) (uInv u : Scalar) :
    (IPACore.foldGenHalves C.ipaOps gL gR uInv u).size = min gL.size gR.size := by
  unfold IPACore.foldGenHalves
  rw [C.batchToAffine_size, Lurk.Util.parallelMap_eq_ofFn, Array.size_ofFn]

theorem foldGenHalves_spec (gL gR : Array Affine) (uInv u : Scalar)
    (hgL : ∀ i (hi : i < gL.size), C.ipaOps.affineIsOnCurve gL[i] = true)
    (hgR : ∀ i (hi : i < gR.size), C.ipaOps.affineIsOnCurve gR[i] = true) :
    (IPACore.foldGenHalves C.ipaOps gL gR uInv u).size = min gL.size gR.size ∧
    (∀ i (hi : i < min gL.size gR.size),
      C.ipaOps.affineIsOnCurve ((IPACore.foldGenHalves C.ipaOps gL gR uInv u)[i]'(by
        rw [foldGenHalves_size]; exact hi)) = true) ∧
    (∀ i (hi : i < min gL.size gR.size),
      C.toG ((IPACore.foldGenHalves C.ipaOps gL gR uInv u)[i]'(by
        rw [foldGenHalves_size]; exact hi)) =
        (FieldModel.toNat uInv) • C.toG (gL[i]'(lt_of_lt_of_le hi (Nat.min_le_left _ _))) +
        (FieldModel.toNat u) • C.toG (gR[i]'(lt_of_lt_of_le hi (Nat.min_le_right _ _)))) := by
  let jacPts := Array.ofFn (n := min gL.size gR.size) fun i : Fin (min gL.size gR.size) =>
    if h : i.val < gL.size ∧ i.val < gR.size then
      C.ipaOps.jacAdd (C.ipaOps.affineScalarMul gL[i.val] uInv) (C.ipaOps.affineScalarMul gR[i.val] u)
    else C.ipaOps.affineToJac C.ipaOps.affineInf
  have hfold : IPACore.foldGenHalves C.ipaOps gL gR uInv u = C.ipaOps.batchToAffine jacPts := by
    unfold IPACore.foldGenHalves
    dsimp only
    rw [Lurk.Util.parallelMap_eq_ofFn]
  have hj_elem : ∀ i (hi : i < min gL.size gR.size),
      jacPts[i]'(by simp [jacPts, hi]) =
        C.ipaOps.jacAdd
          (C.ipaOps.affineScalarMul (gL[i]'(lt_of_lt_of_le hi (Nat.min_le_left _ _))) uInv)
          (C.ipaOps.affineScalarMul (gR[i]'(lt_of_lt_of_le hi (Nat.min_le_right _ _))) u) := by
    intro i hi
    have h1 : i < gL.size := lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have h2 : i < gR.size := lt_of_lt_of_le hi (Nat.min_le_right _ _)
    simp [jacPts, h1, h2]
  have hjon : ∀ i (hi : i < min gL.size gR.size), C.isOnJac (jacPts[i]'(by simp [jacPts, hi])) := by
    intro i hi
    rw [hj_elem i hi]
    exact C.jacAdd_onCurve _ _
      (C.affineScalarMul_onCurve _ _ (hgL i (lt_of_lt_of_le hi (Nat.min_le_left _ _))))
      (C.affineScalarMul_onCurve _ _ (hgR i (lt_of_lt_of_le hi (Nat.min_le_right _ _))))
  refine ⟨foldGenHalves_size gL gR uInv u, ?_, ?_⟩
  · intro i hi
    simp only [hfold]
    exact batchToAffine_onCurve jacPts i (by simp [jacPts, hi]) (hjon i hi)
  · intro i hi
    simp only [hfold]
    rw [batchToAffine_toG jacPts i (by simp [jacPts, hi]) (hjon i hi), hj_elem i hi,
      C.jacAdd_toG _ _
        (C.affineScalarMul_onCurve _ _ (hgL i (lt_of_lt_of_le hi (Nat.min_le_left _ _))))
        (C.affineScalarMul_onCurve _ _ (hgR i (lt_of_lt_of_le hi (Nat.min_le_right _ _)))),
      C.affineScalarMul_toG _ _ (hgL i (lt_of_lt_of_le hi (Nat.min_le_left _ _))),
      C.affineScalarMul_toG _ _ (hgR i (lt_of_lt_of_le hi (Nat.min_le_right _ _)))]

theorem replayRoundsLoop_spec (side : String) (ls rs : Array Affine) (hls : ls.size = rs.size) :
    ∀ (j : Nat) (_hj : j ≤ ls.size) (tr : ByteTranscript) (usAcc : Array Scalar)
      (_hacc : ∀ t (ht : t < usAcc.size), usAcc[t] ≠ 0),
      ∃ (usTail : Array Scalar) (trOut : ByteTranscript),
        IPACore.replayRoundsLoop C.ipaOps.absorbPoint side ls rs j tr usAcc =
          Except.ok (usAcc ++ usTail, trOut) ∧
        usTail.size = ls.size - j ∧
        (∀ t (ht : t < usTail.size), usTail[t] ≠ 0) := by
  intro j hj tr usAcc hacc
  generalize hn : ls.size - j = n
  induction n generalizing j tr usAcc with
  | zero =>
      have hnot : ¬ j < ls.size := by omega
      refine ⟨#[], tr, ?_, by simp, fun t ht => by simp at ht⟩
      unfold IPACore.replayRoundsLoop
      simp only [hnot, ↓reduceDIte]
      change Except.ok (usAcc, tr) = Except.ok (usAcc ++ #[], tr)
      simp
  | succ n ih =>
      have hjlt : j < ls.size := by omega
      have hrj : j < rs.size := by omega
      set tr1 := C.ipaOps.absorbPoint tr "ipa_L" ls[j]
      set tr2 := C.ipaOps.absorbPoint tr1 "ipa_R" rs[j]
      set sq := TranscriptField.squeezeNonZero (F := Scalar) tr2 "ipa_round"
      have hnz : sq.1 ≠ 0 := C.squeezeNonZero_ne_zero tr2 "ipa_round"
      have hbeq : (sq.1 == 0) = false := beq_false_of_ne hnz
      have hacc' : ∀ t (ht : t < (usAcc.push sq.1).size), (usAcc.push sq.1)[t] ≠ 0 := by
        intro t ht
        rw [Array.size_push] at ht
        by_cases hlt : t < usAcc.size
        · rw [Array.getElem_push_lt hlt]; exact hacc t hlt
        · have heq : t = usAcc.size := by omega
          subst heq; rw [Array.getElem_push_eq]; exact hnz
      obtain ⟨usTail, trOut, hrec, hsz, htnz⟩ :=
        ih (j + 1) (by omega) sq.2 (usAcc.push sq.1) hacc' (by omega)
      refine ⟨#[sq.1] ++ usTail, trOut, ?_, by simp [hsz]; omega, ?_⟩
      · unfold IPACore.replayRoundsLoop
        simp only [hjlt, hrj, ↓reduceDIte, hbeq, Bool.false_eq_true, ↓reduceIte, tr1, tr2, sq] at hrec ⊢
        rw [hrec, Array.push_eq_append, Array.append_assoc]
      · intro t ht
        simp only [Array.size_append, List.size_toArray, List.length_singleton] at ht
        by_cases ht0 : t = 0
        · subst ht0; simp [hnz]
        · rw [Array.getElem_append_right (by simp; omega)]
          exact htnz (t - 1) (by omega)

theorem replayVerifyTranscript_spec (side : String)
    (tr : ByteTranscript) (U comm : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (hls : proof.L.size = proof.R.size) :
    ∃ (w : Scalar) (us : Array Scalar) (c : Scalar) (trOut : ByteTranscript),
      IPACore.replayVerifyTranscript C.ipaOps.absorbPoint side tr U comm rPoint vEval proof =
        Except.ok (w, us, c, trOut) ∧
      w ≠ 0 ∧ us.size = proof.L.size ∧ (∀ j (hj : j < us.size), us[j] ≠ 0) := by
  let tr4 := IPACore.initTranscript C.ipaOps.absorbPoint tr U comm rPoint vEval
  let sqW := TranscriptField.squeezeNonZero (F := Scalar) tr4 "ipa_u_scale"
  have hw_nz : sqW.1 ≠ 0 := C.squeezeNonZero_ne_zero tr4 "ipa_u_scale"
  have hw_beq : (sqW.1 == 0) = false := beq_false_of_ne hw_nz
  obtain ⟨us, tr5, hrep, hsz, hnz⟩ :=
    replayRoundsLoop_spec (C := C) side proof.L proof.R hls 0 (Nat.zero_le _) sqW.2 #[]
      (fun t ht => by simp at ht)
  simp only [Array.empty_append] at hrep
  let tr6 := C.ipaOps.absorbPoint tr5 "ipa_schnorr" proof.rSchnorr
  let sqC := TranscriptField.squeeze (F := Scalar) tr6 "ipa_schnorr"
  refine ⟨sqW.1, us, sqC.1, sqC.2, ?_, hw_nz, by omega, hnz⟩
  unfold IPACore.replayVerifyTranscript
  have hcap : Array.emptyWithCapacity proof.L.size = (#[] : Array Scalar) := Array.toList_inj.mp rfl
  simp only [hw_beq, Bool.false_eq_true, ↓reduceIte, tr4, sqW] at hrep ⊢
  change Except.bind (IPACore.replayRoundsLoop C.ipaOps.absorbPoint side proof.L proof.R 0 sqW.2
    (Array.emptyWithCapacity proof.L.size)) _ = _
  rw [hcap, hrep]
  rfl

theorem verifyLhsLoop_spec
    (ls rs : Array Affine) (us uInvs : Array Scalar) (c : Scalar)
    {k : Nat} (hls : ls.size = k) (hrs : rs.size = k) (hus : us.size = k) (huinvs : uInvs.size = k)
    (hlon : ∀ i (hi : i < k), C.ipaOps.affineIsOnCurve (ls[i]'(hls ▸ hi)) = true)
    (hron : ∀ i (hi : i < k), C.ipaOps.affineIsOnCurve (rs[i]'(hrs ▸ hi)) = true) :
    ∀ (n j : Nat) (_hn : n = k - j) (_hj : j ≤ k) (acc : Jacobian) (_hacc : C.isOnJac acc),
      let res := IPACore.verifyLhsLoop C.ipaOps ls rs us uInvs c j acc
      C.isOnJac res ∧
      C.toGJ res = C.toGJ acc +
        ∑ t : Fin n,
          ((FieldModel.toNat (c * (us[j + t.val]'(by omega) * us[j + t.val]'(by omega)))) •
              C.toG (ls[j + t.val]'(by omega)) +
           (FieldModel.toNat (c * (uInvs[j + t.val]'(by omega) * uInvs[j + t.val]'(by omega)))) •
              C.toG (rs[j + t.val]'(by omega))) := by
  intro n
  induction n with
  | zero =>
      intro j hn hj acc hacc
      have hmin : min ls.size (min rs.size (min us.size uInvs.size)) = k := by omega
      have hnot : ¬ j < min ls.size (min rs.size (min us.size uInvs.size)) := by omega
      dsimp only
      unfold IPACore.verifyLhsLoop
      simp only [hnot, ↓reduceDIte]
      exact ⟨hacc, by simp⟩
  | succ n ih =>
      intro j hn hj acc hacc
      have hmin : min ls.size (min rs.size (min us.size uInvs.size)) = k := by omega
      have hjlt : j < min ls.size (min rs.size (min us.size uInvs.size)) := by omega
      let uj := us[j]'(by omega)
      let uInvj := uInvs[j]'(by omega)
      let termL := C.ipaOps.affineScalarMul (ls[j]'(by omega)) (c * (uj * uj))
      let termR := C.ipaOps.affineScalarMul (rs[j]'(by omega)) (c * (uInvj * uInvj))
      have hL : C.isOnJac termL := C.affineScalarMul_onCurve _ _ (hlon j (by omega))
      have hR : C.isOnJac termR := C.affineScalarMul_onCurve _ _ (hron j (by omega))
      have hnext_on : C.isOnJac (C.ipaOps.jacAdd (C.ipaOps.jacAdd acc termL) termR) :=
        C.jacAdd_onCurve _ _ (C.jacAdd_onCurve _ _ hacc hL) hR
      obtain ⟨resOn, resToG⟩ :=
        ih (j + 1) (by omega) (by omega) (C.ipaOps.jacAdd (C.ipaOps.jacAdd acc termL) termR) hnext_on
      dsimp only at resOn resToG ⊢
      unfold IPACore.verifyLhsLoop
      simp only [hjlt, ↓reduceDIte]
      refine ⟨resOn, ?_⟩
      change C.toGJ (IPACore.verifyLhsLoop C.ipaOps ls rs us uInvs c (j + 1)
          (C.ipaOps.jacAdd (C.ipaOps.jacAdd acc termL) termR)) = _
      rw [resToG, C.jacAdd_toG _ _ (C.jacAdd_onCurve _ _ hacc hL) hR,
        C.jacAdd_toG _ _ hacc hL,
        C.affineScalarMul_toG _ _ (hlon j (by omega)),
        C.affineScalarMul_toG _ _ (hron j (by omega))]
      have hsub : n + 1 = 1 + n := by omega
      let f : Fin (1 + n) → G := fun t =>
        (FieldModel.toNat (c * (us[j + t.val]'(by omega) * us[j + t.val]'(by omega)))) •
            C.toG (ls[j + t.val]'(by omega)) +
         (FieldModel.toNat (c * (uInvs[j + t.val]'(by omega) * uInvs[j + t.val]'(by omega)))) •
            C.toG (rs[j + t.val]'(by omega))
      have hcast :
          (∑ t : Fin (n + 1),
            ((FieldModel.toNat (c * (us[j + t.val]'(by omega) * us[j + t.val]'(by omega)))) •
                C.toG (ls[j + t.val]'(by omega)) +
             (FieldModel.toNat (c * (uInvs[j + t.val]'(by omega) * uInvs[j + t.val]'(by omega)))) •
                C.toG (rs[j + t.val]'(by omega)))) =
          ∑ t : Fin (1 + n), f t :=
        Fintype.sum_equiv (finCongr hsub) _ _ fun _ => rfl
      rw [hcast, Fin.sum_univ_add, Fin.sum_univ_one]
      simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.isValue, Fin.val_zero, add_zero, f]
      have htail :
          (∑ t : Fin n,
            ((FieldModel.toNat (c * (us[j + 1 + t.val]'(by omega) * us[j + 1 + t.val]'(by omega)))) •
                C.toG (ls[j + 1 + t.val]'(by omega)) +
             (FieldModel.toNat (c * (uInvs[j + 1 + t.val]'(by omega) * uInvs[j + 1 + t.val]'(by omega)))) •
                C.toG (rs[j + 1 + t.val]'(by omega)))) =
          ∑ x : Fin n,
            ((FieldModel.toNat (c * (us[j + (1 + x.val)]'(by omega) * us[j + (1 + x.val)]'(by omega)))) •
                C.toG (ls[j + (1 + x.val)]'(by omega)) +
             (FieldModel.toNat (c * (uInvs[j + (1 + x.val)]'(by omega) * uInvs[j + (1 + x.val)]'(by omega)))) •
                C.toG (rs[j + (1 + x.val)]'(by omega))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [add_assoc]
      rw [htail]
      abel

omit [TranscriptField Scalar] in
private theorem batchInvert_eq_map_inv (xs : Array Scalar) :
    batchInvert xs = xs.map (·⁻¹) := by
  apply Array.ext
  · simp [batchInvert_size]
  · intro i hi1 hi2
    rw [Array.getElem_map]
    exact batchInvert_getElem xs (by simpa [batchInvert_size] using hi1)

private theorem msm_pair_eq_ipa (half : Nat)
    (gL gR : Array Affine) (aL aR : Array Scalar) :
    (if half >= 64 then
      let tL := Task.spawn fun _ => C.ipaOps.msm gR aL
      let mR := C.ipaOps.msm gL aR
      (tL.get, mR)
    else
      (C.ipaOps.msm gR aL, C.ipaOps.msm gL aR)) =
      (C.ipaOps.msm gR aL, C.ipaOps.msm gL aR) := by
  split_ifs <;> rfl

theorem proveRoundsLoop_round_step
    (hord : ∀ P : G, FieldModel.modulus Scalar • P = 0)
    (uScaled ckH : Affine) (rand : IPARandomness Scalar) (j : Nat)
    (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur : Scalar) (uj : Scalar)
    {half : Nat} (ha : aCur.size = 2 * half) (hb : bCur.size = 2 * half) (hg : gCur.size = 2 * half)
    (hhalf_le : half * 64 < USize.size)
    (huScaled : C.ipaOps.affineIsOnCurve uScaled = true)
    (hckH : C.ipaOps.affineIsOnCurve ckH = true)
    (hg_on : ∀ i (hi : i < gCur.size), C.ipaOps.affineIsOnCurve gCur[i] = true)
    (huj : uj ≠ 0) :
    let aL := aCur.extract 0 half
    let aR := aCur.extract half (2 * half)
    let bL := bCur.extract 0 half
    let bR := bCur.extract half (2 * half)
    let gL := gCur.extract 0 half
    let gR := gCur.extract half (2 * half)
    let cL := MLE.innerProd aL bR
    let cR := MLE.innerProd aR bL
    let rLj := rand.rL.getD j 0
    let rRj := rand.rR.getD j 0
    let msmL := C.ipaOps.msm gR aL
    let msmR := C.ipaOps.msm gL aR
    let ljJ := C.ipaOps.jacAdd (C.ipaOps.jacAdd msmL (C.ipaOps.affineScalarMul uScaled cL))
      (C.ipaOps.affineScalarMul ckH rLj)
    let rjJ := C.ipaOps.jacAdd (C.ipaOps.jacAdd msmR (C.ipaOps.affineScalarMul uScaled cR))
      (C.ipaOps.affineScalarMul ckH rRj)
    let lrAff := C.ipaOps.batchToAffine #[ljJ, rjJ]
    let lj := lrAff.getD 0 C.ipaOps.affineInf
    let rj := lrAff.getD 1 C.ipaOps.affineInf
    let uInvj := uj⁻¹
    let aNext := IPACore.foldScalarHalves aL aR uj uInvj
    let bNext := IPACore.foldScalarHalves bL bR uInvj uj
    let gNext := IPACore.foldGenHalves C.ipaOps gL gR uInvj uj
    let rANext := rACur + (uj * uj) * rLj + (uInvj * uInvj) * rRj
    C.ipaOps.affineIsOnCurve lj = true ∧
    C.ipaOps.affineIsOnCurve rj = true ∧
    aNext.size = half ∧
    bNext.size = half ∧
    gNext.size = half ∧
    (∀ i (hi : i < gNext.size), C.ipaOps.affineIsOnCurve gNext[i] = true) ∧
    (∀ i (hi : i < half),
      C.toG (gNext[i]'(by
        have hgN : gNext.size = half := by
          dsimp only [gNext]
          rw [foldGenHalves_size, Array.size_extract, Array.size_extract, hg]
          omega
        omega)) =
        (FieldModel.toNat uInvj) • C.toG (gL[i]'(by simp [gL, Array.size_extract, hg]; omega)) +
        (FieldModel.toNat uj) • C.toG (gR[i]'(by simp [gR, Array.size_extract, hg]; omega))) ∧
    (∑ i : Fin half,
      (FieldModel.toNat (aNext[i.val]'(by
        have haN : aNext.size = half := by
          dsimp only [aNext]
          rw [IPACore.foldScalarHalves_size, Array.size_extract, Array.size_extract, ha]
          omega
        omega))) •
        C.toG (gNext[i.val]'(by
          have hgN : gNext.size = half := by
            dsimp only [gNext]
            rw [foldGenHalves_size, Array.size_extract, Array.size_extract, hg]
            omega
          omega)) +
      (FieldModel.toNat (MLE.innerProd aNext bNext)) • C.toG uScaled +
      (FieldModel.toNat rANext) • C.toG ckH =
      (∑ i : Fin (2 * half),
        (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • C.toG (gCur[i.val]'(hg.symm ▸ i.isLt)) +
        (FieldModel.toNat (MLE.innerProd aCur bCur)) • C.toG uScaled +
        (FieldModel.toNat rACur) • C.toG ckH) +
      (FieldModel.toNat (uj * uj)) • C.toG lj +
      (FieldModel.toNat (uInvj * uInvj)) • C.toG rj) := by
  intro aL aR bL bR gL gR cL cR rLj rRj msmL msmR ljJ rjJ lrAff lj rj uInvj
    aNext bNext gNext rANext
  have haL : aL.size = half := by simp [aL, Array.size_extract, ha]; omega
  have haR : aR.size = half := by simp [aR, Array.size_extract, ha]; omega
  have hbL : bL.size = half := by simp [bL, Array.size_extract, hb]; omega
  have hbR : bR.size = half := by simp [bR, Array.size_extract, hb]; omega
  have hgL : gL.size = half := by simp [gL, Array.size_extract, hg]; omega
  have hgR : gR.size = half := by simp [gR, Array.size_extract, hg]; omega
  have hgL_on : ∀ i (hi : i < gL.size), C.ipaOps.affineIsOnCurve gL[i] = true := by
    intro i hi
    simp only [gL, Array.getElem_extract, Nat.zero_add]
    exact hg_on i (by rw [hg]; omega)
  have hgR_on : ∀ i (hi : i < gR.size), C.ipaOps.affineIsOnCurve gR[i] = true := by
    intro i hi
    simp only [gR, Array.getElem_extract]
    exact hg_on (half + i) (by rw [hg]; omega)
  have hminL : min gR.size aL.size = half := by rw [hgR, haL, min_self]
  have hminR : min gL.size aR.size = half := by rw [hgL, haR, min_self]
  have hmsmL_on : C.isOnJac msmL := C.msm_onCurve gR aL (by omega) hgR_on
  have hmsmR_on : C.isOnJac msmR := C.msm_onCurve gL aR (by omega) hgL_on
  have hljJ_on : C.isOnJac ljJ :=
    C.jacAdd_onCurve _ _
      (C.jacAdd_onCurve _ _ hmsmL_on (C.affineScalarMul_onCurve _ _ huScaled))
      (C.affineScalarMul_onCurve _ _ hckH)
  have hrjJ_on : C.isOnJac rjJ :=
    C.jacAdd_onCurve _ _
      (C.jacAdd_onCurve _ _ hmsmR_on (C.affineScalarMul_onCurve _ _ huScaled))
      (C.affineScalarMul_onCurve _ _ hckH)
  have hlr_sz : lrAff.size = 2 := by
    dsimp only [lrAff]
    rw [C.batchToAffine_size]
    simp
  have hlj_eq : lj = lrAff[0]'(by omega) := getD_of_lt_ipa lrAff C.ipaOps.affineInf (by omega)
  have hrj_eq : rj = lrAff[1]'(by omega) := getD_of_lt_ipa lrAff C.ipaOps.affineInf (by omega)
  have hlj_on : C.ipaOps.affineIsOnCurve lj = true := by
    rw [hlj_eq]
    exact batchToAffine_onCurve (C := C) #[ljJ, rjJ] 0 (by simp) hljJ_on
  have hrj_on : C.ipaOps.affineIsOnCurve rj = true := by
    rw [hrj_eq]
    exact batchToAffine_onCurve (C := C) #[ljJ, rjJ] 1 (by simp) hrjJ_on
  have hlj_G : C.toG lj =
      (∑ i : Fin half, (FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • C.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) +
      (FieldModel.toNat cL) • C.toG uScaled + (FieldModel.toNat rLj) • C.toG ckH := by
    rw [hlj_eq]
    have hba := batchToAffine_toG (C := C) #[ljJ, rjJ] 0 (by simp) hljJ_on
    change C.toG (lrAff[0]'(by omega)) = _
    rw [hba]
    change C.toGJ ljJ = _
    rw [C.jacAdd_toG _ _ (C.jacAdd_onCurve _ _ hmsmL_on (C.affineScalarMul_onCurve _ _ huScaled))
        (C.affineScalarMul_onCurve _ _ hckH),
      C.jacAdd_toG _ _ hmsmL_on (C.affineScalarMul_onCurve _ _ huScaled),
      C.affineScalarMul_toG _ _ huScaled, C.affineScalarMul_toG _ _ hckH,
      C.msm_toG gR aL (by omega) hgR_on]
    congr 2
    exact Fintype.sum_equiv (finCongr hminL) _ _ fun _ => rfl
  have hrj_G : C.toG rj =
      (∑ i : Fin half, (FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • C.toG (gL[i.val]'(hgL.symm ▸ i.isLt))) +
      (FieldModel.toNat cR) • C.toG uScaled + (FieldModel.toNat rRj) • C.toG ckH := by
    rw [hrj_eq]
    have hba := batchToAffine_toG (C := C) #[ljJ, rjJ] 1 (by simp) hrjJ_on
    change C.toG (lrAff[1]'(by omega)) = _
    rw [hba]
    change C.toGJ rjJ = _
    rw [C.jacAdd_toG _ _ (C.jacAdd_onCurve _ _ hmsmR_on (C.affineScalarMul_onCurve _ _ huScaled))
        (C.affineScalarMul_onCurve _ _ hckH),
      C.jacAdd_toG _ _ hmsmR_on (C.affineScalarMul_onCurve _ _ huScaled),
      C.affineScalarMul_toG _ _ huScaled, C.affineScalarMul_toG _ _ hckH,
      C.msm_toG gL aR (by omega) hgL_on]
    congr 2
    exact Fintype.sum_equiv (finCongr hminR) _ _ fun _ => rfl
  have haN : aNext.size = half := by
    dsimp only [aNext]
    rw [IPACore.foldScalarHalves_size, haL, haR, min_self]
  have hbN : bNext.size = half := by
    dsimp only [bNext]
    rw [IPACore.foldScalarHalves_size, hbL, hbR, min_self]
  obtain ⟨hgN, hgN_on, hgN_G⟩ := foldGenHalves_spec (C := C) gL gR uInvj uj hgL_on hgR_on
  have hgN' : gNext.size = half := by dsimp only [gNext]; rw [hgN, hgL, hgR, min_self]
  refine ⟨hlj_on, hrj_on, haN, hbN, hgN', ?_, ?_, ?_⟩
  · intro i hi
    exact hgN_on i (by rw [hgL, hgR, min_self]; exact hgN'.symm ▸ hi)
  · intro i hi
    exact hgN_G i (by rw [hgL, hgR, min_self]; exact hi)
  · have hsum_next :
        (∑ i : Fin half,
          (FieldModel.toNat (aNext[i.val]'(haN.symm ▸ i.isLt))) • C.toG (gNext[i.val]'(hgN'.symm ▸ i.isLt))) =
        (∑ i : Fin (2 * half),
          (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • C.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) +
        (FieldModel.toNat (uj * uj)) •
          (∑ i : Fin half, (FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • C.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) +
        (FieldModel.toNat (uInvj * uInvj)) •
          (∑ i : Fin half, (FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • C.toG (gL[i.val]'(hgL.symm ▸ i.isLt))) := by
      have hu1 : uInvj * uj = 1 := inv_mul_cancel₀ huj
      have hu2 : uj * uInvj = 1 := mul_inv_cancel₀ huj
      have hterm : ∀ i : Fin half,
          (FieldModel.toNat (aNext[i.val]'(haN.symm ▸ i.isLt))) • C.toG (gNext[i.val]'(hgN'.symm ▸ i.isLt)) =
          ((FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • C.toG (gL[i.val]'(hgL.symm ▸ i.isLt)) +
           (FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • C.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) +
          ((FieldModel.toNat (uj * uj)) • ((FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • C.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) +
           (FieldModel.toNat (uInvj * uInvj)) • ((FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • C.toG (gL[i.val]'(hgL.symm ▸ i.isLt)))) := by
        intro i
        have ha_i : aNext[i.val]'(haN.symm ▸ i.isLt) =
            uj * aL[i.val]'(haL.symm ▸ i.isLt) + uInvj * aR[i.val]'(haR.symm ▸ i.isLt) :=
          IPACore.foldScalarHalves_getElem aL aR uj uInvj (haN.symm ▸ i.isLt)
        have hg_i : C.toG (gNext[i.val]'(hgN'.symm ▸ i.isLt)) =
            (FieldModel.toNat uInvj) • C.toG (gL[i.val]'(hgL.symm ▸ i.isLt)) +
            (FieldModel.toNat uj) • C.toG (gR[i.val]'(hgR.symm ▸ i.isLt)) :=
          hgN_G i.val (by rw [hgL, hgR, min_self]; exact i.isLt)
        rw [ha_i, hg_i, toNat_add_smul (hord _), smul_add, smul_add]
        have h1 : (FieldModel.toNat (uj * aL[i.val]'(haL.symm ▸ i.isLt))) •
            ((FieldModel.toNat uInvj) • C.toG (gL[i.val]'(hgL.symm ▸ i.isLt))) =
            (FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • C.toG (gL[i.val]'(hgL.symm ▸ i.isLt)) := by
          rw [← toNat_mul_smul (hord _)]
          have hmul : (uj * aL[i.val]'(haL.symm ▸ i.isLt)) * uInvj = aL[i.val]'(haL.symm ▸ i.isLt) := by
            calc
              (uj * aL[i.val]'(haL.symm ▸ i.isLt)) * uInvj = (uj * uInvj) * aL[i.val]'(haL.symm ▸ i.isLt) := by ring
              _ = 1 * aL[i.val]'(haL.symm ▸ i.isLt) := by rw [hu2]
              _ = aL[i.val]'(haL.symm ▸ i.isLt) := one_mul _
          rw [hmul]
        have h2 : (FieldModel.toNat (uj * aL[i.val]'(haL.symm ▸ i.isLt))) •
            ((FieldModel.toNat uj) • C.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) =
            (FieldModel.toNat (uj * uj)) •
              ((FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • C.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) := by
          rw [← toNat_mul_smul (hord _), ← toNat_mul_smul (hord _)]
          have hmul : (uj * aL[i.val]'(haL.symm ▸ i.isLt)) * uj =
              (uj * uj) * aL[i.val]'(haL.symm ▸ i.isLt) := by ring
          rw [hmul]
        have h3 : (FieldModel.toNat (uInvj * aR[i.val]'(haR.symm ▸ i.isLt))) •
            ((FieldModel.toNat uInvj) • C.toG (gL[i.val]'(hgL.symm ▸ i.isLt))) =
            (FieldModel.toNat (uInvj * uInvj)) •
              ((FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • C.toG (gL[i.val]'(hgL.symm ▸ i.isLt))) := by
          rw [← toNat_mul_smul (hord _), ← toNat_mul_smul (hord _)]
          have hmul : (uInvj * aR[i.val]'(haR.symm ▸ i.isLt)) * uInvj =
              (uInvj * uInvj) * aR[i.val]'(haR.symm ▸ i.isLt) := by ring
          rw [hmul]
        have h4 : (FieldModel.toNat (uInvj * aR[i.val]'(haR.symm ▸ i.isLt))) •
            ((FieldModel.toNat uj) • C.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) =
            (FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • C.toG (gR[i.val]'(hgR.symm ▸ i.isLt)) := by
          rw [← toNat_mul_smul (hord _)]
          have hmul : (uInvj * aR[i.val]'(haR.symm ▸ i.isLt)) * uj = aR[i.val]'(haR.symm ▸ i.isLt) := by
            calc
              (uInvj * aR[i.val]'(haR.symm ▸ i.isLt)) * uj = (uInvj * uj) * aR[i.val]'(haR.symm ▸ i.isLt) := by ring
              _ = 1 * aR[i.val]'(haR.symm ▸ i.isLt) := by rw [hu1]
              _ = aR[i.val]'(haR.symm ▸ i.isLt) := one_mul _
          rw [hmul]
        rw [h1, h2, h3, h4]
        abel
      have hsplit :
          (∑ i : Fin (2 * half),
            (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • C.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) =
          (∑ i : Fin half,
            (FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • C.toG (gL[i.val]'(hgL.symm ▸ i.isLt))) +
          (∑ i : Fin half,
            (FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • C.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) := by
        have h2 : 2 * half = half + half := by omega
        let f : Fin (half + half) → G := fun i =>
          (FieldModel.toNat (aCur[i.val]'(by rw [ha, h2]; exact i.isLt))) •
            C.toG (gCur[i.val]'(by rw [hg, h2]; exact i.isLt))
        have hcast :
            (∑ i : Fin (2 * half),
              (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • C.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) =
            ∑ i : Fin (half + half), f i :=
          Fintype.sum_equiv (finCongr h2) _ _ fun _ => rfl
        rw [hcast, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp only [f, aL, gL, Array.getElem_extract, Nat.zero_add, Fin.val_castAdd]
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp only [f, aR, gR, Array.getElem_extract, Fin.val_natAdd]
      calc
        (∑ i : Fin half,
          (FieldModel.toNat (aNext[i.val]'(haN.symm ▸ i.isLt))) • C.toG (gNext[i.val]'(hgN'.symm ▸ i.isLt)))
            = ∑ i : Fin half,
                (((FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • C.toG (gL[i.val]'(hgL.symm ▸ i.isLt)) +
                  (FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • C.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) +
                 ((FieldModel.toNat (uj * uj)) • ((FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • C.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) +
                  (FieldModel.toNat (uInvj * uInvj)) • ((FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • C.toG (gL[i.val]'(hgL.symm ▸ i.isLt))))) := by
                refine Finset.sum_congr rfl fun i _ => hterm i
        _ = ((∑ i : Fin half, (FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • C.toG (gL[i.val]'(hgL.symm ▸ i.isLt))) +
             (∑ i : Fin half, (FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • C.toG (gR[i.val]'(hgR.symm ▸ i.isLt)))) +
            ((∑ i : Fin half, (FieldModel.toNat (uj * uj)) • ((FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • C.toG (gR[i.val]'(hgR.symm ▸ i.isLt)))) +
             (∑ i : Fin half, (FieldModel.toNat (uInvj * uInvj)) • ((FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • C.toG (gL[i.val]'(hgL.symm ▸ i.isLt))))) := by
                simp only [Finset.sum_add_distrib]
        _ = _ := by
                rw [← hsplit, ← Finset.smul_sum, ← Finset.smul_sum]
                abel
    have hip := innerProd_foldScalarHalves_ipa ha hb huj
    have hip_G :
        (FieldModel.toNat (MLE.innerProd aNext bNext)) • C.toG uScaled =
        (FieldModel.toNat (MLE.innerProd aCur bCur)) • C.toG uScaled +
        (FieldModel.toNat (uj * uj)) • ((FieldModel.toNat cL) • C.toG uScaled) +
        (FieldModel.toNat (uInvj * uInvj)) • ((FieldModel.toNat cR) • C.toG uScaled) := by
      dsimp only [aNext, bNext]
      rw [hip, toNat_add_smul (hord _), toNat_add_smul (hord _)]
      congr 1
      · congr 1
        exact toNat_mul_smul (hord _) _ _
      · exact toNat_mul_smul (hord _) _ _
    have hr_G :
        (FieldModel.toNat rANext) • C.toG ckH =
        (FieldModel.toNat rACur) • C.toG ckH +
        (FieldModel.toNat (uj * uj)) • ((FieldModel.toNat rLj) • C.toG ckH) +
        (FieldModel.toNat (uInvj * uInvj)) • ((FieldModel.toNat rRj) • C.toG ckH) := by
      dsimp only [rANext]
      rw [toNat_add_smul (hord _), toNat_add_smul (hord _)]
      congr 1
      · congr 1
        exact toNat_mul_smul (hord _) _ _
      · exact toNat_mul_smul (hord _) _ _
    rw [hsum_next, hip_G, hr_G, hlj_G, hrj_G, smul_add, smul_add, smul_add, smul_add]
    abel

private theorem sum_fin_two_mul_ipa {G : Type} [AddCommGroup G] (half : Nat)
    (f : (i : Nat) → i < 2 * half → G) :
    (∑ i : Fin (2 * half), f i.val i.isLt) =
      (∑ i : Fin half, f i.val (by omega)) +
      (∑ i : Fin half, f (half + i.val) (by omega)) := by
  have h2 : 2 * half = half + half := by omega
  let g : Fin (half + half) → G := fun i => f i.val (by omega)
  have heq : (∑ i : Fin (2 * half), f i.val i.isLt) = ∑ i : Fin (half + half), g i := by
    exact Fintype.sum_equiv (finCongr h2) _ g fun i => rfl
  rw [heq, Fin.sum_univ_add]
  rfl

private theorem extract_append_two_mul_ipa {α : Type} (a : Array α) {half : Nat} (ha : a.size = 2 * half) :
    a.extract 0 half ++ a.extract half (2 * half) = a := by
  apply Array.ext
  · simp only [Array.size_append, Array.size_extract, ha]; omega
  · intro i hi1 hi2
    by_cases hlt : i < half
    · have hsz1 : (a.extract 0 half).size = half := by simp [Array.size_extract, ha]; omega
      rw [Array.getElem_append_left (by omega), Array.getElem_extract]
      simp only [Nat.zero_add]
    · have hsz1 : (a.extract 0 half).size = half := by simp [Array.size_extract, ha]; omega
      rw [Array.getElem_append_right (by omega), Array.getElem_extract]
      congr 1; omega

theorem proveRoundsLoop_spec
    (hord : ∀ P : G, FieldModel.modulus Scalar • P = 0)
    (side : String) (uScaled ckH : Affine) (rand : IPARandomness Scalar) (k : Nat)
    (huScaled : C.ipaOps.affineIsOnCurve uScaled = true)
    (hckH : C.ipaOps.affineIsOnCurve ckH = true) :
    ∀ (n j : Nat) (_hn : n = k - j) (_hj : j ≤ k) (_hUS : (2 ^ n) * 64 < USize.size)
      (tr : ByteTranscript) (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur : Scalar)
      (lsAcc rsAcc : Array Affine) (usAcc : Array Scalar)
      (ha : aCur.size = 2 ^ n) (_hb : bCur.size = 2 ^ n) (hg : gCur.size = 2 ^ n)
      (_hls : lsAcc.size = j) (_hrs : rsAcc.size = j) (_hus : usAcc.size = j)
      (_hg_on : ∀ i (hi : i < gCur.size), C.ipaOps.affineIsOnCurve gCur[i] = true),
      ∃ (lsTail rsTail : Array Affine) (usTail : Array Scalar)
        (aFinal bFinal : Array Scalar) (gFinal : Array Affine) (rAFinal : Scalar) (trOut : ByteTranscript),
        IPACore.proveRoundsLoop C.ipaOps uScaled ckH rand k j tr aCur bCur gCur rACur lsAcc rsAcc =
          Except.ok (lsAcc ++ lsTail, rsAcc ++ rsTail, aFinal, bFinal, gFinal, rAFinal, trOut) ∧
        IPACore.replayRoundsLoop C.ipaOps.absorbPoint side (lsAcc ++ lsTail) (rsAcc ++ rsTail) j tr usAcc =
          Except.ok (usAcc ++ usTail, trOut) ∧
        lsTail.size = n ∧
        rsTail.size = n ∧
        usTail.size = n ∧
        aFinal.size = 1 ∧
        bFinal.size = 1 ∧
        gFinal.size = 1 ∧
        (∀ t (_ht : t < n) (hl : t < lsTail.size) (hr : t < rsTail.size) (hu : t < usTail.size),
          C.ipaOps.affineIsOnCurve lsTail[t] = true ∧
          C.ipaOps.affineIsOnCurve rsTail[t] = true ∧
          usTail[t] ≠ 0) ∧
        (∀ (hg0 : 0 < gFinal.size), C.ipaOps.affineIsOnCurve gFinal[0] = true) ∧
        (∀ (ha0 : 0 < aFinal.size) (hb0 : 0 < bFinal.size) (hg0 : 0 < gFinal.size)
           (hlT : lsTail.size = n) (hrT : rsTail.size = n) (huT : usTail.size = n),
          (FieldModel.toNat aFinal[0]) • C.toG gFinal[0] +
            (FieldModel.toNat (aFinal[0] * bFinal[0])) • C.toG uScaled +
            (FieldModel.toNat rAFinal) • C.toG ckH =
            (∑ i : Fin (2 ^ n),
              (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) •
                C.toG (gCur[i.val]'(hg.symm ▸ i.isLt)) +
              (FieldModel.toNat (MLE.innerProd aCur bCur)) • C.toG uScaled +
              (FieldModel.toNat rACur) • C.toG ckH) +
            ∑ t : Fin n,
              ((FieldModel.toNat (usTail[t.val]'(huT.symm ▸ t.isLt) * usTail[t.val]'(huT.symm ▸ t.isLt))) •
                  C.toG (lsTail[t.val]'(hlT.symm ▸ t.isLt)) +
               (FieldModel.toNat ((usTail[t.val]'(huT.symm ▸ t.isLt))⁻¹ * (usTail[t.val]'(huT.symm ▸ t.isLt))⁻¹)) •
                  C.toG (rsTail[t.val]'(hrT.symm ▸ t.isLt)))) ∧
        (∀ (z1 : Scalar) (huT : usTail.size = n) (hg0 : 0 < gFinal.size),
          (FieldModel.toNat z1) • C.toG gFinal[0] =
            ∑ i : Fin (2 ^ n),
              (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by
                rw [foldGenScalars_size, Array.size_map, min_self, huT]
                exact i.isLt))) •
                C.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) ∧
        (∀ (hb0 : 0 < bFinal.size),
          bFinal[0] =
            MLE.innerProd (foldGenScalars (1 : Scalar) usTail (usTail.map (·⁻¹))) bCur) := by
  intro n
  induction n with
  | zero =>
      intro j hn hj hUS tr aCur bCur gCur rACur lsAcc rsAcc usAcc ha hb hg hls hrs hus hg_on
      have hj_not : ¬ j < k := by omega
      simp only [Nat.pow_zero] at ha hb hg
      refine ⟨#[], #[], #[], aCur, bCur, gCur, rACur, tr, ?_, ?_,
        rfl, rfl, rfl, ha, hb, hg, fun t ht => absurd ht (Nat.not_lt_zero t),
        fun _ => hg_on 0 (by omega), ?_, ?_, ?_⟩
      · rw [IPACore.proveRoundsLoop.eq_1]
        simp only [hj_not, ↓reduceDIte]
        change Except.ok (lsAcc, rsAcc, aCur, bCur, gCur, rACur, tr) = _
        simp
      · unfold IPACore.replayRoundsLoop
        have hnot : ¬ j < (lsAcc ++ #[]).size := by simp [hls]
        simp only [hnot, ↓reduceDIte]
        change Except.ok (usAcc, tr) = Except.ok (usAcc ++ #[], tr)
        simp
      · intro ha0 hb0 hg0 _ _ _
        have hip1 : MLE.innerProd aCur bCur = aCur[0] * bCur[0] := by
          rw [innerProd_eq_sum_ipa ha hb]
          simp
        rw [hip1]
        simp only [Nat.pow_zero, Fin.sum_univ_zero, Fin.sum_univ_succ, Fin.isValue, Fin.val_zero,
          add_zero]
      · intro z1 _ hg0
        have hfold : foldGenScalars z1 #[] (#[].map (·⁻¹)) = #[z1] := by
          unfold foldGenScalars foldGenScalarsLoop; simp
        simp only [Nat.pow_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.isValue,
          add_zero, hfold]
        rfl
      · intro hb0
        have hfold : foldGenScalars (1 : Scalar) #[] (#[].map (·⁻¹)) = #[1] := by
          unfold foldGenScalars foldGenScalarsLoop; simp
        have hsz1 : (#[1] : Array Scalar).size = 1 := rfl
        rw [hfold, innerProd_eq_sum_ipa hsz1 hb]
        simp
  | succ n' ih =>
      intro j hn hj hUS tr aCur bCur gCur rACur lsAcc rsAcc usAcc ha hb hg hls hrs hus hg_on
      have hj_lt : j < k := by omega
      let half := 2 ^ n'
      have hpow : 2 ^ (n' + 1) = 2 * half := Nat.pow_succ'
      have ha2 : aCur.size = 2 * half := ha.trans hpow
      have hb2 : bCur.size = 2 * half := hb.trans hpow
      have hg2 : gCur.size = 2 * half := hg.trans hpow
      have hhalf_pos : 0 < half := Nat.pow_pos (by omega)
      have hhalf_le : half * 64 < USize.size :=
        lt_of_le_of_lt (Nat.mul_le_mul_right 64 (Nat.pow_le_pow_right (by omega) (Nat.le_succ n'))) hUS
      let aL := aCur.extract 0 half
      let aR := aCur.extract half (2 * half)
      let bL := bCur.extract 0 half
      let bR := bCur.extract half (2 * half)
      let gL := gCur.extract 0 half
      let gR := gCur.extract half (2 * half)
      let cL := MLE.innerProd aL bR
      let cR := MLE.innerProd aR bL
      let rLj := rand.rL.getD j 0
      let rRj := rand.rR.getD j 0
      let lrPair :=
        if half ≥ 64 then
          let tL := Task.spawn fun _ => C.ipaOps.msm gR aL
          let mR := C.ipaOps.msm gL aR
          (tL.get, mR)
        else
          (C.ipaOps.msm gR aL, C.ipaOps.msm gL aR)
      let msmL := lrPair.1
      let msmR := lrPair.2
      let ljJ := C.ipaOps.jacAdd (C.ipaOps.jacAdd msmL (C.ipaOps.affineScalarMul uScaled cL))
        (C.ipaOps.affineScalarMul ckH rLj)
      let rjJ := C.ipaOps.jacAdd (C.ipaOps.jacAdd msmR (C.ipaOps.affineScalarMul uScaled cR))
        (C.ipaOps.affineScalarMul ckH rRj)
      let lrAff := C.ipaOps.batchToAffine #[ljJ, rjJ]
      let lj := lrAff.getD 0 C.ipaOps.affineInf
      let rj := lrAff.getD 1 C.ipaOps.affineInf
      let tr1 := C.ipaOps.absorbPoint tr "ipa_L" lj
      let tr2 := C.ipaOps.absorbPoint tr1 "ipa_R" rj
      let sqPair := TranscriptField.squeezeNonZero (F := Scalar) tr2 "ipa_round"
      let uj := sqPair.1
      let tr3 := sqPair.2
      have huj : uj ≠ 0 := C.squeezeNonZero_ne_zero tr2 "ipa_round"
      let uInvj := uj⁻¹
      let aNext := IPACore.foldScalarHalves aL aR uj uInvj
      let bNext := IPACore.foldScalarHalves bL bR uInvj uj
      let gNext := IPACore.foldGenHalves C.ipaOps gL gR uInvj uj
      let rANext := rACur + (uj * uj) * rLj + (uInvj * uInvj) * rRj
      obtain ⟨hlj_on, hrj_on, haN, hbN, hgN, hgN_on, hgN_G, hstep_alg⟩ :=
        proveRoundsLoop_round_step (C := C) hord uScaled ckH rand j aCur bCur gCur rACur uj
          ha2 hb2 hg2 hhalf_le huScaled hckH hg_on huj
      have hm_eq := msm_pair_eq_ipa (C := C) half gL gR aL aR
      have hlj_eq : lj = (C.ipaOps.batchToAffine #[
          C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm gR aL) (C.ipaOps.affineScalarMul uScaled cL))
            (C.ipaOps.affineScalarMul ckH rLj),
          C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm gL aR) (C.ipaOps.affineScalarMul uScaled cR))
            (C.ipaOps.affineScalarMul ckH rRj)]).getD 0 C.ipaOps.affineInf := by
        dsimp only [lj, lrAff, ljJ, rjJ, msmL, msmR, lrPair]
        rw [hm_eq]
      have hrj_eq : rj = (C.ipaOps.batchToAffine #[
          C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm gR aL) (C.ipaOps.affineScalarMul uScaled cL))
            (C.ipaOps.affineScalarMul ckH rLj),
          C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm gL aR) (C.ipaOps.affineScalarMul uScaled cR))
            (C.ipaOps.affineScalarMul ckH rRj)]).getD 1 C.ipaOps.affineInf := by
        dsimp only [rj, lrAff, ljJ, rjJ, msmL, msmR, lrPair]
        rw [hm_eq]
      obtain ⟨lsRest, rsRest, usRest, aFinal, bFinal, gFinal, rAFinal, trOut,
        hprove_rec, hrep_rec, hlsR, hrsR, husR, haF, hbF, hgF, htail_rec, hgF_on,
        halg_rec, hgen_rec, hb_rec⟩ :=
        ih (j + 1) (by omega) (by omega) hhalf_le
          tr3 aNext bNext gNext rANext (lsAcc.push lj) (rsAcc.push rj) (usAcc.push uj)
          haN hbN hgN (by simp [hls]) (by simp [hrs]) (by simp [hus]) hgN_on
      let lsTail := #[lj] ++ lsRest
      let rsTail := #[rj] ++ rsRest
      let usTail := #[uj] ++ usRest
      refine ⟨lsTail, rsTail, usTail, aFinal, bFinal, gFinal, rAFinal, trOut, ?_, ?_,
        by simp [lsTail, hlsR]; omega, by simp [rsTail, hrsR]; omega, by simp [usTail, husR]; omega,
        haF, hbF, hgF, ?_, hgF_on, ?_, ?_, ?_⟩
      · rw [IPACore.proveRoundsLoop.eq_1]
        have hdiv : aCur.size / 2 = half := by rw [ha2]; omega
        have hchk : (half == 0 || aCur.size != 2 * half || bCur.size != 2 * half || gCur.size != 2 * half) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
          exact ⟨⟨⟨by omega, ha2⟩, hb2⟩, hg2⟩
        have hbeq0 := beq_false_of_ne huj
        simp only [hj_lt, ↓reduceDIte, hdiv, hchk, Bool.false_eq_true, ↓reduceIte]
        have hm_eq' := msm_pair_eq_ipa (C := C) half (gCur.extract 0 half) (gCur.extract half (2 * half))
          (aCur.extract 0 half) (aCur.extract half (2 * half))
        have hlj_eq' : (C.ipaOps.batchToAffine #[
            C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm (gCur.extract half (2 * half)) (aCur.extract 0 half))
              (C.ipaOps.affineScalarMul uScaled (MLE.innerProd (aCur.extract 0 half) (bCur.extract half (2 * half)))))
              (C.ipaOps.affineScalarMul ckH (rand.rL.getD j 0)),
            C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm (gCur.extract 0 half) (aCur.extract half (2 * half)))
              (C.ipaOps.affineScalarMul uScaled (MLE.innerProd (aCur.extract half (2 * half)) (bCur.extract 0 half))))
              (C.ipaOps.affineScalarMul ckH (rand.rR.getD j 0))]).getD 0 C.ipaOps.affineInf = lj := hlj_eq.symm
        have hrj_eq' : (C.ipaOps.batchToAffine #[
            C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm (gCur.extract half (2 * half)) (aCur.extract 0 half))
              (C.ipaOps.affineScalarMul uScaled (MLE.innerProd (aCur.extract 0 half) (bCur.extract half (2 * half)))))
              (C.ipaOps.affineScalarMul ckH (rand.rL.getD j 0)),
            C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm (gCur.extract 0 half) (aCur.extract half (2 * half)))
              (C.ipaOps.affineScalarMul uScaled (MLE.innerProd (aCur.extract half (2 * half)) (bCur.extract 0 half))))
              (C.ipaOps.affineScalarMul ckH (rand.rR.getD j 0))]).getD 1 C.ipaOps.affineInf = rj := hrj_eq.symm
        rw [hm_eq', hlj_eq', hrj_eq']
        change (if (uj == 0) = true then _ else _) = _
        rw [hbeq0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        change IPACore.proveRoundsLoop C.ipaOps uScaled ckH rand k (j + 1)
            tr3 aNext bNext gNext rANext (lsAcc.push lj) (rsAcc.push rj) =
          Except.ok (lsAcc ++ lsTail, rsAcc ++ rsTail, aFinal, bFinal, gFinal, rAFinal, trOut)
        rw [hprove_rec, Array.push_eq_append, Array.push_eq_append, Array.append_assoc, Array.append_assoc]
      · unfold IPACore.replayRoundsLoop
        have hlt_l : j < (lsAcc ++ lsTail).size := by
          simp only [Array.size_append, List.size_toArray, List.length_singleton, hls, lsTail, hlsR]; omega
        have hlt_r : j < (rsAcc ++ rsTail).size := by
          simp only [Array.size_append, List.size_toArray, List.length_singleton, hrs, rsTail, hrsR]; omega
        have hlj_idx : (lsAcc ++ lsTail)[j]'hlt_l = lj := by
          rw [Array.getElem_append_right (by omega)]
          simp [hls, lsTail]
        have hrj_idx : (rsAcc ++ rsTail)[j]'hlt_r = rj := by
          rw [Array.getElem_append_right (by omega)]
          simp [hrs, rsTail]
        have hbeq0 := beq_false_of_ne huj
        simp only [hlt_l, hlt_r, ↓reduceDIte]
        rw [hlj_idx, hrj_idx]
        change (match (uj, tr3) with
          | (uj', tr3') =>
            if (uj' == 0) = true then _ else _) = _
        dsimp only
        rw [hbeq0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hrep' := hrep_rec
        rw [Array.push_eq_append, Array.push_eq_append, Array.push_eq_append,
          Array.append_assoc, Array.append_assoc, Array.append_assoc] at hrep'
        exact hrep'
      · intro t ht hl hr hu
        rcases t with _ | t'
        · refine ⟨?_, ?_, ?_⟩
          · simp only [lsTail, Array.getElem_append_left (by simp : 0 < #[lj].size),
              List.getElem_toArray, List.getElem_cons_zero]
            rw [hlj_eq]; exact hlj_on
          · simp only [rsTail, Array.getElem_append_left (by simp : 0 < #[rj].size),
              List.getElem_toArray, List.getElem_cons_zero]
            rw [hrj_eq]; exact hrj_on
          · simp only [usTail, Array.getElem_append_left (by simp : 0 < #[uj].size),
              List.getElem_toArray, List.getElem_cons_zero]
            exact huj
        · have ht' : t' < n' := by omega
          have hge1 : (#[lj] : Array Affine).size ≤ t' + 1 := by simp
          have hge2 : (#[rj] : Array Affine).size ≤ t' + 1 := by simp
          have hge3 : (#[uj] : Array Scalar).size ≤ t' + 1 := by simp
          have hlt1 : t' < lsRest.size := by omega
          have hlt2 : t' < rsRest.size := by omega
          have hlt3 : t' < usRest.size := by omega
          have hrec_t := htail_rec t' ht' hlt1 hlt2 hlt3
          refine ⟨?_, ?_, ?_⟩
          · simp only [lsTail, Array.getElem_append_right hge1, List.size_toArray, List.length_singleton,
              Nat.add_sub_cancel]
            exact hrec_t.1
          · simp only [rsTail, Array.getElem_append_right hge2, List.size_toArray, List.length_singleton,
              Nat.add_sub_cancel]
            exact hrec_t.2.1
          · simp only [usTail, Array.getElem_append_right hge3, List.size_toArray, List.length_singleton,
              Nat.add_sub_cancel]
            exact hrec_t.2.2
      · intro ha0 hb0 hg0 hlT hrT huT
        rw [halg_rec (by omega) (by omega) (by omega) hlsR hrsR husR, hstep_alg, Fin.sum_univ_succ]
        have hsum_tail :
            (∑ t : Fin n',
              ((FieldModel.toNat (usRest[t.val]'(husR.symm ▸ t.isLt) * usRest[t.val]'(husR.symm ▸ t.isLt))) •
                  C.toG (lsRest[t.val]'(hlsR.symm ▸ t.isLt)) +
               (FieldModel.toNat ((usRest[t.val]'(husR.symm ▸ t.isLt))⁻¹ * (usRest[t.val]'(husR.symm ▸ t.isLt))⁻¹)) •
                  C.toG (rsRest[t.val]'(hrsR.symm ▸ t.isLt)))) =
            ∑ t : Fin n',
              ((FieldModel.toNat (usTail[(t.succ : Fin (n' + 1)).val]'(huT.symm ▸ (t.succ : Fin (n' + 1)).isLt) *
                    usTail[(t.succ : Fin (n' + 1)).val]'(huT.symm ▸ (t.succ : Fin (n' + 1)).isLt))) •
                  C.toG (lsTail[(t.succ : Fin (n' + 1)).val]'(hlT.symm ▸ (t.succ : Fin (n' + 1)).isLt)) +
               (FieldModel.toNat ((usTail[(t.succ : Fin (n' + 1)).val]'(huT.symm ▸ (t.succ : Fin (n' + 1)).isLt))⁻¹ *
                    (usTail[(t.succ : Fin (n' + 1)).val]'(huT.symm ▸ (t.succ : Fin (n' + 1)).isLt))⁻¹)) •
                  C.toG (rsTail[(t.succ : Fin (n' + 1)).val]'(hrT.symm ▸ (t.succ : Fin (n' + 1)).isLt))) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hu_s : usTail[(t.succ : Fin (n' + 1)).val]'(huT.symm ▸ (t.succ : Fin (n' + 1)).isLt) =
              usRest[t.val]'(husR.symm ▸ t.isLt) := by
            simp [usTail, Array.getElem_append_right]
          have hl_s : lsTail[(t.succ : Fin (n' + 1)).val]'(hlT.symm ▸ (t.succ : Fin (n' + 1)).isLt) =
              lsRest[t.val]'(hlsR.symm ▸ t.isLt) := by
            simp [lsTail, Array.getElem_append_right]
          have hr_s : rsTail[(t.succ : Fin (n' + 1)).val]'(hrT.symm ▸ (t.succ : Fin (n' + 1)).isLt) =
              rsRest[t.val]'(hrsR.symm ▸ t.isLt) := by
            simp [rsTail, Array.getElem_append_right]
          rw [hu_s, hl_s, hr_s]
        have h0_u : usTail[(0 : Fin (n' + 1)).val]'(huT.symm ▸ (0 : Fin (n' + 1)).isLt) = uj := by simp [usTail]
        have h0_l : lsTail[(0 : Fin (n' + 1)).val]'(hlT.symm ▸ (0 : Fin (n' + 1)).isLt) = lj := by simp [lsTail]
        have h0_r : rsTail[(0 : Fin (n' + 1)).val]'(hrT.symm ▸ (0 : Fin (n' + 1)).isLt) = rj := by simp [rsTail]
        have hinit_eq :
            (∑ i : Fin (2 * half),
              (FieldModel.toNat (aCur[i.val]'(ha2.symm ▸ i.isLt))) • C.toG (gCur[i.val]'(hg2.symm ▸ i.isLt))) =
            ∑ i : Fin (2 ^ (n' + 1)),
              (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • C.toG (gCur[i.val]'(hg.symm ▸ i.isLt)) := by
          exact Fintype.sum_equiv (finCongr hpow.symm) _ _ fun _ => rfl
        rw [← hsum_tail, h0_u, h0_l, h0_r, ← hlj_eq, ← hrj_eq, hinit_eq]
        abel
      · intro z1 huT hg0
        have hmap_inv : usTail.map (·⁻¹) = #[uInvj] ++ usRest.map (·⁻¹) := by
          simp [usTail, Array.map_append, uInvj]
        have hfold_split :
            foldGenScalars z1 usTail (usTail.map (·⁻¹)) =
              (foldGenScalars z1 usRest (usRest.map (·⁻¹))).map (uInvj * ·) ++
              (foldGenScalars z1 usRest (usRest.map (·⁻¹))).map (uj * ·) := by
          rw [hmap_inv]
          change foldGenScalars z1 (#[uj] ++ usRest) (#[uInvj] ++ usRest.map (·⁻¹)) = _
          rw [foldGenScalars_cons, mul_comm z1 uInvj, mul_comm z1 uj,
            foldGenScalars_map_mul, foldGenScalars_map_mul]
        have hleft_sz : ((foldGenScalars z1 usRest (usRest.map (·⁻¹))).map (uInvj * ·)).size = half := by
          simp [foldGenScalars_size, Array.size_map, min_self, husR, half]
        have hsum_congr :
            (∑ i : Fin (2 ^ (n' + 1)),
              (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by
                rw [foldGenScalars_size, Array.size_map, min_self, huT]; exact i.isLt))) •
                C.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) =
            ∑ i : Fin (2 * half),
              (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by
                rw [foldGenScalars_size, Array.size_map, min_self, huT]; omega))) •
                C.toG (gCur[i.val]'(hg2.symm ▸ i.isLt)) :=
          Fintype.sum_equiv (finCongr hpow) _ _ fun _ => rfl
        let fSum : (i : Nat) → i < 2 * half → G := fun i hi =>
          (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i]'(by
            rw [foldGenScalars_size, Array.size_map, min_self, huT]; omega))) •
            C.toG (gCur[i]'(hg2.symm ▸ hi))
        have hsum_f :
            (∑ i : Fin (2 * half),
              (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by
                rw [foldGenScalars_size, Array.size_map, min_self, huT]; omega))) •
                C.toG (gCur[i.val]'(hg2.symm ▸ i.isLt))) =
            ∑ i : Fin (2 * half), fSum i.val i.isLt := rfl
        rw [hgen_rec z1 husR (by omega), hsum_congr, hsum_f, sum_fin_two_mul_ipa half fSum]
        have hleft_sum :
            (∑ i : Fin half, fSum i.val (by omega)) =
            ∑ i : Fin half,
              (FieldModel.toNat ((foldGenScalars z1 usRest (usRest.map (·⁻¹)))[i.val]'(by
                rw [foldGenScalars_size, Array.size_map, min_self, husR]; exact i.isLt))) •
                ((FieldModel.toNat uInvj) • C.toG (gL[i.val]'(by simp [gL, Array.size_extract, hg2]; omega))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [fSum]
          have hidx_s : (foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by
              rw [foldGenScalars_size, Array.size_map, min_self, huT]; omega) =
              (foldGenScalars z1 usRest (usRest.map (·⁻¹)))[i.val]'(by
                rw [foldGenScalars_size, Array.size_map, min_self, husR]; exact i.isLt) * uInvj := by
            simp only [hfold_split]
            rw [Array.getElem_append_left (by omega)]
            simp [mul_comm uInvj]
          have hgL_i : gL[i.val]'(by simp [gL, Array.size_extract, hg2]; omega) =
              gCur[i.val]'(hg2.symm ▸ (by omega : i.val < 2 * half)) := by
            simp [gL, Array.getElem_extract]
          rw [hidx_s, hgL_i, toNat_mul_smul (hord _)]
        have hright_sum :
            (∑ i : Fin half, fSum (half + i.val) (by omega)) =
            ∑ i : Fin half,
              (FieldModel.toNat ((foldGenScalars z1 usRest (usRest.map (·⁻¹)))[i.val]'(by
                rw [foldGenScalars_size, Array.size_map, min_self, husR]; exact i.isLt))) •
                ((FieldModel.toNat uj) • C.toG (gR[i.val]'(by simp [gR, Array.size_extract, hg2]; omega))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [fSum]
          have hidx_s : (foldGenScalars z1 usTail (usTail.map (·⁻¹)))[half + i.val]'(by
              rw [foldGenScalars_size, Array.size_map, min_self, huT]; omega) =
              (foldGenScalars z1 usRest (usRest.map (·⁻¹)))[i.val]'(by
                rw [foldGenScalars_size, Array.size_map, min_self, husR]; exact i.isLt) * uj := by
            simp only [hfold_split]
            rw [Array.getElem_append_right (by omega)]
            simp [hleft_sz, mul_comm uj]
          have hgR_i : gR[i.val]'(by simp [gR, Array.size_extract, hg2]; omega) =
              gCur[half + i.val]'(hg2.symm ▸ (by omega : half + i.val < 2 * half)) := by
            simp [gR, Array.getElem_extract]
          rw [hidx_s, hgR_i, toNat_mul_smul (hord _)]
        rw [hleft_sum, hright_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hg_i := hgN_G i.val i.isLt
        rw [hg_i, smul_add]
      · intro hb0
        have hmap_inv : usTail.map (·⁻¹) = #[uInvj] ++ usRest.map (·⁻¹) := by
          simp [usTail, Array.map_append, uInvj]
        have hfold_split :
            foldGenScalars (1 : Scalar) usTail (usTail.map (·⁻¹)) =
              (foldGenScalars (1 : Scalar) usRest (usRest.map (·⁻¹))).map (uInvj * ·) ++
              (foldGenScalars (1 : Scalar) usRest (usRest.map (·⁻¹))).map (uj * ·) := by
          rw [hmap_inv]
          change foldGenScalars (1 : Scalar) (#[uj] ++ usRest) (#[uInvj] ++ usRest.map (·⁻¹)) = _
          rw [foldGenScalars_cons, one_mul, one_mul]
          conv_lhs =>
            arg 1
            rw [← mul_one uInvj, foldGenScalars_map_mul]
          conv_lhs =>
            arg 2
            rw [← mul_one uj, foldGenScalars_map_mul]
        have hbL_sz : bL.size = half := by simp [bL, Array.size_extract, hb2]; omega
        have hbR_sz : bR.size = half := by simp [bR, Array.size_extract, hb2]; omega
        have hs1_sz : (foldGenScalars (1 : Scalar) usRest (usRest.map (·⁻¹))).size = half := by
          simp [foldGenScalars_size, Array.size_map, min_self, husR, half]
        have hbCur_split : bCur = bL ++ bR := (extract_append_two_mul_ipa bCur hb2).symm
        rw [hb_rec (by omega), hfold_split]
        conv_rhs => rw [hbCur_split]
        rw [innerProd_append_ipa (by simp [hs1_sz, hbL_sz]) (by simp [hs1_sz, hbR_sz]),
          innerProd_map_left_ipa, innerProd_map_left_ipa,
          innerProd_eq_sum_ipa hs1_sz hbN, innerProd_eq_sum_ipa hs1_sz hbL_sz,
          innerProd_eq_sum_ipa hs1_sz hbR_sz, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hb_i : bNext[i.val]'(hbN.symm ▸ i.isLt) =
            uInvj * bL[i.val]'(hbL_sz.symm ▸ i.isLt) + uj * bR[i.val]'(hbR_sz.symm ▸ i.isLt) :=
          IPACore.foldScalarHalves_getElem bL bR uInvj uj (hbN.symm ▸ i.isLt)
        rw [hb_i]
        ring


theorem proveWith_complete
    (hord : ∀ P : G, FieldModel.modulus Scalar • P = 0)
    (side : String) (deriveU? : Option Affine) (U : Affine)
    (hU : deriveU? = some U) (hU_on : C.ipaOps.affineIsOnCurve U = true)
    (gens : Array Affine) (ckH : Affine) (tr : ByteTranscript) (comm : Affine)
    (rPoint : Array Scalar) (vEval : Scalar) (a : Array Scalar) (rA : Scalar)
    (rand : IPARandomness Scalar)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ gens.size)
    (hUS : (2 ^ rPoint.size) * 64 < USize.size)
    (hgens_on : ∀ i (hi : i < 2 ^ rPoint.size), C.ipaOps.affineIsOnCurve (gens[i]'(by omega)) = true)
    (hckH : C.ipaOps.affineIsOnCurve ckH = true)
    (_hC_on : C.ipaOps.affineIsOnCurve comm = true)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint))
    (hC_open : C.toG comm =
      ∑ i : Fin (2 ^ rPoint.size),
        (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) • C.toG (gens[i.val]'(by omega)) +
      (FieldModel.toNat rA) • C.toG ckH) :
    let tr4 := IPACore.initTranscript C.ipaOps.absorbPoint tr U comm rPoint vEval
    let (w, _) := TranscriptField.squeezeNonZero tr4 "ipa_u_scale"
    let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul U w)
    ∃ (proof : IPAProof Affine Scalar) (trOut : ByteTranscript) (us : Array Scalar)
      (c a0 b0 rAFinal : Scalar) (g0 : Affine),
      IPACore.proveWith C.ipaOps side deriveU? gens ckH tr comm rPoint vEval a rA rand =
        Except.ok (proof, trOut) ∧
      IPACore.replayVerifyTranscript C.ipaOps.absorbPoint side tr U comm rPoint vEval proof =
        Except.ok (w, us, c, trOut) ∧
      proof.L.size = rPoint.size ∧
      proof.R.size = rPoint.size ∧
      us.size = rPoint.size ∧
      (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size) (hR : i < proof.R.size) (hu : i < us.size),
        C.ipaOps.affineIsOnCurve proof.L[i] = true ∧
        C.ipaOps.affineIsOnCurve proof.R[i] = true ∧
        us[i] ≠ 0) ∧
      C.ipaOps.affineIsOnCurve proof.rSchnorr = true ∧
      C.ipaOps.affineIsOnCurve g0 = true ∧
      b0 = computeFinalB rPoint us (batchInvert us) ∧
      proof.z1 = c * a0 + rand.schnorrD ∧
      proof.z2 = c * rAFinal + rand.schnorrS ∧
      C.toG uScaled = (FieldModel.toNat w) • C.toG U ∧
      (∀ (z : Scalar) (hu : us.size = rPoint.size),
        (FieldModel.toNat z) • C.toG g0 =
          ∑ i : Fin (2 ^ rPoint.size),
            (FieldModel.toNat ((foldGenScalars z us (batchInvert us))[i.val]'(by
              rw [foldGenScalars_size, batchInvert_size, min_self, hu]; exact i.isLt))) •
              C.toG (gens[i.val]'(by omega))) ∧
      (∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hu : us.size = rPoint.size),
        let uInvs := batchInvert us
        (FieldModel.toNat c) • ((FieldModel.toNat a0) • C.toG g0 + (FieldModel.toNat (a0 * b0)) • C.toG uScaled +
            (FieldModel.toNat rAFinal) • C.toG ckH) + C.toG proof.rSchnorr =
          (FieldModel.toNat proof.z1) • C.toG g0 + (FieldModel.toNat (proof.z1 * b0)) • C.toG uScaled +
            (FieldModel.toNat proof.z2) • C.toG ckH ∧
        (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • C.toG U)) +
          (∑ t : Fin rPoint.size,
            ((FieldModel.toNat (c * (us[t.val]'(hu.symm ▸ t.isLt) * us[t.val]'(hu.symm ▸ t.isLt)))) •
                C.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
             (FieldModel.toNat (c * (uInvs[t.val]'(by rw [batchInvert_size, hu]; exact t.isLt) *
                  uInvs[t.val]'(by rw [batchInvert_size, hu]; exact t.isLt)))) •
                C.toG (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
          C.toG proof.rSchnorr =
          (∑ i : Fin (2 ^ rPoint.size),
            (FieldModel.toNat ((foldGenScalars proof.z1 us uInvs)[i.val]'(by
              rw [foldGenScalars_size, batchInvert_size, min_self, hu]; exact i.isLt))) •
              C.toG (gens[i.val]'(by omega))) +
          (FieldModel.toNat (proof.z1 * b0)) • ((FieldModel.toNat w) • C.toG U) +
          (FieldModel.toNat proof.z2) • C.toG ckH) := by
  let k := rPoint.size
  let tr4 := IPACore.initTranscript C.ipaOps.absorbPoint tr U comm rPoint vEval
  let sqW := TranscriptField.squeezeNonZero (F := Scalar) tr4 "ipa_u_scale"
  let w := sqW.1
  let tr5 := sqW.2
  have hw_nz : w ≠ 0 := C.squeezeNonZero_ne_zero tr4 "ipa_u_scale"
  let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul U w)
  have huScaled_on : C.ipaOps.affineIsOnCurve uScaled = true :=
    C.jacToAffine_onCurve _ (C.affineScalarMul_onCurve U w hU_on)
  have huScaled_G : C.toG uScaled = (FieldModel.toNat w) • C.toG U := by
    dsimp only [uScaled]
    rw [C.jacToAffine_toG _ (C.affineScalarMul_onCurve U w hU_on), C.affineScalarMul_toG U w hU_on]
  let b := EqPoly.evals rPoint
  let g := gens.extract 0 (2 ^ k)
  have hb_sz : b.size = 2 ^ k := by
    change (EqPoly.evalsFrom rPoint 0).size = 2 ^ rPoint.size
    rw [evalsFrom_size_ipa rPoint 0, Nat.sub_zero]
  have hg_sz : g.size = 2 ^ k := by
    dsimp only [g, k]
    simp only [Array.size_extract]; omega
  have hg_sz' : g.size = 2 ^ rPoint.size := hg_sz
  have hg_on : ∀ i (hi : i < g.size), C.ipaOps.affineIsOnCurve g[i] = true := by
    intro i hi
    simp only [g, Array.getElem_extract, Nat.zero_add]
    exact hgens_on i (by omega)
  have hcap : Array.emptyWithCapacity k = (#[] : Array Affine) := Array.toList_inj.mp rfl
  have hcapS : Array.emptyWithCapacity k = (#[] : Array Scalar) := Array.toList_inj.mp rfl
  obtain ⟨ls, rs, us, aFinal, bFinal, gFinal, rAFinal, tr6,
    hprove_loop, hrep_loop, hls_sz, hrs_sz, hus_sz, haF_sz, hbF_sz, hgF_sz,
    htail_props, hgF_on, halg_loop, hgen_loop, hb_loop⟩ :=
    proveRoundsLoop_spec (C := C) hord side uScaled ckH rand k
      huScaled_on hckH k 0 (Nat.sub_zero k).symm (Nat.zero_le k) hUS tr5 a b g rA
      #[] #[] #[] ha_sz hb_sz hg_sz rfl rfl rfl hg_on
  simp only [Array.empty_append] at hprove_loop hrep_loop
  let a0 := aFinal[0]'(by omega)
  let b0 := bFinal[0]'(by omega)
  let g0 := gFinal[0]'(by omega)
  have hg0_on : C.ipaOps.affineIsOnCurve g0 = true := hgF_on (by omega)
  let g0PlusB0U := C.ipaOps.jacToAffine (C.ipaOps.jacAdd (C.ipaOps.affineToJac g0) (C.ipaOps.affineScalarMul uScaled b0))
  have hg0PlusB0U_on : C.ipaOps.affineIsOnCurve g0PlusB0U = true :=
    C.jacToAffine_onCurve _ (C.jacAdd_onCurve _ _ (C.affineToJac_onCurve g0 hg0_on)
      (C.affineScalarMul_onCurve uScaled b0 huScaled_on))
  have hg0PlusB0U_G : C.toG g0PlusB0U = C.toG g0 + (FieldModel.toNat b0) • C.toG uScaled := by
    dsimp only [g0PlusB0U]
    rw [C.jacToAffine_toG _ (C.jacAdd_onCurve _ _ (C.affineToJac_onCurve g0 hg0_on)
        (C.affineScalarMul_onCurve uScaled b0 huScaled_on)),
      C.jacAdd_toG _ _ (C.affineToJac_onCurve g0 hg0_on) (C.affineScalarMul_onCurve uScaled b0 huScaled_on),
      C.affineToJac_toG g0 hg0_on, C.affineScalarMul_toG uScaled b0 huScaled_on]
  let rSchnorr := C.ipaOps.jacToAffine
    (C.ipaOps.jacAdd (C.ipaOps.affineScalarMul g0PlusB0U rand.schnorrD) (C.ipaOps.affineScalarMul ckH rand.schnorrS))
  have hrSchnorr_on : C.ipaOps.affineIsOnCurve rSchnorr = true :=
    C.jacToAffine_onCurve _ (C.jacAdd_onCurve _ _
      (C.affineScalarMul_onCurve g0PlusB0U rand.schnorrD hg0PlusB0U_on)
      (C.affineScalarMul_onCurve ckH rand.schnorrS hckH))
  have hrSchnorr_G : C.toG rSchnorr =
      (FieldModel.toNat rand.schnorrD) • C.toG g0 +
      (FieldModel.toNat (rand.schnorrD * b0)) • C.toG uScaled +
      (FieldModel.toNat rand.schnorrS) • C.toG ckH := by
    dsimp only [rSchnorr]
    rw [C.jacToAffine_toG _ (C.jacAdd_onCurve _ _
        (C.affineScalarMul_onCurve g0PlusB0U rand.schnorrD hg0PlusB0U_on)
        (C.affineScalarMul_onCurve ckH rand.schnorrS hckH)),
      C.jacAdd_toG _ _ (C.affineScalarMul_onCurve g0PlusB0U rand.schnorrD hg0PlusB0U_on)
        (C.affineScalarMul_onCurve ckH rand.schnorrS hckH),
      C.affineScalarMul_toG g0PlusB0U rand.schnorrD hg0PlusB0U_on,
      C.affineScalarMul_toG ckH rand.schnorrS hckH,
      hg0PlusB0U_G, smul_add, toNat_mul_smul (hord _)]
  let tr7 := C.ipaOps.absorbPoint tr6 "ipa_schnorr" rSchnorr
  let sqC := TranscriptField.squeeze (F := Scalar) tr7 "ipa_schnorr"
  let c := sqC.1
  let tr8 := sqC.2
  let z1 := c * a0 + rand.schnorrD
  let z2 := c * rAFinal + rand.schnorrS
  let proof : IPAProof Affine Scalar :=
    { L := ls, R := rs, rSchnorr := rSchnorr, z1 := z1, z2 := z2 }
  have huInvs_eq : batchInvert us = us.map (·⁻¹) := batchInvert_eq_map_inv us
  have hb0_final : b0 = computeFinalB rPoint us (batchInvert us) := by
    dsimp only [b0]
    rw [hb_loop (by omega), huInvs_eq]
    exact computeFinalB_eq_innerProd_evals hus_sz (by rw [Array.size_map, hus_sz])
  have hprove_ok : IPACore.proveWith C.ipaOps side deriveU? gens ckH tr comm rPoint vEval a rA rand =
      Except.ok (proof, tr8) := by
    unfold IPACore.proveWith
    have hk0 : (rPoint.size == 0) = false := beq_false_of_ne (by omega)
    have hk62 : ¬ rPoint.size > 62 := by omega
    have ha_chk : (a.size != 2 ^ rPoint.size) = false := by simp [ha_sz]
    have hgens_chk : ¬ 2 ^ rPoint.size > gens.size := by omega
    have hckH_chk : (!C.ipaOps.affineIsOnCurve ckH) = false := by simp [hckH]
    have hw_beq := beq_false_of_ne hw_nz
    simp only [hk0, Bool.false_eq_true, ↓reduceIte, hk62, ha_chk, hgens_chk, hU, hckH_chk]
    change (if (w == 0) = true then _ else _) = _
    rw [hw_beq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (do
      let __x ← IPACore.proveRoundsLoop C.ipaOps uScaled ckH rand k 0 tr5 a b g rA
        (Array.emptyWithCapacity k) (Array.emptyWithCapacity k)
      match __x with
      | (ls, rs, aFinal, bFinal, gFinal, rAFinal, tr6) =>
        if ha : 0 < aFinal.size then
          if hb : 0 < bFinal.size then
            if hg : 0 < gFinal.size then
              have a0 := aFinal[0]
              have b0 := bFinal[0]
              have g0 := gFinal[0]
              have g0PlusB0U := C.ipaOps.jacToAffine (C.ipaOps.jacAdd (C.ipaOps.affineToJac g0) (C.ipaOps.affineScalarMul uScaled b0))
              have rSchnorr := C.ipaOps.jacToAffine
                (C.ipaOps.jacAdd (C.ipaOps.affineScalarMul g0PlusB0U rand.schnorrD) (C.ipaOps.affineScalarMul ckH rand.schnorrS))
              have tr7 := C.ipaOps.absorbPoint tr6 "ipa_schnorr" rSchnorr
              match TranscriptField.squeeze tr7 "ipa_schnorr" with
              | (c, tr8) =>
                have z1 := c * a0 + rand.schnorrD
                have z2 := c * rAFinal + rand.schnorrS
                pure ({ L := ls, R := rs, rSchnorr := rSchnorr, z1 := z1, z2 := z2 }, tr8)
            else throw (toString side ++ toString ".IPA.prove: empty generator vector after folding")
          else throw (toString side ++ toString ".IPA.prove: empty b vector after folding")
        else throw (toString side ++ toString ".IPA.prove: empty witness vector after folding")) =
      Except.ok (proof, tr8)
    rw [hcap, hprove_loop]
    simp only [Bind.bind, Except.bind, haF_sz, hbF_sz, hgF_sz, Nat.zero_lt_one, ↓reduceDIte]
    have hpairC : TranscriptField.squeeze tr7 "ipa_schnorr" = (c, tr8) := Prod.mk.eta.symm
    rw [hpairC]
    rfl
  have hrep_ok : IPACore.replayVerifyTranscript C.ipaOps.absorbPoint side tr U comm rPoint vEval proof =
      Except.ok (w, us, c, tr8) := by
    unfold IPACore.replayVerifyTranscript
    have hw_beq := beq_false_of_ne hw_nz
    have hpairW : TranscriptField.squeezeNonZero (F := Scalar) tr4 "ipa_u_scale" = (w, tr5) := Prod.mk.eta.symm
    dsimp only
    rw [show IPACore.initTranscript C.ipaOps.absorbPoint tr U comm rPoint vEval = tr4 from rfl, hpairW]
    dsimp only
    rw [hw_beq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (do
      let __x ← IPACore.replayRoundsLoop C.ipaOps.absorbPoint side ls rs 0 tr5
        (Array.emptyWithCapacity ls.size)
      match __x with
      | (us, tr6) =>
        let tr7 := C.ipaOps.absorbPoint tr6 "ipa_schnorr" rSchnorr
        match TranscriptField.squeeze tr7 "ipa_schnorr" with
        | (c, tr') => pure (w, us, c, tr')) = Except.ok (w, us, c, tr8)
    have hcapL : Array.emptyWithCapacity ls.size = (#[] : Array Scalar) := Array.toList_inj.mp rfl
    rw [hcapL, hrep_loop]
    simp only [Bind.bind, Except.bind]
    have hpairC : TranscriptField.squeeze tr7 "ipa_schnorr" = (c, tr8) := Prod.mk.eta.symm
    rw [hpairC]
    rfl
  refine ⟨proof, tr8, us, c, a0, b0, rAFinal, g0, hprove_ok, hrep_ok,
    hls_sz, hrs_sz, hus_sz, ?_, hrSchnorr_on, hg0_on, hb0_final, rfl, rfl, huScaled_G, ?_, ?_⟩
  · intro i hi hL hR hu
    exact htail_props i hi hL hR hu
  · intro z hu
    have hfg : ∀ (i : Fin (2 ^ rPoint.size)),
        (foldGenScalars z us (batchInvert us))[i.val]'(by
          rw [foldGenScalars_size, batchInvert_size, min_self, hu]; exact i.isLt) =
        (foldGenScalars z us (us.map (·⁻¹)))[i.val]'(by
          rw [foldGenScalars_size, Array.size_map, min_self, hus_sz]; exact i.isLt) := by
      intro i
      simp only [huInvs_eq]
    rw [hgen_loop z hus_sz (by omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hg_i : g[i.val]'(hg_sz.symm ▸ i.isLt) = gens[i.val]'(by omega) := by
      simp [g, Array.getElem_extract]
    rw [hg_i, hfg i]
  · intro hL hR hu
    have hschnorr_eq :
        (FieldModel.toNat c) • ((FieldModel.toNat a0) • C.toG g0 + (FieldModel.toNat (a0 * b0)) • C.toG uScaled +
            (FieldModel.toNat rAFinal) • C.toG ckH) + C.toG proof.rSchnorr =
          (FieldModel.toNat proof.z1) • C.toG g0 + (FieldModel.toNat (proof.z1 * b0)) • C.toG uScaled +
            (FieldModel.toNat proof.z2) • C.toG ckH := by
      have h1 : (FieldModel.toNat proof.z1) • C.toG g0 =
          (FieldModel.toNat c) • ((FieldModel.toNat a0) • C.toG g0) + (FieldModel.toNat rand.schnorrD) • C.toG g0 := by
        change (FieldModel.toNat (c * a0 + rand.schnorrD)) • C.toG g0 = _
        rw [toNat_add_smul (hord _), toNat_mul_smul (hord _)]
      have h2 : (FieldModel.toNat (proof.z1 * b0)) • C.toG uScaled =
          (FieldModel.toNat c) • ((FieldModel.toNat (a0 * b0)) • C.toG uScaled) +
            (FieldModel.toNat (rand.schnorrD * b0)) • C.toG uScaled := by
        change (FieldModel.toNat ((c * a0 + rand.schnorrD) * b0)) • C.toG uScaled = _
        have hmul : (c * a0 + rand.schnorrD) * b0 = c * (a0 * b0) + rand.schnorrD * b0 := by ring
        rw [hmul, toNat_add_smul (hord _), toNat_mul_smul (hord _)]
      have h3 : (FieldModel.toNat proof.z2) • C.toG ckH =
          (FieldModel.toNat c) • ((FieldModel.toNat rAFinal) • C.toG ckH) + (FieldModel.toNat rand.schnorrS) • C.toG ckH := by
        change (FieldModel.toNat (c * rAFinal + rand.schnorrS)) • C.toG ckH = _
        rw [toNat_add_smul (hord _), toNat_mul_smul (hord _)]
      change _ + C.toG rSchnorr = _
      rw [hrSchnorr_G, h1, h2, h3, smul_add, smul_add]
      abel
    refine ⟨hschnorr_eq, ?_⟩
    have hP_final :
        (FieldModel.toNat a0) • C.toG g0 + (FieldModel.toNat (a0 * b0)) • C.toG uScaled +
            (FieldModel.toNat rAFinal) • C.toG ckH =
          (C.toG comm + (FieldModel.toNat vEval) • C.toG uScaled) +
            ∑ t : Fin k,
              ((FieldModel.toNat (us[t.val]'(hus_sz.symm ▸ t.isLt) * us[t.val]'(hus_sz.symm ▸ t.isLt))) •
                  C.toG (ls[t.val]'(hls_sz.symm ▸ t.isLt)) +
               (FieldModel.toNat ((us[t.val]'(hus_sz.symm ▸ t.isLt))⁻¹ * (us[t.val]'(hus_sz.symm ▸ t.isLt))⁻¹)) •
                  C.toG (rs[t.val]'(hrs_sz.symm ▸ t.isLt))) := by
      have hhalg := halg_loop (by omega) (by omega) (by omega) hls_sz hrs_sz hus_sz
      have hinit_sum :
          (∑ i : Fin (2 ^ k),
            (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) • C.toG (g[i.val]'(hg_sz.symm ▸ i.isLt))) +
            (FieldModel.toNat (MLE.innerProd a b)) • C.toG uScaled +
            (FieldModel.toNat rA) • C.toG ckH =
          C.toG comm + (FieldModel.toNat vEval) • C.toG uScaled := by
        have hg_sum :
            (∑ i : Fin (2 ^ k),
              (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) • C.toG (g[i.val]'(hg_sz.symm ▸ i.isLt))) =
            ∑ i : Fin (2 ^ k),
              (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) •
                C.toG (gens[i.val]'(by omega)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hg_i : g[i.val]'(hg_sz.symm ▸ i.isLt) =
              gens[i.val]'(by omega) := by
            simp [g, Array.getElem_extract]
          rw [hg_i]
        rw [hg_sum, ← hv_eq, hC_open]
        abel
      rw [hhalg, hinit_sum]
    have hc_dist :
        (FieldModel.toNat c) • ((C.toG comm + (FieldModel.toNat vEval) • C.toG uScaled) +
            ∑ t : Fin k,
              ((FieldModel.toNat (us[t.val]'(hus_sz.symm ▸ t.isLt) * us[t.val]'(hus_sz.symm ▸ t.isLt))) •
                  C.toG (ls[t.val]'(hls_sz.symm ▸ t.isLt)) +
               (FieldModel.toNat ((us[t.val]'(hus_sz.symm ▸ t.isLt))⁻¹ * (us[t.val]'(hus_sz.symm ▸ t.isLt))⁻¹)) •
                  C.toG (rs[t.val]'(hrs_sz.symm ▸ t.isLt)))) =
          (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • C.toG U)) +
          ∑ t : Fin rPoint.size,
            ((FieldModel.toNat (c * (us[t.val]'(hu.symm ▸ t.isLt) * us[t.val]'(hu.symm ▸ t.isLt)))) •
                C.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
             (FieldModel.toNat (c * ((batchInvert us)[t.val]'(by rw [batchInvert_size, hu]; exact t.isLt) *
                  (batchInvert us)[t.val]'(by rw [batchInvert_size, hu]; exact t.isLt)))) •
                C.toG (proof.R[t.val]'(hR.symm ▸ t.isLt))) := by
      rw [smul_add, huScaled_G, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have huInv_t : (batchInvert us)[t.val]'(by rw [batchInvert_size, hu]; exact t.isLt) =
          (us[t.val]'(hu.symm ▸ t.isLt))⁻¹ := by
        simp only [huInvs_eq, Array.getElem_map]
      rw [huInv_t, smul_add, ← toNat_mul_smul (hord _), ← toNat_mul_smul (hord _)]
    have hg0_fold :
        (FieldModel.toNat proof.z1) • C.toG g0 =
          ∑ i : Fin (2 ^ rPoint.size),
            (FieldModel.toNat ((foldGenScalars proof.z1 us (batchInvert us))[i.val]'(by
              rw [foldGenScalars_size, batchInvert_size, min_self, hu]; exact i.isLt))) •
              C.toG (gens[i.val]'(by omega)) := by
      have hfg : ∀ (i : Fin (2 ^ rPoint.size)),
          (foldGenScalars proof.z1 us (batchInvert us))[i.val]'(by
            rw [foldGenScalars_size, batchInvert_size, min_self, hu]; exact i.isLt) =
          (foldGenScalars proof.z1 us (us.map (·⁻¹)))[i.val]'(by
            rw [foldGenScalars_size, Array.size_map, min_self, hus_sz]; exact i.isLt) := by
        intro i
        simp only [huInvs_eq]
      rw [hgen_loop proof.z1 hus_sz (by omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hg_i : g[i.val]'(hg_sz'.symm ▸ i.isLt) = gens[i.val]'(by omega) := by
        simp [g, Array.getElem_extract]
      rw [hg_i, hfg i]
    dsimp only [w, sqW, tr4] at hc_dist huScaled_G ⊢
    erw [← hc_dist, ← hP_final, hschnorr_eq, hg0_fold, huScaled_G]
    rfl


private theorem verifyWith_lhs_rhs_G
    (hord : ∀ P : G, FieldModel.modulus Scalar • P = 0)
    (ckH U comm : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (w c : Scalar) (us : Array Scalar) (gAcc : Jacobian)
    (hU_on : C.ipaOps.affineIsOnCurve U = true)
    (hck_on : C.ipaOps.affineIsOnCurve ckH = true)
    (hC_on : C.ipaOps.affineIsOnCurve comm = true)
    (hrS_on : C.ipaOps.affineIsOnCurve proof.rSchnorr = true)
    (hL : proof.L.size = rPoint.size)
    (hR : proof.R.size = rPoint.size)
    (hus : us.size = rPoint.size)
    (hL_on : ∀ i (_hi : i < rPoint.size) (hLi : i < proof.L.size), C.ipaOps.affineIsOnCurve proof.L[i] = true)
    (hR_on : ∀ i (_hi : i < rPoint.size) (hRi : i < proof.R.size), C.ipaOps.affineIsOnCurve proof.R[i] = true)
    (hgAcc_on : C.isOnJac gAcc) :
    let uInvs := batchInvert us
    let b0 := computeFinalB rPoint us uInvs
    let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul U w)
    let lhsBase := C.ipaOps.jacAdd (C.ipaOps.affineScalarMul comm c) (C.ipaOps.affineScalarMul uScaled (c * vEval))
    let lhs := C.ipaOps.jacAdd (IPACore.verifyLhsLoop C.ipaOps proof.L proof.R us uInvs c 0 lhsBase)
      (C.ipaOps.affineToJac proof.rSchnorr)
    let rhs := C.ipaOps.jacAdd (C.ipaOps.jacAdd gAcc (C.ipaOps.affineScalarMul uScaled (proof.z1 * b0)))
      (C.ipaOps.affineScalarMul ckH proof.z2)
    C.isOnJac lhs ∧
    C.isOnJac rhs ∧
    C.toGJ lhs =
      (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • C.toG U)) +
      ∑ t : Fin rPoint.size,
        ((FieldModel.toNat (c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt)))) •
            C.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
         (FieldModel.toNat (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
              uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt)))) •
            C.toG (proof.R[t.val]'(hR.symm ▸ t.isLt))) +
      C.toG proof.rSchnorr ∧
    C.toGJ rhs =
      C.toGJ gAcc + (FieldModel.toNat (proof.z1 * b0)) • ((FieldModel.toNat w) • C.toG U) +
        (FieldModel.toNat proof.z2) • C.toG ckH := by
  intro uInvs b0 uScaled lhsBase lhs rhs
  have huInvs_sz : uInvs.size = rPoint.size := by dsimp only [uInvs]; rw [batchInvert_size, hus]
  have huScaled_on : C.ipaOps.affineIsOnCurve uScaled = true :=
    C.jacToAffine_onCurve _ (C.affineScalarMul_onCurve U w hU_on)
  have huScaled_G : C.toG uScaled = (FieldModel.toNat w) • C.toG U := by
    dsimp only [uScaled]
    rw [C.jacToAffine_toG _ (C.affineScalarMul_onCurve U w hU_on), C.affineScalarMul_toG U w hU_on]
  have hlhsBase_on : C.isOnJac lhsBase :=
    C.jacAdd_onCurve _ _ (C.affineScalarMul_onCurve comm c hC_on)
      (C.affineScalarMul_onCurve uScaled (c * vEval) huScaled_on)
  have hlhsBase_G : C.toGJ lhsBase =
      (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • C.toG U)) := by
    dsimp only [lhsBase]
    rw [C.jacAdd_toG _ _ (C.affineScalarMul_onCurve comm c hC_on)
        (C.affineScalarMul_onCurve uScaled (c * vEval) huScaled_on),
      C.affineScalarMul_toG comm c hC_on,
      C.affineScalarMul_toG uScaled (c * vEval) huScaled_on,
      huScaled_G, toNat_mul_smul (hord _), smul_add]
  obtain ⟨hloop_on, hloop_G⟩ := verifyLhsLoop_spec (C := C) proof.L proof.R us uInvs c
    hL hR hus huInvs_sz
    (fun i hi => hL_on i hi (hL.symm ▸ hi))
    (fun i hi => hR_on i hi (hR.symm ▸ hi))
    rPoint.size 0 (Nat.sub_zero _).symm (Nat.zero_le _) lhsBase hlhsBase_on
  have hlhs_on : C.isOnJac lhs := C.jacAdd_onCurve _ _ hloop_on (C.affineToJac_onCurve _ hrS_on)
  have hrhs_on : C.isOnJac rhs :=
    C.jacAdd_onCurve _ _
      (C.jacAdd_onCurve _ _ hgAcc_on
        (C.affineScalarMul_onCurve uScaled (proof.z1 * b0) huScaled_on))
      (C.affineScalarMul_onCurve ckH proof.z2 hck_on)
  refine ⟨hlhs_on, hrhs_on, ?_, ?_⟩
  · dsimp only [lhs]
    rw [C.jacAdd_toG _ _ hloop_on (C.affineToJac_onCurve _ hrS_on),
      C.affineToJac_toG _ hrS_on, hloop_G, hlhsBase_G]
    simp only [Nat.zero_add]
  · dsimp only [rhs]
    rw [C.jacAdd_toG _ _
        (C.jacAdd_onCurve _ _ hgAcc_on
          (C.affineScalarMul_onCurve uScaled (proof.z1 * b0) huScaled_on))
        (C.affineScalarMul_onCurve ckH proof.z2 hck_on),
      C.jacAdd_toG _ _ hgAcc_on
        (C.affineScalarMul_onCurve uScaled (proof.z1 * b0) huScaled_on),
      C.affineScalarMul_toG uScaled (proof.z1 * b0) huScaled_on,
      C.affineScalarMul_toG ckH proof.z2 hck_on, huScaled_G]

/-- Named `Prop` specification for `IPACore.verifyWith` acceptance (`D87`). -/
structure IPAVerifySpec
    (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ByteTranscript) (comm : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (trOut : ByteTranscript) : Prop where
  k_pos : 1 ≤ rPoint.size
  k_le : rPoint.size ≤ 62
  gens_le : 2 ^ rPoint.size ≤ gensCount
  L_size : proof.L.size = rPoint.size
  R_size : proof.R.size = rPoint.size
  exists_opening :
    ∃ U, deriveU? = some U ∧
      C.ipaOps.affineIsOnCurve U = true ∧
      C.ipaOps.affineIsOnCurve ckH = true ∧
      C.ipaOps.affineIsOnCurve comm = true ∧
      C.ipaOps.affineIsOnCurve proof.rSchnorr = true ∧
      (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), C.ipaOps.affineIsOnCurve proof.L[i] = true) ∧
      (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), C.ipaOps.affineIsOnCurve proof.R[i] = true) ∧
      ∃ (w : Scalar) (us : Array Scalar) (c : Scalar) (gAcc : Jacobian),
        IPACore.replayVerifyTranscript C.ipaOps.absorbPoint side tr U comm rPoint vEval proof =
          Except.ok (w, us, c, trOut) ∧
        us.size = rPoint.size ∧
        commitChecked (foldGenScalars proof.z1 us (batchInvert us)) = Except.ok gAcc ∧
        ∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
          let uInvs := batchInvert us
          let b0 := computeFinalB rPoint us uInvs
          (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • C.toG U)) +
            (∑ t : Fin rPoint.size,
              ((FieldModel.toNat (c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt)))) •
                  C.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
               (FieldModel.toNat (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
                    uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt)))) •
                  C.toG (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
            C.toG proof.rSchnorr =
            C.toGJ gAcc + (FieldModel.toNat (proof.z1 * b0)) • ((FieldModel.toNat w) • C.toG U) +
              (FieldModel.toNat proof.z2) • C.toG ckH

/-- Exact iff characterization of `IPACore.verifyWith` via `Std.WP` `vcgen` and `IPAVerifySpec`. -/
theorem verifyWith_spec_iff
    (hord : ∀ P : G, FieldModel.modulus Scalar • P = 0)
    (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ByteTranscript) (comm : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (trOut : ByteTranscript)
    (hcommit_ok : ∀ s' : Array Scalar, s'.size = 2 ^ rPoint.size → 2 ^ rPoint.size ≤ gensCount →
      ∃ gAcc, commitChecked s' = Except.ok gAcc ∧ C.isOnJac gAcc) :
    IPACore.verifyWith C.ipaOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof =
      Except.ok trOut ↔
      IPAVerifySpec (C := C) side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof trOut := by
  refine except_eq_ok_iff_of_triples
    (prog := IPACore.verifyWith C.ipaOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof)
    (Q := fun v => IPAVerifySpec (C := C) side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof v)
    ?_ ?_ trOut
  · have hrepSpec : ∀ U, proof.L.size = proof.R.size →
        Std.WP.Triple (IPACore.replayVerifyTranscript C.ipaOps.absorbPoint side tr U comm rPoint vEval proof)
          True (fun res =>
            IPACore.replayVerifyTranscript C.ipaOps.absorbPoint side tr U comm rPoint vEval proof = .ok res ∧
            res.2.1.size = proof.L.size) ⊤ := by
      intro U hLR
      obtain ⟨w, us, c, tr', hrep, _, hus, _⟩ :=
        replayVerifyTranscript_spec (C := C) side tr U comm rPoint vEval proof hLR
      rw [hrep]
      exact ⟨fun _ => ⟨rfl, hus⟩⟩
    have hcommSpec : ∀ s' : Array Scalar, s'.size = 2 ^ rPoint.size → 2 ^ rPoint.size ≤ gensCount →
        Std.WP.Triple (commitChecked s') True
          (fun gAcc => commitChecked s' = .ok gAcc ∧ C.isOnJac gAcc) ⊤ := by
      intro s' hsz hge
      obtain ⟨gAcc, hok, hon⟩ := hcommit_ok s' hsz hge
      rw [hok]
      exact ⟨fun _ => ⟨rfl, hon⟩⟩
    cases hU_eq : deriveU? with
    | none =>
      unfold IPACore.verifyWith
      vcgen
      all_goals trivial
    | some U =>
      unfold IPACore.verifyWith
      vcgen [hrepSpec, hcommSpec]
      all_goals try trivial
      all_goals simp +zetaDelta only [Bool.not_eq_true', bne_iff_ne, beq_iff_eq, Bool.not_eq_false,
        Classical.not_not, not_lt] at *
      all_goals first
        | omega
        | (rcases ‹IPACore.replayVerifyTranscript .. = .ok _ ∧ _› with ⟨_, husL⟩
           rw [foldGenScalars_size, batchInvert_size, min_self, husL, ‹proof.L.size = rPoint.size›])
        | (
          have hk_pos : 1 ≤ rPoint.size := by omega
          have hk_le : rPoint.size ≤ 62 := by omega
          have hgens_le : 2 ^ rPoint.size ≤ gensCount := by omega
          have hL : proof.L.size = rPoint.size := ‹_›
          have hR : proof.R.size = rPoint.size := ‹_›
          have hU_on : C.ipaOps.affineIsOnCurve U = true := ‹_›
          have hck_on : C.ipaOps.affineIsOnCurve ckH = true := ‹_›
          have hC_on : C.ipaOps.affineIsOnCurve comm = true := ‹_›
          have hrS_on : C.ipaOps.affineIsOnCurve proof.rSchnorr = true := ‹_›
          have hL_on : ∀ i (_hi : i < rPoint.size) (hLi : i < proof.L.size), C.ipaOps.affineIsOnCurve proof.L[i] = true :=
            fun i _ hLi => (Array.all_eq_true.mp ‹proof.L.all C.ipaOps.affineIsOnCurve = true›) i hLi
          have hR_on : ∀ i (_hi : i < rPoint.size) (hRi : i < proof.R.size), C.ipaOps.affineIsOnCurve proof.R[i] = true :=
            fun i _ hRi => (Array.all_eq_true.mp ‹proof.R.all C.ipaOps.affineIsOnCurve = true›) i hRi
          rcases ‹IPACore.replayVerifyTranscript .. = .ok _ ∧ _› with ⟨hrep, husL⟩
          rcases ‹commitChecked _ = .ok _ ∧ _› with ⟨hgAcc_ok, hgAcc_on⟩
          have hus : us.size = rPoint.size := husL.trans hL
          refine ⟨hk_pos, hk_le, hgens_le, hL, hR, U, rfl, hU_on, hck_on, hC_on, hrS_on,
            hL_on, hR_on, w, us, c, gAcc, hrep, hus, hgAcc_ok, ?_⟩
          intro hL' hR' hus'
          obtain ⟨hlhs_on, hrhs_on, hlhs_G, hrhs_G⟩ := verifyWith_lhs_rhs_G (C := C) hord ckH U comm
            rPoint vEval proof w c us gAcc hU_on hck_on hC_on hrS_on hL' hR' hus' hL_on hR_on hgAcc_on
          have heq_G := (C.jacEq_iff _ _ hlhs_on hrhs_on).mp ‹C.ipaOps.jacEq _ _ = true›
          dsimp only
          rw [← hlhs_G, ← hrhs_G]
          exact heq_G)
  · rintro trOut' ⟨hk_pos, hk_le, hgens_le, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on,
        hL_on, hR_on, w, us, c, gAcc, hrep, hus, hgAcc_ok, halg⟩
    have hL_all : proof.L.all C.ipaOps.affineIsOnCurve = true :=
      Array.all_eq_true.mpr fun i hi => hL_on i (by omega) hi
    have hR_all : proof.R.all C.ipaOps.affineIsOnCurve = true :=
      Array.all_eq_true.mpr fun i hi => hR_on i (by omega) hi
    have hs'_sz : (foldGenScalars proof.z1 us (batchInvert us)).size = 2 ^ rPoint.size := by
      rw [foldGenScalars_size, batchInvert_size, min_self, hus]
    obtain ⟨gAcc', hgAcc'_ok, hgAcc'_on⟩ := hcommit_ok _ hs'_sz hgens_le
    have hgEq : gAcc = gAcc' := by
      have h : Except.ok gAcc = Except.ok gAcc' := hgAcc_ok.symm.trans hgAcc'_ok
      simpa using h
    subst hgEq
    obtain ⟨hlhs_on, hrhs_on, hlhs_G, hrhs_G⟩ := verifyWith_lhs_rhs_G (C := C) hord ckH U comm
      rPoint vEval proof w c us gAcc hU_on hck_on hC_on hrS_on hL hR hus hL_on hR_on hgAcc'_on
    have hjac_eq : C.ipaOps.jacEq _ _ = true :=
      (C.jacEq_iff _ _ hlhs_on hrhs_on).mpr (by rw [hlhs_G, hrhs_G]; exact halg hL hR hus)
    have hrepTrip : Std.WP.Triple
        (IPACore.replayVerifyTranscript C.ipaOps.absorbPoint side tr U comm rPoint vEval proof)
        True (fun res => res = (w, us, c, trOut')) ⊥ := by
      rw [hrep]; exact ⟨fun _ => rfl⟩
    have hcommTrip : ∀ s', s' = foldGenScalars proof.z1 us (batchInvert us) →
        Std.WP.Triple (commitChecked s') True (fun g => g = gAcc) ⊥ := by
      rintro s' rfl; rw [hgAcc_ok]; exact ⟨fun _ => rfl⟩
    unfold IPACore.verifyWith
    rw [hU]
    vcgen [hrepTrip, hcommTrip]
    all_goals simp_all +zetaDelta
    all_goals omega

theorem verifyWith_eq_ok_iff
    (hord : ∀ P : G, FieldModel.modulus Scalar • P = 0)
    (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ByteTranscript) (comm : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (trOut : ByteTranscript)
    (hcommit_ok : ∀ s' : Array Scalar, s'.size = 2 ^ rPoint.size → 2 ^ rPoint.size ≤ gensCount →
      ∃ gAcc, commitChecked s' = Except.ok gAcc ∧ C.isOnJac gAcc) :
    IPACore.verifyWith C.ipaOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof =
      Except.ok trOut ↔
      1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ gensCount ∧
      proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
      (∃ U, deriveU? = some U ∧
        C.ipaOps.affineIsOnCurve U = true ∧
        C.ipaOps.affineIsOnCurve ckH = true ∧
        C.ipaOps.affineIsOnCurve comm = true ∧
        C.ipaOps.affineIsOnCurve proof.rSchnorr = true ∧
        (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), C.ipaOps.affineIsOnCurve proof.L[i] = true) ∧
        (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), C.ipaOps.affineIsOnCurve proof.R[i] = true) ∧
        ∃ (w : Scalar) (us : Array Scalar) (c : Scalar) (gAcc : Jacobian),
          IPACore.replayVerifyTranscript C.ipaOps.absorbPoint side tr U comm rPoint vEval proof =
            Except.ok (w, us, c, trOut) ∧
          us.size = rPoint.size ∧
          commitChecked (foldGenScalars proof.z1 us (batchInvert us)) = Except.ok gAcc ∧
          ∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
            let uInvs := batchInvert us
            let b0 := computeFinalB rPoint us uInvs
            (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • C.toG U)) +
              (∑ t : Fin rPoint.size,
                ((FieldModel.toNat (c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt)))) •
                    C.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
                 (FieldModel.toNat (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
                      uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt)))) •
                    C.toG (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
              C.toG proof.rSchnorr =
              C.toGJ gAcc + (FieldModel.toNat (proof.z1 * b0)) • ((FieldModel.toNat w) • C.toG U) +
                (FieldModel.toNat proof.z2) • C.toG ckH) := by
  rw [verifyWith_spec_iff (C := C) hord side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof trOut hcommit_ok]
  exact ⟨fun h => ⟨h.k_pos, h.k_le, h.gens_le, h.L_size, h.R_size, h.exists_opening⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

theorem verifyWith_toMathlib_of_ok
    (hord : ∀ P : G, FieldModel.modulus Scalar • P = 0)
    (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ByteTranscript) (comm : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (trOut : ByteTranscript)
    (hcommit_ok : ∀ s' : Array Scalar, s'.size = 2 ^ rPoint.size → 2 ^ rPoint.size ≤ gensCount →
      ∃ gAcc, commitChecked s' = Except.ok gAcc ∧ C.isOnJac gAcc)
    (hv : IPACore.verifyWith C.ipaOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof =
      Except.ok trOut) :
    1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ gensCount ∧
    proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
    (∃ U, deriveU? = some U ∧
      C.ipaOps.affineIsOnCurve U = true ∧
      C.ipaOps.affineIsOnCurve ckH = true ∧
      C.ipaOps.affineIsOnCurve comm = true ∧
      C.ipaOps.affineIsOnCurve proof.rSchnorr = true ∧
      (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), C.ipaOps.affineIsOnCurve proof.L[i] = true) ∧
      (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), C.ipaOps.affineIsOnCurve proof.R[i] = true) ∧
      ∃ (w : Scalar) (us : Array Scalar) (c : Scalar) (gAcc : Jacobian),
        IPACore.replayVerifyTranscript C.ipaOps.absorbPoint side tr U comm rPoint vEval proof =
          Except.ok (w, us, c, trOut) ∧
        us.size = rPoint.size ∧
        commitChecked (foldGenScalars proof.z1 us (batchInvert us)) = Except.ok gAcc ∧
        ∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
          let uInvs := batchInvert us
          let b0 := computeFinalB rPoint us uInvs
          (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • C.toG U)) +
            (∑ t : Fin rPoint.size,
              ((FieldModel.toNat (c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt)))) •
                  C.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
               (FieldModel.toNat (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
                    uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt)))) •
                  C.toG (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
            C.toG proof.rSchnorr =
            C.toGJ gAcc + (FieldModel.toNat (proof.z1 * b0)) • ((FieldModel.toNat w) • C.toG U) +
              (FieldModel.toNat proof.z2) • C.toG ckH) :=
  (verifyWith_eq_ok_iff (C := C) hord side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof trOut hcommit_ok).mp hv

/-! ### Generic `LawfulCommitmentKey` IPA Completeness & Verifier Corollaries -/

private theorem generic_ipa_verify_eq_ok_iff {ck : CK} (hck : LawfulCommitmentKey (C := C) ck)
    (tr : ByteTranscript) (comm : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (trOut : ByteTranscript) :
    IPACore.verifyWith C.ipaOps C.side C.deriveU? (C.ckGens ck).size (C.ckH ck)
      (C.commitChecked ck) tr comm rPoint vEval proof = Except.ok trOut ↔
      1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ (C.ckGens ck).size ∧
      proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
      (∃ U, C.deriveU? = some U ∧
        C.ipaOps.affineIsOnCurve U = true ∧
        C.ipaOps.affineIsOnCurve (C.ckH ck) = true ∧
        C.ipaOps.affineIsOnCurve comm = true ∧
        C.ipaOps.affineIsOnCurve proof.rSchnorr = true ∧
        (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), C.ipaOps.affineIsOnCurve proof.L[i] = true) ∧
        (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), C.ipaOps.affineIsOnCurve proof.R[i] = true) ∧
        ∃ (w : Scalar) (us : Array Scalar) (c : Scalar),
          IPACore.replayVerifyTranscript C.ipaOps.absorbPoint C.side tr U comm rPoint vEval proof =
            Except.ok (w, us, c, trOut) ∧
          us.size = rPoint.size ∧
          ∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
            let uInvs := batchInvert us
            let b0 := computeFinalB rPoint us uInvs
            let s' := foldGenScalars proof.z1 us uInvs
            (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • C.toG U)) +
              (∑ t : Fin rPoint.size,
                ((FieldModel.toNat (c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt)))) •
                    C.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
                 (FieldModel.toNat (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
                      uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt)))) •
                    C.toG (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
              C.toG proof.rSchnorr =
              C.toG (C.commitBlindedAffine ck s' 0) +
                (FieldModel.toNat (proof.z1 * b0)) • ((FieldModel.toNat w) • C.toG U) +
                (FieldModel.toNat proof.z2) • C.toG (C.ckH ck)) := by
  have hcommit_ok : ∀ s' : Array Scalar, s'.size = 2 ^ rPoint.size → 2 ^ rPoint.size ≤ (C.ckGens ck).size →
      ∃ gAcc, C.commitChecked ck s' = Except.ok gAcc ∧ C.isOnJac gAcc := fun s' hs' hgens =>
    ⟨C.commit ck s', C.commitChecked_eq_commit ck s' (by omega),
      CommitmentModel.commit_isOnCurve hck s' (by omega)⟩
  rw [verifyWith_eq_ok_iff (C := C) hck.order_dvd C.side C.deriveU? (C.ckGens ck).size (C.ckH ck)
    (C.commitChecked ck) tr comm rPoint vEval proof trOut hcommit_ok]
  constructor
  · rintro ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
      w, us, c, gAcc, hrep, hus, hgAcc_ok, halg⟩
    refine ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
      w, us, c, hrep, hus, fun hL' hR' hus' => ?_⟩
    have hs'_sz : (foldGenScalars proof.z1 us (batchInvert us)).size ≤ (C.ckGens ck).size := by
      rw [foldGenScalars_size, batchInvert_size, min_self, hus']; exact hgens
    have hg_eq : gAcc = C.commit ck (foldGenScalars proof.z1 us (batchInvert us)) := by
      have h1 : Except.ok gAcc = Except.ok (C.commit ck _) :=
        hgAcc_ok.symm.trans (C.commitChecked_eq_commit ck _ hs'_sz)
      cases h1; rfl
    have hg_toG : C.toGJ gAcc = C.toG (C.commitBlindedAffine ck (foldGenScalars proof.z1 us (batchInvert us)) 0) := by
      rw [hg_eq, C.commitBlindedAffine_zero_eq ck _ hck.h_onCurve,
        C.jacToAffine_toG _ (CommitmentModel.commit_isOnCurve hck _ hs'_sz)]
    have h0 := halg hL' hR' hus'
    rwa [hg_toG] at h0
  · rintro ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
      w, us, c, hrep, hus, halg⟩
    have hs'_sz : (foldGenScalars proof.z1 us (batchInvert us)).size ≤ (C.ckGens ck).size := by
      rw [foldGenScalars_size, batchInvert_size, min_self, hus]; exact hgens
    refine ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
      w, us, c, C.commit ck (foldGenScalars proof.z1 us (batchInvert us)),
      hrep, hus, C.commitChecked_eq_commit ck _ hs'_sz, fun hL' hR' hus' => ?_⟩
    have hg_toG : C.toGJ (C.commit ck (foldGenScalars proof.z1 us (batchInvert us))) =
        C.toG (C.commitBlindedAffine ck (foldGenScalars proof.z1 us (batchInvert us)) 0) := by
      rw [C.commitBlindedAffine_zero_eq ck _ hck.h_onCurve,
        C.jacToAffine_toG _ (CommitmentModel.commit_isOnCurve hck _ hs'_sz)]
    rw [hg_toG]
    exact halg hL' hR' hus'

private theorem generic_ipa_verify_toG_of_ok {ck : CK} (hck : LawfulCommitmentKey (C := C) ck)
    {tr : ByteTranscript} {comm : Affine} {rPoint : Array Scalar} {vEval : Scalar}
    {proof : IPAProof Affine Scalar} {trOut : ByteTranscript}
    (hv : IPACore.verifyWith C.ipaOps C.side C.deriveU? (C.ckGens ck).size (C.ckH ck)
      (C.commitChecked ck) tr comm rPoint vEval proof = Except.ok trOut) :
    1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ (C.ckGens ck).size ∧
    proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
    (∃ U, C.deriveU? = some U ∧
      C.ipaOps.affineIsOnCurve U = true ∧
      C.ipaOps.affineIsOnCurve (C.ckH ck) = true ∧
      C.ipaOps.affineIsOnCurve comm = true ∧
      C.ipaOps.affineIsOnCurve proof.rSchnorr = true ∧
      (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), C.ipaOps.affineIsOnCurve proof.L[i] = true) ∧
      (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), C.ipaOps.affineIsOnCurve proof.R[i] = true) ∧
      ∃ (w : Scalar) (us : Array Scalar) (c : Scalar),
        IPACore.replayVerifyTranscript C.ipaOps.absorbPoint C.side tr U comm rPoint vEval proof =
          Except.ok (w, us, c, trOut) ∧
        us.size = rPoint.size ∧
        ∀ (hgens : 2 ^ rPoint.size ≤ (C.ckGens ck).size)
          (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
          let uInvs := batchInvert us
          let b0 := computeFinalB rPoint us uInvs
          let s' := foldGenScalars proof.z1 us uInvs
          (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • C.toG U)) +
            (∑ t : Fin rPoint.size,
              ((FieldModel.toNat (c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt)))) •
                  C.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
               (FieldModel.toNat (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
                    uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt)))) •
                  C.toG (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
            C.toG proof.rSchnorr =
            (∑ i : Fin (2 ^ rPoint.size),
              (FieldModel.toNat (s'[i.val]'(by
                have hs' : s'.size = 2 ^ rPoint.size := by
                  dsimp only [s']; rw [foldGenScalars_size, batchInvert_size, min_self, hus]
                exact hs'.symm ▸ i.isLt))) •
                C.toG ((C.ckGens ck)[i.val]'(by omega))) +
              (FieldModel.toNat (proof.z1 * b0)) • ((FieldModel.toNat w) • C.toG U) +
              (FieldModel.toNat proof.z2) • C.toG (C.ckH ck)) := by
  obtain ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
    w, us, c, hrep, hus, halg⟩ := (generic_ipa_verify_eq_ok_iff hck tr comm rPoint vEval proof trOut).mp hv
  refine ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
    w, us, c, hrep, hus, fun _hgens hL' hR' hus' => ?_⟩
  have hs'_sz : (foldGenScalars proof.z1 us (batchInvert us)).size = 2 ^ rPoint.size := by
    rw [foldGenScalars_size, batchInvert_size, min_self, hus']
  have hc_fin := CommitmentModel.commitBlindedAffine_toG_fin hck
    (foldGenScalars proof.z1 us (batchInvert us)) hs'_sz 0 hgens
  simp only [FieldModel.toNat_zero, zero_smul, add_zero] at hc_fin
  have h0 := halg hL' hR' hus'
  dsimp only at h0 ⊢
  rwa [hc_fin] at h0

private theorem generic_ipa_prove_complete_toG {ck : CK} (hck : LawfulCommitmentKey (C := C) ck)
    (U : Affine) (hU : C.deriveU? = some U) (hU_on : C.ipaOps.affineIsOnCurve U = true)
    (tr : ByteTranscript) (comm : Affine) (rPoint : Array Scalar)
    (vEval : Scalar) (a : Array Scalar) (rA : Scalar) (rand : IPARandomness Scalar)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ (C.ckGens ck).size)
    (hUS : (2 ^ rPoint.size) * 64 < USize.size)
    (hC_on : C.ipaOps.affineIsOnCurve comm = true)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint))
    (hC_open : C.toG comm =
      (∑ i : Fin (2 ^ rPoint.size),
        (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) • C.toG ((C.ckGens ck)[i.val]'(by omega))) +
      (FieldModel.toNat rA) • C.toG (C.ckH ck)) :
    let tr4 := IPACore.initTranscript C.ipaOps.absorbPoint tr U comm rPoint vEval
    let (w, _) := TranscriptField.squeezeNonZero tr4 "ipa_u_scale"
    let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul U w)
    ∃ (proof : IPAProof Affine Scalar) (trOut : ByteTranscript)
      (us : Array Scalar) (c a0 b0 rAFinal : Scalar) (g0 : Affine),
      IPACore.proveWith C.ipaOps C.side C.deriveU? (C.ckGens ck) (C.ckH ck) tr comm rPoint vEval a rA rand =
        Except.ok (proof, trOut) ∧
      IPACore.verifyWith C.ipaOps C.side C.deriveU? (C.ckGens ck).size (C.ckH ck)
        (C.commitChecked ck) tr comm rPoint vEval proof = Except.ok trOut ∧
      IPACore.replayVerifyTranscript C.ipaOps.absorbPoint C.side tr U comm rPoint vEval proof =
        Except.ok (w, us, c, trOut) ∧
      proof.L.size = rPoint.size ∧
      proof.R.size = rPoint.size ∧
      us.size = rPoint.size ∧
      C.ipaOps.affineIsOnCurve g0 = true ∧
      b0 = computeFinalB rPoint us (batchInvert us) ∧
      proof.z1 = c * a0 + rand.schnorrD ∧
      proof.z2 = c * rAFinal + rand.schnorrS ∧
      (FieldModel.toNat c) • ((FieldModel.toNat a0) • C.toG g0 +
          (FieldModel.toNat (a0 * b0)) • C.toG uScaled +
          (FieldModel.toNat rAFinal) • C.toG (C.ckH ck)) + C.toG proof.rSchnorr =
        (FieldModel.toNat proof.z1) • C.toG g0 + (FieldModel.toNat (proof.z1 * b0)) • C.toG uScaled +
          (FieldModel.toNat proof.z2) • C.toG (C.ckH ck) ∧
      (∀ (z : Scalar) (_hu : us.size = rPoint.size),
        (FieldModel.toNat z) • C.toG g0 =
          C.toG (C.commitBlindedAffine ck (foldGenScalars z us (batchInvert us)) 0)) := by
  obtain ⟨proof, trOut, us, c, a0, b0, rAFinal, g0,
    hprove_ok, hrep_ok, hL_sz, hR_sz, hus_sz, htail_on, hrS_on, hg0_on,
    hb0_eq, hz1_eq, hz2_eq, _huScaled_G, hgen_fold, halg_pair⟩ :=
    proveWith_complete (C := C) hck.order_dvd C.side C.deriveU? U hU hU_on (C.ckGens ck) (C.ckH ck)
      tr comm rPoint vEval a rA rand hk_pos hk_le ha_sz hgens_le hUS
      (fun i hi => hck.gens_onCurve i (by omega)) hck.h_onCurve hC_on hv_eq hC_open
  obtain ⟨hschnorr, hverify_alg⟩ := halg_pair hL_sz hR_sz hus_sz
  have hgen_commit : ∀ (z : Scalar) (hu : us.size = rPoint.size),
      (FieldModel.toNat z) • C.toG g0 =
        C.toG (C.commitBlindedAffine ck (foldGenScalars z us (batchInvert us)) 0) := by
    intro z hu
    have hs_sz : (foldGenScalars z us (batchInvert us)).size = 2 ^ rPoint.size := by
      rw [foldGenScalars_size, batchInvert_size, min_self, hu]
    have hfin := CommitmentModel.commitBlindedAffine_toG_fin hck _ hs_sz 0 hgens_le
    simp only [FieldModel.toNat_zero, zero_smul, add_zero] at hfin
    rw [hfin]
    exact hgen_fold z hu
  have hverify_ok : IPACore.verifyWith C.ipaOps C.side C.deriveU? (C.ckGens ck).size (C.ckH ck)
      (C.commitChecked ck) tr comm rPoint vEval proof = Except.ok trOut := by
    refine (generic_ipa_verify_eq_ok_iff hck tr comm rPoint vEval proof trOut).mpr
      ⟨hk_pos, hk_le, hgens_le, hL_sz, hR_sz, U, hU, hU_on, hck.h_onCurve, hC_on, hrS_on,
        fun i hi hLi => (htail_on i hi hLi (by omega) (by omega)).1,
        fun i hi hRi => (htail_on i hi (by omega) hRi (by omega)).2.1,
        _, us, c, hrep_ok, hus_sz, fun hL' hR' hus' => ?_⟩
    have hs_sz : (foldGenScalars proof.z1 us (batchInvert us)).size = 2 ^ rPoint.size := by
      rw [foldGenScalars_size, batchInvert_size, min_self, hus']
    have hfin := CommitmentModel.commitBlindedAffine_toG_fin hck _ hs_sz 0 hgens_le
    simp only [FieldModel.toNat_zero, zero_smul, add_zero] at hfin
    dsimp only
    rw [hfin]
    rw [hb0_eq] at hverify_alg
    exact hverify_alg
  exact ⟨proof, trOut, us, c, a0, b0, rAFinal, g0, hprove_ok, hverify_ok, hrep_ok,
    hL_sz, hR_sz, hus_sz, hg0_on, hb0_eq, hz1_eq, hz2_eq, hschnorr, hgen_commit⟩

end GenericIPA

/-! ## Section 5: Concrete `Pallas.IPA` and `Vesta.IPA` Specializations -/

section ConcreteIPA

theorem Pallas.IPA.batchInvert_spec (xs : Array VestaFp) :
    (batchInvert xs).size = xs.size ∧
    (∀ i (hi : i < xs.size),
      (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) = (xs[i])⁻¹) ∧
    (∀ i (hi : i < xs.size), xs[i] = 0 →
      (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) = 0) :=
  Lurk.Nova.batchInvert_spec xs

theorem Pallas.IPA.foldGenScalars_size (z1 : VestaFp) (u uInv : Array VestaFp) :
    (Pallas.IPA.foldGenScalars z1 u uInv).size = 2 ^ min u.size uInv.size :=
  Lurk.Nova.foldGenScalars_size z1 u uInv

theorem Pallas.IPA.computeFinalB_eq (rPoint u uInv : Array VestaFp) :
    Pallas.IPA.computeFinalB rPoint u uInv =
      ∏ j : Fin (min rPoint.size (min u.size uInv.size)),
        (uInv[j.val]'(by omega) * (1 - rPoint[j.val]'(by omega)) +
          u[j.val]'(by omega) * rPoint[j.val]'(by omega)) :=
  Lurk.Nova.computeFinalB_eq rPoint u uInv

theorem Pallas.IPA.verify_eq_ok_iff {ck : Lurk.Pallas.GeneratorParams}
    (hck : Pallas.PedersenHomomorphic ck)
    (tr : ByteTranscript) (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp)
    (vEval : VestaFp) (proof : IPAProof Lurk.Pallas.Affine VestaFp) (trOut : ByteTranscript) :
    Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ↔
      1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ ck.gens.size ∧
      proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
      (∃ U, Pallas.IPA.deriveU? = some U ∧
        U.isOnCurve = true ∧ ck.h.isOnCurve = true ∧ C.isOnCurve = true ∧
        proof.rSchnorr.isOnCurve = true ∧
        (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), proof.L[i].isOnCurve = true) ∧
        (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), proof.R[i].isOnCurve = true) ∧
        ∃ (w : VestaFp) (us : Array VestaFp) (c : VestaFp),
          IPACore.replayVerifyTranscript ByteTranscript.absorbPallasPoint "Pallas" tr U C rPoint vEval proof =
            Except.ok (w, us, c, trOut) ∧
          us.size = rPoint.size ∧
          ∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
            let uInvs := batchInvert us
            let b0 := Pallas.IPA.computeFinalB rPoint us uInvs
            let s' := Pallas.IPA.foldGenScalars proof.z1 us uInvs
            c.toNat • (Pallas.toMathlib C + vEval.toNat • (w.toNat • Pallas.toMathlib U)) +
              (∑ t : Fin rPoint.size,
                ((c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt))).toNat •
                    Pallas.toMathlib (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
                 (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
                      uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt))).toNat •
                    Pallas.toMathlib (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
              Pallas.toMathlib proof.rSchnorr =
              Pallas.toMathlib (Lurk.Pallas.commitBlindedAffine ck s' 0) +
                (proof.z1 * b0).toNat • (w.toNat • Pallas.toMathlib U) +
                proof.z2.toNat • Pallas.toMathlib ck.h) :=
  generic_ipa_verify_eq_ok_iff hck tr C rPoint vEval proof trOut

theorem Pallas.IPA.verify_toMathlib_of_ok {ck : Lurk.Pallas.GeneratorParams}
    (hck : Pallas.PedersenHomomorphic ck)
    {tr : ByteTranscript} {C : Lurk.Pallas.Affine} {rPoint : Array VestaFp}
    {vEval : VestaFp} {proof : IPAProof Lurk.Pallas.Affine VestaFp} {trOut : ByteTranscript}
    (hv : Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut) :
    1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ ck.gens.size ∧
    proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
    (∃ U, Pallas.IPA.deriveU? = some U ∧
      U.isOnCurve = true ∧ ck.h.isOnCurve = true ∧ C.isOnCurve = true ∧
      proof.rSchnorr.isOnCurve = true ∧
      (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), proof.L[i].isOnCurve = true) ∧
      (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), proof.R[i].isOnCurve = true) ∧
      ∃ (w : VestaFp) (us : Array VestaFp) (c : VestaFp),
        IPACore.replayVerifyTranscript ByteTranscript.absorbPallasPoint "Pallas" tr U C rPoint vEval proof =
          Except.ok (w, us, c, trOut) ∧
        us.size = rPoint.size ∧
        ∀ (hgens : 2 ^ rPoint.size ≤ ck.gens.size)
          (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
          let uInvs := batchInvert us
          let b0 := Pallas.IPA.computeFinalB rPoint us uInvs
          let s' := Pallas.IPA.foldGenScalars proof.z1 us uInvs
          c.toNat • (Pallas.toMathlib C + vEval.toNat • (w.toNat • Pallas.toMathlib U)) +
            (∑ t : Fin rPoint.size,
              ((c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt))).toNat •
                  Pallas.toMathlib (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
               (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
                    uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt))).toNat •
                  Pallas.toMathlib (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
            Pallas.toMathlib proof.rSchnorr =
            (∑ i : Fin (2 ^ rPoint.size),
              (s'[i.val]'(by
                have hs' : s'.size = 2 ^ rPoint.size := by
                  dsimp only [s']; rw [Pallas.IPA.foldGenScalars_size, batchInvert_size, min_self, hus]
                exact hs'.symm ▸ i.isLt)).toNat •
                Pallas.toMathlib (ck.gens[i.val]'(by omega))) +
              (proof.z1 * b0).toNat • (w.toNat • Pallas.toMathlib U) +
              proof.z2.toNat • Pallas.toMathlib ck.h) :=
  generic_ipa_verify_toG_of_ok hck hv

theorem Pallas.IPA.verify_eq_ok_iff_of_valid {ck : Lurk.Pallas.GeneratorParams}
    (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    (tr : ByteTranscript) (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp)
    (vEval : VestaFp) (proof : IPAProof Lurk.Pallas.Affine VestaFp) (trOut : ByteTranscript) :
    Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ↔
      1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ ck.gens.size ∧
      proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
      (∃ U, Pallas.IPA.deriveU? = some U ∧
        U.isOnCurve = true ∧ ck.h.isOnCurve = true ∧ C.isOnCurve = true ∧
        proof.rSchnorr.isOnCurve = true ∧
        (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), proof.L[i].isOnCurve = true) ∧
        (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), proof.R[i].isOnCurve = true) ∧
        ∃ (w : VestaFp) (us : Array VestaFp) (c : VestaFp),
          IPACore.replayVerifyTranscript ByteTranscript.absorbPallasPoint "Pallas" tr U C rPoint vEval proof =
            Except.ok (w, us, c, trOut) ∧
          us.size = rPoint.size ∧
          ∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
            let uInvs := batchInvert us
            let b0 := Pallas.IPA.computeFinalB rPoint us uInvs
            let s' := Pallas.IPA.foldGenScalars proof.z1 us uInvs
            c.toNat • (Pallas.toMathlib C + vEval.toNat • (w.toNat • Pallas.toMathlib U)) +
              (∑ t : Fin rPoint.size,
                ((c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt))).toNat •
                    Pallas.toMathlib (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
                 (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
                      uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt))).toNat •
                    Pallas.toMathlib (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
              Pallas.toMathlib proof.rSchnorr =
              Pallas.toMathlib (Lurk.Pallas.commitBlindedAffine ck s' 0) +
                (proof.z1 * b0).toNat • (w.toNat • Pallas.toMathlib U) +
                proof.z2.toNat • Pallas.toMathlib ck.h) :=
  Pallas.IPA.verify_eq_ok_iff (Pallas.mkPedersenHomomorphic_of_valid ck hv hUS hord)
    tr C rPoint vEval proof trOut

theorem Pallas.IPA.verify_toMathlib_of_valid {ck : Lurk.Pallas.GeneratorParams}
    (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    {tr : ByteTranscript} {C : Lurk.Pallas.Affine} {rPoint : Array VestaFp}
    {vEval : VestaFp} {proof : IPAProof Lurk.Pallas.Affine VestaFp} {trOut : ByteTranscript}
    (hver : Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut) :
    1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ ck.gens.size ∧
    proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
    (∃ U, Pallas.IPA.deriveU? = some U ∧
      U.isOnCurve = true ∧ ck.h.isOnCurve = true ∧ C.isOnCurve = true ∧
      proof.rSchnorr.isOnCurve = true ∧
      (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), proof.L[i].isOnCurve = true) ∧
      (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), proof.R[i].isOnCurve = true) ∧
      ∃ (w : VestaFp) (us : Array VestaFp) (c : VestaFp),
        IPACore.replayVerifyTranscript ByteTranscript.absorbPallasPoint "Pallas" tr U C rPoint vEval proof =
          Except.ok (w, us, c, trOut) ∧
        us.size = rPoint.size ∧
        ∀ (hgens : 2 ^ rPoint.size ≤ ck.gens.size)
          (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
          let uInvs := batchInvert us
          let b0 := Pallas.IPA.computeFinalB rPoint us uInvs
          let s' := Pallas.IPA.foldGenScalars proof.z1 us uInvs
          c.toNat • (Pallas.toMathlib C + vEval.toNat • (w.toNat • Pallas.toMathlib U)) +
            (∑ t : Fin rPoint.size,
              ((c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt))).toNat •
                  Pallas.toMathlib (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
               (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
                    uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt))).toNat •
                  Pallas.toMathlib (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
            Pallas.toMathlib proof.rSchnorr =
            (∑ i : Fin (2 ^ rPoint.size),
              (s'[i.val]'(by
                have hs' : s'.size = 2 ^ rPoint.size := by
                  dsimp only [s']; rw [Pallas.IPA.foldGenScalars_size, batchInvert_size, min_self, hus]
                exact hs'.symm ▸ i.isLt)).toNat •
                Pallas.toMathlib (ck.gens[i.val]'(by omega))) +
              (proof.z1 * b0).toNat • (w.toNat • Pallas.toMathlib U) +
              proof.z2.toNat • Pallas.toMathlib ck.h) :=
  Pallas.IPA.verify_toMathlib_of_ok (Pallas.mkPedersenHomomorphic_of_valid ck hv hUS hord) hver

theorem Pallas.IPA.prove_complete_toMathlib {ck : Lurk.Pallas.GeneratorParams}
    (hck : Pallas.PedersenHomomorphic ck) (hU : Pallas.IPA.deriveU?.isSome = true)
    (tr : ByteTranscript) (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp)
    (vEval : VestaFp) (a : Array VestaFp) (rA : VestaFp) (rand : IPARandomness VestaFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size)
    (hUS : (2 ^ rPoint.size) * 64 < USize.size)
    (hC_on : C.isOnCurve = true)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint))
    (hC_open : Pallas.toMathlib C =
      (∑ i : Fin (2 ^ rPoint.size),
        (a[i.val]'(ha_sz.symm ▸ i.isLt)).toNat • Pallas.toMathlib (ck.gens[i.val]'(by omega))) +
      rA.toNat • Pallas.toMathlib ck.h) :
    let U := Pallas.IPA.deriveU
    let tr4 := IPACore.initTranscript ByteTranscript.absorbPallasPoint tr U C rPoint vEval
    let (w, _) := TranscriptField.squeezeNonZero tr4 "ipa_u_scale"
    let uScaled := (U.scalarMul w).toAffine
    ∃ (proof : IPAProof Lurk.Pallas.Affine VestaFp) (trOut : ByteTranscript)
      (us : Array VestaFp) (c a0 b0 rAFinal : VestaFp) (g0 : Lurk.Pallas.Affine),
      Pallas.IPA.prove ck tr C rPoint vEval a rA rand = Except.ok (proof, trOut) ∧
      Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ∧
      IPACore.replayVerifyTranscript ByteTranscript.absorbPallasPoint "Pallas" tr U C rPoint vEval proof =
        Except.ok (w, us, c, trOut) ∧
      proof.L.size = rPoint.size ∧
      proof.R.size = rPoint.size ∧
      us.size = rPoint.size ∧
      g0.isOnCurve = true ∧
      b0 = Pallas.IPA.computeFinalB rPoint us (batchInvert us) ∧
      proof.z1 = c * a0 + rand.schnorrD ∧
      proof.z2 = c * rAFinal + rand.schnorrS ∧
      c.toNat • (a0.toNat • Pallas.toMathlib g0 + (a0 * b0).toNat • Pallas.toMathlib uScaled +
          rAFinal.toNat • Pallas.toMathlib ck.h) + Pallas.toMathlib proof.rSchnorr =
        proof.z1.toNat • Pallas.toMathlib g0 + (proof.z1 * b0).toNat • Pallas.toMathlib uScaled +
          proof.z2.toNat • Pallas.toMathlib ck.h ∧
      (∀ (z : VestaFp) (_hu : us.size = rPoint.size),
        z.toNat • Pallas.toMathlib g0 =
          Pallas.toMathlib (Lurk.Pallas.commitBlindedAffine ck (Pallas.IPA.foldGenScalars z us (batchInvert us)) 0)) := by
  obtain ⟨hU_eq, hU_on⟩ := Pallas.IPA.deriveU_isOnCurve_of_isSome hU
  exact generic_ipa_prove_complete_toG hck Pallas.IPA.deriveU hU_eq hU_on
    tr C rPoint vEval a rA rand hk_pos hk_le ha_sz hgens_le hUS hC_on hv_eq hC_open

theorem Pallas.IPA.prove_complete {ck : Lurk.Pallas.GeneratorParams}
    (hck : Pallas.PedersenHomomorphic ck) (hU : Pallas.IPA.deriveU?.isSome = true)
    (tr : ByteTranscript) (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp)
    (vEval : VestaFp) (a : Array VestaFp) (rA : VestaFp) (rand : IPARandomness VestaFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size)
    (hUS : (2 ^ rPoint.size) * 64 < USize.size)
    (hC : C = Lurk.Pallas.commitBlindedAffine ck a rA)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint)) :
    let U := Pallas.IPA.deriveU
    let tr4 := IPACore.initTranscript ByteTranscript.absorbPallasPoint tr U C rPoint vEval
    let (w, _) := TranscriptField.squeezeNonZero tr4 "ipa_u_scale"
    let uScaled := (U.scalarMul w).toAffine
    ∃ (proof : IPAProof Lurk.Pallas.Affine VestaFp) (trOut : ByteTranscript)
      (us : Array VestaFp) (c a0 b0 rAFinal : VestaFp) (g0 : Lurk.Pallas.Affine),
      Pallas.IPA.prove ck tr C rPoint vEval a rA rand = Except.ok (proof, trOut) ∧
      Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ∧
      IPACore.replayVerifyTranscript ByteTranscript.absorbPallasPoint "Pallas" tr U C rPoint vEval proof =
        Except.ok (w, us, c, trOut) ∧
      proof.L.size = rPoint.size ∧
      proof.R.size = rPoint.size ∧
      us.size = rPoint.size ∧
      g0.isOnCurve = true ∧
      b0 = Pallas.IPA.computeFinalB rPoint us (batchInvert us) ∧
      proof.z1 = c * a0 + rand.schnorrD ∧
      proof.z2 = c * rAFinal + rand.schnorrS ∧
      c.toNat • (a0.toNat • Pallas.toMathlib g0 + (a0 * b0).toNat • Pallas.toMathlib uScaled +
          rAFinal.toNat • Pallas.toMathlib ck.h) + Pallas.toMathlib proof.rSchnorr =
        proof.z1.toNat • Pallas.toMathlib g0 + (proof.z1 * b0).toNat • Pallas.toMathlib uScaled +
          proof.z2.toNat • Pallas.toMathlib ck.h ∧
      (∀ (z : VestaFp) (_hu : us.size = rPoint.size),
        z.toNat • Pallas.toMathlib g0 =
          Pallas.toMathlib (Lurk.Pallas.commitBlindedAffine ck (Pallas.IPA.foldGenScalars z us (batchInvert us)) 0)) :=
  Pallas.IPA.prove_complete_toMathlib hck hU tr C rPoint vEval a rA rand
    hk_pos hk_le ha_sz hgens_le hUS (hC ▸ hck.commitBlindedAffine_isOnCurve a rA (by rw [ha_sz]; exact hgens_le)) hv_eq
    (hC ▸ CommitmentModel.commitBlindedAffine_toG_fin hck a ha_sz rA hgens_le)

theorem Pallas.IPA.prove_complete_of_valid {ck : Lurk.Pallas.GeneratorParams}
    (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    (hU : Pallas.IPA.deriveU?.isSome = true)
    (tr : ByteTranscript) (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp)
    (vEval : VestaFp) (a : Array VestaFp) (rA : VestaFp) (rand : IPARandomness VestaFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size)
    (hC : C = Lurk.Pallas.commitBlindedAffine ck a rA)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint)) :
    let U := Pallas.IPA.deriveU
    let tr4 := IPACore.initTranscript ByteTranscript.absorbPallasPoint tr U C rPoint vEval
    let (w, _) := TranscriptField.squeezeNonZero tr4 "ipa_u_scale"
    let uScaled := (U.scalarMul w).toAffine
    ∃ (proof : IPAProof Lurk.Pallas.Affine VestaFp) (trOut : ByteTranscript)
      (us : Array VestaFp) (c a0 b0 rAFinal : VestaFp) (g0 : Lurk.Pallas.Affine),
      Pallas.IPA.prove ck tr C rPoint vEval a rA rand = Except.ok (proof, trOut) ∧
      Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ∧
      IPACore.replayVerifyTranscript ByteTranscript.absorbPallasPoint "Pallas" tr U C rPoint vEval proof =
        Except.ok (w, us, c, trOut) ∧
      proof.L.size = rPoint.size ∧
      proof.R.size = rPoint.size ∧
      us.size = rPoint.size ∧
      g0.isOnCurve = true ∧
      b0 = Pallas.IPA.computeFinalB rPoint us (batchInvert us) ∧
      proof.z1 = c * a0 + rand.schnorrD ∧
      proof.z2 = c * rAFinal + rand.schnorrS ∧
      c.toNat • (a0.toNat • Pallas.toMathlib g0 + (a0 * b0).toNat • Pallas.toMathlib uScaled +
          rAFinal.toNat • Pallas.toMathlib ck.h) + Pallas.toMathlib proof.rSchnorr =
        proof.z1.toNat • Pallas.toMathlib g0 + (proof.z1 * b0).toNat • Pallas.toMathlib uScaled +
          proof.z2.toNat • Pallas.toMathlib ck.h ∧
      (∀ (z : VestaFp) (_hu : us.size = rPoint.size),
        z.toNat • Pallas.toMathlib g0 =
          Pallas.toMathlib (Lurk.Pallas.commitBlindedAffine ck (Pallas.IPA.foldGenScalars z us (batchInvert us)) 0)) :=
  Pallas.IPA.prove_complete (Pallas.mkPedersenHomomorphic_of_valid ck hv hUS hord) hU tr C rPoint
    vEval a rA rand hk_pos hk_le ha_sz hgens_le
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hgens_le) hUS) hC hv_eq

theorem Pallas.IPA.prove_complete_of_generators {ck : Lurk.Pallas.GeneratorParams}
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    (hU : Pallas.IPA.deriveU?.isSome = true)
    (tr : ByteTranscript) (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp)
    (vEval : VestaFp) (a : Array VestaFp) (rA : VestaFp) (rand : IPARandomness VestaFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size)
    (hC : C = Lurk.Pallas.commitBlindedAffine ck a rA)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint)) :
    let U := Pallas.IPA.deriveU
    let tr4 := IPACore.initTranscript ByteTranscript.absorbPallasPoint tr U C rPoint vEval
    let (w, _) := TranscriptField.squeezeNonZero tr4 "ipa_u_scale"
    let uScaled := (U.scalarMul w).toAffine
    ∃ (proof : IPAProof Lurk.Pallas.Affine VestaFp) (trOut : ByteTranscript)
      (us : Array VestaFp) (c a0 b0 rAFinal : VestaFp) (g0 : Lurk.Pallas.Affine),
      Pallas.IPA.prove ck tr C rPoint vEval a rA rand = Except.ok (proof, trOut) ∧
      Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ∧
      IPACore.replayVerifyTranscript ByteTranscript.absorbPallasPoint "Pallas" tr U C rPoint vEval proof =
        Except.ok (w, us, c, trOut) ∧
      proof.L.size = rPoint.size ∧
      proof.R.size = rPoint.size ∧
      us.size = rPoint.size ∧
      g0.isOnCurve = true ∧
      b0 = Pallas.IPA.computeFinalB rPoint us (batchInvert us) ∧
      proof.z1 = c * a0 + rand.schnorrD ∧
      proof.z2 = c * rAFinal + rand.schnorrS ∧
      c.toNat • (a0.toNat • Pallas.toMathlib g0 + (a0 * b0).toNat • Pallas.toMathlib uScaled +
          rAFinal.toNat • Pallas.toMathlib ck.h) + Pallas.toMathlib proof.rSchnorr =
        proof.z1.toNat • Pallas.toMathlib g0 + (proof.z1 * b0).toNat • Pallas.toMathlib uScaled +
          proof.z2.toNat • Pallas.toMathlib ck.h ∧
      (∀ (z : VestaFp) (_hu : us.size = rPoint.size),
        z.toNat • Pallas.toMathlib g0 =
          Pallas.toMathlib (Lurk.Pallas.commitBlindedAffine ck (Pallas.IPA.foldGenScalars z us (batchInvert us)) 0)) :=
  Pallas.IPA.prove_complete (Pallas.mkPedersenHomomorphic ck hpacked hgens hh hUS hord) hU tr C rPoint
    vEval a rA rand hk_pos hk_le ha_sz hgens_le
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hgens_le) hUS) hC hv_eq

/-! ### `Vesta.IPA` Specializations -/

theorem Vesta.IPA.batchInvert_spec (xs : Array PallasFp) :
    (batchInvert xs).size = xs.size ∧
    (∀ i (hi : i < xs.size),
      (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) = (xs[i])⁻¹) ∧
    (∀ i (hi : i < xs.size), xs[i] = 0 →
      (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) = 0) :=
  Lurk.Nova.batchInvert_spec xs

theorem Vesta.IPA.foldGenScalars_size (z1 : PallasFp) (u uInv : Array PallasFp) :
    (Vesta.IPA.foldGenScalars z1 u uInv).size = 2 ^ min u.size uInv.size :=
  Lurk.Nova.foldGenScalars_size z1 u uInv

theorem Vesta.IPA.computeFinalB_eq (rPoint u uInv : Array PallasFp) :
    Vesta.IPA.computeFinalB rPoint u uInv =
      ∏ j : Fin (min rPoint.size (min u.size uInv.size)),
        (uInv[j.val]'(by omega) * (1 - rPoint[j.val]'(by omega)) +
          u[j.val]'(by omega) * rPoint[j.val]'(by omega)) :=
  Lurk.Nova.computeFinalB_eq rPoint u uInv

theorem Vesta.IPA.verify_eq_ok_iff {ck : Lurk.Vesta.GeneratorParams}
    (hck : Vesta.PedersenHomomorphic ck)
    (tr : ByteTranscript) (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp)
    (vEval : PallasFp) (proof : IPAProof Lurk.Vesta.Affine PallasFp) (trOut : ByteTranscript) :
    Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ↔
      1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ ck.gens.size ∧
      proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
      (∃ U, Vesta.IPA.deriveU? = some U ∧
        U.isOnCurve = true ∧ ck.h.isOnCurve = true ∧ C.isOnCurve = true ∧
        proof.rSchnorr.isOnCurve = true ∧
        (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), proof.L[i].isOnCurve = true) ∧
        (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), proof.R[i].isOnCurve = true) ∧
        ∃ (w : PallasFp) (us : Array PallasFp) (c : PallasFp),
          IPACore.replayVerifyTranscript ByteTranscript.absorbVestaPoint "Vesta" tr U C rPoint vEval proof =
            Except.ok (w, us, c, trOut) ∧
          us.size = rPoint.size ∧
          ∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
            let uInvs := batchInvert us
            let b0 := Vesta.IPA.computeFinalB rPoint us uInvs
            let s' := Vesta.IPA.foldGenScalars proof.z1 us uInvs
            c.toNat • (Vesta.toMathlib C + vEval.toNat • (w.toNat • Vesta.toMathlib U)) +
              (∑ t : Fin rPoint.size,
                ((c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt))).toNat •
                    Vesta.toMathlib (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
                 (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
                      uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt))).toNat •
                    Vesta.toMathlib (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
              Vesta.toMathlib proof.rSchnorr =
              Vesta.toMathlib (Lurk.Vesta.commitBlindedAffine ck s' 0) +
                (proof.z1 * b0).toNat • (w.toNat • Vesta.toMathlib U) +
                proof.z2.toNat • Vesta.toMathlib ck.h) :=
  generic_ipa_verify_eq_ok_iff hck tr C rPoint vEval proof trOut

theorem Vesta.IPA.verify_eq_ok_iff_of_valid {ck : Lurk.Vesta.GeneratorParams}
    (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    (tr : ByteTranscript) (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp)
    (vEval : PallasFp) (proof : IPAProof Lurk.Vesta.Affine PallasFp) (trOut : ByteTranscript) :
    Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ↔
      1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ ck.gens.size ∧
      proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
      (∃ U, Vesta.IPA.deriveU? = some U ∧
        U.isOnCurve = true ∧ ck.h.isOnCurve = true ∧ C.isOnCurve = true ∧
        proof.rSchnorr.isOnCurve = true ∧
        (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), proof.L[i].isOnCurve = true) ∧
        (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), proof.R[i].isOnCurve = true) ∧
        ∃ (w : PallasFp) (us : Array PallasFp) (c : PallasFp),
          IPACore.replayVerifyTranscript ByteTranscript.absorbVestaPoint "Vesta" tr U C rPoint vEval proof =
            Except.ok (w, us, c, trOut) ∧
          us.size = rPoint.size ∧
          ∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
            let uInvs := batchInvert us
            let b0 := Vesta.IPA.computeFinalB rPoint us uInvs
            let s' := Vesta.IPA.foldGenScalars proof.z1 us uInvs
            c.toNat • (Vesta.toMathlib C + vEval.toNat • (w.toNat • Vesta.toMathlib U)) +
              (∑ t : Fin rPoint.size,
                ((c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt))).toNat •
                    Vesta.toMathlib (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
                 (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
                      uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt))).toNat •
                    Vesta.toMathlib (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
              Vesta.toMathlib proof.rSchnorr =
              Vesta.toMathlib (Lurk.Vesta.commitBlindedAffine ck s' 0) +
                (proof.z1 * b0).toNat • (w.toNat • Vesta.toMathlib U) +
                proof.z2.toNat • Vesta.toMathlib ck.h) :=
  Vesta.IPA.verify_eq_ok_iff (Vesta.mkPedersenHomomorphic_of_valid ck hv hUS hord)
    tr C rPoint vEval proof trOut

theorem Vesta.IPA.verify_toMathlib_of_ok {ck : Lurk.Vesta.GeneratorParams}
    (hck : Vesta.PedersenHomomorphic ck)
    {tr : ByteTranscript} {C : Lurk.Vesta.Affine} {rPoint : Array PallasFp}
    {vEval : PallasFp} {proof : IPAProof Lurk.Vesta.Affine PallasFp} {trOut : ByteTranscript}
    (hv : Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut) :
    1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ ck.gens.size ∧
    proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
    (∃ U, Vesta.IPA.deriveU? = some U ∧
      U.isOnCurve = true ∧ ck.h.isOnCurve = true ∧ C.isOnCurve = true ∧
      proof.rSchnorr.isOnCurve = true ∧
      (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), proof.L[i].isOnCurve = true) ∧
      (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), proof.R[i].isOnCurve = true) ∧
      ∃ (w : PallasFp) (us : Array PallasFp) (c : PallasFp),
        IPACore.replayVerifyTranscript ByteTranscript.absorbVestaPoint "Vesta" tr U C rPoint vEval proof =
          Except.ok (w, us, c, trOut) ∧
        us.size = rPoint.size ∧
        ∀ (hgens : 2 ^ rPoint.size ≤ ck.gens.size)
          (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
          let uInvs := batchInvert us
          let b0 := Vesta.IPA.computeFinalB rPoint us uInvs
          let s' := Vesta.IPA.foldGenScalars proof.z1 us uInvs
          c.toNat • (Vesta.toMathlib C + vEval.toNat • (w.toNat • Vesta.toMathlib U)) +
            (∑ t : Fin rPoint.size,
              ((c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt))).toNat •
                  Vesta.toMathlib (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
               (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
                    uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt))).toNat •
                  Vesta.toMathlib (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
            Vesta.toMathlib proof.rSchnorr =
            (∑ i : Fin (2 ^ rPoint.size),
              (s'[i.val]'(by
                have hs' : s'.size = 2 ^ rPoint.size := by
                  dsimp only [s']; rw [Vesta.IPA.foldGenScalars_size, batchInvert_size, min_self, hus]
                exact hs'.symm ▸ i.isLt)).toNat •
                Vesta.toMathlib (ck.gens[i.val]'(by omega))) +
              (proof.z1 * b0).toNat • (w.toNat • Vesta.toMathlib U) +
              proof.z2.toNat • Vesta.toMathlib ck.h) :=
  generic_ipa_verify_toG_of_ok hck hv

theorem Vesta.IPA.verify_toMathlib_of_valid {ck : Lurk.Vesta.GeneratorParams}
    (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    {tr : ByteTranscript} {C : Lurk.Vesta.Affine} {rPoint : Array PallasFp}
    {vEval : PallasFp} {proof : IPAProof Lurk.Vesta.Affine PallasFp} {trOut : ByteTranscript}
    (hver : Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut) :
    1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ ck.gens.size ∧
    proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
    (∃ U, Vesta.IPA.deriveU? = some U ∧
      U.isOnCurve = true ∧ ck.h.isOnCurve = true ∧ C.isOnCurve = true ∧
      proof.rSchnorr.isOnCurve = true ∧
      (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), proof.L[i].isOnCurve = true) ∧
      (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), proof.R[i].isOnCurve = true) ∧
      ∃ (w : PallasFp) (us : Array PallasFp) (c : PallasFp),
        IPACore.replayVerifyTranscript ByteTranscript.absorbVestaPoint "Vesta" tr U C rPoint vEval proof =
          Except.ok (w, us, c, trOut) ∧
        us.size = rPoint.size ∧
        ∀ (hgens : 2 ^ rPoint.size ≤ ck.gens.size)
          (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
          let uInvs := batchInvert us
          let b0 := Vesta.IPA.computeFinalB rPoint us uInvs
          let s' := Vesta.IPA.foldGenScalars proof.z1 us uInvs
          c.toNat • (Vesta.toMathlib C + vEval.toNat • (w.toNat • Vesta.toMathlib U)) +
            (∑ t : Fin rPoint.size,
              ((c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt))).toNat •
                  Vesta.toMathlib (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
               (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
                    uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt))).toNat •
                  Vesta.toMathlib (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
            Vesta.toMathlib proof.rSchnorr =
            (∑ i : Fin (2 ^ rPoint.size),
              (s'[i.val]'(by
                have hs' : s'.size = 2 ^ rPoint.size := by
                  dsimp only [s']; rw [Vesta.IPA.foldGenScalars_size, batchInvert_size, min_self, hus]
                exact hs'.symm ▸ i.isLt)).toNat •
                Vesta.toMathlib (ck.gens[i.val]'(by omega))) +
              (proof.z1 * b0).toNat • (w.toNat • Vesta.toMathlib U) +
              proof.z2.toNat • Vesta.toMathlib ck.h) :=
  Vesta.IPA.verify_toMathlib_of_ok (Vesta.mkPedersenHomomorphic_of_valid ck hv hUS hord) hver

theorem Vesta.IPA.prove_complete_toMathlib {ck : Lurk.Vesta.GeneratorParams}
    (hck : Vesta.PedersenHomomorphic ck) (hU : Vesta.IPA.deriveU?.isSome = true)
    (tr : ByteTranscript) (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp)
    (vEval : PallasFp) (a : Array PallasFp) (rA : PallasFp) (rand : IPARandomness PallasFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size)
    (hUS : (2 ^ rPoint.size) * 64 < USize.size)
    (hC_on : C.isOnCurve = true)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint))
    (hC_open : Vesta.toMathlib C =
      (∑ i : Fin (2 ^ rPoint.size),
        (a[i.val]'(ha_sz.symm ▸ i.isLt)).toNat • Vesta.toMathlib (ck.gens[i.val]'(by omega))) +
      rA.toNat • Vesta.toMathlib ck.h) :
    let U := Vesta.IPA.deriveU
    let tr4 := IPACore.initTranscript ByteTranscript.absorbVestaPoint tr U C rPoint vEval
    let (w, _) := TranscriptField.squeezeNonZero tr4 "ipa_u_scale"
    let uScaled := (U.scalarMul w).toAffine
    ∃ (proof : IPAProof Lurk.Vesta.Affine PallasFp) (trOut : ByteTranscript)
      (us : Array PallasFp) (c a0 b0 rAFinal : PallasFp) (g0 : Lurk.Vesta.Affine),
      Vesta.IPA.prove ck tr C rPoint vEval a rA rand = Except.ok (proof, trOut) ∧
      Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ∧
      IPACore.replayVerifyTranscript ByteTranscript.absorbVestaPoint "Vesta" tr U C rPoint vEval proof =
        Except.ok (w, us, c, trOut) ∧
      proof.L.size = rPoint.size ∧
      proof.R.size = rPoint.size ∧
      us.size = rPoint.size ∧
      g0.isOnCurve = true ∧
      b0 = Vesta.IPA.computeFinalB rPoint us (batchInvert us) ∧
      proof.z1 = c * a0 + rand.schnorrD ∧
      proof.z2 = c * rAFinal + rand.schnorrS ∧
      c.toNat • (a0.toNat • Vesta.toMathlib g0 + (a0 * b0).toNat • Vesta.toMathlib uScaled +
          rAFinal.toNat • Vesta.toMathlib ck.h) + Vesta.toMathlib proof.rSchnorr =
        proof.z1.toNat • Vesta.toMathlib g0 + (proof.z1 * b0).toNat • Vesta.toMathlib uScaled +
          proof.z2.toNat • Vesta.toMathlib ck.h ∧
      (∀ (z : PallasFp) (_hu : us.size = rPoint.size),
        z.toNat • Vesta.toMathlib g0 =
          Vesta.toMathlib (Lurk.Vesta.commitBlindedAffine ck (Vesta.IPA.foldGenScalars z us (batchInvert us)) 0)) := by
  obtain ⟨hU_eq, hU_on⟩ := Vesta.IPA.deriveU_isOnCurve_of_isSome hU
  exact generic_ipa_prove_complete_toG hck Vesta.IPA.deriveU hU_eq hU_on
    tr C rPoint vEval a rA rand hk_pos hk_le ha_sz hgens_le hUS hC_on hv_eq hC_open

theorem Vesta.IPA.prove_complete {ck : Lurk.Vesta.GeneratorParams}
    (hck : Vesta.PedersenHomomorphic ck) (hU : Vesta.IPA.deriveU?.isSome = true)
    (tr : ByteTranscript) (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp)
    (vEval : PallasFp) (a : Array PallasFp) (rA : PallasFp) (rand : IPARandomness PallasFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size)
    (hUS : (2 ^ rPoint.size) * 64 < USize.size)
    (hC : C = Lurk.Vesta.commitBlindedAffine ck a rA)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint)) :
    let U := Vesta.IPA.deriveU
    let tr4 := IPACore.initTranscript ByteTranscript.absorbVestaPoint tr U C rPoint vEval
    let (w, _) := TranscriptField.squeezeNonZero tr4 "ipa_u_scale"
    let uScaled := (U.scalarMul w).toAffine
    ∃ (proof : IPAProof Lurk.Vesta.Affine PallasFp) (trOut : ByteTranscript)
      (us : Array PallasFp) (c a0 b0 rAFinal : PallasFp) (g0 : Lurk.Vesta.Affine),
      Vesta.IPA.prove ck tr C rPoint vEval a rA rand = Except.ok (proof, trOut) ∧
      Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ∧
      IPACore.replayVerifyTranscript ByteTranscript.absorbVestaPoint "Vesta" tr U C rPoint vEval proof =
        Except.ok (w, us, c, trOut) ∧
      proof.L.size = rPoint.size ∧
      proof.R.size = rPoint.size ∧
      us.size = rPoint.size ∧
      g0.isOnCurve = true ∧
      b0 = Vesta.IPA.computeFinalB rPoint us (batchInvert us) ∧
      proof.z1 = c * a0 + rand.schnorrD ∧
      proof.z2 = c * rAFinal + rand.schnorrS ∧
      c.toNat • (a0.toNat • Vesta.toMathlib g0 + (a0 * b0).toNat • Vesta.toMathlib uScaled +
          rAFinal.toNat • Vesta.toMathlib ck.h) + Vesta.toMathlib proof.rSchnorr =
        proof.z1.toNat • Vesta.toMathlib g0 + (proof.z1 * b0).toNat • Vesta.toMathlib uScaled +
          proof.z2.toNat • Vesta.toMathlib ck.h ∧
      (∀ (z : PallasFp) (_hu : us.size = rPoint.size),
        z.toNat • Vesta.toMathlib g0 =
          Vesta.toMathlib (Lurk.Vesta.commitBlindedAffine ck (Vesta.IPA.foldGenScalars z us (batchInvert us)) 0)) :=
  Vesta.IPA.prove_complete_toMathlib hck hU tr C rPoint vEval a rA rand
    hk_pos hk_le ha_sz hgens_le hUS (hC ▸ hck.commitBlindedAffine_isOnCurve a rA (by rw [ha_sz]; exact hgens_le)) hv_eq
    (hC ▸ CommitmentModel.commitBlindedAffine_toG_fin hck a ha_sz rA hgens_le)

theorem Vesta.IPA.prove_complete_of_valid {ck : Lurk.Vesta.GeneratorParams}
    (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    (hU : Vesta.IPA.deriveU?.isSome = true)
    (tr : ByteTranscript) (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp)
    (vEval : PallasFp) (a : Array PallasFp) (rA : PallasFp) (rand : IPARandomness PallasFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size)
    (hC : C = Lurk.Vesta.commitBlindedAffine ck a rA)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint)) :
    let U := Vesta.IPA.deriveU
    let tr4 := IPACore.initTranscript ByteTranscript.absorbVestaPoint tr U C rPoint vEval
    let (w, _) := TranscriptField.squeezeNonZero tr4 "ipa_u_scale"
    let uScaled := (U.scalarMul w).toAffine
    ∃ (proof : IPAProof Lurk.Vesta.Affine PallasFp) (trOut : ByteTranscript)
      (us : Array PallasFp) (c a0 b0 rAFinal : PallasFp) (g0 : Lurk.Vesta.Affine),
      Vesta.IPA.prove ck tr C rPoint vEval a rA rand = Except.ok (proof, trOut) ∧
      Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ∧
      IPACore.replayVerifyTranscript ByteTranscript.absorbVestaPoint "Vesta" tr U C rPoint vEval proof =
        Except.ok (w, us, c, trOut) ∧
      proof.L.size = rPoint.size ∧
      proof.R.size = rPoint.size ∧
      us.size = rPoint.size ∧
      g0.isOnCurve = true ∧
      b0 = Vesta.IPA.computeFinalB rPoint us (batchInvert us) ∧
      proof.z1 = c * a0 + rand.schnorrD ∧
      proof.z2 = c * rAFinal + rand.schnorrS ∧
      c.toNat • (a0.toNat • Vesta.toMathlib g0 + (a0 * b0).toNat • Vesta.toMathlib uScaled +
          rAFinal.toNat • Vesta.toMathlib ck.h) + Vesta.toMathlib proof.rSchnorr =
        proof.z1.toNat • Vesta.toMathlib g0 + (proof.z1 * b0).toNat • Vesta.toMathlib uScaled +
          proof.z2.toNat • Vesta.toMathlib ck.h ∧
      (∀ (z : PallasFp) (_hu : us.size = rPoint.size),
        z.toNat • Vesta.toMathlib g0 =
          Vesta.toMathlib (Lurk.Vesta.commitBlindedAffine ck (Vesta.IPA.foldGenScalars z us (batchInvert us)) 0)) :=
  Vesta.IPA.prove_complete (Vesta.mkPedersenHomomorphic_of_valid ck hv hUS hord) hU tr C rPoint
    vEval a rA rand hk_pos hk_le ha_sz hgens_le
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hgens_le) hUS) hC hv_eq

theorem Vesta.IPA.prove_complete_of_generators {ck : Lurk.Vesta.GeneratorParams}
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    (hU : Vesta.IPA.deriveU?.isSome = true)
    (tr : ByteTranscript) (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp)
    (vEval : PallasFp) (a : Array PallasFp) (rA : PallasFp) (rand : IPARandomness PallasFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size)
    (hC : C = Lurk.Vesta.commitBlindedAffine ck a rA)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint)) :
    let U := Vesta.IPA.deriveU
    let tr4 := IPACore.initTranscript ByteTranscript.absorbVestaPoint tr U C rPoint vEval
    let (w, _) := TranscriptField.squeezeNonZero tr4 "ipa_u_scale"
    let uScaled := (U.scalarMul w).toAffine
    ∃ (proof : IPAProof Lurk.Vesta.Affine PallasFp) (trOut : ByteTranscript)
      (us : Array PallasFp) (c a0 b0 rAFinal : PallasFp) (g0 : Lurk.Vesta.Affine),
      Vesta.IPA.prove ck tr C rPoint vEval a rA rand = Except.ok (proof, trOut) ∧
      Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ∧
      IPACore.replayVerifyTranscript ByteTranscript.absorbVestaPoint "Vesta" tr U C rPoint vEval proof =
        Except.ok (w, us, c, trOut) ∧
      proof.L.size = rPoint.size ∧
      proof.R.size = rPoint.size ∧
      us.size = rPoint.size ∧
      g0.isOnCurve = true ∧
      b0 = Vesta.IPA.computeFinalB rPoint us (batchInvert us) ∧
      proof.z1 = c * a0 + rand.schnorrD ∧
      proof.z2 = c * rAFinal + rand.schnorrS ∧
      c.toNat • (a0.toNat • Vesta.toMathlib g0 + (a0 * b0).toNat • Vesta.toMathlib uScaled +
          rAFinal.toNat • Vesta.toMathlib ck.h) + Vesta.toMathlib proof.rSchnorr =
        proof.z1.toNat • Vesta.toMathlib g0 + (proof.z1 * b0).toNat • Vesta.toMathlib uScaled +
          proof.z2.toNat • Vesta.toMathlib ck.h ∧
      (∀ (z : PallasFp) (_hu : us.size = rPoint.size),
        z.toNat • Vesta.toMathlib g0 =
          Vesta.toMathlib (Lurk.Vesta.commitBlindedAffine ck (Vesta.IPA.foldGenScalars z us (batchInvert us)) 0)) :=
  Vesta.IPA.prove_complete (Vesta.mkPedersenHomomorphic ck hpacked hgens hh hUS hord) hU tr C rPoint
    vEval a rA rand hk_pos hk_le ha_sz hgens_le
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hgens_le) hUS) hC hv_eq

end ConcreteIPA

end Lurk.Nova
