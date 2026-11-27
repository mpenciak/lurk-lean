module

public import Lurk.Nova.IPA
public import LurkProofs.Nova.MLE
public import LurkProofs.Nova.PedersenBridge
public import LurkProofs.Util.Parallel

/-!
# Formal Verification of Blinded Schnorr ZK-IPA (`Lurk/Nova/IPA.lean`)

Formally verifies `Lurk/Nova/IPA.lean` across both sides of the Pasta cycle (`Pallas.IPA` over
`VestaFp` and `Vesta.IPA` over `PallasFp`) against Mathlib's `PallasCurve` / `VestaCurve`
through the unified `[LawfulCommitmentCurve]` interface (`D87`):
1. Halving algebra (`foldScalarHalves_*`, `innerProd_foldScalarHalves_ipa`).
2. Montgomery `batchInvert` (`batchInvert_size`, `batchInvert_getElem`, `batchInvert_spec`).
3. MSB-first scalar/evaluation folding (`foldGenScalars_*`, `computeFinalB_*`).
4. Unified generic `IPACore` prover completeness & `Std.WP` `vcgen` verifier specification.
5. Thin `Pallas.IPA` & `Vesta.IPA` specializations via transparent `abbrev` specifications.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk.Nova

open Lurk ArrayLemmas
open scoped Std.WP

/-! ## Section 1: Halving Algebra & `foldScalarHalves` -/

namespace IPACore

theorem foldScalarHalves_size {F : Type} [PrimeField F] (left right : Array F) (cL cR : F) :
    (foldScalarHalves left right cL cR).size = min left.size right.size := by
  unfold foldScalarHalves; simp

theorem foldScalarHalves_getElem {F : Type} [PrimeField F] (left right : Array F) (cL cR : F)
    {i : Nat} (hi : i < (foldScalarHalves left right cL cR).size) :
    (foldScalarHalves left right cL cR)[i] =
      cL * left[i]'(by rw [foldScalarHalves_size] at hi; omega) +
      cR * right[i]'(by rw [foldScalarHalves_size] at hi; omega) := by
  simp only [foldScalarHalves, Array.getElem_ofFn]

end IPACore

section HalvingAlgebra

private theorem sum_fin_two_mul_ipa {M : Type} [AddCommMonoid M] (half : Nat)
    (f : (i : Nat) → i < 2 * half → M) :
    (∑ i : Fin (2 * half), f i.val i.isLt) =
      (∑ i : Fin half, f i.val (by omega)) + (∑ i : Fin half, f (half + i.val) (by omega)) := by
  have h2 : 2 * half = half + half := by omega
  have heq : (∑ i : Fin (2 * half), f i.val i.isLt) =
      ∑ i : Fin (half + half), f i.val (by omega) :=
    Fintype.sum_equiv (finCongr h2) _ _ fun _ => rfl
  rw [heq, Fin.sum_univ_add]; rfl

private theorem extract_append_two_mul_ipa {α : Type} (a : Array α) {half : Nat} (ha : a.size = 2 * half) :
    a.extract 0 half ++ a.extract half (2 * half) = a := by
  refine Array.ext (by simp [ha]) fun i hi1 hi2 => ?_
  have hsz1 : (a.extract 0 half).size = half := by simp [ha]; omega
  by_cases hlt : i < half
  · rw [Array.getElem_append_left (by omega), Array.getElem_extract]; simp
  · rw [Array.getElem_append_right (by omega), Array.getElem_extract]; congr 1; omega

private theorem innerProd_foldScalarHalves_ipa {F : Type} [FieldModel F]
    {a b : Array F} {m : Nat} (ha : a.size = 2 * m) (hb : b.size = 2 * m) {u : F} (hu : u ≠ 0) :
    let uInv := u⁻¹
    let aL := a.extract 0 m; let aR := a.extract m (2 * m)
    let bL := b.extract 0 m; let bR := b.extract m (2 * m)
    MLE.innerProd (IPACore.foldScalarHalves aL aR u uInv) (IPACore.foldScalarHalves bL bR uInv u) =
      MLE.innerProd a b + (u * u) * MLE.innerProd aL bR + (uInv * uInv) * MLE.innerProd aR bL := by
  intro uInv aL aR bL bR
  have haL : aL.size = m := by simp [aL, ha]; omega
  have haR : aR.size = m := by simp [aR, ha]; omega
  have hbL : bL.size = m := by simp [bL, hb]; omega
  have hbR : bR.size = m := by simp [bR, hb]; omega
  have haN : (IPACore.foldScalarHalves aL aR u uInv).size = m := by
    rw [IPACore.foldScalarHalves_size, haL, haR, min_self]
  have hbN : (IPACore.foldScalarHalves bL bR uInv u).size = m := by
    rw [IPACore.foldScalarHalves_size, hbL, hbR, min_self]
  rw [MLE.innerProd_eq_sum_of_size haN hbN, MLE.innerProd_eq_sum_of_size ha hb,
    MLE.innerProd_eq_sum_of_size haL hbR, MLE.innerProd_eq_sum_of_size haR hbL,
    sum_fin_two_mul_ipa m (fun i hi => a[i]'(ha.symm ▸ hi) * b[i]'(hb.symm ▸ hi)),
    Finset.mul_sum, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IPACore.foldScalarHalves_getElem aL aR u uInv (haN.symm ▸ i.isLt),
    IPACore.foldScalarHalves_getElem bL bR uInv u (hbN.symm ▸ i.isLt)]
  simp only [aL, aR, bL, bR, Array.getElem_extract, Nat.zero_add, uInv]
  field_simp [hu]; ring

end HalvingAlgebra

/-! ## Section 2: Montgomery `batchInvert` Verification -/

section BatchInvert

private def batchPrefixProd {F : Type} [FieldModel F] (xs : Array F) : Nat → F
  | 0 => 1
  | i + 1 => let xi := xs.getD i 0; if xi == 0 then batchPrefixProd xs i else batchPrefixProd xs i * xi

private theorem batchPrefixProd_ne_zero {F : Type} [FieldModel F] (xs : Array F) (k : Nat) :
    batchPrefixProd xs k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih =>
    unfold batchPrefixProd; dsimp only; split_ifs with h
    · exact ih
    · exact mul_ne_zero ih fun hz => h (by rw [hz]; exact beq_self_eq_true _)

private theorem batchInvertPrefix_spec {F : Type} [FieldModel F] (xs : Array F) (i : Nat)
    (hi_le : i ≤ xs.size) (prefixes : Array F) (hpsz : prefixes.size = i)
    (hpget : ∀ j (hj : j < i), prefixes[j]'(hpsz ▸ hj) = batchPrefixProd xs j) :
    let res := batchInvertPrefix xs i (batchPrefixProd xs i) prefixes
    res.1 = batchPrefixProd xs xs.size ∧
    ∃ hsz : res.2.size = xs.size, ∀ j (hj : j < xs.size), res.2[j]'(hsz ▸ hj) = batchPrefixProd xs j := by
  generalize hn : xs.size - i = n
  induction n generalizing i prefixes with
  | zero =>
    have heq : i = xs.size := by omega
    subst heq; unfold batchInvertPrefix; simp only [lt_irrefl, ↓reduceDIte]
    exact ⟨trivial, hpsz, hpget⟩
  | succ n ih =>
    have hilt : i < xs.size := by omega
    have hpsz' : (prefixes.push (batchPrefixProd xs i)).size = i + 1 := by simp [hpsz]
    have hpget' : ∀ j (hj : j < i + 1),
        (prefixes.push (batchPrefixProd xs i))[j]'(hpsz' ▸ hj) = batchPrefixProd xs j := fun j hj => by
      by_cases hji : j < i
      · rw [Array.getElem_push_lt (hpsz ▸ hji)]; exact hpget j hji
      · have hjeq : j = i := by omega
        subst j; rw [Array.getElem_push]; split_ifs <;> [omega; rfl]
    have hacc : (if xs[i] == 0 then batchPrefixProd xs i else batchPrefixProd xs i * xs[i]) =
        batchPrefixProd xs (i + 1) := by rw [← array_getD_eq_getElem xs i 0 hilt]; rfl
    have hstep : batchInvertPrefix xs i (batchPrefixProd xs i) prefixes =
        batchInvertPrefix xs (i + 1) (batchPrefixProd xs (i + 1)) (prefixes.push (batchPrefixProd xs i)) := by
      rw [batchInvertPrefix]; simp only [hilt, ↓reduceDIte, hacc]
    dsimp only; rw [hstep]
    exact ih (i + 1) (by omega) _ hpsz' hpget' (by omega)

private theorem batchInvertSuffix_spec {F : Type} [FieldModel F] (xs prefixes : Array F)
    (hpsz : prefixes.size = xs.size)
    (hpget : ∀ j (hj : j < xs.size), prefixes[j]'(hpsz ▸ hj) = batchPrefixProd xs j)
    (rem : Nat) (hrem : rem ≤ xs.size) (out : Array F) (hosz : out.size = xs.size)
    (holo : ∀ j (hj : j < rem), out[j]'(by omega) = 0)
    (hohi : ∀ j (hj : j < xs.size), rem ≤ j → out[j]'(by omega) = (xs[j])⁻¹) :
    let res := batchInvertSuffix xs prefixes rem (batchPrefixProd xs rem)⁻¹ out
    res.size = xs.size ∧ ∀ j (hj : j < xs.size), res.getD j 0 = (xs[j])⁻¹ := by
  induction rem generalizing out with
  | zero =>
    dsimp only; rw [batchInvertSuffix.eq_1]
    exact ⟨hosz, fun j hj => by rw [array_getD_eq_getElem _ _ _ (hosz ▸ hj)]; exact hohi j hj (Nat.zero_le j)⟩
  | succ i ih =>
    have hilt : i < xs.size := by omega
    have hxi : xs.getD i 0 = xs[i] := array_getD_eq_getElem xs i 0 hilt
    by_cases hz : xs[i] = 0
    · have hzb : (xs.getD i 0 == 0) = true := by rw [hxi, hz]; exact beq_self_eq_true _
      have hstep : batchPrefixProd xs (i + 1) = batchPrefixProd xs i := by
        rw [batchPrefixProd.eq_2, ite_eq_left_of_eq_true _ _ (eq_true hzb)]
      have hrec : batchInvertSuffix xs prefixes (i + 1) (batchPrefixProd xs (i + 1))⁻¹ out =
          batchInvertSuffix xs prefixes i (batchPrefixProd xs i)⁻¹ out := by
        rw [batchInvertSuffix.eq_2]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hzb), hstep]
      dsimp only; rw [hrec]
      exact ih (by omega) out hosz (fun j hj => holo j (by omega)) fun j hj hge => by
        by_cases hji : j = i
        · subst j; rw [holo _ (by omega), hz, inv_zero]
        · exact hohi j hj (by omega)
    · have hzb : (xs.getD i 0 == 0) = false := by rw [hxi]; exact beq_false_of_ne hz
      have hpi : prefixes.getD i 0 = batchPrefixProd xs i := by
        rw [array_getD_eq_getElem prefixes i 0 (hpsz ▸ hilt)]; exact hpget i hilt
      have hstep : batchPrefixProd xs (i + 1) = batchPrefixProd xs i * xs[i] := by
        rw [batchPrefixProd.eq_2, ite_eq_right_of_eq_false _ _ (eq_false (by rw [hzb]; decide)), hxi]
      have hneP : batchPrefixProd xs i ≠ 0 := batchPrefixProd_ne_zero xs i
      have hinvXi : (batchPrefixProd xs (i + 1))⁻¹ * prefixes.getD i 0 = (xs[i])⁻¹ := by
        rw [hstep, hpi, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hneP, mul_one]
      have hinvAcc : (batchPrefixProd xs (i + 1))⁻¹ * xs.getD i 0 = (batchPrefixProd xs i)⁻¹ := by
        rw [hstep, hxi, mul_inv_rev, mul_comm (xs[i])⁻¹, mul_assoc, inv_mul_cancel₀ hz, mul_one]
      have hi_out : i < out.size := hosz ▸ hilt
      have hrec : batchInvertSuffix xs prefixes (i + 1) (batchPrefixProd xs (i + 1))⁻¹ out =
          batchInvertSuffix xs prefixes i (batchPrefixProd xs i)⁻¹ (out.set i (xs[i])⁻¹) := by
        rw [batchInvertSuffix.eq_2]; dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hzb]; decide))]
        simp only [hi_out, ↓reduceDIte, hinvXi, hinvAcc]
      dsimp only; rw [hrec]
      exact ih (by omega) (out.set i (xs[i])⁻¹) (by simp [hosz])
        (fun j hj => by rw [Array.getElem_set_ne hi_out (by omega) (by omega)]; exact holo j (by omega))
        fun j hj hge => by
          by_cases hji : j = i
          · subst j; simp
          · rw [Array.getElem_set_ne hi_out (by omega) (Ne.symm hji)]; exact hohi j hj (by omega)

private theorem batchInvert_core {F : Type} [FieldModel F] (xs : Array F) :
    (batchInvert xs).size = xs.size ∧
      ∀ i (hi : i < xs.size), (batchInvert xs).getD i 0 = (xs[i])⁻¹ := by
  unfold batchInvert
  obtain ⟨htot, hpsz, hpget⟩ :=
    batchInvertPrefix_spec xs 0 (Nat.zero_le _) (Array.emptyWithCapacity xs.size) rfl (fun _ h => by omega)
  set p := batchInvertPrefix xs 0 (batchPrefixProd xs 0) (Array.emptyWithCapacity xs.size)
  have hsuf := batchInvertSuffix_spec xs p.2 hpsz hpget xs.size (le_refl _)
    (Array.replicate xs.size 0) (Array.size_replicate ..)
    (fun _ _ => Array.getElem_replicate ..) (fun _ _ _ => by omega)
  dsimp only at hsuf; rw [← htot] at hsuf; exact hsuf

/-- Output array of `batchInvert` has the exact same length as `xs`. -/
theorem batchInvert_size {F : Type} [FieldModel F] (xs : Array F) :
    (batchInvert xs).size = xs.size := (batchInvert_core xs).1

/-- Every entry `(batchInvert xs)[i]` equals `(xs[i])⁻¹` (mapping `0 ↦ 0`). -/
theorem batchInvert_getElem {F : Type} [FieldModel F] (xs : Array F) {i : Nat} (hi : i < xs.size) :
    (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) = (xs[i])⁻¹ := by
  rw [← array_getD_eq_getElem _ i 0 (batchInvert_size xs ▸ hi)]; exact (batchInvert_core xs).2 i hi

/-- Complete specification of Montgomery `batchInvert`: preserves length and computes `(xs[i])⁻¹`
for every element (with `0 ↦ 0`). -/
theorem batchInvert_spec {F : Type} [FieldModel F] (xs : Array F) :
    (batchInvert xs).size = xs.size ∧
    (∀ i (hi : i < xs.size), (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) = (xs[i])⁻¹) ∧
    (∀ i (hi : i < xs.size), xs[i] = 0 → (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) = 0) :=
  ⟨batchInvert_size xs, fun _ hi => batchInvert_getElem xs hi,
   fun _ hi hz => by rw [batchInvert_getElem xs hi, hz, inv_zero]⟩

theorem batchInvert_getElem_ne_zero {F : Type} [FieldModel F] {xs : Array F} {i : Nat}
    (hi : i < xs.size) (hne : xs[i] ≠ 0) :
    (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) ≠ 0 := by
  rw [batchInvert_getElem xs hi]; exact inv_ne_zero hne

theorem batchInvert_mul_cancel {F : Type} [FieldModel F] {xs : Array F} {i : Nat}
    (hi : i < xs.size) (hne : xs[i] ≠ 0) :
    xs[i] * (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) = 1 := by
  rw [batchInvert_getElem xs hi]; exact mul_inv_cancel₀ hne

end BatchInvert

/-! ## Section 3: `foldGenScalars` and `computeFinalB` Verification -/

section ScalarFolding

private def foldGenStep {F : Type} [PrimeField F] (uInvj uj : F) (acc : Array F) : Array F :=
  acc.foldl (init := Array.emptyWithCapacity (acc.size * 2)) fun out x =>
    (out.push (x * uInvj)).push (x * uj)

private theorem foldGenStep_toList {F : Type} [FieldModel F] (uInvj uj : F) (acc : Array F) :
    (foldGenStep uInvj uj acc).toList = acc.toList.flatMap (fun x => [x * uInvj, x * uj]) := by
  have hfold : ∀ (l : List F) (init : Array F),
      (l.foldl (fun out x => (out.push (x * uInvj)).push (x * uj)) init).toList =
        init.toList ++ l.flatMap (fun x => [x * uInvj, x * uj]) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons, List.flatMap_cons]
      rw [ih, Array.toList_push, Array.toList_push, List.append_assoc, List.append_assoc]; simp
  unfold foldGenStep; rw [← Array.foldl_toList, hfold]; simp

private theorem flatMap_pair_length {F : Type} [FieldModel F] (uInvj uj : F) (l : List F) :
    (l.flatMap (fun x => [x * uInvj, x * uj])).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [List.flatMap_cons]; omega

private theorem foldGenStep_size {F : Type} [FieldModel F] (uInvj uj : F) (acc : Array F) :
    (foldGenStep uInvj uj acc).size = 2 * acc.size := by
  rw [← Array.length_toList, foldGenStep_toList, flatMap_pair_length, Array.length_toList]

private theorem foldGenStep_getElem {F : Type} [FieldModel F] (uInvj uj : F) (acc : Array F)
    {p : Nat} (hp : p < 2 * acc.size) :
    (foldGenStep uInvj uj acc)[p]'(foldGenStep_size uInvj uj acc ▸ hp) =
      acc[p / 2]'(by omega) * (if p.testBit 0 then uj else uInvj) := by
  have hget : ∀ (l : List F) (p : Nat) (hp : p < 2 * l.length),
      (l.flatMap (fun x => [x * uInvj, x * uj]))[p]'(flatMap_pair_length uInvj uj l ▸ hp) =
        l[p / 2]'(by omega) * (if p.testBit 0 then uj else uInvj) := by
    intro l; induction l with
    | nil => intro p hp; simp at hp
    | cons x xs ih =>
      intro p hp
      match p with
      | 0 => simp
      | 1 => simp
      | p + 2 =>
        have hbit : (p + 2).testBit 0 = p.testBit 0 := by simp [Nat.testBit_zero]
        have hdiv : (p + 2) / 2 = p / 2 + 1 := by omega
        simp only [List.flatMap_cons, List.cons_append, List.getElem_cons_succ, hbit, hdiv]
        exact ih p (by simp at hp; omega)
  change (foldGenStep uInvj uj acc).toList[p]'(by rw [Array.length_toList, foldGenStep_size]; exact hp) = _
  simp only [foldGenStep_toList]
  exact hget acc.toList p (by simpa using hp)

private theorem foldGenStep_map_mul {F : Type} [FieldModel F] (c uInvj uj : F) (acc : Array F) :
    foldGenStep uInvj uj (acc.map (c * ·)) = (foldGenStep uInvj uj acc).map (c * ·) := by
  apply Array.toList_inj.mp
  rw [foldGenStep_toList, Array.toList_map, Array.toList_map, foldGenStep_toList,
    List.flatMap_map, List.map_flatMap]
  congr 1; funext x; simp [mul_assoc]

private theorem foldGenStep_append {F : Type} [FieldModel F] (uInvj uj : F) (a b : Array F) :
    foldGenStep uInvj uj (a ++ b) = foldGenStep uInvj uj a ++ foldGenStep uInvj uj b := by
  apply Array.toList_inj.mp
  rw [Array.toList_append, foldGenStep_toList, foldGenStep_toList, foldGenStep_toList,
    Array.toList_append, List.flatMap_append]

private theorem foldGenScalarsLoop_eq_step {F : Type} [FieldModel F] (u uInv : Array F) (j : Nat)
    (hj : j < min u.size uInv.size) (acc : Array F) :
    foldGenScalarsLoop u uInv j acc = foldGenScalarsLoop u uInv (j + 1) (foldGenStep uInv[j] u[j] acc) := by
  rw [foldGenScalarsLoop]; simp only [hj, ↓reduceDIte]; rfl

theorem foldGenScalarsLoop_size {F : Type} [FieldModel F] (u uInv : Array F) (j : Nat)
    (hj : j ≤ min u.size uInv.size) (acc : Array F) :
    (foldGenScalarsLoop u uInv j acc).size = acc.size * 2 ^ (min u.size uInv.size - j) := by
  generalize hn : min u.size uInv.size - j = n
  induction n generalizing j acc with
  | zero => unfold foldGenScalarsLoop; simp [show ¬ j < min u.size uInv.size by omega]
  | succ n ih =>
    rw [foldGenScalarsLoop_eq_step u uInv j (by omega), ih (j + 1) (by omega) _ (by omega),
      foldGenStep_size, Nat.pow_succ']; ring

/-- Output of `foldGenScalars` has length `2 ^ min u.size uInv.size`. -/
theorem foldGenScalars_size {F : Type} [FieldModel F] (z1 : F) (u uInv : Array F) :
    (foldGenScalars z1 u uInv).size = 2 ^ min u.size uInv.size := by
  unfold foldGenScalars; rw [foldGenScalarsLoop_size u uInv 0 (Nat.zero_le _) #[z1]]; simp

theorem foldGenScalars_size_of_eq {F : Type} [FieldModel F] (z1 : F) {u uInv : Array F}
    (hsz : u.size = uInv.size) : (foldGenScalars z1 u uInv).size = 2 ^ u.size := by
  rw [foldGenScalars_size, hsz, min_self]

private theorem foldGenScalarsLoop_map_mul {F : Type} [FieldModel F] (c : F)
    (u uInv : Array F) (j : Nat) (acc : Array F) :
    foldGenScalarsLoop u uInv j (acc.map (c * ·)) = (foldGenScalarsLoop u uInv j acc).map (c * ·) := by
  generalize hn : min u.size uInv.size - j = n
  induction n generalizing j acc with
  | zero => unfold foldGenScalarsLoop; simp [show ¬ j < min u.size uInv.size by omega]
  | succ n ih =>
    have hlt : j < min u.size uInv.size := by omega
    rw [foldGenScalarsLoop_eq_step _ _ j hlt, foldGenScalarsLoop_eq_step _ _ j hlt,
      foldGenStep_map_mul, ih (j + 1) _ (by omega)]

theorem foldGenScalars_map_mul {F : Type} [FieldModel F] (z1 c : F) (u uInv : Array F) :
    foldGenScalars (c * z1) u uInv = (foldGenScalars z1 u uInv).map (c * ·) := by
  unfold foldGenScalars
  rw [show #[c * z1] = (#[z1] : Array F).map (c * ·) by simp, foldGenScalarsLoop_map_mul]

private theorem foldGenScalarsLoop_append {F : Type} [FieldModel F] (u uInv : Array F) (j : Nat)
    (a b : Array F) :
    foldGenScalarsLoop u uInv j (a ++ b) = foldGenScalarsLoop u uInv j a ++ foldGenScalarsLoop u uInv j b := by
  generalize hn : min u.size uInv.size - j = n
  induction n generalizing j a b with
  | zero => unfold foldGenScalarsLoop; simp [show ¬ j < min u.size uInv.size by omega]
  | succ n ih =>
    have hlt : j < min u.size uInv.size := by omega
    rw [foldGenScalarsLoop_eq_step _ _ j hlt, foldGenScalarsLoop_eq_step _ _ j hlt,
      foldGenScalarsLoop_eq_step _ _ j hlt, foldGenStep_append, ih (j + 1) _ _ (by omega)]

private theorem foldGenScalarsLoop_shift {F : Type} [FieldModel F]
    (u0 uInv0 : F) (u uInv : Array F) (j : Nat) (acc : Array F) :
    foldGenScalarsLoop (#[u0] ++ u) (#[uInv0] ++ uInv) (j + 1) acc = foldGenScalarsLoop u uInv j acc := by
  generalize hn : min u.size uInv.size - j = n
  induction n generalizing j acc with
  | zero =>
    have h1 : ¬ j + 1 < min (#[u0] ++ u).size (#[uInv0] ++ uInv).size := by simp; omega
    have h2 : ¬ j < min u.size uInv.size := by omega
    rw [foldGenScalarsLoop, foldGenScalarsLoop]; simp only [h1, h2, ↓reduceDIte]
  | succ n ih =>
    have h1 : j + 1 < min (#[u0] ++ u).size (#[uInv0] ++ uInv).size := by simp; omega
    rw [foldGenScalarsLoop_eq_step _ _ (j + 1) h1, foldGenScalarsLoop_eq_step _ _ j (by omega)]
    have hu : (#[u0] ++ u)[j + 1] = u[j] := by rw [Array.getElem_append_right (by simp)]; simp
    have huI : (#[uInv0] ++ uInv)[j + 1] = uInv[j] := by rw [Array.getElem_append_right (by simp)]; simp
    rw [hu, huI]; exact ih (j + 1) _ (by omega)

theorem foldGenScalars_cons {F : Type} [FieldModel F] (z1 u0 uInv0 : F) (u uInv : Array F) :
    foldGenScalars z1 (#[u0] ++ u) (#[uInv0] ++ uInv) =
      foldGenScalars (z1 * uInv0) u uInv ++ foldGenScalars (z1 * u0) u uInv := by
  unfold foldGenScalars
  rw [foldGenScalarsLoop_eq_step _ _ 0 (by simp)]
  have hstep : foldGenStep (#[uInv0] ++ uInv)[0] (#[u0] ++ u)[0] #[z1] = #[z1 * uInv0] ++ #[z1 * u0] :=
    Array.toList_inj.mp (by rw [foldGenStep_toList]; simp)
  rw [hstep, foldGenScalarsLoop_append, foldGenScalarsLoop_shift, foldGenScalarsLoop_shift]

private theorem foldGenScalarsLoop_getElem_aux {F : Type} [FieldModel F] (z1 : F)
    (u uInv : Array F) {idx : Nat} (hidx : idx < 2 ^ min u.size uInv.size) :
    ∀ n k (hk : k ≤ min u.size uInv.size) (_hn : min u.size uInv.size - k = n)
      (acc : Array F) (hacc_sz : acc.size = 2 ^ k)
      (_hacc_get : ∀ p (hp : p < 2 ^ k), acc[p]'(hacc_sz ▸ hp) =
        z1 * ∏ t : Fin k, (if p.testBit (k - 1 - t.val) then u[t.val]'(by omega) else uInv[t.val]'(by omega))),
      (foldGenScalarsLoop u uInv k acc)[idx]'(by
        rw [foldGenScalarsLoop_size u uInv k hk acc, hacc_sz, ← Nat.pow_add, Nat.add_sub_cancel' hk]; exact hidx) =
        z1 * ∏ t : Fin (min u.size uInv.size),
          (if idx.testBit (min u.size uInv.size - 1 - t.val) then u[t.val]'(by omega) else uInv[t.val]'(by omega)) := by
  intro n; induction n with
  | zero =>
    intro k hk hn acc hacc_sz hacc_get
    have hkeq : k = min u.size uInv.size := by omega
    have hloop : foldGenScalarsLoop u uInv k acc = acc := by
      rw [foldGenScalarsLoop]; simp [show ¬ k < min u.size uInv.size by omega]
    simp only [hloop, hacc_get idx (hkeq ▸ hidx)]
    congr 1; exact Fintype.prod_equiv (finCongr hkeq) _ _ fun _ => by simp only [hkeq]; rfl
  | succ n ih =>
    intro k hk hn acc hacc_sz hacc_get
    have hlt : k < min u.size uInv.size := by omega
    have hnext_sz : (foldGenStep uInv[k] u[k] acc).size = 2 ^ (k + 1) := by
      rw [foldGenStep_size, hacc_sz, Nat.pow_succ']
    simp only [foldGenScalarsLoop_eq_step u uInv k hlt acc]
    refine ih (k + 1) (by omega) (by omega) (foldGenStep uInv[k] u[k] acc) hnext_sz fun p hp => ?_
    have hp_half : p / 2 < 2 ^ k := by rw [Nat.pow_succ'] at hp; omega
    have hstep := foldGenStep_getElem uInv[k] u[k] acc (p := p) (by rw [hacc_sz, ← Nat.pow_succ']; exact hp)
    rw [hstep, hacc_get (p / 2) hp_half, mul_assoc, Fin.prod_univ_castSucc]
    congr 1; congr 1
    · refine Finset.prod_congr rfl fun t _ => ?_
      have hbit : (p / 2).testBit (k - 1 - t.val) = p.testBit (k + 1 - 1 - t.val) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul,
          show 2 * 2 ^ (k - 1 - t.val) = 2 ^ (k + 1 - 1 - t.val) by rw [← Nat.pow_succ']; congr 1; omega]
      simp only [Fin.val_castSucc, hbit]
    · simp only [Fin.val_last, show k + 1 - 1 - k = 0 by omega, Nat.testBit_eq_decide_div_mod_eq,
        Nat.pow_zero, Nat.div_one, decide_eq_true_eq]

/-- Exact MSB-first generator scalar formula for `foldGenScalars`. -/
theorem foldGenScalars_getElem {F : Type} [FieldModel F] (z1 : F)
    {u uInv : Array F} {k : Nat} (hu : u.size = k) (huInv : uInv.size = k) {idx : Nat} (hidx : idx < 2 ^ k) :
    (foldGenScalars z1 u uInv)[idx]'(by rw [foldGenScalars_size, hu, huInv, min_self]; exact hidx) =
      z1 * ∏ t : Fin k, (if idx.testBit (k - 1 - t.val) then u[t.val] else uInv[t.val]) := by
  have hmin : min u.size uInv.size = k := by omega
  have h := foldGenScalarsLoop_getElem_aux z1 u uInv (hmin ▸ hidx) (min u.size uInv.size) 0
    (Nat.zero_le _) (Nat.sub_zero _) #[z1] rfl (fun p hp => by
      have hp0 : p = 0 := by omega
      subst hp0; simp)
  rw [← array_getD_eq_getElem (foldGenScalars z1 u uInv) idx 0 (by rw [foldGenScalars_size, hu, huInv, min_self]; exact hidx),
    show foldGenScalars z1 u uInv = foldGenScalarsLoop u uInv 0 #[z1] from rfl,
    array_getD_eq_getElem _ idx 0 (by rw [foldGenScalarsLoop_size u uInv 0 (Nat.zero_le _) #[z1]]; simpa [hmin] using hidx), h]
  congr 1; exact Fintype.prod_equiv (finCongr hmin) _ _ fun _ => by simp only [hmin]; rfl

private theorem computeFinalBLoop_acc {F : Type} [FieldModel F] (rPoint u uInv : Array F) (j : Nat) (acc s : F) :
    computeFinalBLoop rPoint u uInv j (acc * s) = acc * computeFinalBLoop rPoint u uInv j s := by
  generalize hn : min rPoint.size (min u.size uInv.size) - j = n
  induction n generalizing j s with
  | zero => unfold computeFinalBLoop; simp [show ¬ j < min rPoint.size (min u.size uInv.size) by omega]
  | succ n ih =>
    rw [computeFinalBLoop, computeFinalBLoop]; simp only [show j < min rPoint.size (min u.size uInv.size) by omega, ↓reduceDIte]
    rw [mul_assoc, ih (j + 1) _ (by omega)]

private theorem computeFinalBLoop_eq_prod_ico {F : Type} [FieldModel F] (rPoint u uInv : Array F) (j : Nat) :
    computeFinalBLoop rPoint u uInv j 1 =
      ∏ t ∈ Finset.Ico j (min rPoint.size (min u.size uInv.size)),
        (uInv.getD t 0 * (1 - rPoint.getD t 0) + u.getD t 0 * rPoint.getD t 0) := by
  generalize hn : min rPoint.size (min u.size uInv.size) - j = n
  induction n generalizing j with
  | zero =>
    have hle : min rPoint.size (min u.size uInv.size) ≤ j := by omega
    unfold computeFinalBLoop
    simp [show ¬ j < min rPoint.size (min u.size uInv.size) by omega, Finset.Ico_eq_empty_of_le hle]
  | succ n ih =>
    have hlt : j < min rPoint.size (min u.size uInv.size) := by omega
    rw [computeFinalBLoop]; simp only [hlt, ↓reduceDIte, one_mul]
    rw [← mul_one (uInv[j] * (1 - rPoint[j]) + u[j] * rPoint[j]), computeFinalBLoop_acc, ih (j + 1) (by omega),
      Finset.prod_eq_prod_Ico_succ_bot hlt, array_getD_eq_getElem uInv j 0 (by omega),
      array_getD_eq_getElem u j 0 (by omega), array_getD_eq_getElem rPoint j 0 (by omega)]

/-- Exact product formula for `computeFinalB`. -/
theorem computeFinalB_eq {F : Type} [FieldModel F] (rPoint u uInv : Array F) :
    computeFinalB rPoint u uInv =
      ∏ j : Fin (min rPoint.size (min u.size uInv.size)),
        (uInv[j.val]'(by omega) * (1 - rPoint[j.val]'(by omega)) +
          u[j.val]'(by omega) * rPoint[j.val]'(by omega)) := by
  unfold computeFinalB
  rw [computeFinalBLoop_eq_prod_ico, Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun j _ => by
    rw [array_getD_eq_getElem uInv _ 0 (by omega), array_getD_eq_getElem rPoint _ 0 (by omega),
      array_getD_eq_getElem u _ 0 (by omega)]

theorem computeFinalB_eq_of_eq {F : Type} [FieldModel F] {k : Nat}
    {rPoint u uInv : Array F} (hr : rPoint.size = k) (hu : u.size = k) (huInv : uInv.size = k) :
    computeFinalB rPoint u uInv =
      ∏ j : Fin k,
        (uInv[j.val]'(huInv ▸ j.isLt) * (1 - rPoint[j.val]'(hr ▸ j.isLt)) +
          u[j.val]'(hu ▸ j.isLt) * rPoint[j.val]'(hr ▸ j.isLt)) := by
  rw [computeFinalB_eq]; exact Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ => rfl

private theorem extract_cons_ipa {α : Type} (a : Array α) {j k : Nat} (h : j < k) (hk : k ≤ a.size) :
    a.extract j k = #[a[j]'(by omega)] ++ a.extract (j + 1) k := by
  refine Array.ext (by simp; omega) fun i hi1 _ => ?_
  rw [Array.getElem_extract]; cases i with
  | zero => simp
  | succ i => rw [Array.getElem_append_right (by simp), Array.getElem_extract]; simp; congr 1; omega

private theorem computeFinalBLoop_eq_innerProd_evalsFrom {F : Type} [FieldModel F]
    {k : Nat} {rPoint u uInv : Array F} (hr : rPoint.size = k) (hu : u.size = k)
    (huInv : uInv.size = k) (j : Nat) (hj : j ≤ k) :
    MLE.innerProd (foldGenScalars 1 (u.extract j k) (uInv.extract j k)) (EqPoly.evalsFrom rPoint j) =
      computeFinalBLoop rPoint u uInv j 1 := by
  generalize hn : k - j = n
  induction n generalizing j with
  | zero =>
    have hjeq : j = k := by omega
    subst j
    have hu0 : u.extract k k = #[] := Array.ext (by simp) fun _ h _ => by simp at h
    have huI0 : uInv.extract k k = #[] := Array.ext (by simp) fun _ h _ => by simp at h
    rw [hu0, huI0, show foldGenScalars (1 : F) #[] #[] = #[1] by unfold foldGenScalars foldGenScalarsLoop; simp,
      show EqPoly.evalsFrom rPoint k = #[1] by unfold EqPoly.evalsFrom; simp [show ¬ k < rPoint.size by omega],
      show computeFinalBLoop rPoint u uInv k 1 = 1 by unfold computeFinalBLoop; simp [show ¬ k < min rPoint.size (min u.size uInv.size) by omega],
      MLE.innerProd_eq_sum_of_size (n := 1) rfl rfl]; simp
  | succ n ih =>
    have hjlt : j < k := by omega
    have hjr : j < rPoint.size := hr ▸ hjlt
    have hjm : j < min rPoint.size (min u.size uInv.size) := by omega
    rw [extract_cons_ipa u hjlt (by omega), extract_cons_ipa uInv hjlt (by omega),
      foldGenScalars_cons, one_mul, one_mul]
    rw [show foldGenScalars (uInv[j]'(huInv ▸ hjlt)) (u.extract (j + 1) k) (uInv.extract (j + 1) k) =
          (foldGenScalars (1 : F) (u.extract (j + 1) k) (uInv.extract (j + 1) k)).map (uInv[j]'(huInv ▸ hjlt) * ·) by
        conv_lhs => rw [← mul_one (uInv[j]'(huInv ▸ hjlt)), foldGenScalars_map_mul],
      show foldGenScalars (u[j]'(hu ▸ hjlt)) (u.extract (j + 1) k) (uInv.extract (j + 1) k) =
          (foldGenScalars (1 : F) (u.extract (j + 1) k) (uInv.extract (j + 1) k)).map (u[j]'(hu ▸ hjlt) * ·) by
        conv_lhs => rw [← mul_one (u[j]'(hu ▸ hjlt)), foldGenScalars_map_mul],
      show EqPoly.evalsFrom rPoint j = (EqPoly.evalsFrom rPoint (j + 1)).map ((1 - rPoint[j]'hjr) * ·) ++
          (EqPoly.evalsFrom rPoint (j + 1)).map (rPoint[j]'hjr * ·) by rw [EqPoly.evalsFrom]; simp [hjr]]
    rw [MLE.innerProd_append (by simp [foldGenScalars_size, EqPoly.evalsFrom_size, hu, huInv, hr]),
      MLE.innerProd_map_left, MLE.innerProd_map_right, MLE.innerProd_map_left, MLE.innerProd_map_right,
      ih (j + 1) (by omega) (by omega)]
    conv_rhs =>
      rw [computeFinalBLoop]; simp only [hjm, ↓reduceDIte, one_mul]
      rw [← mul_one (uInv[j] * (1 - rPoint[j]) + u[j] * rPoint[j]), computeFinalBLoop_acc]
    ring

/-- `computeFinalB rPoint u uInv` equals `⟨foldGenScalars 1 u uInv, EqPoly.evals rPoint⟩`. -/
theorem computeFinalB_eq_innerProd_evals {F : Type} [FieldModel F]
    {rPoint u uInv : Array F} (hu : u.size = rPoint.size) (huInv : uInv.size = rPoint.size) :
    MLE.innerProd (foldGenScalars 1 u uInv) (EqPoly.evals rPoint) = computeFinalB rPoint u uInv := by
  have h := computeFinalBLoop_eq_innerProd_evalsFrom rfl hu huInv 0 (Nat.zero_le _)
  rwa [extract_zero_of_size_eq u hu, extract_zero_of_size_eq uInv huInv] at h

end ScalarFolding

/-! ## Section 4: Unified Generic `IPACore` Verification over `[LawfulCommitmentCurve]` (`D87`) -/

section GenericIPA

variable {Scalar Affine Jacobian CK StdInst RelInst G : Type}
  [FieldModel Scalar] [TranscriptField Scalar] [AddCommGroup G]
  [C : LawfulCommitmentCurve Scalar Affine Jacobian CK StdInst RelInst G]

private theorem batchToAffine_onCurve (js : Array Jacobian) (i : Nat) (hi : i < js.size) (hon : C.isOnJac js[i]) :
    C.ipaOps.affineIsOnCurve ((C.ipaOps.batchToAffine js)[i]'(C.batchToAffine_size js ▸ hi)) = true := by
  rw [C.batchToAffine_getElem js i hi]; exact C.jacToAffine_onCurve js[i] hon

private theorem batchToAffine_toG (js : Array Jacobian) (i : Nat) (hi : i < js.size) (hon : C.isOnJac js[i]) :
    C.toG ((C.ipaOps.batchToAffine js)[i]'(C.batchToAffine_size js ▸ hi)) = C.toGJ js[i] := by
  rw [C.batchToAffine_getElem js i hi]; exact C.jacToAffine_toG js[i] hon

theorem foldGenHalves_size (gL gR : Array Affine) (uInv u : Scalar) :
    (IPACore.foldGenHalves C.ipaOps gL gR uInv u).size = min gL.size gR.size := by
  unfold IPACore.foldGenHalves; rw [C.batchToAffine_size, Lurk.Util.parallelMap_eq_ofFn, Array.size_ofFn]

theorem foldGenHalves_spec (gL gR : Array Affine) (uInv u : Scalar)
    (hgL : ∀ i (hi : i < gL.size), C.ipaOps.affineIsOnCurve gL[i] = true)
    (hgR : ∀ i (hi : i < gR.size), C.ipaOps.affineIsOnCurve gR[i] = true) :
    (IPACore.foldGenHalves C.ipaOps gL gR uInv u).size = min gL.size gR.size ∧
    (∀ i (hi : i < min gL.size gR.size),
      C.ipaOps.affineIsOnCurve ((IPACore.foldGenHalves C.ipaOps gL gR uInv u)[i]'(by rw [foldGenHalves_size]; exact hi)) = true) ∧
    (∀ i (hi : i < min gL.size gR.size),
      C.toG ((IPACore.foldGenHalves C.ipaOps gL gR uInv u)[i]'(by rw [foldGenHalves_size]; exact hi)) =
        (FieldModel.toNat uInv) • C.toG (gL[i]'(lt_of_lt_of_le hi (Nat.min_le_left _ _))) +
        (FieldModel.toNat u) • C.toG (gR[i]'(lt_of_lt_of_le hi (Nat.min_le_right _ _)))) := by
  let jacPts := Array.ofFn (n := min gL.size gR.size) fun i : Fin (min gL.size gR.size) =>
    if h : i.val < gL.size ∧ i.val < gR.size then
      C.ipaOps.jacAdd (C.ipaOps.affineScalarMul gL[i.val] uInv) (C.ipaOps.affineScalarMul gR[i.val] u)
    else C.ipaOps.affineToJac C.ipaOps.affineInf
  have hfold : IPACore.foldGenHalves C.ipaOps gL gR uInv u = C.ipaOps.batchToAffine jacPts := by
    unfold IPACore.foldGenHalves; dsimp only; rw [Lurk.Util.parallelMap_eq_ofFn]
  have hj_elem : ∀ i (hi : i < min gL.size gR.size),
      jacPts[i]'(by simp [jacPts, hi]) =
        C.ipaOps.jacAdd (C.ipaOps.affineScalarMul (gL[i]'(by omega)) uInv)
          (C.ipaOps.affineScalarMul (gR[i]'(by omega)) u) := fun i hi => by
    simp [jacPts, show i < gL.size by omega, show i < gR.size by omega]
  have hjon : ∀ i (hi : i < min gL.size gR.size), C.isOnJac (jacPts[i]'(by simp [jacPts, hi])) := fun i hi => by
    rw [hj_elem i hi]
    exact C.jacAdd_onCurve _ _ (C.affineScalarMul_onCurve _ _ (hgL i (by omega)))
      (C.affineScalarMul_onCurve _ _ (hgR i (by omega)))
  refine ⟨foldGenHalves_size .., fun i hi => ?_, fun i hi => ?_⟩
  · simp only [hfold]; exact batchToAffine_onCurve jacPts i (by simp [jacPts, hi]) (hjon i hi)
  · simp only [hfold]
    rw [batchToAffine_toG jacPts i (by simp [jacPts, hi]) (hjon i hi), hj_elem i hi,
      C.jacAdd_toG _ _ (C.affineScalarMul_onCurve _ _ (hgL i (by omega)))
        (C.affineScalarMul_onCurve _ _ (hgR i (by omega))),
      C.affineScalarMul_toG _ _ (hgL i (by omega)), C.affineScalarMul_toG _ _ (hgR i (by omega))]

theorem replayRoundsLoop_spec (side : String) (ls rs : Array Affine) (hls : ls.size = rs.size) :
    ∀ (j : Nat) (_hj : j ≤ ls.size) (tr : ByteTranscript) (usAcc : Array Scalar)
      (_hacc : ∀ t (ht : t < usAcc.size), usAcc[t] ≠ 0),
      ∃ (usTail : Array Scalar) (trOut : ByteTranscript),
        IPACore.replayRoundsLoop C.ipaOps.absorbPoint side ls rs j tr usAcc = Except.ok (usAcc ++ usTail, trOut) ∧
        usTail.size = ls.size - j ∧ (∀ t (ht : t < usTail.size), usTail[t] ≠ 0) := by
  intro j hj tr usAcc hacc; generalize hn : ls.size - j = n
  induction n generalizing j tr usAcc with
  | zero =>
    refine ⟨#[], tr, ?_, by simp, fun _ ht => by simp at ht⟩
    unfold IPACore.replayRoundsLoop; simp only [show ¬ j < ls.size by omega, ↓reduceDIte]
    change Except.ok (usAcc, tr) = Except.ok (usAcc ++ #[], tr); simp
  | succ n ih =>
    have hjlt : j < ls.size := by omega
    have hrj : j < rs.size := by omega
    set tr1 := C.ipaOps.absorbPoint tr "ipa_L" ls[j]
    set tr2 := C.ipaOps.absorbPoint tr1 "ipa_R" rs[j]
    set sq := TranscriptField.squeezeNonZero (F := Scalar) tr2 "ipa_round"
    have hnz : sq.1 ≠ 0 := C.squeezeNonZero_ne_zero tr2 "ipa_round"
    have hacc' : ∀ t (ht : t < (usAcc.push sq.1).size), (usAcc.push sq.1)[t] ≠ 0 := fun t ht => by
      by_cases hlt : t < usAcc.size
      · rw [Array.getElem_push_lt hlt]; exact hacc t hlt
      · have heq : t = usAcc.size := by simp at ht; omega
        subst heq; rw [Array.getElem_push_eq]; exact hnz
    obtain ⟨usTail, trOut, hrec, hsz, htnz⟩ := ih (j + 1) (by omega) sq.2 (usAcc.push sq.1) hacc' (by omega)
    refine ⟨#[sq.1] ++ usTail, trOut, ?_, by simp [hsz]; omega, fun t ht => ?_⟩
    · unfold IPACore.replayRoundsLoop
      simp only [hjlt, hrj, ↓reduceDIte, beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte, tr1, tr2, sq] at hrec ⊢
      rw [hrec, Array.push_eq_append, Array.append_assoc]
    · by_cases ht0 : t = 0
      · subst ht0; simp [hnz]
      · rw [Array.getElem_append_right (by simp; omega)]; exact htnz (t - 1) (by simp at ht; omega)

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
  obtain ⟨us, tr5, hrep, hsz, hnz⟩ :=
    replayRoundsLoop_spec (C := C) side proof.L proof.R hls 0 (Nat.zero_le _) sqW.2 #[] (fun _ h => by simp at h)
  simp only [Array.empty_append] at hrep
  let sqC := TranscriptField.squeeze (F := Scalar) (C.ipaOps.absorbPoint tr5 "ipa_schnorr" proof.rSchnorr) "ipa_schnorr"
  refine ⟨sqW.1, us, sqC.1, sqC.2, ?_, hw_nz, by omega, hnz⟩
  unfold IPACore.replayVerifyTranscript
  have hcap : Array.emptyWithCapacity proof.L.size = (#[] : Array Scalar) := Array.toList_inj.mp rfl
  simp only [beq_false_of_ne hw_nz, Bool.false_eq_true, ↓reduceIte, tr4, sqW] at hrep ⊢
  change Except.bind (IPACore.replayRoundsLoop C.ipaOps.absorbPoint side proof.L proof.R 0 sqW.2
    (Array.emptyWithCapacity proof.L.size)) _ = _
  rw [hcap, hrep]; rfl

theorem verifyLhsLoop_spec (ls rs : Array Affine) (us uInvs : Array Scalar) (c : Scalar)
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
  intro n; induction n with
  | zero =>
    intro j hn hj acc hacc; dsimp only; unfold IPACore.verifyLhsLoop
    simp only [show ¬ j < min ls.size (min rs.size (min us.size uInvs.size)) by omega, ↓reduceDIte]
    exact ⟨hacc, by simp⟩
  | succ n ih =>
    intro j hn hj acc hacc
    have hjlt : j < min ls.size (min rs.size (min us.size uInvs.size)) := by omega
    let termL := C.ipaOps.affineScalarMul (ls[j]'(by omega)) (c * (us[j]'(by omega) * us[j]'(by omega)))
    let termR := C.ipaOps.affineScalarMul (rs[j]'(by omega)) (c * (uInvs[j]'(by omega) * uInvs[j]'(by omega)))
    have hL := C.affineScalarMul_onCurve _ (c * (us[j]'(by omega) * us[j]'(by omega))) (hlon j (by omega))
    have hR := C.affineScalarMul_onCurve _ (c * (uInvs[j]'(by omega) * uInvs[j]'(by omega))) (hron j (by omega))
    obtain ⟨resOn, resToG⟩ := ih (j + 1) (by omega) (by omega)
      (C.ipaOps.jacAdd (C.ipaOps.jacAdd acc termL) termR) (C.jacAdd_onCurve _ _ (C.jacAdd_onCurve _ _ hacc hL) hR)
    dsimp only at resOn resToG ⊢; unfold IPACore.verifyLhsLoop; simp only [hjlt, ↓reduceDIte]
    refine ⟨resOn, ?_⟩
    rw [resToG, C.jacAdd_toG _ _ (C.jacAdd_onCurve _ _ hacc hL) hR, C.jacAdd_toG _ _ hacc hL,
      C.affineScalarMul_toG _ _ (hlon j (by omega)), C.affineScalarMul_toG _ _ (hron j (by omega)),
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ, ← add_assoc]
    have htail :
        (∑ t : Fin n,
          ((FieldModel.toNat (c * (us[j + 1 + t.val]'(by omega) * us[j + 1 + t.val]'(by omega)))) • C.toG (ls[j + 1 + t.val]'(by omega)) +
           (FieldModel.toNat (c * (uInvs[j + 1 + t.val]'(by omega) * uInvs[j + 1 + t.val]'(by omega)))) • C.toG (rs[j + 1 + t.val]'(by omega)))) =
        ∑ t : Fin n,
          ((FieldModel.toNat (c * (us[j + (t.val + 1)]'(by omega) * us[j + (t.val + 1)]'(by omega)))) • C.toG (ls[j + (t.val + 1)]'(by omega)) +
           (FieldModel.toNat (c * (uInvs[j + (t.val + 1)]'(by omega) * uInvs[j + (t.val + 1)]'(by omega)))) • C.toG (rs[j + (t.val + 1)]'(by omega))) :=
      Finset.sum_congr rfl fun t _ => by simp only [show j + 1 + t.val = j + (t.val + 1) by omega]
    rw [htail]; abel

omit [TranscriptField Scalar] in
private theorem batchInvert_eq_map_inv (xs : Array Scalar) : batchInvert xs = xs.map (·⁻¹) :=
  Array.ext (by simp [batchInvert_size]) fun i hi1 _ => by
    rw [Array.getElem_map]; exact batchInvert_getElem xs (by simpa [batchInvert_size] using hi1)

private theorem msm_pair_eq_ipa (half : Nat) (gL gR : Array Affine) (aL aR : Array Scalar) :
    (if half >= 64 then let tL := Task.spawn fun _ => C.ipaOps.msm gR aL; (tL.get, C.ipaOps.msm gL aR)
     else (C.ipaOps.msm gR aL, C.ipaOps.msm gL aR)) =
      (C.ipaOps.msm gR aL, C.ipaOps.msm gL aR) := by split_ifs <;> rfl

theorem proveRoundsLoop_round_step (hord : ∀ P : G, FieldModel.modulus Scalar • P = 0)
    (uScaled ckH : Affine) (rand : IPARandomness Scalar) (j : Nat)
    (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur uj : Scalar)
    {half : Nat} (ha : aCur.size = 2 * half) (hb : bCur.size = 2 * half) (hg : gCur.size = 2 * half)
    (hhalf_le : half * 64 < USize.size)
    (huScaled : C.ipaOps.affineIsOnCurve uScaled = true) (hckH : C.ipaOps.affineIsOnCurve ckH = true)
    (hg_on : ∀ i (hi : i < gCur.size), C.ipaOps.affineIsOnCurve gCur[i] = true) (huj : uj ≠ 0) :
    let aL := aCur.extract 0 half; let aR := aCur.extract half (2 * half)
    let bL := bCur.extract 0 half; let bR := bCur.extract half (2 * half)
    let gL := gCur.extract 0 half; let gR := gCur.extract half (2 * half)
    let cL := MLE.innerProd aL bR; let cR := MLE.innerProd aR bL
    let rLj := rand.rL.getD j 0; let rRj := rand.rR.getD j 0
    let ljJ := C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm gR aL) (C.ipaOps.affineScalarMul uScaled cL))
      (C.ipaOps.affineScalarMul ckH rLj)
    let rjJ := C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm gL aR) (C.ipaOps.affineScalarMul uScaled cR))
      (C.ipaOps.affineScalarMul ckH rRj)
    let lrAff := C.ipaOps.batchToAffine #[ljJ, rjJ]
    let lj := lrAff.getD 0 C.ipaOps.affineInf; let rj := lrAff.getD 1 C.ipaOps.affineInf
    let uInvj := uj⁻¹
    let aNext := IPACore.foldScalarHalves aL aR uj uInvj
    let bNext := IPACore.foldScalarHalves bL bR uInvj uj
    let gNext := IPACore.foldGenHalves C.ipaOps gL gR uInvj uj
    let rANext := rACur + (uj * uj) * rLj + (uInvj * uInvj) * rRj
    C.ipaOps.affineIsOnCurve lj = true ∧ C.ipaOps.affineIsOnCurve rj = true ∧
    aNext.size = half ∧ bNext.size = half ∧ gNext.size = half ∧
    (∀ i (hi : i < gNext.size), C.ipaOps.affineIsOnCurve gNext[i] = true) ∧
    (∀ i (hi : i < half),
      C.toG (gNext[i]'(by dsimp only [gNext]; rw [foldGenHalves_size, Array.size_extract, Array.size_extract, hg]; omega)) =
        (FieldModel.toNat uInvj) • C.toG (gL[i]'(by simp [gL, hg]; omega)) +
        (FieldModel.toNat uj) • C.toG (gR[i]'(by simp [gR, hg]; omega))) ∧
    (∑ i : Fin half,
      (FieldModel.toNat (aNext[i.val]'(by dsimp only [aNext]; rw [IPACore.foldScalarHalves_size, Array.size_extract, Array.size_extract, ha]; omega))) •
        C.toG (gNext[i.val]'(by dsimp only [gNext]; rw [foldGenHalves_size, Array.size_extract, Array.size_extract, hg]; omega)) +
      (FieldModel.toNat (MLE.innerProd aNext bNext)) • C.toG uScaled + (FieldModel.toNat rANext) • C.toG ckH =
      (∑ i : Fin (2 * half),
        (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • C.toG (gCur[i.val]'(hg.symm ▸ i.isLt)) +
        (FieldModel.toNat (MLE.innerProd aCur bCur)) • C.toG uScaled + (FieldModel.toNat rACur) • C.toG ckH) +
      (FieldModel.toNat (uj * uj)) • C.toG lj + (FieldModel.toNat (uInvj * uInvj)) • C.toG rj) := by
  intro aL aR bL bR gL gR cL cR rLj rRj ljJ rjJ lrAff lj rj uInvj aNext bNext gNext rANext
  have haL : aL.size = half := by simp [aL, ha]; omega
  have haR : aR.size = half := by simp [aR, ha]; omega
  have hbL : bL.size = half := by simp [bL, hb]; omega
  have hbR : bR.size = half := by simp [bR, hb]; omega
  have hgL : gL.size = half := by simp [gL, hg]; omega
  have hgR : gR.size = half := by simp [gR, hg]; omega
  have hgL_on : ∀ i (hi : i < gL.size), C.ipaOps.affineIsOnCurve gL[i] = true := fun i hi => by
    simp only [gL, Array.getElem_extract, Nat.zero_add]; exact hg_on i (by rw [hg]; omega)
  have hgR_on : ∀ i (hi : i < gR.size), C.ipaOps.affineIsOnCurve gR[i] = true := fun i hi => by
    simp only [gR, Array.getElem_extract]; exact hg_on (half + i) (by rw [hg]; omega)
  have mkLR : ∀ (gs : Array Affine) (as : Array Scalar) (cS rS : Scalar)
      (hgs : gs.size = half) (has : as.size = half) (hgon : ∀ i (hi : i < gs.size), C.ipaOps.affineIsOnCurve gs[i] = true),
      let jj := C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm gs as) (C.ipaOps.affineScalarMul uScaled cS))
        (C.ipaOps.affineScalarMul ckH rS)
      C.isOnJac jj ∧ C.toGJ jj =
        (∑ i : Fin half, (FieldModel.toNat (as[i.val]'(has.symm ▸ i.isLt))) • C.toG (gs[i.val]'(hgs.symm ▸ i.isLt))) +
        (FieldModel.toNat cS) • C.toG uScaled + (FieldModel.toNat rS) • C.toG ckH := by
    intro gs as cS rS hgs has hgon
    have hm := C.msm_onCurve gs as (by omega) hgon
    have hc := C.affineScalarMul_onCurve uScaled cS huScaled
    have hr := C.affineScalarMul_onCurve ckH rS hckH
    refine ⟨C.jacAdd_onCurve _ _ (C.jacAdd_onCurve _ _ hm hc) hr, ?_⟩
    rw [C.jacAdd_toG _ _ (C.jacAdd_onCurve _ _ hm hc) hr, C.jacAdd_toG _ _ hm hc,
      C.affineScalarMul_toG _ _ huScaled, C.affineScalarMul_toG _ _ hckH, C.msm_toG gs as (by omega) hgon]
    congr 2; exact Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
  obtain ⟨hljJ_on, hljJ_G⟩ := mkLR gR aL cL rLj hgR haL hgR_on
  obtain ⟨hrjJ_on, hrjJ_G⟩ := mkLR gL aR cR rRj hgL haR hgL_on
  have hlr_sz : lrAff.size = 2 := by dsimp only [lrAff]; rw [C.batchToAffine_size]; simp
  have hlj_eq : lj = lrAff[0]'(by omega) := array_getD_eq_getElem _ 0 _ (by omega)
  have hrj_eq : rj = lrAff[1]'(by omega) := array_getD_eq_getElem _ 1 _ (by omega)
  have hlj_G : C.toG lj = C.toGJ ljJ := by rw [hlj_eq]; exact batchToAffine_toG (C := C) #[ljJ, rjJ] 0 (by simp) hljJ_on
  have hrj_G : C.toG rj = C.toGJ rjJ := by rw [hrj_eq]; exact batchToAffine_toG (C := C) #[ljJ, rjJ] 1 (by simp) hrjJ_on
  have haN : aNext.size = half := by rw [IPACore.foldScalarHalves_size, haL, haR, min_self]
  have hbN : bNext.size = half := by rw [IPACore.foldScalarHalves_size, hbL, hbR, min_self]
  obtain ⟨hgN, hgN_on, hgN_G⟩ := foldGenHalves_spec (C := C) gL gR uInvj uj hgL_on hgR_on
  have hgN' : gNext.size = half := by rw [hgN, hgL, hgR, min_self]
  refine ⟨by rw [hlj_eq]; exact batchToAffine_onCurve (C := C) #[ljJ, rjJ] 0 (by simp) hljJ_on,
    by rw [hrj_eq]; exact batchToAffine_onCurve (C := C) #[ljJ, rjJ] 1 (by simp) hrjJ_on,
    haN, hbN, hgN', fun i hi => hgN_on i (by rw [hgL, hgR, min_self]; exact hgN'.symm ▸ hi),
    fun i hi => hgN_G i (by rw [hgL, hgR, min_self]; exact hi), ?_⟩
  have hsum_next :
      (∑ i : Fin half, (FieldModel.toNat (aNext[i.val]'(haN.symm ▸ i.isLt))) • C.toG (gNext[i.val]'(hgN'.symm ▸ i.isLt))) =
      (∑ i : Fin (2 * half), (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • C.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) +
      (FieldModel.toNat (uj * uj)) • (∑ i : Fin half, (FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • C.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) +
      (FieldModel.toNat (uInvj * uInvj)) • (∑ i : Fin half, (FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • C.toG (gL[i.val]'(hgL.symm ▸ i.isLt))) := by
    have hsplit : (∑ i : Fin (2 * half), (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • C.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) =
        (∑ i : Fin half, (FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • C.toG (gL[i.val]'(hgL.symm ▸ i.isLt))) +
        (∑ i : Fin half, (FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • C.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) := by
      rw [sum_fin_two_mul_ipa half (fun i hi => (FieldModel.toNat (aCur[i]'(ha.symm ▸ hi))) • C.toG (gCur[i]'(hg.symm ▸ hi)))]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp [aL, aR, gL, gR]
    rw [hsplit, Finset.smul_sum, Finset.smul_sum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IPACore.foldScalarHalves_getElem aL aR uj uInvj (haN.symm ▸ i.isLt),
      hgN_G i.val (by rw [hgL, hgR, min_self]; exact i.isLt),
      toNat_add_smul (hord _), smul_add, smul_add,
      ← toNat_mul_smul (hord _), ← toNat_mul_smul (hord _), ← toNat_mul_smul (hord _), ← toNat_mul_smul (hord _),
      ← toNat_mul_smul (hord _), ← toNat_mul_smul (hord _),
      show (uj * aL[i.val]'(haL.symm ▸ i.isLt)) * uInvj = aL[i.val]'(haL.symm ▸ i.isLt) by
        dsimp only [uInvj]; field_simp [huj],
      show (uj * aL[i.val]'(haL.symm ▸ i.isLt)) * uj = (uj * uj) * aL[i.val]'(haL.symm ▸ i.isLt) by ring,
      show (uInvj * aR[i.val]'(haR.symm ▸ i.isLt)) * uInvj = (uInvj * uInvj) * aR[i.val]'(haR.symm ▸ i.isLt) by ring,
      show (uInvj * aR[i.val]'(haR.symm ▸ i.isLt)) * uj = aR[i.val]'(haR.symm ▸ i.isLt) by
        dsimp only [uInvj]; field_simp [huj]]
    abel
  have hip := innerProd_foldScalarHalves_ipa ha hb huj
  have hip_G : (FieldModel.toNat (MLE.innerProd aNext bNext)) • C.toG uScaled =
      (FieldModel.toNat (MLE.innerProd aCur bCur)) • C.toG uScaled +
      (FieldModel.toNat (uj * uj)) • ((FieldModel.toNat cL) • C.toG uScaled) +
      (FieldModel.toNat (uInvj * uInvj)) • ((FieldModel.toNat cR) • C.toG uScaled) := by
    dsimp only [aNext, bNext]
    rw [hip, toNat_add_smul (hord _), toNat_add_smul (hord _)]
    congr 1
    · congr 1; exact toNat_mul_smul (hord _) _ _
    · exact toNat_mul_smul (hord _) _ _
  have hr_G : (FieldModel.toNat rANext) • C.toG ckH =
      (FieldModel.toNat rACur) • C.toG ckH +
      (FieldModel.toNat (uj * uj)) • ((FieldModel.toNat rLj) • C.toG ckH) +
      (FieldModel.toNat (uInvj * uInvj)) • ((FieldModel.toNat rRj) • C.toG ckH) := by
    dsimp only [rANext]
    rw [toNat_add_smul (hord _), toNat_add_smul (hord _)]
    congr 1
    · congr 1; exact toNat_mul_smul (hord _) _ _
    · exact toNat_mul_smul (hord _) _ _
  rw [hsum_next, hip_G, hr_G, hlj_G, hrj_G, hljJ_G, hrjJ_G, smul_add, smul_add, smul_add, smul_add]
  abel

theorem proveRoundsLoop_spec (hord : ∀ P : G, FieldModel.modulus Scalar • P = 0)
    (side : String) (uScaled ckH : Affine) (rand : IPARandomness Scalar) (k : Nat)
    (huScaled : C.ipaOps.affineIsOnCurve uScaled = true) (hckH : C.ipaOps.affineIsOnCurve ckH = true) :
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
        lsTail.size = n ∧ rsTail.size = n ∧ usTail.size = n ∧
        aFinal.size = 1 ∧ bFinal.size = 1 ∧ gFinal.size = 1 ∧
        (∀ t (_ht : t < n) (hl : t < lsTail.size) (hr : t < rsTail.size) (hu : t < usTail.size),
          C.ipaOps.affineIsOnCurve lsTail[t] = true ∧ C.ipaOps.affineIsOnCurve rsTail[t] = true ∧ usTail[t] ≠ 0) ∧
        (∀ (hg0 : 0 < gFinal.size), C.ipaOps.affineIsOnCurve gFinal[0] = true) ∧
        (∀ (ha0 : 0 < aFinal.size) (hb0 : 0 < bFinal.size) (hg0 : 0 < gFinal.size)
           (hlT : lsTail.size = n) (hrT : rsTail.size = n) (huT : usTail.size = n),
          (FieldModel.toNat aFinal[0]) • C.toG gFinal[0] +
            (FieldModel.toNat (aFinal[0] * bFinal[0])) • C.toG uScaled + (FieldModel.toNat rAFinal) • C.toG ckH =
            (∑ i : Fin (2 ^ n),
              (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • C.toG (gCur[i.val]'(hg.symm ▸ i.isLt)) +
              (FieldModel.toNat (MLE.innerProd aCur bCur)) • C.toG uScaled + (FieldModel.toNat rACur) • C.toG ckH) +
            ∑ t : Fin n,
              ((FieldModel.toNat (usTail[t.val]'(huT.symm ▸ t.isLt) * usTail[t.val]'(huT.symm ▸ t.isLt))) •
                  C.toG (lsTail[t.val]'(hlT.symm ▸ t.isLt)) +
               (FieldModel.toNat ((usTail[t.val]'(huT.symm ▸ t.isLt))⁻¹ * (usTail[t.val]'(huT.symm ▸ t.isLt))⁻¹)) •
                  C.toG (rsTail[t.val]'(hrT.symm ▸ t.isLt)))) ∧
        (∀ (z1 : Scalar) (huT : usTail.size = n) (hg0 : 0 < gFinal.size),
          (FieldModel.toNat z1) • C.toG gFinal[0] =
            ∑ i : Fin (2 ^ n),
              (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by
                rw [foldGenScalars_size, Array.size_map, min_self, huT]; exact i.isLt))) •
                C.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) ∧
        (∀ (hb0 : 0 < bFinal.size),
          bFinal[0] = MLE.innerProd (foldGenScalars (1 : Scalar) usTail (usTail.map (·⁻¹))) bCur) := by
  intro n; induction n with
  | zero =>
    intro j hn hj _ tr aCur bCur gCur rACur lsAcc rsAcc usAcc ha hb hg hls _ _ hg_on
    simp only [Nat.pow_zero] at ha hb hg
    refine ⟨#[], #[], #[], aCur, bCur, gCur, rACur, tr, ?_, ?_,
      rfl, rfl, rfl, ha, hb, hg, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ => hg_on 0 (by omega), ?_, ?_, ?_⟩
    · rw [IPACore.proveRoundsLoop.eq_1]; simp only [show ¬ j < k by omega, ↓reduceDIte]
      change Except.ok (lsAcc, rsAcc, aCur, bCur, gCur, rACur, tr) = _; simp
    · unfold IPACore.replayRoundsLoop; simp only [show ¬ j < (lsAcc ++ #[]).size by simp [hls], ↓reduceDIte]
      change Except.ok (usAcc, tr) = Except.ok (usAcc ++ #[], tr); simp
    · intro _ _ _ _ _ _
      rw [MLE.innerProd_eq_sum_of_size ha hb]; simp
    · intro z1 _ _
      have hfold : foldGenScalars z1 #[] (#[].map (·⁻¹)) = #[z1] := by unfold foldGenScalars foldGenScalarsLoop; simp
      simp only [Nat.pow_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.isValue, add_zero, hfold]; rfl
    · intro _
      rw [show foldGenScalars (1 : Scalar) #[] (#[].map (·⁻¹)) = #[1] by unfold foldGenScalars foldGenScalarsLoop; simp,
        MLE.innerProd_eq_sum_of_size (n := 1) rfl hb]; simp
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
    let aL := aCur.extract 0 half; let aR := aCur.extract half (2 * half)
    let bL := bCur.extract 0 half; let bR := bCur.extract half (2 * half)
    let gL := gCur.extract 0 half; let gR := gCur.extract half (2 * half)
    let ljJ := C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm gR aL) (C.ipaOps.affineScalarMul uScaled (MLE.innerProd aL bR)))
      (C.ipaOps.affineScalarMul ckH (rand.rL.getD j 0))
    let rjJ := C.ipaOps.jacAdd (C.ipaOps.jacAdd (C.ipaOps.msm gL aR) (C.ipaOps.affineScalarMul uScaled (MLE.innerProd aR bL)))
      (C.ipaOps.affineScalarMul ckH (rand.rR.getD j 0))
    let lrAff := C.ipaOps.batchToAffine #[ljJ, rjJ]
    let lj := lrAff.getD 0 C.ipaOps.affineInf; let rj := lrAff.getD 1 C.ipaOps.affineInf
    let tr2 := C.ipaOps.absorbPoint (C.ipaOps.absorbPoint tr "ipa_L" lj) "ipa_R" rj
    let sqPair := TranscriptField.squeezeNonZero (F := Scalar) tr2 "ipa_round"
    let uj := sqPair.1; let tr3 := sqPair.2; let uInvj := uj⁻¹
    have huj : uj ≠ 0 := C.squeezeNonZero_ne_zero tr2 "ipa_round"
    let aNext := IPACore.foldScalarHalves aL aR uj uInvj
    let bNext := IPACore.foldScalarHalves bL bR uInvj uj
    let gNext := IPACore.foldGenHalves C.ipaOps gL gR uInvj uj
    let rANext := rACur + (uj * uj) * rand.rL.getD j 0 + (uInvj * uInvj) * rand.rR.getD j 0
    obtain ⟨hlj_on, hrj_on, haN, hbN, hgN, hgN_on, hgN_G, hstep_alg⟩ :=
      proveRoundsLoop_round_step (C := C) hord uScaled ckH rand j aCur bCur gCur rACur uj
        ha2 hb2 hg2 hhalf_le huScaled hckH hg_on huj
    obtain ⟨lsRest, rsRest, usRest, aFinal, bFinal, gFinal, rAFinal, trOut,
      hprove_rec, hrep_rec, hlsR, hrsR, husR, haF, hbF, hgF, htail_rec, hgF_on,
      halg_rec, hgen_rec, hb_rec⟩ :=
      ih (j + 1) (by omega) (by omega) hhalf_le tr3 aNext bNext gNext rANext
        (lsAcc.push lj) (rsAcc.push rj) (usAcc.push uj) haN hbN hgN (by simp [hls]) (by simp [hrs]) (by simp [hus]) hgN_on
    let lsTail := #[lj] ++ lsRest; let rsTail := #[rj] ++ rsRest; let usTail := #[uj] ++ usRest
    have hfold_split : ∀ z1 : Scalar,
        foldGenScalars z1 usTail (usTail.map (·⁻¹)) =
          (foldGenScalars z1 usRest (usRest.map (·⁻¹))).map (uInvj * ·) ++
          (foldGenScalars z1 usRest (usRest.map (·⁻¹))).map (uj * ·) := fun z1 => by
      have hmi : usTail.map (·⁻¹) = #[uInvj] ++ usRest.map (·⁻¹) := by simp [usTail, Array.map_append, uInvj]
      rw [hmi]; change foldGenScalars z1 (#[uj] ++ usRest) (#[uInvj] ++ usRest.map (·⁻¹)) = _
      rw [foldGenScalars_cons, mul_comm z1 uInvj, mul_comm z1 uj, foldGenScalars_map_mul, foldGenScalars_map_mul]
    refine ⟨lsTail, rsTail, usTail, aFinal, bFinal, gFinal, rAFinal, trOut, ?_, ?_,
      by simp [lsTail, hlsR]; omega, by simp [rsTail, hrsR]; omega, by simp [usTail, husR]; omega,
      haF, hbF, hgF, ?_, hgF_on, ?_, ?_, ?_⟩
    · rw [IPACore.proveRoundsLoop.eq_1]
      have hdiv : aCur.size / 2 = half := by rw [ha2]; omega
      have hchk : (half == 0 || aCur.size != 2 * half || bCur.size != 2 * half || gCur.size != 2 * half) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]; exact ⟨⟨⟨by omega, ha2⟩, hb2⟩, hg2⟩
      simp only [hj_lt, ↓reduceDIte, hdiv, hchk, Bool.false_eq_true, ↓reduceIte, msm_pair_eq_ipa]
      change (if (uj == 0) = true then _ else _) = _
      rw [beq_false_of_ne huj]; simp only [Bool.false_eq_true, ↓reduceIte]
      change IPACore.proveRoundsLoop C.ipaOps uScaled ckH rand k (j + 1) tr3 aNext bNext gNext rANext
        (lsAcc.push lj) (rsAcc.push rj) = _
      rw [hprove_rec, Array.push_eq_append, Array.push_eq_append, Array.append_assoc, Array.append_assoc]
    · unfold IPACore.replayRoundsLoop
      have hlt_l : j < (lsAcc ++ lsTail).size := by simp [hls, lsTail, hlsR]; omega
      have hlt_r : j < (rsAcc ++ rsTail).size := by simp [hrs, rsTail, hrsR]; omega
      have hlj_idx : (lsAcc ++ lsTail)[j]'hlt_l = lj := by rw [Array.getElem_append_right (by omega)]; simp [hls, lsTail]
      have hrj_idx : (rsAcc ++ rsTail)[j]'hlt_r = rj := by rw [Array.getElem_append_right (by omega)]; simp [hrs, rsTail]
      simp only [hlt_l, hlt_r, ↓reduceDIte, hlj_idx, hrj_idx]
      change (match (uj, tr3) with | (uj', tr3') => if (uj' == 0) = true then _ else _) = _
      dsimp only; rw [beq_false_of_ne huj]; simp only [Bool.false_eq_true, ↓reduceIte]
      simpa only [Array.push_eq_append, Array.append_assoc] using hrep_rec
    · intro t ht hl hr hu
      rcases t with _ | t'
      · exact ⟨by simp only [lsTail, Array.getElem_append_left (by simp : 0 < #[lj].size),
            List.getElem_toArray, List.getElem_cons_zero]; exact hlj_on,
          by simp only [rsTail, Array.getElem_append_left (by simp : 0 < #[rj].size),
            List.getElem_toArray, List.getElem_cons_zero]; exact hrj_on,
          by simp only [usTail, Array.getElem_append_left (by simp : 0 < #[uj].size),
            List.getElem_toArray, List.getElem_cons_zero]; exact huj⟩
      · have hrt := htail_rec t' (by omega) (by simp [lsTail] at hl; omega) (by simp [rsTail] at hr; omega) (by simp [usTail] at hu; omega)
        exact ⟨by simpa [lsTail, Array.getElem_append_right] using hrt.1,
          by simpa [rsTail, Array.getElem_append_right] using hrt.2.1,
          by simpa [usTail, Array.getElem_append_right] using hrt.2.2⟩
    · intro _ _ _ hlT hrT huT
      rw [halg_rec (by omega) (by omega) (by omega) hlsR hrsR husR, hstep_alg, Fin.sum_univ_succ]
      have hsum_tail :
          (∑ t : Fin n',
            ((FieldModel.toNat (usRest[t.val]'(husR.symm ▸ t.isLt) * usRest[t.val]'(husR.symm ▸ t.isLt))) • C.toG (lsRest[t.val]'(hlsR.symm ▸ t.isLt)) +
             (FieldModel.toNat ((usRest[t.val]'(husR.symm ▸ t.isLt))⁻¹ * (usRest[t.val]'(husR.symm ▸ t.isLt))⁻¹)) • C.toG (rsRest[t.val]'(hrsR.symm ▸ t.isLt)))) =
          ∑ t : Fin n',
            ((FieldModel.toNat (usTail[t.succ.val]'(huT.symm ▸ t.succ.isLt) * usTail[t.succ.val]'(huT.symm ▸ t.succ.isLt))) • C.toG (lsTail[t.succ.val]'(hlT.symm ▸ t.succ.isLt)) +
             (FieldModel.toNat ((usTail[t.succ.val]'(huT.symm ▸ t.succ.isLt))⁻¹ * (usTail[t.succ.val]'(huT.symm ▸ t.succ.isLt))⁻¹)) • C.toG (rsTail[t.succ.val]'(hrT.symm ▸ t.succ.isLt))) :=
        Finset.sum_congr rfl fun t _ => by simp [usTail, lsTail, rsTail, Array.getElem_append_right]
      have h0_u : usTail[(0 : Fin (n' + 1)).val]'(huT.symm ▸ (0 : Fin (n' + 1)).isLt) = uj := by simp [usTail]
      have h0_l : lsTail[(0 : Fin (n' + 1)).val]'(hlT.symm ▸ (0 : Fin (n' + 1)).isLt) = lj := by simp [lsTail]
      have h0_r : rsTail[(0 : Fin (n' + 1)).val]'(hrT.symm ▸ (0 : Fin (n' + 1)).isLt) = rj := by simp [rsTail]
      have hinit_eq : (∑ i : Fin (2 * half), (FieldModel.toNat (aCur[i.val]'(ha2.symm ▸ i.isLt))) • C.toG (gCur[i.val]'(hg2.symm ▸ i.isLt))) =
          ∑ i : Fin (2 ^ (n' + 1)), (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • C.toG (gCur[i.val]'(hg.symm ▸ i.isLt)) :=
        Fintype.sum_equiv (finCongr hpow.symm) _ _ fun _ => rfl
      rw [← hsum_tail, h0_u, h0_l, h0_r, hinit_eq]
      abel
    · intro z1 huT _
      have hleft_sz : ((foldGenScalars z1 usRest (usRest.map (·⁻¹))).map (uInvj * ·)).size = half := by
        simp [foldGenScalars_size, husR, half]
      have hsum_congr :
          (∑ i : Fin (2 ^ (n' + 1)), (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by
              rw [foldGenScalars_size, Array.size_map, min_self, huT]; exact i.isLt))) • C.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) =
          ∑ i : Fin (2 * half), (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by
              rw [foldGenScalars_size, Array.size_map, min_self, huT]; omega))) • C.toG (gCur[i.val]'(hg2.symm ▸ i.isLt)) :=
        Fintype.sum_equiv (finCongr hpow) _ _ fun _ => rfl
      rw [hgen_rec z1 husR (by omega), hsum_congr,
        sum_fin_two_mul_ipa half (fun i hi => (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i]'(by
          rw [foldGenScalars_size, Array.size_map, min_self, huT]; omega))) • C.toG (gCur[i]'(hg2.symm ▸ hi))),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hgN_G i.val i.isLt, smul_add]
      have hL_s : (foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by rw [foldGenScalars_size, Array.size_map, min_self, huT]; omega) =
          (foldGenScalars z1 usRest (usRest.map (·⁻¹)))[i.val]'(by rw [foldGenScalars_size, Array.size_map, min_self, husR]; exact i.isLt) * uInvj := by
        simp only [hfold_split z1]; rw [Array.getElem_append_left (by omega)]; simp [mul_comm uInvj]
      have hR_s : (foldGenScalars z1 usTail (usTail.map (·⁻¹)))[half + i.val]'(by rw [foldGenScalars_size, Array.size_map, min_self, huT]; omega) =
          (foldGenScalars z1 usRest (usRest.map (·⁻¹)))[i.val]'(by rw [foldGenScalars_size, Array.size_map, min_self, husR]; exact i.isLt) * uj := by
        simp only [hfold_split z1]; rw [Array.getElem_append_right (by omega)]; simp [hleft_sz, mul_comm uj]
      have hgL_i : gL[i.val]'(by simp [gL, hg2]; omega) = gCur[i.val]'(hg2.symm ▸ (by omega)) := by simp [gL]
      have hgR_i : gR[i.val]'(by simp [gR, hg2]; omega) = gCur[half + i.val]'(hg2.symm ▸ (by omega)) := by simp [gR]
      rw [hL_s, hR_s, hgL_i, hgR_i, toNat_mul_smul (hord _), toNat_mul_smul (hord _)]
    · intro _
      have hbL_sz : bL.size = half := by simp [bL, hb2]; omega
      have hbR_sz : bR.size = half := by simp [bR, hb2]; omega
      have hs1_sz : (foldGenScalars (1 : Scalar) usRest (usRest.map (·⁻¹))).size = half := by
        simp [foldGenScalars_size, husR, half]
      rw [hb_rec (by omega), hfold_split 1]
      conv_rhs => rw [(extract_append_two_mul_ipa bCur hb2).symm]
      rw [MLE.innerProd_append (by simp [hs1_sz, hb2]; omega), MLE.innerProd_map_left, MLE.innerProd_map_left,
        MLE.innerProd_eq_sum_of_size hs1_sz hbN, MLE.innerProd_eq_sum_of_size hs1_sz hbL_sz,
        MLE.innerProd_eq_sum_of_size hs1_sz hbR_sz, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [IPACore.foldScalarHalves_getElem bL bR uInvj uj (hbN.symm ▸ i.isLt)]; ring

theorem proveWith_complete (hord : ∀ P : G, FieldModel.modulus Scalar • P = 0)
    (side : String) (deriveU? : Option Affine) (U : Affine)
    (hU : deriveU? = some U) (hU_on : C.ipaOps.affineIsOnCurve U = true)
    (gens : Array Affine) (ckH : Affine) (tr : ByteTranscript) (comm : Affine)
    (rPoint : Array Scalar) (vEval : Scalar) (a : Array Scalar) (rA : Scalar) (rand : IPARandomness Scalar)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ gens.size)
    (hUS : (2 ^ rPoint.size) * 64 < USize.size)
    (hgens_on : ∀ i (hi : i < 2 ^ rPoint.size), C.ipaOps.affineIsOnCurve (gens[i]'(by omega)) = true)
    (hckH : C.ipaOps.affineIsOnCurve ckH = true) (_hC_on : C.ipaOps.affineIsOnCurve comm = true)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint))
    (hC_open : C.toG comm =
      ∑ i : Fin (2 ^ rPoint.size), (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) • C.toG (gens[i.val]'(by omega)) +
      (FieldModel.toNat rA) • C.toG ckH) :
    let tr4 := IPACore.initTranscript C.ipaOps.absorbPoint tr U comm rPoint vEval
    let (w, _) := TranscriptField.squeezeNonZero tr4 "ipa_u_scale"
    let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul U w)
    ∃ (proof : IPAProof Affine Scalar) (trOut : ByteTranscript) (us : Array Scalar)
      (c a0 b0 rAFinal : Scalar) (g0 : Affine),
      IPACore.proveWith C.ipaOps side deriveU? gens ckH tr comm rPoint vEval a rA rand = Except.ok (proof, trOut) ∧
      IPACore.replayVerifyTranscript C.ipaOps.absorbPoint side tr U comm rPoint vEval proof = Except.ok (w, us, c, trOut) ∧
      proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧ us.size = rPoint.size ∧
      (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size) (hR : i < proof.R.size) (hu : i < us.size),
        C.ipaOps.affineIsOnCurve proof.L[i] = true ∧ C.ipaOps.affineIsOnCurve proof.R[i] = true ∧ us[i] ≠ 0) ∧
      C.ipaOps.affineIsOnCurve proof.rSchnorr = true ∧ C.ipaOps.affineIsOnCurve g0 = true ∧
      b0 = computeFinalB rPoint us (batchInvert us) ∧
      proof.z1 = c * a0 + rand.schnorrD ∧ proof.z2 = c * rAFinal + rand.schnorrS ∧
      C.toG uScaled = (FieldModel.toNat w) • C.toG U ∧
      (∀ (z : Scalar) (hu : us.size = rPoint.size),
        (FieldModel.toNat z) • C.toG g0 =
          ∑ i : Fin (2 ^ rPoint.size),
            (FieldModel.toNat ((foldGenScalars z us (batchInvert us))[i.val]'(by
              rw [foldGenScalars_size, batchInvert_size, min_self, hu]; exact i.isLt))) • C.toG (gens[i.val]'(by omega))) ∧
      (∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hu : us.size = rPoint.size),
        let uInvs := batchInvert us
        (FieldModel.toNat c) • ((FieldModel.toNat a0) • C.toG g0 + (FieldModel.toNat (a0 * b0)) • C.toG uScaled +
            (FieldModel.toNat rAFinal) • C.toG ckH) + C.toG proof.rSchnorr =
          (FieldModel.toNat proof.z1) • C.toG g0 + (FieldModel.toNat (proof.z1 * b0)) • C.toG uScaled +
            (FieldModel.toNat proof.z2) • C.toG ckH ∧
        (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • C.toG U)) +
          (∑ t : Fin rPoint.size,
            ((FieldModel.toNat (c * (us[t.val]'(hu.symm ▸ t.isLt) * us[t.val]'(hu.symm ▸ t.isLt)))) • C.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
             (FieldModel.toNat (c * (uInvs[t.val]'(by rw [batchInvert_size, hu]; exact t.isLt) *
                  uInvs[t.val]'(by rw [batchInvert_size, hu]; exact t.isLt)))) • C.toG (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
          C.toG proof.rSchnorr =
          (∑ i : Fin (2 ^ rPoint.size),
            (FieldModel.toNat ((foldGenScalars proof.z1 us uInvs)[i.val]'(by
              rw [foldGenScalars_size, batchInvert_size, min_self, hu]; exact i.isLt))) • C.toG (gens[i.val]'(by omega))) +
          (FieldModel.toNat (proof.z1 * b0)) • ((FieldModel.toNat w) • C.toG U) + (FieldModel.toNat proof.z2) • C.toG ckH) := by
  let k := rPoint.size
  let tr4 := IPACore.initTranscript C.ipaOps.absorbPoint tr U comm rPoint vEval
  let sqW := TranscriptField.squeezeNonZero (F := Scalar) tr4 "ipa_u_scale"
  let w := sqW.1; let tr5 := sqW.2
  have hw_nz : w ≠ 0 := C.squeezeNonZero_ne_zero tr4 "ipa_u_scale"
  let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul U w)
  have huScaled_on : C.ipaOps.affineIsOnCurve uScaled = true :=
    C.jacToAffine_onCurve _ (C.affineScalarMul_onCurve U w hU_on)
  have huScaled_G : C.toG uScaled = (FieldModel.toNat w) • C.toG U := by
    dsimp only [uScaled]; rw [C.jacToAffine_toG _ (C.affineScalarMul_onCurve U w hU_on), C.affineScalarMul_toG U w hU_on]
  let b := EqPoly.evals rPoint; let g := gens.extract 0 (2 ^ k)
  have hb_sz : b.size = 2 ^ k := EqPoly.evals_size rPoint
  have hg_sz : g.size = 2 ^ k := by simp [g, k]; omega
  have hg_on : ∀ i (hi : i < g.size), C.ipaOps.affineIsOnCurve g[i] = true := fun i hi => by
    simp only [g, Array.getElem_extract, Nat.zero_add]; exact hgens_on i (by rw [hg_sz] at hi; exact hi)
  have hcap : Array.emptyWithCapacity k = (#[] : Array Affine) := Array.toList_inj.mp rfl
  have hcapS : Array.emptyWithCapacity k = (#[] : Array Scalar) := Array.toList_inj.mp rfl
  obtain ⟨ls, rs, us, aFinal, bFinal, gFinal, rAFinal, tr6,
    hprove_loop, hrep_loop, hls_sz, hrs_sz, hus_sz, haF_sz, hbF_sz, hgF_sz,
    htail_props, hgF_on, halg_loop, hgen_loop, hb_loop⟩ :=
    proveRoundsLoop_spec (C := C) hord side uScaled ckH rand k huScaled_on hckH k 0
      (Nat.sub_zero k).symm (Nat.zero_le k) hUS tr5 a b g rA #[] #[] #[] ha_sz hb_sz hg_sz rfl rfl rfl hg_on
  simp only [Array.empty_append] at hprove_loop hrep_loop
  let a0 := aFinal[0]'(by omega); let b0 := bFinal[0]'(by omega); let g0 := gFinal[0]'(by omega)
  have hg0_on : C.ipaOps.affineIsOnCurve g0 = true := hgF_on (by omega)
  let g0PlusB0U := C.ipaOps.jacToAffine (C.ipaOps.jacAdd (C.ipaOps.affineToJac g0) (C.ipaOps.affineScalarMul uScaled b0))
  have hg0PlusB0U_j := C.jacAdd_onCurve _ _ (C.affineToJac_onCurve g0 hg0_on) (C.affineScalarMul_onCurve uScaled b0 huScaled_on)
  have hg0PlusB0U_on : C.ipaOps.affineIsOnCurve g0PlusB0U = true := C.jacToAffine_onCurve _ hg0PlusB0U_j
  have hg0PlusB0U_G : C.toG g0PlusB0U = C.toG g0 + (FieldModel.toNat b0) • C.toG uScaled := by
    dsimp only [g0PlusB0U]
    rw [C.jacToAffine_toG _ hg0PlusB0U_j, C.jacAdd_toG _ _ (C.affineToJac_onCurve g0 hg0_on)
      (C.affineScalarMul_onCurve uScaled b0 huScaled_on), C.affineToJac_toG g0 hg0_on, C.affineScalarMul_toG uScaled b0 huScaled_on]
  let rSchnorr := C.ipaOps.jacToAffine (C.ipaOps.jacAdd (C.ipaOps.affineScalarMul g0PlusB0U rand.schnorrD)
    (C.ipaOps.affineScalarMul ckH rand.schnorrS))
  have hrS_j := C.jacAdd_onCurve _ _ (C.affineScalarMul_onCurve g0PlusB0U rand.schnorrD hg0PlusB0U_on)
    (C.affineScalarMul_onCurve ckH rand.schnorrS hckH)
  have hrSchnorr_on : C.ipaOps.affineIsOnCurve rSchnorr = true := C.jacToAffine_onCurve _ hrS_j
  have hrSchnorr_G : C.toG rSchnorr =
      (FieldModel.toNat rand.schnorrD) • C.toG g0 + (FieldModel.toNat (rand.schnorrD * b0)) • C.toG uScaled +
      (FieldModel.toNat rand.schnorrS) • C.toG ckH := by
    dsimp only [rSchnorr]
    rw [C.jacToAffine_toG _ hrS_j, C.jacAdd_toG _ _ (C.affineScalarMul_onCurve g0PlusB0U rand.schnorrD hg0PlusB0U_on)
      (C.affineScalarMul_onCurve ckH rand.schnorrS hckH), C.affineScalarMul_toG _ _ hg0PlusB0U_on,
      C.affineScalarMul_toG _ _ hckH, hg0PlusB0U_G, smul_add, toNat_mul_smul (hord _)]
  let tr7 := C.ipaOps.absorbPoint tr6 "ipa_schnorr" rSchnorr
  let sqC := TranscriptField.squeeze (F := Scalar) tr7 "ipa_schnorr"
  let c := sqC.1; let tr8 := sqC.2
  let proof : IPAProof Affine Scalar :=
    { L := ls, R := rs, rSchnorr := rSchnorr, z1 := c * a0 + rand.schnorrD, z2 := c * rAFinal + rand.schnorrS }
  have huInvs_eq : batchInvert us = us.map (·⁻¹) := batchInvert_eq_map_inv us
  have hb0_final : b0 = computeFinalB rPoint us (batchInvert us) := by
    dsimp only [b0]; rw [hb_loop (by omega), huInvs_eq]
    exact computeFinalB_eq_innerProd_evals hus_sz (by rw [Array.size_map, hus_sz])
  have hprove_ok : IPACore.proveWith C.ipaOps side deriveU? gens ckH tr comm rPoint vEval a rA rand = Except.ok (proof, tr8) := by
    unfold IPACore.proveWith
    simp only [beq_false_of_ne (show rPoint.size ≠ 0 by omega), Bool.false_eq_true, ↓reduceIte,
      show ¬ rPoint.size > 62 by omega, show (a.size != 2 ^ rPoint.size) = false by simp [ha_sz],
      show ¬ 2 ^ rPoint.size > gens.size by omega, hU, show (!C.ipaOps.affineIsOnCurve ckH) = false by simp [hckH]]
    change (if (w == 0) = true then _ else _) = _
    rw [beq_false_of_ne hw_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
    change Except.bind (IPACore.proveRoundsLoop C.ipaOps uScaled ckH rand k 0 tr5 a b g rA
      (Array.emptyWithCapacity k) (Array.emptyWithCapacity k)) _ = _
    rw [hcap, hprove_loop]
    simp only [Except.bind, haF_sz, hbF_sz, hgF_sz, Nat.zero_lt_one, ↓reduceDIte]
    have hpairC : TranscriptField.squeeze tr7 "ipa_schnorr" = (c, tr8) := Prod.mk.eta.symm
    rw [hpairC]; rfl
  have hrep_ok : IPACore.replayVerifyTranscript C.ipaOps.absorbPoint side tr U comm rPoint vEval proof =
      Except.ok (w, us, c, tr8) := by
    unfold IPACore.replayVerifyTranscript
    change (if (w == 0) = true then _ else _) = _
    rw [beq_false_of_ne hw_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
    change Except.bind (IPACore.replayRoundsLoop C.ipaOps.absorbPoint side ls rs 0 tr5 (Array.emptyWithCapacity ls.size)) _ = _
    rw [hls_sz, hcapS, hrep_loop]; rfl
  have hg0_fold_fn : ∀ (z : Scalar) (hu : us.size = rPoint.size),
      (FieldModel.toNat z) • C.toG g0 =
        ∑ i : Fin (2 ^ rPoint.size),
          (FieldModel.toNat ((foldGenScalars z us (batchInvert us))[i.val]'(by
            rw [foldGenScalars_size, batchInvert_size, min_self, hu]; exact i.isLt))) • C.toG (gens[i.val]'(by omega)) := by
    intro z hu; rw [hgen_loop z hus_sz (by omega)]
    exact Finset.sum_congr rfl fun i _ => by simp [g, huInvs_eq]
  refine ⟨proof, tr8, us, c, a0, b0, rAFinal, g0, hprove_ok, hrep_ok, hls_sz, hrs_sz, hus_sz,
    htail_props, hrSchnorr_on, hg0_on, hb0_final, rfl, rfl, huScaled_G, hg0_fold_fn, fun hL hR hu => ?_⟩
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
      rw [show (c * a0 + rand.schnorrD) * b0 = c * (a0 * b0) + rand.schnorrD * b0 by ring,
        toNat_add_smul (hord _)]
      congr 1; exact toNat_mul_smul (hord _) _ _
    have h3 : (FieldModel.toNat proof.z2) • C.toG ckH =
        (FieldModel.toNat c) • ((FieldModel.toNat rAFinal) • C.toG ckH) + (FieldModel.toNat rand.schnorrS) • C.toG ckH := by
      change (FieldModel.toNat (c * rAFinal + rand.schnorrS)) • C.toG ckH = _
      rw [toNat_add_smul (hord _), toNat_mul_smul (hord _)]
    rw [h1, h2, h3, show C.toG proof.rSchnorr = C.toG rSchnorr from rfl, hrSchnorr_G, smul_add, smul_add]
    abel
  refine ⟨hschnorr_eq, ?_⟩
  have hP_final := halg_loop (by omega) (by omega) (by omega) hls_sz hrs_sz hus_sz
  have hinit_sum : (∑ i : Fin (2 ^ k), (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) • C.toG (g[i.val]'(hg_sz.symm ▸ i.isLt))) +
      (FieldModel.toNat (MLE.innerProd a b)) • C.toG uScaled + (FieldModel.toNat rA) • C.toG ckH =
      C.toG comm + (FieldModel.toNat vEval) • C.toG uScaled := by
    have hg_sum : (∑ i : Fin (2 ^ k), (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) • C.toG (g[i.val]'(hg_sz.symm ▸ i.isLt))) =
        ∑ i : Fin (2 ^ k), (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) • C.toG (gens[i.val]'(lt_of_lt_of_le i.isLt hgens_le)) :=
      Finset.sum_congr rfl fun i _ => by simp [g]
    rw [hg_sum, ← hv_eq, hC_open]; abel
  rw [hinit_sum] at hP_final
  have hc_dist : (FieldModel.toNat c) • ((C.toG comm + (FieldModel.toNat vEval) • C.toG uScaled) +
        ∑ t : Fin k, ((FieldModel.toNat (us[t.val]'(hus_sz.symm ▸ t.isLt) * us[t.val]'(hus_sz.symm ▸ t.isLt))) • C.toG (ls[t.val]'(hls_sz.symm ▸ t.isLt)) +
          (FieldModel.toNat ((us[t.val]'(hus_sz.symm ▸ t.isLt))⁻¹ * (us[t.val]'(hus_sz.symm ▸ t.isLt))⁻¹)) • C.toG (rs[t.val]'(hrs_sz.symm ▸ t.isLt)))) =
      (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • C.toG U)) +
      ∑ t : Fin rPoint.size, ((FieldModel.toNat (c * (us[t.val]'(hu.symm ▸ t.isLt) * us[t.val]'(hu.symm ▸ t.isLt)))) • C.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
        (FieldModel.toNat (c * ((batchInvert us)[t.val]'(by rw [batchInvert_size, hu]; exact t.isLt) *
          (batchInvert us)[t.val]'(by rw [batchInvert_size, hu]; exact t.isLt)))) • C.toG (proof.R[t.val]'(hR.symm ▸ t.isLt))) := by
    rw [smul_add, huScaled_G, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun t _ => ?_
    simp only [huInvs_eq, Array.getElem_map]
    rw [smul_add, ← toNat_mul_smul (hord _), ← toNat_mul_smul (hord _)]
  dsimp only [w, sqW, tr4] at hc_dist huScaled_G ⊢
  erw [← hc_dist, ← hP_final, hschnorr_eq, hg0_fold_fn proof.z1 hu, huScaled_G]; rfl

private theorem verifyWith_lhs_rhs_G (hord : ∀ P : G, FieldModel.modulus Scalar • P = 0)
    (ckH U comm : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (w c : Scalar) (us : Array Scalar) (gAcc : Jacobian)
    (hU_on : C.ipaOps.affineIsOnCurve U = true) (hck_on : C.ipaOps.affineIsOnCurve ckH = true)
    (hC_on : C.ipaOps.affineIsOnCurve comm = true) (hrS_on : C.ipaOps.affineIsOnCurve proof.rSchnorr = true)
    (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size)
    (hL_on : ∀ i (_hi : i < rPoint.size) (hLi : i < proof.L.size), C.ipaOps.affineIsOnCurve proof.L[i] = true)
    (hR_on : ∀ i (_hi : i < rPoint.size) (hRi : i < proof.R.size), C.ipaOps.affineIsOnCurve proof.R[i] = true)
    (hgAcc_on : C.isOnJac gAcc) :
    let uInvs := batchInvert us; let b0 := computeFinalB rPoint us uInvs
    let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul U w)
    let lhsBase := C.ipaOps.jacAdd (C.ipaOps.affineScalarMul comm c) (C.ipaOps.affineScalarMul uScaled (c * vEval))
    let lhs := C.ipaOps.jacAdd (IPACore.verifyLhsLoop C.ipaOps proof.L proof.R us uInvs c 0 lhsBase) (C.ipaOps.affineToJac proof.rSchnorr)
    let rhs := C.ipaOps.jacAdd (C.ipaOps.jacAdd gAcc (C.ipaOps.affineScalarMul uScaled (proof.z1 * b0))) (C.ipaOps.affineScalarMul ckH proof.z2)
    C.isOnJac lhs ∧ C.isOnJac rhs ∧
    C.toGJ lhs =
      (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • C.toG U)) +
      ∑ t : Fin rPoint.size,
        ((FieldModel.toNat (c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt)))) • C.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
         (FieldModel.toNat (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
              uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt)))) • C.toG (proof.R[t.val]'(hR.symm ▸ t.isLt))) +
      C.toG proof.rSchnorr ∧
    C.toGJ rhs = C.toGJ gAcc + (FieldModel.toNat (proof.z1 * b0)) • ((FieldModel.toNat w) • C.toG U) +
      (FieldModel.toNat proof.z2) • C.toG ckH := by
  intro uInvs b0 uScaled lhsBase lhs rhs
  have huInvs_sz : uInvs.size = rPoint.size := by dsimp only [uInvs]; rw [batchInvert_size, hus]
  have huScaled_on : C.ipaOps.affineIsOnCurve uScaled = true := C.jacToAffine_onCurve _ (C.affineScalarMul_onCurve U w hU_on)
  have huScaled_G : C.toG uScaled = (FieldModel.toNat w) • C.toG U := by
    dsimp only [uScaled]; rw [C.jacToAffine_toG _ (C.affineScalarMul_onCurve U w hU_on), C.affineScalarMul_toG U w hU_on]
  have hlhsBase_on : C.isOnJac lhsBase :=
    C.jacAdd_onCurve _ _ (C.affineScalarMul_onCurve comm c hC_on) (C.affineScalarMul_onCurve uScaled (c * vEval) huScaled_on)
  have hlhsBase_G : C.toGJ lhsBase =
      (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • C.toG U)) := by
    dsimp only [lhsBase]
    rw [C.jacAdd_toG _ _ (C.affineScalarMul_onCurve comm c hC_on) (C.affineScalarMul_onCurve uScaled (c * vEval) huScaled_on),
      C.affineScalarMul_toG comm c hC_on, C.affineScalarMul_toG uScaled (c * vEval) huScaled_on,
      huScaled_G, toNat_mul_smul (hord _), smul_add]
  obtain ⟨hloop_on, hloop_G⟩ := verifyLhsLoop_spec (C := C) proof.L proof.R us uInvs c
    hL hR hus huInvs_sz (fun i hi => hL_on i hi (hL.symm ▸ hi)) (fun i hi => hR_on i hi (hR.symm ▸ hi))
    rPoint.size 0 (Nat.sub_zero _).symm (Nat.zero_le _) lhsBase hlhsBase_on
  refine ⟨C.jacAdd_onCurve _ _ hloop_on (C.affineToJac_onCurve _ hrS_on),
    C.jacAdd_onCurve _ _ (C.jacAdd_onCurve _ _ hgAcc_on (C.affineScalarMul_onCurve uScaled (proof.z1 * b0) huScaled_on))
      (C.affineScalarMul_onCurve ckH proof.z2 hck_on), ?_, ?_⟩
  · dsimp only [lhs]
    rw [C.jacAdd_toG _ _ hloop_on (C.affineToJac_onCurve _ hrS_on), C.affineToJac_toG _ hrS_on, hloop_G, hlhsBase_G]
    simp only [Nat.zero_add]
  · dsimp only [rhs]
    rw [C.jacAdd_toG _ _ (C.jacAdd_onCurve _ _ hgAcc_on (C.affineScalarMul_onCurve uScaled (proof.z1 * b0) huScaled_on))
        (C.affineScalarMul_onCurve ckH proof.z2 hck_on),
      C.jacAdd_toG _ _ hgAcc_on (C.affineScalarMul_onCurve uScaled (proof.z1 * b0) huScaled_on),
      C.affineScalarMul_toG uScaled (proof.z1 * b0) huScaled_on, C.affineScalarMul_toG ckH proof.z2 hck_on, huScaled_G]

/-- Transparent `abbrev` for the core IPA verification algebraic group equation. -/
abbrev IPAVerifyGroupEq (comm U ckH : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (w c : Scalar) (us : Array Scalar) (rhsGen : G)
    (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size) : Prop :=
  let uInvs := batchInvert us
  let b0 := computeFinalB rPoint us uInvs
  (FieldModel.toNat c) • (C.toG comm + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • C.toG U)) +
    (∑ t : Fin rPoint.size,
      ((FieldModel.toNat (c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt)))) • C.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
       (FieldModel.toNat (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
            uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt)))) • C.toG (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
    C.toG proof.rSchnorr =
    rhsGen + (FieldModel.toNat (proof.z1 * b0)) • ((FieldModel.toNat w) • C.toG U) + (FieldModel.toNat proof.z2) • C.toG ckH

/-- Named `Prop` specification for `IPACore.verifyWith` acceptance (`D87`). -/
structure IPAVerifySpec (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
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
      C.ipaOps.affineIsOnCurve U = true ∧ C.ipaOps.affineIsOnCurve ckH = true ∧
      C.ipaOps.affineIsOnCurve comm = true ∧ C.ipaOps.affineIsOnCurve proof.rSchnorr = true ∧
      (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), C.ipaOps.affineIsOnCurve proof.L[i] = true) ∧
      (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), C.ipaOps.affineIsOnCurve proof.R[i] = true) ∧
      ∃ (w : Scalar) (us : Array Scalar) (c : Scalar) (gAcc : Jacobian),
        IPACore.replayVerifyTranscript C.ipaOps.absorbPoint side tr U comm rPoint vEval proof = Except.ok (w, us, c, trOut) ∧
        us.size = rPoint.size ∧
        commitChecked (foldGenScalars proof.z1 us (batchInvert us)) = Except.ok gAcc ∧
        ∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
          IPAVerifyGroupEq (C := C) comm U ckH rPoint vEval proof w c us (C.toGJ gAcc) hL hR hus

/-- Exact iff characterization of `IPACore.verifyWith` via `Std.WP` `vcgen` and `IPAVerifySpec`. -/
theorem verifyWith_spec_iff (hord : ∀ P : G, FieldModel.modulus Scalar • P = 0)
    (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ByteTranscript) (comm : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (trOut : ByteTranscript)
    (hcommit_ok : ∀ s' : Array Scalar, s'.size = 2 ^ rPoint.size → 2 ^ rPoint.size ≤ gensCount →
      ∃ gAcc, commitChecked s' = Except.ok gAcc ∧ C.isOnJac gAcc) :
    IPACore.verifyWith C.ipaOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof = Except.ok trOut ↔
      IPAVerifySpec (C := C) side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof trOut := by
  refine except_eq_ok_iff_of_triples
    (prog := IPACore.verifyWith C.ipaOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof)
    (Q := fun v => IPAVerifySpec (C := C) side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof v)
    ?_ ?_ trOut
  · have hrepSpec : ∀ U, proof.L.size = proof.R.size →
        Std.WP.Triple (IPACore.replayVerifyTranscript C.ipaOps.absorbPoint side tr U comm rPoint vEval proof)
          True (fun res => IPACore.replayVerifyTranscript C.ipaOps.absorbPoint side tr U comm rPoint vEval proof = .ok res ∧
            res.2.1.size = proof.L.size) ⊤ := fun U hLR => by
      obtain ⟨_, _, _, _, hrep, _, hus, _⟩ := replayVerifyTranscript_spec (C := C) side tr U comm rPoint vEval proof hLR
      rw [hrep]; exact ⟨fun _ => ⟨rfl, hus⟩⟩
    have hcommSpec : ∀ s' : Array Scalar, s'.size = 2 ^ rPoint.size → 2 ^ rPoint.size ≤ gensCount →
        Std.WP.Triple (commitChecked s') True (fun gAcc => commitChecked s' = .ok gAcc ∧ C.isOnJac gAcc) ⊤ := fun s' hsz hge => by
      obtain ⟨_, hok, hon⟩ := hcommit_ok s' hsz hge; rw [hok]; exact ⟨fun _ => ⟨rfl, hon⟩⟩
    cases hU_eq : deriveU? with
    | none => unfold IPACore.verifyWith; vcgen <;> trivial
    | some U =>
      unfold IPACore.verifyWith; vcgen [hrepSpec, hcommSpec]
      all_goals try trivial
      all_goals simp +zetaDelta only [Bool.not_eq_true', bne_iff_ne, beq_iff_eq, Bool.not_eq_false, Classical.not_not, not_lt] at *
      all_goals first
        | omega
        | (rcases ‹IPACore.replayVerifyTranscript .. = .ok _ ∧ _› with ⟨_, husL⟩
           rw [foldGenScalars_size, batchInvert_size, min_self, husL, ‹proof.L.size = rPoint.size›])
        | (rcases ‹IPACore.replayVerifyTranscript .. = .ok _ ∧ _› with ⟨hrep, husL⟩
           rcases ‹commitChecked _ = .ok _ ∧ _› with ⟨hgAcc_ok, hgAcc_on⟩
           have hL_on : ∀ i (_hi : i < rPoint.size) (hLi : i < proof.L.size), C.ipaOps.affineIsOnCurve proof.L[i] = true :=
             fun i _ hLi => (Array.all_eq_true.mp ‹proof.L.all C.ipaOps.affineIsOnCurve = true›) i hLi
           have hR_on : ∀ i (_hi : i < rPoint.size) (hRi : i < proof.R.size), C.ipaOps.affineIsOnCurve proof.R[i] = true :=
             fun i _ hRi => (Array.all_eq_true.mp ‹proof.R.all C.ipaOps.affineIsOnCurve = true›) i hRi
           refine ⟨by omega, by omega, by omega, ‹_›, ‹_›, U, rfl, ‹_›, ‹_›, ‹_›, ‹_›,
             hL_on, hR_on, w, us, c, gAcc, hrep, husL.trans ‹_›, hgAcc_ok, fun hL' hR' hus' => ?_⟩
           obtain ⟨hlhs_on, hrhs_on, hlhs_G, hrhs_G⟩ := verifyWith_lhs_rhs_G (C := C) hord ckH U comm
             rPoint vEval proof w c us gAcc ‹_› ‹_› ‹_› ‹_› hL' hR' hus' hL_on hR_on hgAcc_on
           dsimp only [IPAVerifyGroupEq]
           rw [← hlhs_G, ← hrhs_G]
           exact (C.jacEq_iff _ _ hlhs_on hrhs_on).mp ‹C.ipaOps.jacEq _ _ = true›)
  · rintro trOut' ⟨hk_pos, hk_le, hgens_le, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on,
        hL_on, hR_on, w, us, c, gAcc, hrep, hus, hgAcc_ok, halg⟩
    have hL_all : proof.L.all C.ipaOps.affineIsOnCurve = true := Array.all_eq_true.mpr fun i hi => hL_on i (by omega) hi
    have hR_all : proof.R.all C.ipaOps.affineIsOnCurve = true := Array.all_eq_true.mpr fun i hi => hR_on i (by omega) hi
    obtain ⟨gAcc', hgAcc'_ok, hgAcc'_on⟩ :=
      hcommit_ok (foldGenScalars proof.z1 us (batchInvert us))
        (by rw [foldGenScalars_size, batchInvert_size, min_self, hus]) hgens_le
    have hgEq : gAcc = gAcc' := by simpa using hgAcc_ok.symm.trans hgAcc'_ok
    subst hgEq
    obtain ⟨hlhs_on, hrhs_on, hlhs_G, hrhs_G⟩ := verifyWith_lhs_rhs_G (C := C) hord ckH U comm
      rPoint vEval proof w c us gAcc hU_on hck_on hC_on hrS_on hL hR hus hL_on hR_on hgAcc'_on
    have hjac_eq : C.ipaOps.jacEq _ _ = true :=
      (C.jacEq_iff _ _ hlhs_on hrhs_on).mpr (by rw [hlhs_G, hrhs_G]; exact halg hL hR hus)
    have hrepTrip : Std.WP.Triple (IPACore.replayVerifyTranscript C.ipaOps.absorbPoint side tr U comm rPoint vEval proof)
        True (fun res => res = (w, us, c, trOut')) ⊥ := by rw [hrep]; exact ⟨fun _ => rfl⟩
    have hcommTrip : ∀ s', s' = foldGenScalars proof.z1 us (batchInvert us) →
        Std.WP.Triple (commitChecked s') True (fun g => g = gAcc) ⊥ := by rintro _ rfl; rw [hgAcc_ok]; exact ⟨fun _ => rfl⟩
    unfold IPACore.verifyWith; rw [hU]; vcgen [hrepTrip, hcommTrip]
    all_goals simp_all +zetaDelta
    all_goals omega

abbrev IPAVerifyBody (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (comm : Affine) (rPoint : Array Scalar) (proof : IPAProof Affine Scalar)
    (tail : Affine → Scalar → Array Scalar → Scalar → Prop) : Prop :=
  1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ gensCount ∧
  proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
  (∃ U, deriveU? = some U ∧
    C.ipaOps.affineIsOnCurve U = true ∧ C.ipaOps.affineIsOnCurve ckH = true ∧
    C.ipaOps.affineIsOnCurve comm = true ∧ C.ipaOps.affineIsOnCurve proof.rSchnorr = true ∧
    (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), C.ipaOps.affineIsOnCurve proof.L[i] = true) ∧
    (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), C.ipaOps.affineIsOnCurve proof.R[i] = true) ∧
    ∃ (w : Scalar) (us : Array Scalar) (c : Scalar), tail U w us c)

abbrev IPAVerifyRawProp (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ByteTranscript) (comm : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (trOut : ByteTranscript) : Prop :=
  IPAVerifyBody (C := C) deriveU? gensCount ckH comm rPoint proof fun U w us c =>
    ∃ gAcc : Jacobian,
      IPACore.replayVerifyTranscript C.ipaOps.absorbPoint side tr U comm rPoint vEval proof = Except.ok (w, us, c, trOut) ∧
      us.size = rPoint.size ∧ commitChecked (foldGenScalars proof.z1 us (batchInvert us)) = Except.ok gAcc ∧
      ∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
        IPAVerifyGroupEq (C := C) comm U ckH rPoint vEval proof w c us (C.toGJ gAcc) hL hR hus

theorem verifyWith_eq_ok_iff (hord : ∀ P : G, FieldModel.modulus Scalar • P = 0)
    (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ByteTranscript) (comm : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (trOut : ByteTranscript)
    (hcommit_ok : ∀ s' : Array Scalar, s'.size = 2 ^ rPoint.size → 2 ^ rPoint.size ≤ gensCount →
      ∃ gAcc, commitChecked s' = Except.ok gAcc ∧ C.isOnJac gAcc) :
    IPACore.verifyWith C.ipaOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof = Except.ok trOut ↔
      IPAVerifyRawProp (C := C) side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof trOut := by
  rw [verifyWith_spec_iff (C := C) hord side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof trOut hcommit_ok]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

theorem verifyWith_toMathlib_of_ok (hord : ∀ P : G, FieldModel.modulus Scalar • P = 0)
    (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ByteTranscript) (comm : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (trOut : ByteTranscript)
    (hcommit_ok : ∀ s' : Array Scalar, s'.size = 2 ^ rPoint.size → 2 ^ rPoint.size ≤ gensCount →
      ∃ gAcc, commitChecked s' = Except.ok gAcc ∧ C.isOnJac gAcc)
    (hv : IPACore.verifyWith C.ipaOps side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof = Except.ok trOut) :
    IPAVerifyRawProp (C := C) side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof trOut :=
  (verifyWith_eq_ok_iff (C := C) hord side deriveU? gensCount ckH commitChecked tr comm rPoint vEval proof trOut hcommit_ok).mp hv

/-! ### Generic `LawfulCommitmentKey` IPA Completeness & Verifier Corollaries -/

abbrev IPAVerifyCommitSpec (ck : CK) (tr : ByteTranscript) (comm : Affine) (rPoint : Array Scalar)
    (vEval : Scalar) (proof : IPAProof Affine Scalar) (trOut : ByteTranscript) : Prop :=
  IPAVerifyBody (C := C) C.deriveU? (C.ckGens ck).size (C.ckH ck) comm rPoint proof fun U w us c =>
    IPACore.replayVerifyTranscript C.ipaOps.absorbPoint C.side tr U comm rPoint vEval proof = Except.ok (w, us, c, trOut) ∧
    us.size = rPoint.size ∧
    ∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
      IPAVerifyGroupEq (C := C) comm U (C.ckH ck) rPoint vEval proof w c us
        (C.toG (C.commitBlindedAffine ck (foldGenScalars proof.z1 us (batchInvert us)) 0)) hL hR hus

abbrev IPAVerifyToGSpec (ck : CK) (tr : ByteTranscript) (comm : Affine) (rPoint : Array Scalar)
    (vEval : Scalar) (proof : IPAProof Affine Scalar) (trOut : ByteTranscript) : Prop :=
  IPAVerifyBody (C := C) C.deriveU? (C.ckGens ck).size (C.ckH ck) comm rPoint proof fun U w us c =>
    IPACore.replayVerifyTranscript C.ipaOps.absorbPoint C.side tr U comm rPoint vEval proof = Except.ok (w, us, c, trOut) ∧
    us.size = rPoint.size ∧
    ∀ (hgens : 2 ^ rPoint.size ≤ (C.ckGens ck).size)
      (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
      let s' := foldGenScalars proof.z1 us (batchInvert us)
      IPAVerifyGroupEq (C := C) comm U (C.ckH ck) rPoint vEval proof w c us
        (∑ i : Fin (2 ^ rPoint.size),
          (FieldModel.toNat (s'[i.val]'(by dsimp only [s']; rw [foldGenScalars_size, batchInvert_size, min_self, hus]; exact i.isLt))) •
            C.toG ((C.ckGens ck)[i.val]'(by omega))) hL hR hus

abbrev IPAProveCompleteSpec (ck : CK) (U : Affine) (tr : ByteTranscript) (comm : Affine)
    (rPoint : Array Scalar) (vEval : Scalar) (a : Array Scalar) (rA : Scalar) (rand : IPARandomness Scalar) : Prop :=
  let tr4 := IPACore.initTranscript C.ipaOps.absorbPoint tr U comm rPoint vEval
  let (w, _) := TranscriptField.squeezeNonZero tr4 "ipa_u_scale"
  let uScaled := C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul U w)
  ∃ (proof : IPAProof Affine Scalar) (trOut : ByteTranscript)
    (us : Array Scalar) (c a0 b0 rAFinal : Scalar) (g0 : Affine),
    IPACore.proveWith C.ipaOps C.side C.deriveU? (C.ckGens ck) (C.ckH ck) tr comm rPoint vEval a rA rand = Except.ok (proof, trOut) ∧
    IPACore.verifyWith C.ipaOps C.side C.deriveU? (C.ckGens ck).size (C.ckH ck) (C.commitChecked ck) tr comm rPoint vEval proof = Except.ok trOut ∧
    IPACore.replayVerifyTranscript C.ipaOps.absorbPoint C.side tr U comm rPoint vEval proof = Except.ok (w, us, c, trOut) ∧
    proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧ us.size = rPoint.size ∧
    C.ipaOps.affineIsOnCurve g0 = true ∧ b0 = computeFinalB rPoint us (batchInvert us) ∧
    proof.z1 = c * a0 + rand.schnorrD ∧ proof.z2 = c * rAFinal + rand.schnorrS ∧
    (FieldModel.toNat c) • ((FieldModel.toNat a0) • C.toG g0 + (FieldModel.toNat (a0 * b0)) • C.toG uScaled +
        (FieldModel.toNat rAFinal) • C.toG (C.ckH ck)) + C.toG proof.rSchnorr =
      (FieldModel.toNat proof.z1) • C.toG g0 + (FieldModel.toNat (proof.z1 * b0)) • C.toG uScaled +
        (FieldModel.toNat proof.z2) • C.toG (C.ckH ck) ∧
    (∀ (z : Scalar) (_hu : us.size = rPoint.size),
      (FieldModel.toNat z) • C.toG g0 = C.toG (C.commitBlindedAffine ck (foldGenScalars z us (batchInvert us)) 0))

private theorem generic_ipa_verify_eq_ok_iff {ck : CK} (hck : LawfulCommitmentKey (C := C) ck)
    (tr : ByteTranscript) (comm : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (trOut : ByteTranscript) :
    IPACore.verifyWith C.ipaOps C.side C.deriveU? (C.ckGens ck).size (C.ckH ck)
      (C.commitChecked ck) tr comm rPoint vEval proof = Except.ok trOut ↔
      IPAVerifyCommitSpec (C := C) ck tr comm rPoint vEval proof trOut := by
  have hcommit_ok : ∀ s' : Array Scalar, s'.size = 2 ^ rPoint.size → 2 ^ rPoint.size ≤ (C.ckGens ck).size →
      ∃ gAcc, C.commitChecked ck s' = Except.ok gAcc ∧ C.isOnJac gAcc := fun s' hs' hgens =>
    ⟨C.commit ck s', C.commitChecked_eq_commit ck s' (by omega), CommitmentModel.commit_isOnCurve hck s' (by omega)⟩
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
      simpa using hgAcc_ok.symm.trans (C.commitChecked_eq_commit ck _ hs'_sz)
    have h0 := halg hL' hR' hus'
    rwa [hg_eq, ← C.jacToAffine_toG _ (CommitmentModel.commit_isOnCurve hck _ hs'_sz),
      ← C.commitBlindedAffine_zero_eq ck _ hck.h_onCurve] at h0
  · rintro ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
      w, us, c, hrep, hus, halg⟩
    have hs'_sz : (foldGenScalars proof.z1 us (batchInvert us)).size ≤ (C.ckGens ck).size := by
      rw [foldGenScalars_size, batchInvert_size, min_self, hus]; exact hgens
    refine ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
      w, us, c, C.commit ck (foldGenScalars proof.z1 us (batchInvert us)),
      hrep, hus, C.commitChecked_eq_commit ck _ hs'_sz, fun hL' hR' hus' => ?_⟩
    have h0 := halg hL' hR' hus'
    rwa [C.commitBlindedAffine_zero_eq ck _ hck.h_onCurve,
      C.jacToAffine_toG _ (CommitmentModel.commit_isOnCurve hck _ hs'_sz)] at h0

private theorem generic_ipa_verify_toG_of_ok {ck : CK} (hck : LawfulCommitmentKey (C := C) ck)
    {tr : ByteTranscript} {comm : Affine} {rPoint : Array Scalar} {vEval : Scalar}
    {proof : IPAProof Affine Scalar} {trOut : ByteTranscript}
    (hv : IPACore.verifyWith C.ipaOps C.side C.deriveU? (C.ckGens ck).size (C.ckH ck)
      (C.commitChecked ck) tr comm rPoint vEval proof = Except.ok trOut) :
    IPAVerifyToGSpec (C := C) ck tr comm rPoint vEval proof trOut := by
  obtain ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
    w, us, c, hrep, hus, halg⟩ := (generic_ipa_verify_eq_ok_iff hck tr comm rPoint vEval proof trOut).mp hv
  refine ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
    w, us, c, hrep, hus, fun _hgens hL' hR' hus' => ?_⟩
  have hc_fin := CommitmentModel.commitBlindedAffine_toG_fin hck
    (foldGenScalars proof.z1 us (batchInvert us)) (by rw [foldGenScalars_size, batchInvert_size, min_self, hus']) 0 hgens
  simp only [FieldModel.toNat_zero, zero_smul, add_zero] at hc_fin
  have h0 := halg hL' hR' hus'; dsimp only [IPAVerifyGroupEq] at h0 ⊢; rwa [hc_fin] at h0

private theorem generic_ipa_prove_complete_toG {ck : CK} (hck : LawfulCommitmentKey (C := C) ck)
    (U : Affine) (hU : C.deriveU? = some U) (hU_on : C.ipaOps.affineIsOnCurve U = true)
    (tr : ByteTranscript) (comm : Affine) (rPoint : Array Scalar)
    (vEval : Scalar) (a : Array Scalar) (rA : Scalar) (rand : IPARandomness Scalar)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ (C.ckGens ck).size)
    (hUS : (2 ^ rPoint.size) * 64 < USize.size) (hC_on : C.ipaOps.affineIsOnCurve comm = true)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint))
    (hC_open : C.toG comm =
      (∑ i : Fin (2 ^ rPoint.size), (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) • C.toG ((C.ckGens ck)[i.val]'(by omega))) +
      (FieldModel.toNat rA) • C.toG (C.ckH ck)) :
    IPAProveCompleteSpec (C := C) ck U tr comm rPoint vEval a rA rand := by
  obtain ⟨proof, trOut, us, c, a0, b0, rAFinal, g0, hprove_ok, hrep_ok, hL_sz, hR_sz, hus_sz,
    htail_on, hrS_on, hg0_on, hb0_eq, hz1_eq, hz2_eq, _, hgen_fold, halg_pair⟩ :=
    proveWith_complete (C := C) hck.order_dvd C.side C.deriveU? U hU hU_on (C.ckGens ck) (C.ckH ck)
      tr comm rPoint vEval a rA rand hk_pos hk_le ha_sz hgens_le hUS
      (fun i hi => hck.gens_onCurve i (by omega)) hck.h_onCurve hC_on hv_eq hC_open
  obtain ⟨hschnorr, hverify_alg⟩ := halg_pair hL_sz hR_sz hus_sz
  have hfin_zero : ∀ (z : Scalar) (hu : us.size = rPoint.size),
      C.toG (C.commitBlindedAffine ck (foldGenScalars z us (batchInvert us)) 0) =
        ∑ i : Fin (2 ^ rPoint.size),
          (FieldModel.toNat ((foldGenScalars z us (batchInvert us))[i.val]'(by
            rw [foldGenScalars_size, batchInvert_size, min_self, hu]; exact i.isLt))) • C.toG ((C.ckGens ck)[i.val]'(by omega)) := by
    intro z hu
    have hfin := CommitmentModel.commitBlindedAffine_toG_fin hck (foldGenScalars z us (batchInvert us))
      (by rw [foldGenScalars_size, batchInvert_size, min_self, hu]) 0 hgens_le
    simpa only [FieldModel.toNat_zero, zero_smul, add_zero] using hfin
  refine ⟨proof, trOut, us, c, a0, b0, rAFinal, g0, hprove_ok, ?_, hrep_ok,
    hL_sz, hR_sz, hus_sz, hg0_on, hb0_eq, hz1_eq, hz2_eq, hschnorr,
    fun z hu => by rw [hfin_zero z hu]; exact hgen_fold z hu⟩
  refine (generic_ipa_verify_eq_ok_iff hck tr comm rPoint vEval proof trOut).mpr
    ⟨hk_pos, hk_le, hgens_le, hL_sz, hR_sz, U, hU, hU_on, hck.h_onCurve, hC_on, hrS_on,
      fun i hi hLi => (htail_on i hi hLi (by omega) (by omega)).1,
      fun i hi hRi => (htail_on i hi (by omega) hRi (by omega)).2.1,
      _, us, c, hrep_ok, hus_sz, fun _ _ hus' => ?_⟩
  dsimp only [IPAVerifyGroupEq]; rw [hfin_zero proof.z1 hus']; rwa [hb0_eq] at hverify_alg

end GenericIPA

/-! ## Section 5: Concrete `Pallas.IPA` and `Vesta.IPA` Specializations -/

section ConcreteIPA

theorem Pallas.IPA.batchInvert_spec (xs : Array VestaFp) :
    (batchInvert xs).size = xs.size ∧ (∀ i (hi : i < xs.size), (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) = (xs[i])⁻¹) ∧
    (∀ i (hi : i < xs.size), xs[i] = 0 → (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) = 0) :=
  Lurk.Nova.batchInvert_spec xs

theorem Pallas.IPA.foldGenScalars_size (z1 : VestaFp) (u uInv : Array VestaFp) :
    (Pallas.IPA.foldGenScalars z1 u uInv).size = 2 ^ min u.size uInv.size := Lurk.Nova.foldGenScalars_size z1 u uInv

theorem Pallas.IPA.computeFinalB_eq (rPoint u uInv : Array VestaFp) :
    Pallas.IPA.computeFinalB rPoint u uInv = ∏ j : Fin (min rPoint.size (min u.size uInv.size)),
      (uInv[j.val]'(by omega) * (1 - rPoint[j.val]'(by omega)) + u[j.val]'(by omega) * rPoint[j.val]'(by omega)) :=
  Lurk.Nova.computeFinalB_eq rPoint u uInv

theorem Pallas.IPA.verify_eq_ok_iff {ck : Lurk.Pallas.GeneratorParams} (hck : Pallas.PedersenHomomorphic ck)
    (tr : ByteTranscript) (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp) (vEval : VestaFp)
    (proof : IPAProof Lurk.Pallas.Affine VestaFp) (trOut : ByteTranscript) :
    Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ↔
      IPAVerifyCommitSpec (C := instLawfulCommitmentCurvePallas) ck tr C rPoint vEval proof trOut :=
  generic_ipa_verify_eq_ok_iff hck tr C rPoint vEval proof trOut

theorem Pallas.IPA.verify_toMathlib_of_ok {ck : Lurk.Pallas.GeneratorParams} (hck : Pallas.PedersenHomomorphic ck)
    {tr : ByteTranscript} {C : Lurk.Pallas.Affine} {rPoint : Array VestaFp} {vEval : VestaFp}
    {proof : IPAProof Lurk.Pallas.Affine VestaFp} {trOut : ByteTranscript}
    (hv : Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut) :
    IPAVerifyToGSpec (C := instLawfulCommitmentCurvePallas) ck tr C rPoint vEval proof trOut :=
  generic_ipa_verify_toG_of_ok hck hv

theorem Pallas.IPA.verify_eq_ok_iff_of_valid {ck : Lurk.Pallas.GeneratorParams} (hv : ck.Valid)
    (hUS : ck.gens.size * 64 < USize.size) (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    (tr : ByteTranscript) (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp) (vEval : VestaFp)
    (proof : IPAProof Lurk.Pallas.Affine VestaFp) (trOut : ByteTranscript) :
    Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ↔
      IPAVerifyCommitSpec (C := instLawfulCommitmentCurvePallas) ck tr C rPoint vEval proof trOut :=
  Pallas.IPA.verify_eq_ok_iff (Pallas.mkPedersenHomomorphic_of_valid ck hv hUS hord) tr C rPoint vEval proof trOut

theorem Pallas.IPA.verify_toMathlib_of_valid {ck : Lurk.Pallas.GeneratorParams} (hv : ck.Valid)
    (hUS : ck.gens.size * 64 < USize.size) (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    {tr : ByteTranscript} {C : Lurk.Pallas.Affine} {rPoint : Array VestaFp} {vEval : VestaFp}
    {proof : IPAProof Lurk.Pallas.Affine VestaFp} {trOut : ByteTranscript}
    (hver : Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut) :
    IPAVerifyToGSpec (C := instLawfulCommitmentCurvePallas) ck tr C rPoint vEval proof trOut :=
  Pallas.IPA.verify_toMathlib_of_ok (Pallas.mkPedersenHomomorphic_of_valid ck hv hUS hord) hver

theorem Pallas.IPA.prove_complete_toMathlib {ck : Lurk.Pallas.GeneratorParams}
    (hck : Pallas.PedersenHomomorphic ck) (hU : Pallas.IPA.deriveU?.isSome = true)
    (tr : ByteTranscript) (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp) (vEval : VestaFp)
    (a : Array VestaFp) (rA : VestaFp) (rand : IPARandomness VestaFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62) (ha_sz : a.size = 2 ^ rPoint.size)
    (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size) (hUS : (2 ^ rPoint.size) * 64 < USize.size)
    (hC_on : C.isOnCurve = true) (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint))
    (hC_open : Pallas.toMathlib C = (∑ i : Fin (2 ^ rPoint.size),
      (a[i.val]'(ha_sz.symm ▸ i.isLt)).toNat • Pallas.toMathlib (ck.gens[i.val]'(by omega))) + rA.toNat • Pallas.toMathlib ck.h) :
    IPAProveCompleteSpec (C := instLawfulCommitmentCurvePallas) ck Pallas.IPA.deriveU tr C rPoint vEval a rA rand :=
  let ⟨hU_eq, hU_on⟩ := Pallas.IPA.deriveU_isOnCurve_of_isSome hU
  generic_ipa_prove_complete_toG hck Pallas.IPA.deriveU hU_eq hU_on tr C rPoint vEval a rA rand hk_pos hk_le ha_sz hgens_le hUS hC_on hv_eq hC_open

theorem Pallas.IPA.prove_complete {ck : Lurk.Pallas.GeneratorParams}
    (hck : Pallas.PedersenHomomorphic ck) (hU : Pallas.IPA.deriveU?.isSome = true)
    (tr : ByteTranscript) (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp) (vEval : VestaFp)
    (a : Array VestaFp) (rA : VestaFp) (rand : IPARandomness VestaFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62) (ha_sz : a.size = 2 ^ rPoint.size)
    (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size) (hUS : (2 ^ rPoint.size) * 64 < USize.size)
    (hC : C = Lurk.Pallas.commitBlindedAffine ck a rA) (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint)) :
    IPAProveCompleteSpec (C := instLawfulCommitmentCurvePallas) ck Pallas.IPA.deriveU tr C rPoint vEval a rA rand :=
  Pallas.IPA.prove_complete_toMathlib hck hU tr C rPoint vEval a rA rand hk_pos hk_le ha_sz hgens_le hUS
    (hC ▸ hck.commitBlindedAffine_isOnCurve a rA (ha_sz ▸ hgens_le)) hv_eq
    (hC ▸ CommitmentModel.commitBlindedAffine_toG_fin hck a ha_sz rA hgens_le)

theorem Pallas.IPA.prove_complete_of_valid {ck : Lurk.Pallas.GeneratorParams} (hv : ck.Valid)
    (hUS : ck.gens.size * 64 < USize.size) (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    (hU : Pallas.IPA.deriveU?.isSome = true) (tr : ByteTranscript) (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp)
    (vEval : VestaFp) (a : Array VestaFp) (rA : VestaFp) (rand : IPARandomness VestaFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62) (ha_sz : a.size = 2 ^ rPoint.size)
    (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size) (hC : C = Lurk.Pallas.commitBlindedAffine ck a rA)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint)) :
    IPAProveCompleteSpec (C := instLawfulCommitmentCurvePallas) ck Pallas.IPA.deriveU tr C rPoint vEval a rA rand :=
  Pallas.IPA.prove_complete (Pallas.mkPedersenHomomorphic_of_valid ck hv hUS hord) hU tr C rPoint vEval a rA rand
    hk_pos hk_le ha_sz hgens_le (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hgens_le) hUS) hC hv_eq

theorem Pallas.IPA.prove_complete_of_generators {ck : Lurk.Pallas.GeneratorParams} (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true) (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size) (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    (hU : Pallas.IPA.deriveU?.isSome = true) (tr : ByteTranscript) (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp)
    (vEval : VestaFp) (a : Array VestaFp) (rA : VestaFp) (rand : IPARandomness VestaFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62) (ha_sz : a.size = 2 ^ rPoint.size)
    (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size) (hC : C = Lurk.Pallas.commitBlindedAffine ck a rA)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint)) :
    IPAProveCompleteSpec (C := instLawfulCommitmentCurvePallas) ck Pallas.IPA.deriveU tr C rPoint vEval a rA rand :=
  Pallas.IPA.prove_complete (Pallas.mkPedersenHomomorphic ck hpacked hgens hh hUS hord) hU tr C rPoint vEval a rA rand
    hk_pos hk_le ha_sz hgens_le (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hgens_le) hUS) hC hv_eq

theorem Vesta.IPA.batchInvert_spec (xs : Array PallasFp) :
    (batchInvert xs).size = xs.size ∧ (∀ i (hi : i < xs.size), (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) = (xs[i])⁻¹) ∧
    (∀ i (hi : i < xs.size), xs[i] = 0 → (batchInvert xs)[i]'(batchInvert_size xs ▸ hi) = 0) :=
  Lurk.Nova.batchInvert_spec xs

theorem Vesta.IPA.foldGenScalars_size (z1 : PallasFp) (u uInv : Array PallasFp) :
    (Vesta.IPA.foldGenScalars z1 u uInv).size = 2 ^ min u.size uInv.size := Lurk.Nova.foldGenScalars_size z1 u uInv

theorem Vesta.IPA.computeFinalB_eq (rPoint u uInv : Array PallasFp) :
    Vesta.IPA.computeFinalB rPoint u uInv = ∏ j : Fin (min rPoint.size (min u.size uInv.size)),
      (uInv[j.val]'(by omega) * (1 - rPoint[j.val]'(by omega)) + u[j.val]'(by omega) * rPoint[j.val]'(by omega)) :=
  Lurk.Nova.computeFinalB_eq rPoint u uInv

theorem Vesta.IPA.verify_eq_ok_iff {ck : Lurk.Vesta.GeneratorParams} (hck : Vesta.PedersenHomomorphic ck)
    (tr : ByteTranscript) (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp) (vEval : PallasFp)
    (proof : IPAProof Lurk.Vesta.Affine PallasFp) (trOut : ByteTranscript) :
    Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ↔
      IPAVerifyCommitSpec (C := instLawfulCommitmentCurveVesta) ck tr C rPoint vEval proof trOut :=
  generic_ipa_verify_eq_ok_iff hck tr C rPoint vEval proof trOut

theorem Vesta.IPA.verify_eq_ok_iff_of_valid {ck : Lurk.Vesta.GeneratorParams} (hv : ck.Valid)
    (hUS : ck.gens.size * 64 < USize.size) (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    (tr : ByteTranscript) (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp) (vEval : PallasFp)
    (proof : IPAProof Lurk.Vesta.Affine PallasFp) (trOut : ByteTranscript) :
    Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ↔
      IPAVerifyCommitSpec (C := instLawfulCommitmentCurveVesta) ck tr C rPoint vEval proof trOut :=
  Vesta.IPA.verify_eq_ok_iff (Vesta.mkPedersenHomomorphic_of_valid ck hv hUS hord) tr C rPoint vEval proof trOut

theorem Vesta.IPA.verify_toMathlib_of_ok {ck : Lurk.Vesta.GeneratorParams} (hck : Vesta.PedersenHomomorphic ck)
    {tr : ByteTranscript} {C : Lurk.Vesta.Affine} {rPoint : Array PallasFp} {vEval : PallasFp}
    {proof : IPAProof Lurk.Vesta.Affine PallasFp} {trOut : ByteTranscript}
    (hv : Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut) :
    IPAVerifyToGSpec (C := instLawfulCommitmentCurveVesta) ck tr C rPoint vEval proof trOut :=
  generic_ipa_verify_toG_of_ok hck hv

theorem Vesta.IPA.verify_toMathlib_of_valid {ck : Lurk.Vesta.GeneratorParams} (hv : ck.Valid)
    (hUS : ck.gens.size * 64 < USize.size) (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    {tr : ByteTranscript} {C : Lurk.Vesta.Affine} {rPoint : Array PallasFp} {vEval : PallasFp}
    {proof : IPAProof Lurk.Vesta.Affine PallasFp} {trOut : ByteTranscript}
    (hver : Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut) :
    IPAVerifyToGSpec (C := instLawfulCommitmentCurveVesta) ck tr C rPoint vEval proof trOut :=
  Vesta.IPA.verify_toMathlib_of_ok (Vesta.mkPedersenHomomorphic_of_valid ck hv hUS hord) hver

theorem Vesta.IPA.prove_complete_toMathlib {ck : Lurk.Vesta.GeneratorParams}
    (hck : Vesta.PedersenHomomorphic ck) (hU : Vesta.IPA.deriveU?.isSome = true)
    (tr : ByteTranscript) (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp) (vEval : PallasFp)
    (a : Array PallasFp) (rA : PallasFp) (rand : IPARandomness PallasFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62) (ha_sz : a.size = 2 ^ rPoint.size)
    (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size) (hUS : (2 ^ rPoint.size) * 64 < USize.size)
    (hC_on : C.isOnCurve = true) (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint))
    (hC_open : Vesta.toMathlib C = (∑ i : Fin (2 ^ rPoint.size),
      (a[i.val]'(ha_sz.symm ▸ i.isLt)).toNat • Vesta.toMathlib (ck.gens[i.val]'(by omega))) + rA.toNat • Vesta.toMathlib ck.h) :
    IPAProveCompleteSpec (C := instLawfulCommitmentCurveVesta) ck Vesta.IPA.deriveU tr C rPoint vEval a rA rand :=
  let ⟨hU_eq, hU_on⟩ := Vesta.IPA.deriveU_isOnCurve_of_isSome hU
  generic_ipa_prove_complete_toG hck Vesta.IPA.deriveU hU_eq hU_on tr C rPoint vEval a rA rand hk_pos hk_le ha_sz hgens_le hUS hC_on hv_eq hC_open

theorem Vesta.IPA.prove_complete {ck : Lurk.Vesta.GeneratorParams}
    (hck : Vesta.PedersenHomomorphic ck) (hU : Vesta.IPA.deriveU?.isSome = true)
    (tr : ByteTranscript) (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp) (vEval : PallasFp)
    (a : Array PallasFp) (rA : PallasFp) (rand : IPARandomness PallasFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62) (ha_sz : a.size = 2 ^ rPoint.size)
    (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size) (hUS : (2 ^ rPoint.size) * 64 < USize.size)
    (hC : C = Lurk.Vesta.commitBlindedAffine ck a rA) (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint)) :
    IPAProveCompleteSpec (C := instLawfulCommitmentCurveVesta) ck Vesta.IPA.deriveU tr C rPoint vEval a rA rand :=
  Vesta.IPA.prove_complete_toMathlib hck hU tr C rPoint vEval a rA rand hk_pos hk_le ha_sz hgens_le hUS
    (hC ▸ hck.commitBlindedAffine_isOnCurve a rA (ha_sz ▸ hgens_le)) hv_eq
    (hC ▸ CommitmentModel.commitBlindedAffine_toG_fin hck a ha_sz rA hgens_le)

theorem Vesta.IPA.prove_complete_of_valid {ck : Lurk.Vesta.GeneratorParams} (hv : ck.Valid)
    (hUS : ck.gens.size * 64 < USize.size) (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    (hU : Vesta.IPA.deriveU?.isSome = true) (tr : ByteTranscript) (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp)
    (vEval : PallasFp) (a : Array PallasFp) (rA : PallasFp) (rand : IPARandomness PallasFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62) (ha_sz : a.size = 2 ^ rPoint.size)
    (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size) (hC : C = Lurk.Vesta.commitBlindedAffine ck a rA)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint)) :
    IPAProveCompleteSpec (C := instLawfulCommitmentCurveVesta) ck Vesta.IPA.deriveU tr C rPoint vEval a rA rand :=
  Vesta.IPA.prove_complete (Vesta.mkPedersenHomomorphic_of_valid ck hv hUS hord) hU tr C rPoint vEval a rA rand
    hk_pos hk_le ha_sz hgens_le (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hgens_le) hUS) hC hv_eq

theorem Vesta.IPA.prove_complete_of_generators {ck : Lurk.Vesta.GeneratorParams} (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true) (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size) (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    (hU : Vesta.IPA.deriveU?.isSome = true) (tr : ByteTranscript) (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp)
    (vEval : PallasFp) (a : Array PallasFp) (rA : PallasFp) (rand : IPARandomness PallasFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62) (ha_sz : a.size = 2 ^ rPoint.size)
    (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size) (hC : C = Lurk.Vesta.commitBlindedAffine ck a rA)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint)) :
    IPAProveCompleteSpec (C := instLawfulCommitmentCurveVesta) ck Vesta.IPA.deriveU tr C rPoint vEval a rA rand :=
  Vesta.IPA.prove_complete (Vesta.mkPedersenHomomorphic ck hpacked hgens hh hUS hord) hU tr C rPoint vEval a rA rand
    hk_pos hk_le ha_sz hgens_le (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hgens_le) hUS) hC hv_eq

end ConcreteIPA

end Lurk.Nova
