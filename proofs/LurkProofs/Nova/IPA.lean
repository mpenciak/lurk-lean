module

public import Lurk.Nova.IPA
public import LurkProofs.Nova.PedersenBridge

/-!
# Formal Verification of Blinded Schnorr ZK-IPA (`Lurk/Nova/IPA.lean`)

Formally verifies `Lurk/Nova/IPA.lean` across both sides of the Pasta cycle (`Pallas.IPA` over
`VestaFp` and `Vesta.IPA` over `PallasFp`) against Mathlib's `PallasCurve` / `VestaCurve`
(`PedersenBridge`), with zero `sorry` and standard Lean axioms only:

1. **Montgomery `batchInvert` (`batchInvert_size`, `batchInvert_getElem`, `batchInvert_spec`)**:
   proves `(batchInvert xs).size = xs.size` and `(batchInvert xs)[i] = (xs[i])⁻¹` (preserving
   `0 ↦ 0`) in 1 field inversion over any `[FieldModel F]`.
2. **MSB-first scalar/evaluation folding (`foldGenScalars_size`, `foldGenScalars_getElem`,
   `computeFinalB_eq`, `computeFinalB_eq_innerProd_evals`)**: proves `foldGenScalars` has length
   `2 ^ min u.size uInv.size`, computes the exact MSB-first folded generator scalar product, and
   `computeFinalB` matches both the product `∏ (uInv[j]*(1 - r[j]) + u[j]*r[j])` and
   `⟨foldGenScalars 1 u uInv, EqPoly.evals r⟩`.
3. **Algebraic round-invariant & Schnorr base check (`IPACore`, `Pallas.IPA`, `Vesta.IPA`)**:
   proves one-round halving preservation (`proveRoundsLoop_round_step`), multi-round induction
   (`proveRoundsLoop_spec`), folded generator equivalence (`foldGenHalves` ↔ `foldGenScalars`),
   and the final Schnorr base identity `c • P_final + R_schnorr = z1 • G_0 + (z1 * b_0) • U' + z2 • H`.
4. **Top-level completeness & verifier specifications**:
   - `Pallas.IPA.verify_eq_ok_iff` and `Vesta.IPA.verify_eq_ok_iff` (unconditional iff specs),
   - `Pallas.IPA.prove_complete` and `Vesta.IPA.prove_complete` (from `PedersenHomomorphic ck`),
   - `*_of_generators` and `*_of_valid` corollaries via `PedersenBridge`.
-/

@[expose] public section

namespace Lurk.Nova

open Lurk

/-! ## Section 1: Generic Array, `Except`, `EqPoly.evalsFrom`, and `MLE.innerProd` Helpers -/

section Helpers

private theorem except_bind_ok_ipa {ε α β : Type} (x : Except ε α) (f : α → Except ε β) {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem except_error_bind_ipa {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

private theorem getD_of_lt_ipa {α : Type} (a : Array α) (d : α) {i : Nat} (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, h]

private theorem getD_of_ge_ipa {α : Type} (a : Array α) (d : α) {i : Nat} (h : a.size ≤ i) :
    a.getD i d = d := by
  simp [Array.getD, Nat.not_lt.mpr h]

private theorem smul_mod_eq_ipa {F G : Type} [FieldModel F] [AddCommGroup G]
    (hord : ∀ P : G, FieldModel.modulus F • P = 0) (P : G) (n : Nat) :
    (n % FieldModel.modulus F) • P = n • P := by
  have hdiv : FieldModel.modulus F * (n / FieldModel.modulus F) + n % FieldModel.modulus F = n :=
    Nat.div_add_mod n (FieldModel.modulus F)
  conv_rhs => rw [← hdiv]
  rw [add_nsmul, mul_nsmul, hord P, smul_zero, zero_add]

private theorem toNat_add_smul_ipa {F G : Type} [FieldModel F] [AddCommGroup G]
    (hord : ∀ P : G, FieldModel.modulus F • P = 0) (P : G) (a b : F) :
    (FieldModel.toNat (a + b)) • P = (FieldModel.toNat a) • P + (FieldModel.toNat b) • P := by
  rw [FieldModel.toNat_add, smul_mod_eq_ipa hord, add_nsmul]

private theorem toNat_mul_smul_ipa {F G : Type} [FieldModel F] [AddCommGroup G]
    (hord : ∀ P : G, FieldModel.modulus F • P = 0) (P : G) (a b : F) :
    (FieldModel.toNat (a * b)) • P = (FieldModel.toNat a) • ((FieldModel.toNat b) • P) := by
  rw [FieldModel.toNat_mul, smul_mod_eq_ipa hord, mul_comm, mul_nsmul]

private theorem foldl_append_task_toList_ipa {α : Type} (l : List (Task (Array α)))
    (init : Array α) :
    (l.foldl (fun out (task : Task (Array α)) => out ++ task.get) init).toList =
      init.toList ++ l.flatMap (fun task => task.get.toList) := by
  induction l generalizing init with
  | nil => simp
  | cons t ts ih =>
      simp only [List.foldl_cons, List.flatMap_cons]
      rw [ih (init ++ t.get), Array.toList_append, List.append_assoc]

private theorem range_push_toList_ipa {α : Type} (lo hi : Nat) (f : Nat → α) :
    (Id.run do
      let mut chunk := Array.emptyWithCapacity (hi - lo)
      for i in [lo:hi] do
        chunk := chunk.push (f i)
      return chunk).toList = (List.range' lo (hi - lo)).map f := by
  have hfold : ∀ (l : List Nat) (init : Array α),
      (l.foldl (fun acc x => acc.push (f x)) init).toList = init.toList ++ l.map f := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons]
        rw [ih (init.push (f x)), Array.toList_push, List.append_assoc, List.singleton_append]
  have hforIn : ∀ (l : List Nat) (init : Array α),
      forIn (m := Id) l init (fun a b => ForInStep.yield (b.push (f a))) =
        l.foldl (fun b a => b.push (f a)) init := by
    intro l init
    simpa [pure] using (List.forIn_pure_yield_eq_foldl (m := Id) (l := l)
      (fun a b => b.push (f a)) init)
  dsimp only [bind, pure, Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
  rw [hforIn, hfold]
  simp

private theorem range'_append_min_ipa (m a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    List.range' (min m a) (min m b - min m a) ++ List.range' (min m b) (min m c - min m b) =
      List.range' (min m a) (min m c - min m a) := by
  have h1 : min m a ≤ min m b := by omega
  have h2 : min m b ≤ min m c := by omega
  have h3 : min m a + 1 * (min m b - min m a) = min m b := by omega
  have h4 : (min m b - min m a) + (min m c - min m b) = min m c - min m a := by omega
  have h := List.range'_append (s := min m a) (m := min m b - min m a)
    (n := min m c - min m b) (step := 1)
  rw [h3, h4] at h
  exact h

private theorem ceil_div_mul_ge_ipa (m k : Nat) (hk : 1 ≤ k) :
    m ≤ k * ((m + k - 1) / k) := by
  have hdiv : m + k - 1 = k * ((m + k - 1) / k) + (m + k - 1) % k :=
    (Nat.div_add_mod (m + k - 1) k).symm
  have hmod : (m + k - 1) % k < k := Nat.mod_lt _ (by omega)
  omega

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
  · simp [Array.size_extract, hsz]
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
  · simp [Array.size_extract, hsz]; omega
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
    apply Array.ext <;> simp [Array.size_extract, hu]
  have huInv_ex : uInv.extract 0 rPoint.size = uInv := by
    apply Array.ext <;> simp [Array.size_extract, huInv]
  have h := computeFinalBLoop_eq_innerProd_evalsFrom rfl hu huInv 0 (Nat.zero_le _)
  rw [hu_ex, huInv_ex] at h
  exact h

end ScalarFolding

/-! ## Section 4: Non-Zero Transcript Squeeze & `hashToCurveWithParams` On-Curve Lemmas -/

section TranscriptAndCurveU

private theorem vestaOfCanonicalLimbs4_ne_zero {l : Limbs4}
    (hlt : l.toNat < Pasta.q) (hnz : l ≠ Limbs4.zero) :
    vestaOfCanonicalLimbs4 l ≠ 0 := by
  intro h
  have hz : (vestaOfCanonicalLimbs4 l).toZMod = 0 := by rw [h]; exact VestaFp.toZMod_zero
  have hzm : (vestaOfCanonicalLimbs4 l).toZMod = (l.toNat : ZMod Pasta.q) := by
    rw [VestaFp.toZMod_eq]
    change (Limbs4.montMul Pasta.qLimbs Pasta.qNegInv l Pasta.qR2Mod).toNat *
      (2 ^ 256 : ZMod Pasta.q)⁻¹ = _
    have hneg : Pasta.qNegInv.toNat * Pasta.qLimbs.l0.toNat % 2 ^ 64 = 2 ^ 64 - 1 := by decide
    have hmul := Limbs4.montMul_toZMod Pasta.qLimbs_lt
      (Pasta.qLimbs_toNat ▸ Pasta.qR2Mod_lt) hneg (a := l)
    rw [Pasta.qLimbs_toNat] at hmul
    have hq2 : 2 < Pasta.q := Pasta.two_lt_q_fact.out
    have hR : (2 ^ 256 : ZMod Pasta.q) ≠ 0 := by
      apply pow_ne_zero
      intro h2
      have hdvd : Pasta.q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Pasta.q).mp (by simpa using h2)
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    have hr2 : (Pasta.qR2Mod.toNat : ZMod Pasta.q) =
        (2 ^ 256 : ZMod Pasta.q) * (2 ^ 256 : ZMod Pasta.q) := by
      rw [Pasta.qR2Mod_toNat, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      ((Limbs4.montMul Pasta.qLimbs Pasta.qNegInv l Pasta.qR2Mod).toNat : ZMod Pasta.q) *
        (2 ^ 256 : ZMod Pasta.q)⁻¹
          = (((Limbs4.montMul Pasta.qLimbs Pasta.qNegInv l Pasta.qR2Mod).toNat : ZMod Pasta.q) *
              (2 ^ 256 : ZMod Pasta.q)) *
              ((2 ^ 256 : ZMod Pasta.q)⁻¹ * (2 ^ 256 : ZMod Pasta.q)⁻¹) := by
            rw [mul_assoc, ← mul_assoc (2 ^ 256 : ZMod Pasta.q), mul_inv_cancel₀ hR, one_mul]
      _ = (l.toNat : ZMod Pasta.q) * (Pasta.qR2Mod.toNat : ZMod Pasta.q) *
            ((2 ^ 256 : ZMod Pasta.q)⁻¹ * (2 ^ 256 : ZMod Pasta.q)⁻¹) := by rw [hmul]
      _ = (l.toNat : ZMod Pasta.q) *
            (((2 ^ 256 : ZMod Pasta.q) * (2 ^ 256 : ZMod Pasta.q)⁻¹) *
              ((2 ^ 256 : ZMod Pasta.q) * (2 ^ 256 : ZMod Pasta.q)⁻¹)) := by rw [hr2]; ring
      _ = (l.toNat : ZMod Pasta.q) := by rw [mul_inv_cancel₀ hR, one_mul, mul_one]
  rw [hzm] at hz
  have hdvd : Pasta.q ∣ l.toNat := (ZMod.natCast_eq_zero_iff l.toNat Pasta.q).mp hz
  have hl0 : l.toNat = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  exact hnz (Limbs4.toNat_injective (by simpa [Limbs4.toNat_zero] using hl0))

private theorem pallasOfCanonicalLimbs4_ne_zero {l : Limbs4}
    (hlt : l.toNat < Pasta.p) (hnz : l ≠ Limbs4.zero) :
    pallasOfCanonicalLimbs4 l ≠ 0 := by
  intro h
  have hz : (pallasOfCanonicalLimbs4 l).toZMod = 0 := by rw [h]; exact PallasFp.toZMod_zero
  have hzm : (pallasOfCanonicalLimbs4 l).toZMod = (l.toNat : ZMod Pasta.p) := by
    rw [PallasFp.toZMod_eq]
    change (Limbs4.montMul Pasta.pLimbs Pasta.pNegInv l Pasta.pR2Mod).toNat *
      (2 ^ 256 : ZMod Pasta.p)⁻¹ = _
    have hneg : Pasta.pNegInv.toNat * Pasta.pLimbs.l0.toNat % 2 ^ 64 = 2 ^ 64 - 1 := by decide
    have hmul := Limbs4.montMul_toZMod Pasta.pLimbs_lt
      (Pasta.pLimbs_toNat ▸ Pasta.pR2Mod_lt) hneg (a := l)
    rw [Pasta.pLimbs_toNat] at hmul
    have hp2 : 2 < Pasta.p := Pasta.two_lt_p_fact.out
    have hR : (2 ^ 256 : ZMod Pasta.p) ≠ 0 := by
      apply pow_ne_zero
      intro h2
      have hdvd : Pasta.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Pasta.p).mp (by simpa using h2)
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    have hr2 : (Pasta.pR2Mod.toNat : ZMod Pasta.p) =
        (2 ^ 256 : ZMod Pasta.p) * (2 ^ 256 : ZMod Pasta.p) := by
      rw [Pasta.pR2Mod_toNat, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      ((Limbs4.montMul Pasta.pLimbs Pasta.pNegInv l Pasta.pR2Mod).toNat : ZMod Pasta.p) *
        (2 ^ 256 : ZMod Pasta.p)⁻¹
          = (((Limbs4.montMul Pasta.pLimbs Pasta.pNegInv l Pasta.pR2Mod).toNat : ZMod Pasta.p) *
              (2 ^ 256 : ZMod Pasta.p)) *
              ((2 ^ 256 : ZMod Pasta.p)⁻¹ * (2 ^ 256 : ZMod Pasta.p)⁻¹) := by
            rw [mul_assoc, ← mul_assoc (2 ^ 256 : ZMod Pasta.p), mul_inv_cancel₀ hR, one_mul]
      _ = (l.toNat : ZMod Pasta.p) * (Pasta.pR2Mod.toNat : ZMod Pasta.p) *
            ((2 ^ 256 : ZMod Pasta.p)⁻¹ * (2 ^ 256 : ZMod Pasta.p)⁻¹) := by rw [hmul]
      _ = (l.toNat : ZMod Pasta.p) *
            (((2 ^ 256 : ZMod Pasta.p) * (2 ^ 256 : ZMod Pasta.p)⁻¹) *
              ((2 ^ 256 : ZMod Pasta.p) * (2 ^ 256 : ZMod Pasta.p)⁻¹)) := by rw [hr2]; ring
      _ = (l.toNat : ZMod Pasta.p) := by rw [mul_inv_cancel₀ hR, one_mul, mul_one]
  rw [hzm] at hz
  have hdvd : Pasta.p ∣ l.toNat := (ZMod.natCast_eq_zero_iff l.toNat Pasta.p).mp hz
  have hl0 : l.toNat = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  exact hnz (Limbs4.toNat_injective (by simpa [Limbs4.toNat_zero] using hl0))

private theorem sampleFromBase_nonZero_ne_zero {F : Type} [Zero F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (hfb : fallback ≠ 0)
    (hof : ∀ l, Limbs4.lt l modLimbs = true → limbs4IsZero l = false → ofCanonical l ≠ 0)
    (baseSt : Sha256.State) (ctr : UInt64) (rem : Nat) :
    (sampleFromBase modLimbs ofCanonical fallback true baseSt ctr rem).1 ≠ 0 := by
  induction rem generalizing ctr with
  | zero => exact hfb
  | succ rem ih =>
      unfold sampleFromBase
      dsimp only
      split_ifs with h
      · simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h
        exact hof _ h.1 h.2
      · exact ih (ctr + 1)

theorem squeezeNonZeroVesta_ne_zero (tr : ByteTranscript) (label : String) :
    (ByteTranscript.squeezeNonZeroVesta tr label).1 ≠ 0 := by
  unfold ByteTranscript.squeezeNonZeroVesta ByteTranscript.squeezeWith
  dsimp only
  refine sampleFromBase_nonZero_ne_zero Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one
    (by decide) (fun l hlt hnz => ?_) _ 0 transcriptSqueezeMaxAttempts
  have hltq : l.toNat < Pasta.q := Pasta.qLimbs_toNat ▸ (Limbs4.lt_iff l Pasta.qLimbs).mp hlt
  have hlne : l ≠ Limbs4.zero := fun h => by
    have : limbs4IsZero l = true := (limbs4IsZero_eq_true_iff l).mpr h
    rw [this] at hnz; cases hnz
  exact vestaOfCanonicalLimbs4_ne_zero hltq hlne

theorem squeezeNonZeroPallas_ne_zero (tr : ByteTranscript) (label : String) :
    (ByteTranscript.squeezeNonZeroPallas tr label).1 ≠ 0 := by
  unfold ByteTranscript.squeezeNonZeroPallas ByteTranscript.squeezeWith
  dsimp only
  refine sampleFromBase_nonZero_ne_zero Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one
    (by decide) (fun l hlt hnz => ?_) _ 0 transcriptSqueezeMaxAttempts
  have hltp : l.toNat < Pasta.p := Pasta.pLimbs_toNat ▸ (Limbs4.lt_iff l Pasta.pLimbs).mp hlt
  have hlne : l ≠ Limbs4.zero := fun h => by
    have : limbs4IsZero l = true := (limbs4IsZero_eq_true_iff l).mpr h
    rw [this] at hnz; cases hnz
  exact pallasOfCanonicalLimbs4_ne_zero hltp hlne

private theorem forIn_option_early_prop {α : Type} (l : List Nat) (P : α → Prop)
    (step : Nat → Option (Option α) × Unit → Id (ForInStep (Option (Option α) × Unit)))
    (hstep : ∀ i ∈ l, ∀ s r, step i s = .done (some (some r), ()) → P r)
    (hnoNone : ∀ i ∈ l, ∀ s, step i s ≠ .done (some none, ()))
    (hnoYield : ∀ i ∈ l, ∀ s x, step i s ≠ .yield (some x, ())) :
    ∀ p,
      (forIn (m := Id) l ((none : Option (Option α)), ()) step).1 = some (some p) →
      P p := by
  induction l with
  | nil =>
      intro p hp
      simp at hp
  | cons i is ih =>
      intro p hp
      rw [List.forIn_cons] at hp
      cases hs : step i ((none : Option (Option α)), ()) with
      | done st =>
          rcases st with ⟨o, _⟩
          rcases o with _ | (_ | q)
          · simp [hs, bind] at hp
          · exact absurd hs (hnoNone i (List.mem_cons_self ..) _)
          · simp only [hs, bind] at hp
            cases hp
            exact hstep i (List.mem_cons_self ..) _ _ hs
      | yield st =>
          rcases st with ⟨o, _⟩
          rcases o with _ | x
          · simp only [hs, bind] at hp
            exact ih (fun j hj => hstep j (List.mem_cons_of_mem _ hj))
              (fun j hj => hnoNone j (List.mem_cons_of_mem _ hj))
              (fun j hj => hnoYield j (List.mem_cons_of_mem _ hj)) p hp
          · exact absurd hs (hnoYield i (List.mem_cons_self ..) _ x)

private theorem forIn_stdRange_early_prop {α : Type} (r : Std.Legacy.Range) (P : α → Prop)
    (step : Nat → Option (Option α) × Unit → Id (ForInStep (Option (Option α) × Unit)))
    (hstep : ∀ i s q, step i s = .done (some (some q), ()) → P q)
    (hnoNone : ∀ i s, step i s ≠ .done (some none, ()))
    (hnoYield : ∀ i s x, step i s ≠ .yield (some x, ()))
    (p : α) (h : (forIn (m := Id) r ((none : Option (Option α)), ()) step).1 = some (some p)) :
    P p := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  exact forIn_option_early_prop _ P step
    (fun i _ s q hq => hstep i s q hq)
    (fun i _ s => hnoNone i s)
    (fun i _ s x => hnoYield i s x) p h

private theorem forIn_let2_early_prop {α A B : Type} (a : A) (b : B)
    (r : Std.Legacy.Range) (P : α → Prop)
    (step : A → B → Nat → Option (Option α) × Unit → Id (ForInStep (Option (Option α) × Unit)))
    (g : Option (Option α) × Unit → Option α)
    (p : α)
    (hg : ∀ st q, g st = some q → st.1 = some (some q))
    (hstep : ∀ i s q, step a b i s = .done (some (some q), ()) → P q)
    (hnoNone : ∀ i s, step a b i s ≠ .done (some none, ()))
    (hnoYield : ∀ i s x, step a b i s ≠ .yield (some x, ()))
    (h : (let x := a; let y := b;
          have __r := forIn (m := Id) r ((none : Option (Option α)), ()) (step x y);
          g __r) = some p) :
    P p := by
  dsimp only at h
  exact forIn_stdRange_early_prop r P (step a b) hstep hnoNone hnoYield p (hg _ p h)

section MetaHelper
open Lean Elab Tactic Meta

local elab "apply_forIn_let2 " hId:ident Pterm:term : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName hId.getId
  let some (_, lhs, rhs) := decl.type.eq? | throwError "expected equality"
  let some (_, pTerm) := rhs.app2? ``Option.some | throwError "expected some p"
  let .letE n1 t1 a body1 _ := lhs | throwError "expected let1"
  let .letE n2 t2 b body2 _ := body1 | throwError "expected let2"
  let .letE n3 t3 forInExpr matchBody _ := body2 | throwError "expected let3"
  let stepBody := forInExpr.appArg!
  let rExpr := forInExpr.appFn!.appFn!.appArg!
  let stepFn := Expr.lam n1 t1 (Expr.lam n2 t2 stepBody .default) .default
  let gFn := Expr.lam n3 t3 matchBody .default
  let PExpr ← elabTerm Pterm none
  let pf ← mkAppM ``forIn_let2_early_prop #[a, b, rExpr, PExpr, stepFn, gFn, pTerm]
  let mvar ← getMainGoal
  let mvars ← mvar.apply pf
  let mh := mvars.getLast!
  mh.withContext do
    if ← isDefEq decl.type (← mh.getType) then
      mh.assign decl.toExpr
    else
      throwError "hash loop hypothesis type mismatch"
  replaceMainGoal mvars.dropLast

theorem pallas_hashToCurveWithParams_isOnCurve (params : PoseidonParams PallasFp 3) (tag idx : Nat)
    {p : Lurk.Pallas.Affine} (h : Lurk.Pallas.hashToCurveWithParams params tag idx = some p) :
    p.isOnCurve = true := by
  unfold Lurk.Pallas.hashToCurveWithParams at h
  simp (config := { zeta := false }) only [Id.run, bind] at h
  apply_forIn_let2 h (fun q : Lurk.Pallas.Affine => q.isOnCurve = true)
  · intro st q hst
    rcases st with ⟨_ | _ | r, _⟩
    · simp [pure] at hst
    · simp [pure] at hst
    · simp [pure] at hst; exact congrArg (fun x => some (some x)) hst
  · intro i _ q hq
    extract_lets x rhs at hq
    clear_value x rhs
    split at hq
    · extract_lets p' at hq
      clear_value p'
      split_ifs at hq with hon
      · simp only [pure] at hq
        injection hq with hq
        injection hq with hq _
        injection hq with hq
        injection hq with hq
        rw [← hq]
        exact hon
    · simp only [pure] at hq; cases hq
  · intro i _ hcon
    extract_lets x rhs at hcon
    clear_value x rhs
    split at hcon
    · extract_lets p' at hcon
      clear_value p'
      split_ifs at hcon
      simp only [pure] at hcon
      cases hcon
    · simp only [pure] at hcon; cases hcon
  · intro i _ x hcon
    extract_lets x' rhs at hcon
    clear_value x' rhs
    split at hcon
    · extract_lets p' at hcon
      clear_value p'
      split_ifs at hcon
      simp only [pure] at hcon
      cases hcon
    · simp only [pure] at hcon; cases hcon

theorem vesta_hashToCurveWithParams_isOnCurve (params : PoseidonParams VestaFp 3) (tag idx : Nat)
    {p : Lurk.Vesta.Affine} (h : Lurk.Vesta.hashToCurveWithParams params tag idx = some p) :
    p.isOnCurve = true := by
  unfold Lurk.Vesta.hashToCurveWithParams at h
  simp (config := { zeta := false }) only [Id.run, bind] at h
  apply_forIn_let2 h (fun q : Lurk.Vesta.Affine => q.isOnCurve = true)
  · intro st q hst
    rcases st with ⟨_ | _ | r, _⟩
    · simp [pure] at hst
    · simp [pure] at hst
    · simp [pure] at hst; exact congrArg (fun x => some (some x)) hst
  · intro i _ q hq
    extract_lets x rhs at hq
    clear_value x rhs
    split at hq
    · extract_lets p' at hq
      clear_value p'
      split_ifs at hq with hon
      · simp only [pure] at hq
        injection hq with hq
        injection hq with hq _
        injection hq with hq
        injection hq with hq
        rw [← hq]
        exact hon
    · simp only [pure] at hq; cases hq
  · intro i _ hcon
    extract_lets x rhs at hcon
    clear_value x rhs
    split at hcon
    · extract_lets p' at hcon
      clear_value p'
      split_ifs at hcon
      simp only [pure] at hcon
      cases hcon
    · simp only [pure] at hcon; cases hcon
  · intro i _ x hcon
    extract_lets x' rhs at hcon
    clear_value x' rhs
    split at hcon
    · extract_lets p' at hcon
      clear_value p'
      split_ifs at hcon
      simp only [pure] at hcon
      cases hcon
    · simp only [pure] at hcon; cases hcon

end MetaHelper

theorem Pallas.IPA.deriveU_isOnCurve_of_isSome (h : Pallas.IPA.deriveU?.isSome = true) :
    Pallas.IPA.deriveU? = some Pallas.IPA.deriveU ∧ Pallas.IPA.deriveU.isOnCurve = true := by
  obtain ⟨U, hd⟩ := Option.isSome_iff_exists.mp h
  have hu : Pallas.IPA.deriveU = U := by rw [Pallas.IPA.deriveU, hd]; rfl
  have h' : Lurk.Pallas.hashToCurveWithParams Lurk.Pallas.poseidonT3Params
      DomainTag.ipaInnerProdPallasTag 0 = some U := hd
  rw [hu]
  exact ⟨hd, pallas_hashToCurveWithParams_isOnCurve _ _ _ h'⟩

theorem Vesta.IPA.deriveU_isOnCurve_of_isSome (h : Vesta.IPA.deriveU?.isSome = true) :
    Vesta.IPA.deriveU? = some Vesta.IPA.deriveU ∧ Vesta.IPA.deriveU.isOnCurve = true := by
  obtain ⟨U, hd⟩ := Option.isSome_iff_exists.mp h
  have hu : Vesta.IPA.deriveU = U := by rw [Vesta.IPA.deriveU, hd]; rfl
  have h' : Lurk.Vesta.hashToCurveWithParams Lurk.Vesta.poseidonT3Params
      DomainTag.ipaInnerProdVestaTag 0 = some U := hd
  rw [hu]
  exact ⟨hd, vesta_hashToCurveWithParams_isOnCurve _ _ _ h'⟩

end TranscriptAndCurveU

/-! ## Section 5: Generic `IPACore` Verification (`foldGenHalves`, `proveRoundsLoop`, `verifyWith`) -/

section IPACoreModelSection

/-- Curve-and-transcript homomorphism model over `[FieldModel Scalar]` and `[AddCommGroup G]`
sufficient to verify all operations of `IPACore`. -/
structure IPACoreModel (Affine Jacobian Scalar G : Type) [FieldModel Scalar] [AddCommGroup G] where
  ops : IPACurveOps Affine Jacobian Scalar
  tf : TranscriptField Scalar
  primeField_eq : tf.toPrimeField = Fp.fieldModelToPrimeField Scalar
  squeezeNonZero_ne_zero : ∀ tr label, (tf.squeezeNonZero tr label).1 ≠ 0
  maxLen : Nat
  isOnJac : Jacobian → Prop
  toG : Affine → G
  toGJ : Jacobian → G
  order_dvd : ∀ P : G, FieldModel.modulus Scalar • P = 0
  inf_onCurve : ops.affineIsOnCurve ops.affineInf = true
  inf_toG : toG ops.affineInf = 0
  affineToJac_onCurve : ∀ P, ops.affineIsOnCurve P = true → isOnJac (ops.affineToJac P)
  affineToJac_toG : ∀ P, ops.affineIsOnCurve P = true → toGJ (ops.affineToJac P) = toG P
  jacToAffine_onCurve : ∀ J, isOnJac J → ops.affineIsOnCurve (ops.jacToAffine J) = true
  jacToAffine_toG : ∀ J, isOnJac J → toG (ops.jacToAffine J) = toGJ J
  jacAdd_onCurve : ∀ J1 J2, isOnJac J1 → isOnJac J2 → isOnJac (ops.jacAdd J1 J2)
  jacAdd_toG : ∀ J1 J2, isOnJac J1 → isOnJac J2 → toGJ (ops.jacAdd J1 J2) = toGJ J1 + toGJ J2
  jacEq_iff : ∀ J1 J2, isOnJac J1 → isOnJac J2 → (ops.jacEq J1 J2 = true ↔ toGJ J1 = toGJ J2)
  affineScalarMul_onCurve : ∀ P s, ops.affineIsOnCurve P = true → isOnJac (ops.affineScalarMul P s)
  affineScalarMul_toG : ∀ P s, ops.affineIsOnCurve P = true →
    toGJ (ops.affineScalarMul P s) = (FieldModel.toNat s) • toG P
  batchToAffine_size : ∀ js, (ops.batchToAffine js).size = js.size
  batchToAffine_onCurve : ∀ js i (hi : i < js.size), isOnJac js[i] →
    ops.affineIsOnCurve ((ops.batchToAffine js)[i]'(batchToAffine_size js ▸ hi)) = true
  batchToAffine_toG : ∀ js i (hi : i < js.size), isOnJac js[i] →
    toG ((ops.batchToAffine js)[i]'(batchToAffine_size js ▸ hi)) = toGJ js[i]
  msm_onCurve : ∀ (bs : Array Affine) (ss : Array Scalar),
    min bs.size ss.size ≤ maxLen →
    (∀ i (hi : i < bs.size), ops.affineIsOnCurve bs[i] = true) →
    isOnJac (ops.msm bs ss)
  msm_toG : ∀ (bs : Array Affine) (ss : Array Scalar),
    min bs.size ss.size ≤ maxLen →
    (∀ i (hi : i < bs.size), ops.affineIsOnCurve bs[i] = true) →
    toGJ (ops.msm bs ss) =
      ∑ i : Fin (min bs.size ss.size),
        (FieldModel.toNat (ss[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)))) •
          toG (bs[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))

private theorem tf_beq_zero_eq_false {Scalar : Type} [FieldModel Scalar]
    (tf : TranscriptField Scalar) (hpf : tf.toPrimeField = Fp.fieldModelToPrimeField Scalar)
    {x : Scalar} (hx : x ≠ 0) :
    (@BEq.beq Scalar (@instBEqOfDecidableEq Scalar (@PrimeField.decEq Scalar tf.toPrimeField))
      x (@OfNat.ofNat Scalar 0 (@Zero.toOfNat0 Scalar (@PrimeField.toZero Scalar tf.toPrimeField)))) =
      false := by
  rw [hpf]
  exact beq_false_of_ne hx

private theorem task_get_spawn_ipa {α : Type} (f : Unit → α) : (Task.spawn f).get = f () := rfl

private theorem forIn_push_cond_toList_ipa {α : Type} (l : List Nat) (P : Nat → Prop)
    [∀ i, Decidable (P i)] (d : α) (f : ∀ i, P i → α) (hl : ∀ i ∈ l, P i) (init : Array α) :
    (forIn (m := Id) l init fun i acc =>
      (if h : P i then ForInStep.yield (acc.push (f i h))
       else ForInStep.yield acc : Id (ForInStep (Array α)))).toList =
      init.toList ++ l.map (fun i => if h : P i then f i h else d) := by
  induction l generalizing init with
  | nil => simp [pure]
  | cons x xs ih =>
      have hx : P x := hl x (List.mem_cons_self ..)
      have hxs : ∀ i ∈ xs, P i := fun i hi => hl i (List.mem_cons_of_mem _ hi)
      rw [List.forIn_cons]
      simp only [hx, ↓reduceDIte, bind]
      rw [ih hxs (init.push (f x hx)), Array.toList_push, List.append_assoc,
        List.singleton_append, List.map_cons]
      simp only [hx, ↓reduceDIte]

private theorem foldGenHalves_jacPts_toList {Affine Jacobian Scalar : Type}
    (ops : IPACurveOps Affine Jacobian Scalar) (gL gR : Array Affine) (uInv u : Scalar) :
    let m := min gL.size gR.size
    let g := fun i =>
      if h : i < gL.size ∧ i < gR.size then
        ops.jacAdd (ops.affineScalarMul gL[i] uInv) (ops.affineScalarMul gR[i] u)
      else ops.affineToJac ops.affineInf
    let foldRange := fun (lo hi : Nat) => Id.run do
      let mut chunk := Array.emptyWithCapacity (hi - lo)
      for i in [lo:hi] do
        if h : i < gL.size ∧ i < gR.size then
          chunk := chunk.push
            (ops.jacAdd (ops.affineScalarMul gL[i] uInv) (ops.affineScalarMul gR[i] u))
      return chunk
    let jacPts :=
      if m < 64 then foldRange 0 m
      else
        let numChunks := min 16 ((m + 15) / 16)
        let chunkSize := (m + numChunks - 1) / numChunks
        let tasks := Array.ofFn (n := numChunks) fun t : Fin numChunks =>
          let lo := t.val * chunkSize
          let hi := min m (lo + chunkSize)
          Task.spawn fun _ => if lo < hi then foldRange lo hi else #[]
        tasks.foldl (init := Array.emptyWithCapacity m) fun acc task => acc ++ task.get
    jacPts.toList = (List.range' 0 m).map g := by
  intro m g foldRange jacPts
  have hfold : ∀ lo hi, hi ≤ m → (foldRange lo hi).toList = (List.range' lo (hi - lo)).map g := by
    intro lo hi hhi
    unfold foldRange
    dsimp only [bind, pure, Id.run]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hstep1 : (([lo:hi] : Std.Legacy.Range).step) = 1 := rfl
    have hstart : (([lo:hi] : Std.Legacy.Range).start) = lo := rfl
    have hsz : (([lo:hi] : Std.Legacy.Range).size) = hi - lo := by
      simp [Std.Legacy.Range.size]
    rw [hstart, hsz, hstep1]
    have hpred : ∀ i ∈ List.range' lo (hi - lo), i < gL.size ∧ i < gR.size := by
      intro i hi_mem
      rw [List.mem_range'] at hi_mem
      obtain ⟨j, hj, rfl⟩ := hi_mem
      omega
    have hloop := forIn_push_cond_toList_ipa (List.range' lo (hi - lo))
      (fun i => i < gL.size ∧ i < gR.size) (ops.affineToJac ops.affineInf)
      (fun i h => ops.jacAdd (ops.affineScalarMul gL[i] uInv) (ops.affineScalarMul gR[i] u))
      hpred (Array.emptyWithCapacity (hi - lo))
    simpa [g] using hloop
  by_cases hm : m < 64
  · simp only [jacPts, hm, ↓reduceIte]
    exact hfold 0 m (le_refl _)
  · simp only [jacPts, hm, ↓reduceIte]
    set numChunks := min 16 ((m + 15) / 16)
    set chunkSize := (m + numChunks - 1) / numChunks
    have hnum_pos : 1 ≤ numChunks := by omega
    have hm_le : m ≤ numChunks * chunkSize := ceil_div_mul_ge_ipa m numChunks hnum_pos
    let tasks := Array.ofFn (n := numChunks) fun t : Fin numChunks =>
      let lo := t.val * chunkSize
      let hi := min m (lo + chunkSize)
      Task.spawn fun _ => if lo < hi then foldRange lo hi else #[]
    have hfoldl : ∀ (k : Nat), k ≤ numChunks →
        ((tasks.toList.take k).foldl (fun acc task => acc ++ task.get) (Array.emptyWithCapacity m)).toList =
          (List.range' 0 (min m (k * chunkSize))).map g := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          have hk' : k < numChunks := by omega
          have htake : tasks.toList.take (k + 1) = tasks.toList.take k ++ [tasks[k]'(by simp [tasks, hk'])] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp [tasks, hk'])]
            simp
          rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.toList_append,
            ih (Nat.le_of_lt hk')]
          have htask : (tasks[k]'(by simp [tasks, hk'])).get.toList =
              (List.range' (min m (k * chunkSize))
                (min m ((k + 1) * chunkSize) - min m (k * chunkSize))).map g := by
            simp only [tasks, Array.getElem_ofFn, task_get_spawn_ipa]
            by_cases hlt : k * chunkSize < min m (k * chunkSize + chunkSize)
            · simp only [hlt, ↓reduceIte]
              have hmin_eq : min m (k * chunkSize) = k * chunkSize := by omega
              have hadd_eq : (k + 1) * chunkSize = k * chunkSize + chunkSize := by ring
              have hfold_sub := hfold (k * chunkSize) (min m (k * chunkSize + chunkSize)) (Nat.min_le_left _ _)
              rw [hfold_sub, hmin_eq, hadd_eq]
            · simp only [hlt, ↓reduceIte, Array.toList_empty]
              have hge : min m ((k + 1) * chunkSize) ≤ min m (k * chunkSize) := by
                have hadd_eq : (k + 1) * chunkSize = k * chunkSize + chunkSize := by ring
                rw [hadd_eq]; omega
              have hsub0 : min m ((k + 1) * chunkSize) - min m (k * chunkSize) = 0 := by omega
              simp [hsub0]
          rw [htask, ← List.map_append]
          congr 1
          have h0 : min m 0 = 0 := Nat.min_zero m
          have hr := range'_append_min_ipa m 0 (k * chunkSize) ((k + 1) * chunkSize)
            (Nat.zero_le _) (Nat.mul_le_mul_right chunkSize (Nat.le_succ k))
          simpa [h0] using hr
    have htake_all : tasks.toList.take numChunks = tasks.toList :=
      List.take_of_length_le (by simp [tasks])
    have hres := hfoldl numChunks (le_refl _)
    rw [htake_all, Nat.min_eq_left hm_le] at hres
    rw [← Array.foldl_toList]
    exact hres

theorem foldGenHalves_size {Affine Jacobian Scalar G : Type} [FieldModel Scalar] [AddCommGroup G]
    (M : IPACoreModel Affine Jacobian Scalar G)
    (gL gR : Array Affine) (uInv u : Scalar) :
    (IPACore.foldGenHalves M.ops gL gR uInv u).size = min gL.size gR.size := by
  unfold IPACore.foldGenHalves
  rw [M.batchToAffine_size]
  have hlist := foldGenHalves_jacPts_toList M.ops gL gR uInv u
  dsimp only at hlist
  rw [← Array.length_toList, hlist, List.length_map, List.length_range']

theorem foldGenHalves_spec {Affine Jacobian Scalar G : Type} [FieldModel Scalar] [AddCommGroup G]
    (M : IPACoreModel Affine Jacobian Scalar G)
    (gL gR : Array Affine) (uInv u : Scalar)
    (hgL : ∀ i (hi : i < gL.size), M.ops.affineIsOnCurve gL[i] = true)
    (hgR : ∀ i (hi : i < gR.size), M.ops.affineIsOnCurve gR[i] = true) :
    (IPACore.foldGenHalves M.ops gL gR uInv u).size = min gL.size gR.size ∧
    (∀ i (hi : i < min gL.size gR.size),
      M.ops.affineIsOnCurve ((IPACore.foldGenHalves M.ops gL gR uInv u)[i]'(by
        rw [foldGenHalves_size M]; exact hi)) = true) ∧
    (∀ i (hi : i < min gL.size gR.size),
      M.toG ((IPACore.foldGenHalves M.ops gL gR uInv u)[i]'(by
        rw [foldGenHalves_size M]; exact hi)) =
        (FieldModel.toNat uInv) • M.toG (gL[i]'(lt_of_lt_of_le hi (Nat.min_le_left _ _))) +
        (FieldModel.toNat u) • M.toG (gR[i]'(lt_of_lt_of_le hi (Nat.min_le_right _ _)))) := by
  let m := min gL.size gR.size
  let foldRange := fun (lo hi : Nat) => Id.run do
    let mut chunk := Array.emptyWithCapacity (hi - lo)
    for k in [lo:hi] do
      if h : k < gL.size ∧ k < gR.size then
        chunk := chunk.push
          (M.ops.jacAdd (M.ops.affineScalarMul gL[k] uInv) (M.ops.affineScalarMul gR[k] u))
    return chunk
  let jacPts :=
    if m < 64 then foldRange 0 m
    else
      let numChunks := min 16 ((m + 15) / 16)
      let chunkSize := (m + numChunks - 1) / numChunks
      let tasks := Array.ofFn (n := numChunks) fun t : Fin numChunks =>
        let lo := t.val * chunkSize
        let hi := min m (lo + chunkSize)
        Task.spawn fun _ => if lo < hi then foldRange lo hi else #[]
      tasks.foldl (init := Array.emptyWithCapacity m) fun acc task => acc ++ task.get
  have hlist : jacPts.toList = (List.range' 0 m).map (fun k =>
      if h : k < gL.size ∧ k < gR.size then
        M.ops.jacAdd (M.ops.affineScalarMul gL[k] uInv) (M.ops.affineScalarMul gR[k] u)
      else M.ops.affineToJac M.ops.affineInf) :=
    foldGenHalves_jacPts_toList M.ops gL gR uInv u
  have hjsz : jacPts.size = min gL.size gR.size := by
    rw [← Array.length_toList, hlist, List.length_map, List.length_range']
  have hj_elem : ∀ i (hi : i < min gL.size gR.size),
      jacPts[i]'(hjsz ▸ hi) = M.ops.jacAdd
        (M.ops.affineScalarMul (gL[i]'(lt_of_lt_of_le hi (Nat.min_le_left _ _))) uInv)
        (M.ops.affineScalarMul (gR[i]'(lt_of_lt_of_le hi (Nat.min_le_right _ _))) u) := by
    intro i hi
    have hlt1 : i < gL.size := lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have hlt2 : i < gR.size := lt_of_lt_of_le hi (Nat.min_le_right _ _)
    rw [← Array.getElem_toList]
    simp [hlist, hlt1, hlt2]
  have hjon : ∀ i (hi : i < min gL.size gR.size), M.isOnJac (jacPts[i]'(hjsz ▸ hi)) := by
    intro i hi
    rw [hj_elem i hi]
    exact M.jacAdd_onCurve _ _
      (M.affineScalarMul_onCurve _ _ (hgL i (lt_of_lt_of_le hi (Nat.min_le_left _ _))))
      (M.affineScalarMul_onCurve _ _ (hgR i (lt_of_lt_of_le hi (Nat.min_le_right _ _))))
  refine ⟨foldGenHalves_size M gL gR uInv u, ?_, ?_⟩
  · intro i hi
    exact M.batchToAffine_onCurve jacPts i (hjsz ▸ hi) (hjon i hi)
  · intro i hi
    change M.toG ((M.ops.batchToAffine jacPts)[i]'(M.batchToAffine_size jacPts ▸ (hjsz ▸ hi))) = _
    rw [M.batchToAffine_toG jacPts i (hjsz ▸ hi) (hjon i hi), hj_elem i hi,
      M.jacAdd_toG _ _
        (M.affineScalarMul_onCurve _ _ (hgL i (lt_of_lt_of_le hi (Nat.min_le_left _ _))))
        (M.affineScalarMul_onCurve _ _ (hgR i (lt_of_lt_of_le hi (Nat.min_le_right _ _)))),
      M.affineScalarMul_toG _ _ (hgL i (lt_of_lt_of_le hi (Nat.min_le_left _ _))),
      M.affineScalarMul_toG _ _ (hgR i (lt_of_lt_of_le hi (Nat.min_le_right _ _)))]

theorem replayRoundsLoop_spec {Affine Jacobian Scalar G : Type} [FieldModel Scalar] [AddCommGroup G]
    (M : IPACoreModel Affine Jacobian Scalar G) (side : String)
    (ls rs : Array Affine) (hls : ls.size = rs.size) :
    ∀ (j : Nat) (_hj : j ≤ ls.size) (tr : ByteTranscript) (usAcc : Array Scalar)
      (_hacc : ∀ t (ht : t < usAcc.size), usAcc[t] ≠ 0),
      ∃ (usTail : Array Scalar) (trOut : ByteTranscript),
        @IPACore.replayRoundsLoop Affine Scalar M.tf M.ops.absorbPoint side ls rs j tr usAcc =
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
      set tr1 := M.ops.absorbPoint tr "ipa_L" ls[j]
      set tr2 := M.ops.absorbPoint tr1 "ipa_R" rs[j]
      set sq := M.tf.squeezeNonZero tr2 "ipa_round"
      have hnz : sq.1 ≠ 0 := M.squeezeNonZero_ne_zero tr2 "ipa_round"
      have hbeq := tf_beq_zero_eq_false M.tf M.primeField_eq hnz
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
        simp only [hjlt, hrj, ↓reduceDIte]
        change (if (@BEq.beq Scalar (@instBEqOfDecidableEq Scalar (@PrimeField.decEq Scalar M.tf.toPrimeField))
            sq.1 (@OfNat.ofNat Scalar 0 (@Zero.toOfNat0 Scalar (@PrimeField.toZero Scalar M.tf.toPrimeField)))) = true
          then _ else _) = _
        rw [hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte, tr1, tr2, sq] at hrec ⊢
        rw [hrec, Array.push_eq_append, Array.append_assoc]
      · intro t ht
        simp only [Array.size_append, List.size_toArray, List.length_singleton] at ht
        by_cases ht0 : t = 0
        · subst ht0; simp [hnz]
        · rw [Array.getElem_append_right (by simp; omega)]
          exact htnz (t - 1) (by omega)

theorem replayVerifyTranscript_spec {Affine Jacobian Scalar G : Type} [FieldModel Scalar] [AddCommGroup G]
    (M : IPACoreModel Affine Jacobian Scalar G) (side : String)
    (tr : ByteTranscript) (U C : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (hls : proof.L.size = proof.R.size) :
    ∃ (w : Scalar) (us : Array Scalar) (c : Scalar) (trOut : ByteTranscript),
      @IPACore.replayVerifyTranscript Affine Scalar M.tf M.ops.absorbPoint side tr U C rPoint vEval proof =
        Except.ok (w, us, c, trOut) ∧
      w ≠ 0 ∧ us.size = proof.L.size ∧ (∀ j (hj : j < us.size), us[j] ≠ 0) := by
  let tr1 := M.ops.absorbPoint tr "ipa_U" U
  let tr2 := M.ops.absorbPoint tr1 "ipa_C" C
  let tr3 := M.tf.absorbArray tr2 "ipa_r" rPoint
  let tr4 := M.tf.absorb tr3 "ipa_v" vEval
  let sqW := M.tf.squeezeNonZero tr4 "ipa_u_scale"
  have hw_nz : sqW.1 ≠ 0 := M.squeezeNonZero_ne_zero tr4 "ipa_u_scale"
  have hw_beq := tf_beq_zero_eq_false M.tf M.primeField_eq hw_nz
  obtain ⟨us, tr5, hrep, hsz, hnz⟩ :=
    replayRoundsLoop_spec M side proof.L proof.R hls 0 (Nat.zero_le _) sqW.2 #[]
      (fun t ht => by simp at ht)
  simp only [Array.empty_append] at hrep
  let tr6 := M.ops.absorbPoint tr5 "ipa_schnorr" proof.rSchnorr
  let sqC := M.tf.squeeze tr6 "ipa_schnorr"
  refine ⟨sqW.1, us, sqC.1, sqC.2, ?_, hw_nz, by omega, hnz⟩
  unfold IPACore.replayVerifyTranscript
  change (if (@BEq.beq Scalar (@instBEqOfDecidableEq Scalar (@PrimeField.decEq Scalar M.tf.toPrimeField))
      sqW.1 (@OfNat.ofNat Scalar 0 (@Zero.toOfNat0 Scalar (@PrimeField.toZero Scalar M.tf.toPrimeField)))) = true
    then _ else _) = _
  rw [hw_beq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcap : Array.emptyWithCapacity proof.L.size = (#[] : Array Scalar) := by
    apply Array.toList_inj.mp; rfl
  change (Except.bind
      (@IPACore.replayRoundsLoop Affine Scalar M.tf M.ops.absorbPoint side proof.L proof.R 0 sqW.2
        (Array.emptyWithCapacity proof.L.size))
      fun ⟨us, tr5⟩ => pure (sqW.1, us, (M.tf.squeeze (M.ops.absorbPoint tr5 "ipa_schnorr" proof.rSchnorr) "ipa_schnorr").1,
        (M.tf.squeeze (M.ops.absorbPoint tr5 "ipa_schnorr" proof.rSchnorr) "ipa_schnorr").2)) = _
  rw [hcap, hrep]
  rfl

theorem verifyLhsLoop_spec {Affine Jacobian Scalar G : Type} [FieldModel Scalar] [AddCommGroup G]
    (M : IPACoreModel Affine Jacobian Scalar G)
    (ls rs : Array Affine) (us uInvs : Array Scalar) (c : Scalar)
    {k : Nat} (hls : ls.size = k) (hrs : rs.size = k) (hus : us.size = k) (huinvs : uInvs.size = k)
    (hlon : ∀ i (hi : i < k), M.ops.affineIsOnCurve (ls[i]'(hls ▸ hi)) = true)
    (hron : ∀ i (hi : i < k), M.ops.affineIsOnCurve (rs[i]'(hrs ▸ hi)) = true) :
    ∀ (n j : Nat) (_hn : n = k - j) (_hj : j ≤ k) (acc : Jacobian) (_hacc : M.isOnJac acc),
      let res := IPACore.verifyLhsLoop M.ops ls rs us uInvs c j acc
      M.isOnJac res ∧
      M.toGJ res = M.toGJ acc +
        ∑ t : Fin n,
          ((FieldModel.toNat (c * (us[j + t.val]'(by omega) * us[j + t.val]'(by omega)))) •
              M.toG (ls[j + t.val]'(by omega)) +
           (FieldModel.toNat (c * (uInvs[j + t.val]'(by omega) * uInvs[j + t.val]'(by omega)))) •
              M.toG (rs[j + t.val]'(by omega))) := by
  intro n
  induction n with
  | zero =>
      intro j hn hj acc hacc
      have hmin : min ls.size (min rs.size (min us.size uInvs.size)) = k := by omega
      have hnot : ¬ j < min ls.size (min rs.size (min us.size uInvs.size)) := by omega
      dsimp only
      unfold IPACore.verifyLhsLoop
      simp only [hnot, ↓reduceDIte]
      refine ⟨hacc, ?_⟩
      simp
  | succ n ih =>
      intro j hn hj acc hacc
      have hmin : min ls.size (min rs.size (min us.size uInvs.size)) = k := by omega
      have hjlt : j < min ls.size (min rs.size (min us.size uInvs.size)) := by omega
      let uj := us[j]'(by omega)
      let uInvj := uInvs[j]'(by omega)
      let termL := M.ops.affineScalarMul (ls[j]'(by omega)) (c * (uj * uj))
      let termR := M.ops.affineScalarMul (rs[j]'(by omega)) (c * (uInvj * uInvj))
      have hL : M.isOnJac termL := M.affineScalarMul_onCurve _ _ (hlon j (by omega))
      have hR : M.isOnJac termR := M.affineScalarMul_onCurve _ _ (hron j (by omega))
      have hnext_on : M.isOnJac (M.ops.jacAdd (M.ops.jacAdd acc termL) termR) :=
        M.jacAdd_onCurve _ _ (M.jacAdd_onCurve _ _ hacc hL) hR
      obtain ⟨resOn, resToG⟩ :=
        ih (j + 1) (by omega) (by omega) (M.ops.jacAdd (M.ops.jacAdd acc termL) termR) hnext_on
      dsimp only at resOn resToG ⊢
      unfold IPACore.verifyLhsLoop
      simp only [hjlt, ↓reduceDIte]
      refine ⟨resOn, ?_⟩
      change M.toGJ (IPACore.verifyLhsLoop M.ops ls rs us uInvs c (j + 1)
          (M.ops.jacAdd (M.ops.jacAdd acc termL) termR)) = _
      rw [resToG, M.jacAdd_toG _ _ (M.jacAdd_onCurve _ _ hacc hL) hR,
        M.jacAdd_toG _ _ hacc hL,
        M.affineScalarMul_toG _ _ (hlon j (by omega)),
        M.affineScalarMul_toG _ _ (hron j (by omega))]
      have hsub : n + 1 = 1 + n := by omega
      let f : Fin (1 + n) → G := fun t =>
        (FieldModel.toNat (c * (us[j + t.val]'(by omega) * us[j + t.val]'(by omega)))) •
            M.toG (ls[j + t.val]'(by omega)) +
         (FieldModel.toNat (c * (uInvs[j + t.val]'(by omega) * uInvs[j + t.val]'(by omega)))) •
            M.toG (rs[j + t.val]'(by omega))
      have hcast :
          (∑ t : Fin (n + 1),
            ((FieldModel.toNat (c * (us[j + t.val]'(by omega) * us[j + t.val]'(by omega)))) •
                M.toG (ls[j + t.val]'(by omega)) +
             (FieldModel.toNat (c * (uInvs[j + t.val]'(by omega) * uInvs[j + t.val]'(by omega)))) •
                M.toG (rs[j + t.val]'(by omega)))) =
          ∑ t : Fin (1 + n), f t :=
        Fintype.sum_equiv (finCongr hsub) _ _ fun _ => rfl
      rw [hcast, Fin.sum_univ_add, Fin.sum_univ_one]
      simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.isValue, Fin.val_zero, add_zero, f]
      have htail :
          (∑ t : Fin n,
            ((FieldModel.toNat (c * (us[j + 1 + t.val]'(by omega) * us[j + 1 + t.val]'(by omega)))) •
                M.toG (ls[j + 1 + t.val]'(by omega)) +
             (FieldModel.toNat (c * (uInvs[j + 1 + t.val]'(by omega) * uInvs[j + 1 + t.val]'(by omega)))) •
                M.toG (rs[j + 1 + t.val]'(by omega)))) =
          ∑ x : Fin n,
            ((FieldModel.toNat (c * (us[j + (1 + x.val)]'(by omega) * us[j + (1 + x.val)]'(by omega)))) •
                M.toG (ls[j + (1 + x.val)]'(by omega)) +
             (FieldModel.toNat (c * (uInvs[j + (1 + x.val)]'(by omega) * uInvs[j + (1 + x.val)]'(by omega)))) •
                M.toG (rs[j + (1 + x.val)]'(by omega))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [add_assoc]
      rw [htail]
      abel

private theorem batchInvert_eq_map_inv {F : Type} [FieldModel F] (xs : Array F) :
    batchInvert xs = xs.map (·⁻¹) := by
  apply Array.ext
  · simp [batchInvert_size]
  · intro i hi1 hi2
    rw [Array.getElem_map]
    exact batchInvert_getElem xs (by simpa [batchInvert_size] using hi1)

private theorem msm_pair_eq_ipa {Affine Jacobian Scalar G : Type} [FieldModel Scalar] [AddCommGroup G]
    (M : IPACoreModel Affine Jacobian Scalar G) (half : Nat)
    (gL gR : Array Affine) (aL aR : Array Scalar) :
    (if half >= 64 then
      let tL := Task.spawn fun _ => M.ops.msm gR aL
      let mR := M.ops.msm gL aR
      (tL.get, mR)
    else
      (M.ops.msm gR aL, M.ops.msm gL aR)) =
      (M.ops.msm gR aL, M.ops.msm gL aR) := by
  split_ifs
  · simp [task_get_spawn_ipa]
  · rfl

theorem proveRoundsLoop_round_step {Affine Jacobian Scalar G : Type}
    [FieldModel Scalar] [AddCommGroup G]
    (M : IPACoreModel Affine Jacobian Scalar G)
    (uScaled ckH : Affine) (rand : IPARandomness Scalar) (j : Nat)
    (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur : Scalar) (uj : Scalar)
    {half : Nat} (ha : aCur.size = 2 * half) (hb : bCur.size = 2 * half) (hg : gCur.size = 2 * half)
    (hhalf_le : half ≤ M.maxLen)
    (huScaled : M.ops.affineIsOnCurve uScaled = true)
    (hckH : M.ops.affineIsOnCurve ckH = true)
    (hg_on : ∀ i (hi : i < gCur.size), M.ops.affineIsOnCurve gCur[i] = true)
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
    let msmL := M.ops.msm gR aL
    let msmR := M.ops.msm gL aR
    let ljJ := M.ops.jacAdd (M.ops.jacAdd msmL (M.ops.affineScalarMul uScaled cL))
      (M.ops.affineScalarMul ckH rLj)
    let rjJ := M.ops.jacAdd (M.ops.jacAdd msmR (M.ops.affineScalarMul uScaled cR))
      (M.ops.affineScalarMul ckH rRj)
    let lrAff := M.ops.batchToAffine #[ljJ, rjJ]
    let lj := lrAff.getD 0 M.ops.affineInf
    let rj := lrAff.getD 1 M.ops.affineInf
    let uInvj := uj⁻¹
    let aNext := IPACore.foldScalarHalves aL aR uj uInvj
    let bNext := IPACore.foldScalarHalves bL bR uInvj uj
    let gNext := IPACore.foldGenHalves M.ops gL gR uInvj uj
    let rANext := rACur + (uj * uj) * rLj + (uInvj * uInvj) * rRj
    M.ops.affineIsOnCurve lj = true ∧
    M.ops.affineIsOnCurve rj = true ∧
    aNext.size = half ∧
    bNext.size = half ∧
    gNext.size = half ∧
    (∀ i (hi : i < gNext.size), M.ops.affineIsOnCurve gNext[i] = true) ∧
    (∀ i (hi : i < half),
      M.toG (gNext[i]'(by
        have hgN : gNext.size = half := by
          dsimp only [gNext]
          rw [foldGenHalves_size, Array.size_extract, Array.size_extract, hg]
          omega
        omega)) =
        (FieldModel.toNat uInvj) • M.toG (gL[i]'(by simp [gL, Array.size_extract, hg]; omega)) +
        (FieldModel.toNat uj) • M.toG (gR[i]'(by simp [gR, Array.size_extract, hg]; omega))) ∧
    (∑ i : Fin half,
      (FieldModel.toNat (aNext[i.val]'(by
        have haN : aNext.size = half := by
          dsimp only [aNext]
          rw [IPACore.foldScalarHalves_size, Array.size_extract, Array.size_extract, ha]
          omega
        omega))) •
        M.toG (gNext[i.val]'(by
          have hgN : gNext.size = half := by
            dsimp only [gNext]
            rw [foldGenHalves_size, Array.size_extract, Array.size_extract, hg]
            omega
          omega)) +
      (FieldModel.toNat (MLE.innerProd aNext bNext)) • M.toG uScaled +
      (FieldModel.toNat rANext) • M.toG ckH =
      (∑ i : Fin (2 * half),
        (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • M.toG (gCur[i.val]'(hg.symm ▸ i.isLt)) +
        (FieldModel.toNat (MLE.innerProd aCur bCur)) • M.toG uScaled +
        (FieldModel.toNat rACur) • M.toG ckH) +
      (FieldModel.toNat (uj * uj)) • M.toG lj +
      (FieldModel.toNat (uInvj * uInvj)) • M.toG rj) := by
  intro aL aR bL bR gL gR cL cR rLj rRj msmL msmR ljJ rjJ lrAff lj rj uInvj
    aNext bNext gNext rANext
  have haL : aL.size = half := by simp [aL, Array.size_extract, ha]; omega
  have haR : aR.size = half := by simp [aR, Array.size_extract, ha]; omega
  have hbL : bL.size = half := by simp [bL, Array.size_extract, hb]; omega
  have hbR : bR.size = half := by simp [bR, Array.size_extract, hb]; omega
  have hgL : gL.size = half := by simp [gL, Array.size_extract, hg]; omega
  have hgR : gR.size = half := by simp [gR, Array.size_extract, hg]; omega
  have hgL_on : ∀ i (hi : i < gL.size), M.ops.affineIsOnCurve gL[i] = true := by
    intro i hi
    simp only [gL, Array.getElem_extract, Nat.zero_add]
    exact hg_on i (by rw [hg]; omega)
  have hgR_on : ∀ i (hi : i < gR.size), M.ops.affineIsOnCurve gR[i] = true := by
    intro i hi
    simp only [gR, Array.getElem_extract]
    exact hg_on (half + i) (by rw [hg]; omega)
  have hminL : min gR.size aL.size = half := by rw [hgR, haL, min_self]
  have hminR : min gL.size aR.size = half := by rw [hgL, haR, min_self]
  have hmsmL_on : M.isOnJac msmL := M.msm_onCurve gR aL (by omega) hgR_on
  have hmsmR_on : M.isOnJac msmR := M.msm_onCurve gL aR (by omega) hgL_on
  have hljJ_on : M.isOnJac ljJ :=
    M.jacAdd_onCurve _ _
      (M.jacAdd_onCurve _ _ hmsmL_on (M.affineScalarMul_onCurve _ _ huScaled))
      (M.affineScalarMul_onCurve _ _ hckH)
  have hrjJ_on : M.isOnJac rjJ :=
    M.jacAdd_onCurve _ _
      (M.jacAdd_onCurve _ _ hmsmR_on (M.affineScalarMul_onCurve _ _ huScaled))
      (M.affineScalarMul_onCurve _ _ hckH)
  have hlr_sz : lrAff.size = 2 := by
    dsimp only [lrAff]
    rw [M.batchToAffine_size]
    simp
  have hlj_eq : lj = lrAff[0]'(by omega) := getD_of_lt_ipa lrAff M.ops.affineInf (by omega)
  have hrj_eq : rj = lrAff[1]'(by omega) := getD_of_lt_ipa lrAff M.ops.affineInf (by omega)
  have hlj_on : M.ops.affineIsOnCurve lj = true := by
    rw [hlj_eq]
    exact M.batchToAffine_onCurve #[ljJ, rjJ] 0 (by simp) hljJ_on
  have hrj_on : M.ops.affineIsOnCurve rj = true := by
    rw [hrj_eq]
    exact M.batchToAffine_onCurve #[ljJ, rjJ] 1 (by simp) hrjJ_on
  have hlj_G : M.toG lj =
      (∑ i : Fin half, (FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • M.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) +
      (FieldModel.toNat cL) • M.toG uScaled + (FieldModel.toNat rLj) • M.toG ckH := by
    rw [hlj_eq]
    have hba := M.batchToAffine_toG #[ljJ, rjJ] 0 (by simp) hljJ_on
    change M.toG (lrAff[0]'(by omega)) = _
    rw [hba]
    change M.toGJ ljJ = _
    rw [M.jacAdd_toG _ _ (M.jacAdd_onCurve _ _ hmsmL_on (M.affineScalarMul_onCurve _ _ huScaled))
        (M.affineScalarMul_onCurve _ _ hckH),
      M.jacAdd_toG _ _ hmsmL_on (M.affineScalarMul_onCurve _ _ huScaled),
      M.affineScalarMul_toG _ _ huScaled, M.affineScalarMul_toG _ _ hckH,
      M.msm_toG gR aL (by omega) hgR_on]
    congr 2
    exact Fintype.sum_equiv (finCongr hminL) _ _ fun _ => rfl
  have hrj_G : M.toG rj =
      (∑ i : Fin half, (FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • M.toG (gL[i.val]'(hgL.symm ▸ i.isLt))) +
      (FieldModel.toNat cR) • M.toG uScaled + (FieldModel.toNat rRj) • M.toG ckH := by
    rw [hrj_eq]
    have hba := M.batchToAffine_toG #[ljJ, rjJ] 1 (by simp) hrjJ_on
    change M.toG (lrAff[1]'(by omega)) = _
    rw [hba]
    change M.toGJ rjJ = _
    rw [M.jacAdd_toG _ _ (M.jacAdd_onCurve _ _ hmsmR_on (M.affineScalarMul_onCurve _ _ huScaled))
        (M.affineScalarMul_onCurve _ _ hckH),
      M.jacAdd_toG _ _ hmsmR_on (M.affineScalarMul_onCurve _ _ huScaled),
      M.affineScalarMul_toG _ _ huScaled, M.affineScalarMul_toG _ _ hckH,
      M.msm_toG gL aR (by omega) hgL_on]
    congr 2
    exact Fintype.sum_equiv (finCongr hminR) _ _ fun _ => rfl
  have haN : aNext.size = half := by
    dsimp only [aNext]
    rw [IPACore.foldScalarHalves_size, haL, haR, min_self]
  have hbN : bNext.size = half := by
    dsimp only [bNext]
    rw [IPACore.foldScalarHalves_size, hbL, hbR, min_self]
  obtain ⟨hgN, hgN_on, hgN_G⟩ := foldGenHalves_spec M gL gR uInvj uj hgL_on hgR_on
  have hgN' : gNext.size = half := by dsimp only [gNext]; rw [hgN, hgL, hgR, min_self]
  refine ⟨hlj_on, hrj_on, haN, hbN, hgN', ?_, ?_, ?_⟩
  · intro i hi
    exact hgN_on i (by rw [hgL, hgR, min_self]; exact hgN'.symm ▸ hi)
  · intro i hi
    exact hgN_G i (by rw [hgL, hgR, min_self]; exact hi)
  · have hsum_next :
        (∑ i : Fin half,
          (FieldModel.toNat (aNext[i.val]'(haN.symm ▸ i.isLt))) • M.toG (gNext[i.val]'(hgN'.symm ▸ i.isLt))) =
        (∑ i : Fin (2 * half),
          (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • M.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) +
        (FieldModel.toNat (uj * uj)) •
          (∑ i : Fin half, (FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • M.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) +
        (FieldModel.toNat (uInvj * uInvj)) •
          (∑ i : Fin half, (FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • M.toG (gL[i.val]'(hgL.symm ▸ i.isLt))) := by
      have hu1 : uInvj * uj = 1 := inv_mul_cancel₀ huj
      have hu2 : uj * uInvj = 1 := mul_inv_cancel₀ huj
      have hterm : ∀ i : Fin half,
          (FieldModel.toNat (aNext[i.val]'(haN.symm ▸ i.isLt))) • M.toG (gNext[i.val]'(hgN'.symm ▸ i.isLt)) =
          ((FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • M.toG (gL[i.val]'(hgL.symm ▸ i.isLt)) +
           (FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • M.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) +
          ((FieldModel.toNat (uj * uj)) • ((FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • M.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) +
           (FieldModel.toNat (uInvj * uInvj)) • ((FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • M.toG (gL[i.val]'(hgL.symm ▸ i.isLt)))) := by
        intro i
        have ha_i : aNext[i.val]'(haN.symm ▸ i.isLt) =
            uj * aL[i.val]'(haL.symm ▸ i.isLt) + uInvj * aR[i.val]'(haR.symm ▸ i.isLt) :=
          IPACore.foldScalarHalves_getElem aL aR uj uInvj (haN.symm ▸ i.isLt)
        have hg_i : M.toG (gNext[i.val]'(hgN'.symm ▸ i.isLt)) =
            (FieldModel.toNat uInvj) • M.toG (gL[i.val]'(hgL.symm ▸ i.isLt)) +
            (FieldModel.toNat uj) • M.toG (gR[i.val]'(hgR.symm ▸ i.isLt)) :=
          hgN_G i.val (by rw [hgL, hgR, min_self]; exact i.isLt)
        rw [ha_i, hg_i, toNat_add_smul_ipa M.order_dvd, smul_add, smul_add]
        have h1 : (FieldModel.toNat (uj * aL[i.val]'(haL.symm ▸ i.isLt))) •
            ((FieldModel.toNat uInvj) • M.toG (gL[i.val]'(hgL.symm ▸ i.isLt))) =
            (FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • M.toG (gL[i.val]'(hgL.symm ▸ i.isLt)) := by
          rw [← toNat_mul_smul_ipa M.order_dvd]
          have hmul : (uj * aL[i.val]'(haL.symm ▸ i.isLt)) * uInvj = aL[i.val]'(haL.symm ▸ i.isLt) := by
            calc
              (uj * aL[i.val]'(haL.symm ▸ i.isLt)) * uInvj = (uj * uInvj) * aL[i.val]'(haL.symm ▸ i.isLt) := by ring
              _ = 1 * aL[i.val]'(haL.symm ▸ i.isLt) := by rw [hu2]
              _ = aL[i.val]'(haL.symm ▸ i.isLt) := one_mul _
          rw [hmul]
        have h2 : (FieldModel.toNat (uj * aL[i.val]'(haL.symm ▸ i.isLt))) •
            ((FieldModel.toNat uj) • M.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) =
            (FieldModel.toNat (uj * uj)) •
              ((FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • M.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) := by
          rw [← toNat_mul_smul_ipa M.order_dvd, ← toNat_mul_smul_ipa M.order_dvd]
          have hmul : (uj * aL[i.val]'(haL.symm ▸ i.isLt)) * uj =
              (uj * uj) * aL[i.val]'(haL.symm ▸ i.isLt) := by ring
          rw [hmul]
        have h3 : (FieldModel.toNat (uInvj * aR[i.val]'(haR.symm ▸ i.isLt))) •
            ((FieldModel.toNat uInvj) • M.toG (gL[i.val]'(hgL.symm ▸ i.isLt))) =
            (FieldModel.toNat (uInvj * uInvj)) •
              ((FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • M.toG (gL[i.val]'(hgL.symm ▸ i.isLt))) := by
          rw [← toNat_mul_smul_ipa M.order_dvd, ← toNat_mul_smul_ipa M.order_dvd]
          have hmul : (uInvj * aR[i.val]'(haR.symm ▸ i.isLt)) * uInvj =
              (uInvj * uInvj) * aR[i.val]'(haR.symm ▸ i.isLt) := by ring
          rw [hmul]
        have h4 : (FieldModel.toNat (uInvj * aR[i.val]'(haR.symm ▸ i.isLt))) •
            ((FieldModel.toNat uj) • M.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) =
            (FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • M.toG (gR[i.val]'(hgR.symm ▸ i.isLt)) := by
          rw [← toNat_mul_smul_ipa M.order_dvd]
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
            (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • M.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) =
          (∑ i : Fin half,
            (FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • M.toG (gL[i.val]'(hgL.symm ▸ i.isLt))) +
          (∑ i : Fin half,
            (FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • M.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) := by
        have h2 : 2 * half = half + half := by omega
        let f : Fin (half + half) → G := fun i =>
          (FieldModel.toNat (aCur[i.val]'(by rw [ha, h2]; exact i.isLt))) •
            M.toG (gCur[i.val]'(by rw [hg, h2]; exact i.isLt))
        have hcast :
            (∑ i : Fin (2 * half),
              (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • M.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) =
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
          (FieldModel.toNat (aNext[i.val]'(haN.symm ▸ i.isLt))) • M.toG (gNext[i.val]'(hgN'.symm ▸ i.isLt)))
            = ∑ i : Fin half,
                (((FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • M.toG (gL[i.val]'(hgL.symm ▸ i.isLt)) +
                  (FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • M.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) +
                 ((FieldModel.toNat (uj * uj)) • ((FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • M.toG (gR[i.val]'(hgR.symm ▸ i.isLt))) +
                  (FieldModel.toNat (uInvj * uInvj)) • ((FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • M.toG (gL[i.val]'(hgL.symm ▸ i.isLt))))) := by
                refine Finset.sum_congr rfl fun i _ => hterm i
        _ = ((∑ i : Fin half, (FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • M.toG (gL[i.val]'(hgL.symm ▸ i.isLt))) +
             (∑ i : Fin half, (FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • M.toG (gR[i.val]'(hgR.symm ▸ i.isLt)))) +
            ((∑ i : Fin half, (FieldModel.toNat (uj * uj)) • ((FieldModel.toNat (aL[i.val]'(haL.symm ▸ i.isLt))) • M.toG (gR[i.val]'(hgR.symm ▸ i.isLt)))) +
             (∑ i : Fin half, (FieldModel.toNat (uInvj * uInvj)) • ((FieldModel.toNat (aR[i.val]'(haR.symm ▸ i.isLt))) • M.toG (gL[i.val]'(hgL.symm ▸ i.isLt))))) := by
                simp only [Finset.sum_add_distrib]
        _ = _ := by
                rw [← hsplit, ← Finset.smul_sum, ← Finset.smul_sum]
                abel
    have hip := innerProd_foldScalarHalves_ipa ha hb huj
    have hip_G :
        (FieldModel.toNat (MLE.innerProd aNext bNext)) • M.toG uScaled =
        (FieldModel.toNat (MLE.innerProd aCur bCur)) • M.toG uScaled +
        (FieldModel.toNat (uj * uj)) • ((FieldModel.toNat cL) • M.toG uScaled) +
        (FieldModel.toNat (uInvj * uInvj)) • ((FieldModel.toNat cR) • M.toG uScaled) := by
      dsimp only [aNext, bNext]
      rw [hip, toNat_add_smul_ipa M.order_dvd, toNat_add_smul_ipa M.order_dvd]
      congr 1
      · congr 1
        exact toNat_mul_smul_ipa M.order_dvd _ _ _
      · exact toNat_mul_smul_ipa M.order_dvd _ _ _
    have hr_G :
        (FieldModel.toNat rANext) • M.toG ckH =
        (FieldModel.toNat rACur) • M.toG ckH +
        (FieldModel.toNat (uj * uj)) • ((FieldModel.toNat rLj) • M.toG ckH) +
        (FieldModel.toNat (uInvj * uInvj)) • ((FieldModel.toNat rRj) • M.toG ckH) := by
      dsimp only [rANext]
      rw [toNat_add_smul_ipa M.order_dvd, toNat_add_smul_ipa M.order_dvd]
      congr 1
      · congr 1
        exact toNat_mul_smul_ipa M.order_dvd _ _ _
      · exact toNat_mul_smul_ipa M.order_dvd _ _ _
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

private theorem tf_beq_zero_eq_false_mk {Scalar : Type} [FieldModel Scalar]
    (abs : ByteTranscript → String → Scalar → ByteTranscript)
    (absArr : ByteTranscript → String → Array Scalar → ByteTranscript)
    (sq sqNZ : ByteTranscript → String → Scalar × ByteTranscript) (i2 i6 : Scalar)
    {x : Scalar} (hx : x ≠ 0) :
    let _tf : TranscriptField Scalar :=
      { toPrimeField := Fp.fieldModelToPrimeField Scalar,
        absorb := abs, absorbArray := absArr, squeeze := sq, squeezeNonZero := sqNZ,
        inv2 := i2, inv6 := i6 }
    (x == 0) = false := by
  dsimp only
  change (@BEq.beq Scalar (@instBEqOfDecidableEq Scalar (@PrimeField.decEq Scalar (Fp.fieldModelToPrimeField Scalar)))
    x (@OfNat.ofNat Scalar 0 (@Zero.toOfNat0 Scalar (@PrimeField.toZero Scalar (Fp.fieldModelToPrimeField Scalar))))) = false
  exact beq_false_of_ne hx

private theorem proveRoundsLoop_spec_aux {Affine Jacobian Scalar G : Type}
    [FieldModel Scalar] [AddCommGroup G]
    (M : IPACoreModel Affine Jacobian Scalar G)
    (abs : ByteTranscript → String → Scalar → ByteTranscript)
    (absArr : ByteTranscript → String → Array Scalar → ByteTranscript)
    (sq sqNZ : ByteTranscript → String → Scalar × ByteTranscript) (i2 i6 : Scalar)
    (hsqNZ : ∀ tr label, (sqNZ tr label).1 ≠ 0)
    (side : String) (uScaled ckH : Affine) (rand : IPARandomness Scalar) (k : Nat)
    (huScaled : M.ops.affineIsOnCurve uScaled = true)
    (hckH : M.ops.affineIsOnCurve ckH = true) :
    ∀ (n j : Nat) (_hn : n = k - j) (_hj : j ≤ k) (_hmax : 2 ^ n ≤ M.maxLen)
      (tr : ByteTranscript) (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur : Scalar)
      (lsAcc rsAcc : Array Affine) (usAcc : Array Scalar)
      (ha : aCur.size = 2 ^ n) (_hb : bCur.size = 2 ^ n) (hg : gCur.size = 2 ^ n)
      (_hls : lsAcc.size = j) (_hrs : rsAcc.size = j) (_hus : usAcc.size = j)
      (_hg_on : ∀ i (hi : i < gCur.size), M.ops.affineIsOnCurve gCur[i] = true),
      let tf0 : TranscriptField Scalar :=
        { toPrimeField := Fp.fieldModelToPrimeField Scalar,
          absorb := abs, absorbArray := absArr, squeeze := sq, squeezeNonZero := sqNZ,
          inv2 := i2, inv6 := i6 }
      ∃ (lsTail rsTail : Array Affine) (usTail : Array Scalar)
        (aFinal bFinal : Array Scalar) (gFinal : Array Affine) (rAFinal : Scalar) (trOut : ByteTranscript),
        @IPACore.proveRoundsLoop Affine Jacobian Scalar tf0 M.ops uScaled ckH rand k j tr aCur bCur gCur rACur lsAcc rsAcc =
          Except.ok (lsAcc ++ lsTail, rsAcc ++ rsTail, aFinal, bFinal, gFinal, rAFinal, trOut) ∧
        @IPACore.replayRoundsLoop Affine Scalar tf0 M.ops.absorbPoint side (lsAcc ++ lsTail) (rsAcc ++ rsTail) j tr usAcc =
          Except.ok (usAcc ++ usTail, trOut) ∧
        lsTail.size = n ∧
        rsTail.size = n ∧
        usTail.size = n ∧
        aFinal.size = 1 ∧
        bFinal.size = 1 ∧
        gFinal.size = 1 ∧
        (∀ t (_ht : t < n) (hl : t < lsTail.size) (hr : t < rsTail.size) (hu : t < usTail.size),
          M.ops.affineIsOnCurve lsTail[t] = true ∧
          M.ops.affineIsOnCurve rsTail[t] = true ∧
          usTail[t] ≠ 0) ∧
        (∀ (hg0 : 0 < gFinal.size), M.ops.affineIsOnCurve gFinal[0] = true) ∧
        (∀ (ha0 : 0 < aFinal.size) (hb0 : 0 < bFinal.size) (hg0 : 0 < gFinal.size)
           (hlT : lsTail.size = n) (hrT : rsTail.size = n) (huT : usTail.size = n),
          (FieldModel.toNat aFinal[0]) • M.toG gFinal[0] +
            (FieldModel.toNat (aFinal[0] * bFinal[0])) • M.toG uScaled +
            (FieldModel.toNat rAFinal) • M.toG ckH =
            (∑ i : Fin (2 ^ n),
              (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) •
                M.toG (gCur[i.val]'(hg.symm ▸ i.isLt)) +
              (FieldModel.toNat (MLE.innerProd aCur bCur)) • M.toG uScaled +
              (FieldModel.toNat rACur) • M.toG ckH) +
            ∑ t : Fin n,
              ((FieldModel.toNat (usTail[t.val]'(huT.symm ▸ t.isLt) * usTail[t.val]'(huT.symm ▸ t.isLt))) •
                  M.toG (lsTail[t.val]'(hlT.symm ▸ t.isLt)) +
               (FieldModel.toNat ((usTail[t.val]'(huT.symm ▸ t.isLt))⁻¹ * (usTail[t.val]'(huT.symm ▸ t.isLt))⁻¹)) •
                  M.toG (rsTail[t.val]'(hrT.symm ▸ t.isLt)))) ∧
        (∀ (z1 : Scalar) (huT : usTail.size = n) (hg0 : 0 < gFinal.size),
          (FieldModel.toNat z1) • M.toG gFinal[0] =
            ∑ i : Fin (2 ^ n),
              (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by
                rw [foldGenScalars_size, Array.size_map, min_self, huT]
                exact i.isLt))) •
                M.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) ∧
        (∀ (hb0 : 0 < bFinal.size),
          bFinal[0] =
            MLE.innerProd (foldGenScalars (1 : Scalar) usTail (usTail.map (·⁻¹))) bCur) := by
  intro n
  let tf0 : TranscriptField Scalar :=
    { toPrimeField := Fp.fieldModelToPrimeField Scalar,
      absorb := abs, absorbArray := absArr, squeeze := sq, squeezeNonZero := sqNZ,
      inv2 := i2, inv6 := i6 }
  induction n with
  | zero =>
      intro j hn hj hmax tr aCur bCur gCur rACur lsAcc rsAcc usAcc ha hb hg hls hrs hus hg_on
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
      intro j hn hj hmax tr aCur bCur gCur rACur lsAcc rsAcc usAcc ha hb hg hls hrs hus hg_on
      have hj_lt : j < k := by omega
      let half := 2 ^ n'
      have hpow : 2 ^ (n' + 1) = 2 * half := Nat.pow_succ'
      have ha2 : aCur.size = 2 * half := ha.trans hpow
      have hb2 : bCur.size = 2 * half := hb.trans hpow
      have hg2 : gCur.size = 2 * half := hg.trans hpow
      have hhalf_pos : 0 < half := Nat.pow_pos (by omega)
      have hhalf_le : half ≤ M.maxLen :=
        Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ n')) hmax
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
          let tL := Task.spawn fun _ => M.ops.msm gR aL
          let mR := M.ops.msm gL aR
          (tL.get, mR)
        else
          (M.ops.msm gR aL, M.ops.msm gL aR)
      let msmL := lrPair.1
      let msmR := lrPair.2
      let ljJ := M.ops.jacAdd (M.ops.jacAdd msmL (M.ops.affineScalarMul uScaled cL))
        (M.ops.affineScalarMul ckH rLj)
      let rjJ := M.ops.jacAdd (M.ops.jacAdd msmR (M.ops.affineScalarMul uScaled cR))
        (M.ops.affineScalarMul ckH rRj)
      let lrAff := M.ops.batchToAffine #[ljJ, rjJ]
      let lj := lrAff.getD 0 M.ops.affineInf
      let rj := lrAff.getD 1 M.ops.affineInf
      let tr1 := M.ops.absorbPoint tr "ipa_L" lj
      let tr2 := M.ops.absorbPoint tr1 "ipa_R" rj
      let sqPair := sqNZ tr2 "ipa_round"
      let uj := sqPair.1
      let tr3 := sqPair.2
      have huj : uj ≠ 0 := hsqNZ tr2 "ipa_round"
      let uInvj := uj⁻¹
      let aNext := @IPACore.foldScalarHalves Scalar (Fp.fieldModelToPrimeField Scalar) aL aR uj uInvj
      let bNext := @IPACore.foldScalarHalves Scalar (Fp.fieldModelToPrimeField Scalar) bL bR uInvj uj
      let gNext := IPACore.foldGenHalves M.ops gL gR uInvj uj
      let rANext := rACur + (uj * uj) * rLj + (uInvj * uInvj) * rRj
      obtain ⟨hlj_on, hrj_on, haN, hbN, hgN, hgN_on, hgN_G, hstep_alg⟩ :=
        proveRoundsLoop_round_step M uScaled ckH rand j aCur bCur gCur rACur uj
          ha2 hb2 hg2 hhalf_le huScaled hckH hg_on huj
      have hm_eq := msm_pair_eq_ipa M half gL gR aL aR
      have hlj_eq : lj = (M.ops.batchToAffine #[
          M.ops.jacAdd (M.ops.jacAdd (M.ops.msm gR aL) (M.ops.affineScalarMul uScaled cL))
            (M.ops.affineScalarMul ckH rLj),
          M.ops.jacAdd (M.ops.jacAdd (M.ops.msm gL aR) (M.ops.affineScalarMul uScaled cR))
            (M.ops.affineScalarMul ckH rRj)]).getD 0 M.ops.affineInf := by
        dsimp only [lj, lrAff, ljJ, rjJ, msmL, msmR, lrPair]
        rw [hm_eq]
      have hrj_eq : rj = (M.ops.batchToAffine #[
          M.ops.jacAdd (M.ops.jacAdd (M.ops.msm gR aL) (M.ops.affineScalarMul uScaled cL))
            (M.ops.affineScalarMul ckH rLj),
          M.ops.jacAdd (M.ops.jacAdd (M.ops.msm gL aR) (M.ops.affineScalarMul uScaled cR))
            (M.ops.affineScalarMul ckH rRj)]).getD 1 M.ops.affineInf := by
        dsimp only [rj, lrAff, ljJ, rjJ, msmL, msmR, lrPair]
        rw [hm_eq]
      obtain ⟨lsRest, rsRest, usRest, aFinal, bFinal, gFinal, rAFinal, trOut,
        hprove_rec, hrep_rec, hlsR, hrsR, husR, haF, hbF, hgF, htail_rec, hgF_on,
        halg_rec, hgen_rec, hb_rec⟩ :=
        ih (j + 1) (by omega) (by omega) (Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ n')) hmax)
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
        have hbeq0 := tf_beq_zero_eq_false_mk abs absArr sq sqNZ i2 i6 huj
        simp only [hj_lt, ↓reduceDIte, hdiv, hchk, Bool.false_eq_true, ↓reduceIte]
        have hm_eq' := msm_pair_eq_ipa M half (gCur.extract 0 half) (gCur.extract half (2 * half))
          (aCur.extract 0 half) (aCur.extract half (2 * half))
        have hlj_eq' : (M.ops.batchToAffine #[
            M.ops.jacAdd (M.ops.jacAdd (M.ops.msm (gCur.extract half (2 * half)) (aCur.extract 0 half))
              (M.ops.affineScalarMul uScaled (MLE.innerProd (aCur.extract 0 half) (bCur.extract half (2 * half)))))
              (M.ops.affineScalarMul ckH (rand.rL.getD j 0)),
            M.ops.jacAdd (M.ops.jacAdd (M.ops.msm (gCur.extract 0 half) (aCur.extract half (2 * half)))
              (M.ops.affineScalarMul uScaled (MLE.innerProd (aCur.extract half (2 * half)) (bCur.extract 0 half))))
              (M.ops.affineScalarMul ckH (rand.rR.getD j 0))]).getD 0 M.ops.affineInf = lj := hlj_eq.symm
        have hrj_eq' : (M.ops.batchToAffine #[
            M.ops.jacAdd (M.ops.jacAdd (M.ops.msm (gCur.extract half (2 * half)) (aCur.extract 0 half))
              (M.ops.affineScalarMul uScaled (MLE.innerProd (aCur.extract 0 half) (bCur.extract half (2 * half)))))
              (M.ops.affineScalarMul ckH (rand.rL.getD j 0)),
            M.ops.jacAdd (M.ops.jacAdd (M.ops.msm (gCur.extract 0 half) (aCur.extract half (2 * half)))
              (M.ops.affineScalarMul uScaled (MLE.innerProd (aCur.extract half (2 * half)) (bCur.extract 0 half))))
              (M.ops.affineScalarMul ckH (rand.rR.getD j 0))]).getD 1 M.ops.affineInf = rj := hrj_eq.symm
        rw [hm_eq', hlj_eq', hrj_eq']
        have hpair : sqNZ tr2 "ipa_round" = (uj, tr3) := Prod.mk.eta.symm
        change (match sqNZ tr2 "ipa_round" with
          | (uj', tr3') =>
            if (uj' == 0) = true then _ else _) = _
        rw [hpair]
        dsimp only
        rw [hbeq0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        change @IPACore.proveRoundsLoop Affine Jacobian Scalar tf0 M.ops uScaled ckH rand k (j + 1)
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
        have hbeq0 := tf_beq_zero_eq_false_mk abs absArr sq sqNZ i2 i6 huj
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
                  M.toG (lsRest[t.val]'(hlsR.symm ▸ t.isLt)) +
               (FieldModel.toNat ((usRest[t.val]'(husR.symm ▸ t.isLt))⁻¹ * (usRest[t.val]'(husR.symm ▸ t.isLt))⁻¹)) •
                  M.toG (rsRest[t.val]'(hrsR.symm ▸ t.isLt)))) =
            ∑ t : Fin n',
              ((FieldModel.toNat (usTail[(t.succ : Fin (n' + 1)).val]'(huT.symm ▸ (t.succ : Fin (n' + 1)).isLt) *
                    usTail[(t.succ : Fin (n' + 1)).val]'(huT.symm ▸ (t.succ : Fin (n' + 1)).isLt))) •
                  M.toG (lsTail[(t.succ : Fin (n' + 1)).val]'(hlT.symm ▸ (t.succ : Fin (n' + 1)).isLt)) +
               (FieldModel.toNat ((usTail[(t.succ : Fin (n' + 1)).val]'(huT.symm ▸ (t.succ : Fin (n' + 1)).isLt))⁻¹ *
                    (usTail[(t.succ : Fin (n' + 1)).val]'(huT.symm ▸ (t.succ : Fin (n' + 1)).isLt))⁻¹)) •
                  M.toG (rsTail[(t.succ : Fin (n' + 1)).val]'(hrT.symm ▸ (t.succ : Fin (n' + 1)).isLt))) := by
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
              (FieldModel.toNat (aCur[i.val]'(ha2.symm ▸ i.isLt))) • M.toG (gCur[i.val]'(hg2.symm ▸ i.isLt))) =
            ∑ i : Fin (2 ^ (n' + 1)),
              (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) • M.toG (gCur[i.val]'(hg.symm ▸ i.isLt)) := by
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
                M.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) =
            ∑ i : Fin (2 * half),
              (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by
                rw [foldGenScalars_size, Array.size_map, min_self, huT]; omega))) •
                M.toG (gCur[i.val]'(hg2.symm ▸ i.isLt)) :=
          Fintype.sum_equiv (finCongr hpow) _ _ fun _ => rfl
        let fSum : (i : Nat) → i < 2 * half → G := fun i hi =>
          (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i]'(by
            rw [foldGenScalars_size, Array.size_map, min_self, huT]; omega))) •
            M.toG (gCur[i]'(hg2.symm ▸ hi))
        have hsum_f :
            (∑ i : Fin (2 * half),
              (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by
                rw [foldGenScalars_size, Array.size_map, min_self, huT]; omega))) •
                M.toG (gCur[i.val]'(hg2.symm ▸ i.isLt))) =
            ∑ i : Fin (2 * half), fSum i.val i.isLt := rfl
        rw [hgen_rec z1 husR (by omega), hsum_congr, hsum_f, sum_fin_two_mul_ipa half fSum]
        have hleft_sum :
            (∑ i : Fin half, fSum i.val (by omega)) =
            ∑ i : Fin half,
              (FieldModel.toNat ((foldGenScalars z1 usRest (usRest.map (·⁻¹)))[i.val]'(by
                rw [foldGenScalars_size, Array.size_map, min_self, husR]; exact i.isLt))) •
                ((FieldModel.toNat uInvj) • M.toG (gL[i.val]'(by simp [gL, Array.size_extract, hg2]; omega))) := by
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
          rw [hidx_s, hgL_i, toNat_mul_smul_ipa M.order_dvd]
        have hright_sum :
            (∑ i : Fin half, fSum (half + i.val) (by omega)) =
            ∑ i : Fin half,
              (FieldModel.toNat ((foldGenScalars z1 usRest (usRest.map (·⁻¹)))[i.val]'(by
                rw [foldGenScalars_size, Array.size_map, min_self, husR]; exact i.isLt))) •
                ((FieldModel.toNat uj) • M.toG (gR[i.val]'(by simp [gR, Array.size_extract, hg2]; omega))) := by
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
          rw [hidx_s, hgR_i, toNat_mul_smul_ipa M.order_dvd]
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

theorem proveRoundsLoop_spec {Affine Jacobian Scalar G : Type}
    [FieldModel Scalar] [AddCommGroup G]
    (M : IPACoreModel Affine Jacobian Scalar G)
    (side : String) (uScaled ckH : Affine) (rand : @IPARandomness Scalar M.tf.toZero) (k : Nat)
    (huScaled : M.ops.affineIsOnCurve uScaled = true)
    (hckH : M.ops.affineIsOnCurve ckH = true) :
    ∀ (n j : Nat) (_hn : n = k - j) (_hj : j ≤ k) (_hmax : 2 ^ n ≤ M.maxLen)
      (tr : ByteTranscript) (aCur bCur : Array Scalar) (gCur : Array Affine) (rACur : Scalar)
      (lsAcc rsAcc : Array Affine) (usAcc : Array Scalar)
      (ha : aCur.size = 2 ^ n) (_hb : bCur.size = 2 ^ n) (hg : gCur.size = 2 ^ n)
      (_hls : lsAcc.size = j) (_hrs : rsAcc.size = j) (_hus : usAcc.size = j)
      (_hg_on : ∀ i (hi : i < gCur.size), M.ops.affineIsOnCurve gCur[i] = true),
      ∃ (lsTail rsTail : Array Affine) (usTail : Array Scalar)
        (aFinal bFinal : Array Scalar) (gFinal : Array Affine) (rAFinal : Scalar) (trOut : ByteTranscript),
        @IPACore.proveRoundsLoop Affine Jacobian Scalar M.tf M.ops uScaled ckH rand k j tr aCur bCur gCur rACur lsAcc rsAcc =
          Except.ok (lsAcc ++ lsTail, rsAcc ++ rsTail, aFinal, bFinal, gFinal, rAFinal, trOut) ∧
        @IPACore.replayRoundsLoop Affine Scalar M.tf M.ops.absorbPoint side (lsAcc ++ lsTail) (rsAcc ++ rsTail) j tr usAcc =
          Except.ok (usAcc ++ usTail, trOut) ∧
        lsTail.size = n ∧
        rsTail.size = n ∧
        usTail.size = n ∧
        aFinal.size = 1 ∧
        bFinal.size = 1 ∧
        gFinal.size = 1 ∧
        (∀ t (_ht : t < n) (hl : t < lsTail.size) (hr : t < rsTail.size) (hu : t < usTail.size),
          M.ops.affineIsOnCurve lsTail[t] = true ∧
          M.ops.affineIsOnCurve rsTail[t] = true ∧
          usTail[t] ≠ 0) ∧
        (∀ (hg0 : 0 < gFinal.size), M.ops.affineIsOnCurve gFinal[0] = true) ∧
        (∀ (ha0 : 0 < aFinal.size) (hb0 : 0 < bFinal.size) (hg0 : 0 < gFinal.size)
           (hlT : lsTail.size = n) (hrT : rsTail.size = n) (huT : usTail.size = n),
          (FieldModel.toNat aFinal[0]) • M.toG gFinal[0] +
            (FieldModel.toNat (aFinal[0] * bFinal[0])) • M.toG uScaled +
            (FieldModel.toNat rAFinal) • M.toG ckH =
            (∑ i : Fin (2 ^ n),
              (FieldModel.toNat (aCur[i.val]'(ha.symm ▸ i.isLt))) •
                M.toG (gCur[i.val]'(hg.symm ▸ i.isLt)) +
              (FieldModel.toNat (MLE.innerProd aCur bCur)) • M.toG uScaled +
              (FieldModel.toNat rACur) • M.toG ckH) +
            ∑ t : Fin n,
              ((FieldModel.toNat (usTail[t.val]'(huT.symm ▸ t.isLt) * usTail[t.val]'(huT.symm ▸ t.isLt))) •
                  M.toG (lsTail[t.val]'(hlT.symm ▸ t.isLt)) +
               (FieldModel.toNat ((usTail[t.val]'(huT.symm ▸ t.isLt))⁻¹ * (usTail[t.val]'(huT.symm ▸ t.isLt))⁻¹)) •
                  M.toG (rsTail[t.val]'(hrT.symm ▸ t.isLt)))) ∧
        (∀ (z1 : Scalar) (huT : usTail.size = n) (hg0 : 0 < gFinal.size),
          (FieldModel.toNat z1) • M.toG gFinal[0] =
            ∑ i : Fin (2 ^ n),
              (FieldModel.toNat ((foldGenScalars z1 usTail (usTail.map (·⁻¹)))[i.val]'(by
                rw [foldGenScalars_size, Array.size_map, min_self, huT]
                exact i.isLt))) •
                M.toG (gCur[i.val]'(hg.symm ▸ i.isLt))) ∧
        (∀ (hb0 : 0 < bFinal.size),
          bFinal[0] =
            MLE.innerProd (foldGenScalars (1 : Scalar) usTail (usTail.map (·⁻¹))) bCur) := by
  intro n j hn hj hmax tr aCur bCur gCur rACur lsAcc rsAcc usAcc ha hb hg hls hrs hus hg_on
  revert rand
  rcases htf : M.tf with @⟨pf, abs, absArr, sq, sqNZ, i2, i6⟩
  have hpf : pf = Fp.fieldModelToPrimeField Scalar := by
    have h := M.primeField_eq; rw [htf] at h; exact h
  have hsqNZ : ∀ tr label, (sqNZ tr label).1 ≠ 0 := by
    intro tr' label
    have h := M.squeezeNonZero_ne_zero tr' label
    rw [htf] at h
    exact h
  rw [hpf]
  intro rand
  exact proveRoundsLoop_spec_aux M abs absArr sq sqNZ i2 i6 hsqNZ side uScaled ckH rand k
    huScaled hckH n j hn hj hmax tr aCur bCur gCur rACur lsAcc rsAcc usAcc ha hb hg hls hrs hus hg_on

private theorem proveWith_complete_aux {Affine Jacobian Scalar G : Type}
    [FieldModel Scalar] [AddCommGroup G]
    (M : IPACoreModel Affine Jacobian Scalar G)
    (abs : ByteTranscript → String → Scalar → ByteTranscript)
    (absArr : ByteTranscript → String → Array Scalar → ByteTranscript)
    (sq sqNZ : ByteTranscript → String → Scalar × ByteTranscript) (i2 i6 : Scalar)
    (hsqNZ : ∀ tr label, (sqNZ tr label).1 ≠ 0)
    (side : String) (deriveU? : Option Affine) (U : Affine)
    (hU : deriveU? = some U) (hU_on : M.ops.affineIsOnCurve U = true)
    (gens : Array Affine) (ckH : Affine) (tr : ByteTranscript) (C : Affine)
    (rPoint : Array Scalar) (vEval : Scalar) (a : Array Scalar) (rA : Scalar)
    (rand : IPARandomness Scalar)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ gens.size)
    (hmax : 2 ^ rPoint.size ≤ M.maxLen)
    (hgens_on : ∀ i (hi : i < 2 ^ rPoint.size), M.ops.affineIsOnCurve (gens[i]'(by omega)) = true)
    (hckH : M.ops.affineIsOnCurve ckH = true)
    (_hC_on : M.ops.affineIsOnCurve C = true)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint))
    (hC_open : M.toG C =
      ∑ i : Fin (2 ^ rPoint.size),
        (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) • M.toG (gens[i.val]'(by omega)) +
      (FieldModel.toNat rA) • M.toG ckH) :
    let tf0 : TranscriptField Scalar :=
      { toPrimeField := Fp.fieldModelToPrimeField Scalar,
        absorb := abs, absorbArray := absArr, squeeze := sq, squeezeNonZero := sqNZ,
        inv2 := i2, inv6 := i6 }
    let tr1 := M.ops.absorbPoint tr "ipa_U" U
    let tr2 := M.ops.absorbPoint tr1 "ipa_C" C
    let tr3 := absArr tr2 "ipa_r" rPoint
    let tr4 := abs tr3 "ipa_v" vEval
    let (w, _) := sqNZ tr4 "ipa_u_scale"
    let uScaled := M.ops.jacToAffine (M.ops.affineScalarMul U w)
    ∃ (proof : IPAProof Affine Scalar) (trOut : ByteTranscript) (us : Array Scalar)
      (c a0 b0 rAFinal : Scalar) (g0 : Affine),
      @IPACore.proveWith Affine Jacobian Scalar tf0 M.ops side deriveU? gens ckH tr C rPoint vEval a rA rand =
        Except.ok (proof, trOut) ∧
      @IPACore.replayVerifyTranscript Affine Scalar tf0 M.ops.absorbPoint side tr U C rPoint vEval proof =
        Except.ok (w, us, c, trOut) ∧
      proof.L.size = rPoint.size ∧
      proof.R.size = rPoint.size ∧
      us.size = rPoint.size ∧
      (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size) (hR : i < proof.R.size) (hu : i < us.size),
        M.ops.affineIsOnCurve proof.L[i] = true ∧
        M.ops.affineIsOnCurve proof.R[i] = true ∧
        us[i] ≠ 0) ∧
      M.ops.affineIsOnCurve proof.rSchnorr = true ∧
      M.ops.affineIsOnCurve g0 = true ∧
      b0 = computeFinalB rPoint us (batchInvert us) ∧
      proof.z1 = c * a0 + rand.schnorrD ∧
      proof.z2 = c * rAFinal + rand.schnorrS ∧
      M.toG uScaled = (FieldModel.toNat w) • M.toG U ∧
      (∀ (z : Scalar) (hu : us.size = rPoint.size),
        (FieldModel.toNat z) • M.toG g0 =
          ∑ i : Fin (2 ^ rPoint.size),
            (FieldModel.toNat ((foldGenScalars z us (batchInvert us))[i.val]'(by
              rw [foldGenScalars_size, batchInvert_size, min_self, hu]; exact i.isLt))) •
              M.toG (gens[i.val]'(by omega))) ∧
      (∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hu : us.size = rPoint.size),
        let uInvs := batchInvert us
        (FieldModel.toNat c) • ((FieldModel.toNat a0) • M.toG g0 + (FieldModel.toNat (a0 * b0)) • M.toG uScaled +
            (FieldModel.toNat rAFinal) • M.toG ckH) + M.toG proof.rSchnorr =
          (FieldModel.toNat proof.z1) • M.toG g0 + (FieldModel.toNat (proof.z1 * b0)) • M.toG uScaled +
            (FieldModel.toNat proof.z2) • M.toG ckH ∧
        (FieldModel.toNat c) • (M.toG C + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • M.toG U)) +
          (∑ t : Fin rPoint.size,
            ((FieldModel.toNat (c * (us[t.val]'(hu.symm ▸ t.isLt) * us[t.val]'(hu.symm ▸ t.isLt)))) •
                M.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
             (FieldModel.toNat (c * (uInvs[t.val]'(by rw [batchInvert_size, hu]; exact t.isLt) *
                  uInvs[t.val]'(by rw [batchInvert_size, hu]; exact t.isLt)))) •
                M.toG (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
          M.toG proof.rSchnorr =
          (∑ i : Fin (2 ^ rPoint.size),
            (FieldModel.toNat ((foldGenScalars proof.z1 us uInvs)[i.val]'(by
              rw [foldGenScalars_size, batchInvert_size, min_self, hu]; exact i.isLt))) •
              M.toG (gens[i.val]'(by omega))) +
          (FieldModel.toNat (proof.z1 * b0)) • ((FieldModel.toNat w) • M.toG U) +
          (FieldModel.toNat proof.z2) • M.toG ckH) := by
  let tf0 : TranscriptField Scalar :=
    { toPrimeField := Fp.fieldModelToPrimeField Scalar,
      absorb := abs, absorbArray := absArr, squeeze := sq, squeezeNonZero := sqNZ,
      inv2 := i2, inv6 := i6 }
  let k := rPoint.size
  let tr1 := M.ops.absorbPoint tr "ipa_U" U
  let tr2 := M.ops.absorbPoint tr1 "ipa_C" C
  let tr3 := absArr tr2 "ipa_r" rPoint
  let tr4 := abs tr3 "ipa_v" vEval
  let sqW := sqNZ tr4 "ipa_u_scale"
  let w := sqW.1
  let tr5 := sqW.2
  have hw_nz : w ≠ 0 := hsqNZ tr4 "ipa_u_scale"
  let uScaled := M.ops.jacToAffine (M.ops.affineScalarMul U w)
  have huScaled_on : M.ops.affineIsOnCurve uScaled = true :=
    M.jacToAffine_onCurve _ (M.affineScalarMul_onCurve U w hU_on)
  have huScaled_G : M.toG uScaled = (FieldModel.toNat w) • M.toG U := by
    dsimp only [uScaled]
    rw [M.jacToAffine_toG _ (M.affineScalarMul_onCurve U w hU_on), M.affineScalarMul_toG U w hU_on]
  let b := EqPoly.evals rPoint
  let g := gens.extract 0 (2 ^ k)
  have hb_sz : b.size = 2 ^ k := by
    change (EqPoly.evalsFrom rPoint 0).size = 2 ^ rPoint.size
    rw [evalsFrom_size_ipa rPoint 0, Nat.sub_zero]
  have hg_sz : g.size = 2 ^ k := by
    dsimp only [g, k]
    simp only [Array.size_extract]; omega
  have hg_sz' : g.size = 2 ^ rPoint.size := hg_sz
  have hg_on : ∀ i (hi : i < g.size), M.ops.affineIsOnCurve g[i] = true := by
    intro i hi
    simp only [g, Array.getElem_extract, Nat.zero_add]
    exact hgens_on i (by omega)
  have hcap : Array.emptyWithCapacity k = (#[] : Array Affine) := Array.toList_inj.mp rfl
  have hcapS : Array.emptyWithCapacity k = (#[] : Array Scalar) := Array.toList_inj.mp rfl
  obtain ⟨ls, rs, us, aFinal, bFinal, gFinal, rAFinal, tr6,
    hprove_loop, hrep_loop, hls_sz, hrs_sz, hus_sz, haF_sz, hbF_sz, hgF_sz,
    htail_props, hgF_on, halg_loop, hgen_loop, hb_loop⟩ :=
    proveRoundsLoop_spec_aux M abs absArr sq sqNZ i2 i6 hsqNZ side uScaled ckH rand k
      huScaled_on hckH k 0 (Nat.sub_zero k).symm (Nat.zero_le k) hmax tr5 a b g rA
      #[] #[] #[] ha_sz hb_sz hg_sz rfl rfl rfl hg_on
  simp only [Array.empty_append] at hprove_loop hrep_loop
  let a0 := aFinal[0]'(by omega)
  let b0 := bFinal[0]'(by omega)
  let g0 := gFinal[0]'(by omega)
  have hg0_on : M.ops.affineIsOnCurve g0 = true := hgF_on (by omega)
  let g0PlusB0U := M.ops.jacToAffine (M.ops.jacAdd (M.ops.affineToJac g0) (M.ops.affineScalarMul uScaled b0))
  have hg0PlusB0U_on : M.ops.affineIsOnCurve g0PlusB0U = true :=
    M.jacToAffine_onCurve _ (M.jacAdd_onCurve _ _ (M.affineToJac_onCurve g0 hg0_on)
      (M.affineScalarMul_onCurve uScaled b0 huScaled_on))
  have hg0PlusB0U_G : M.toG g0PlusB0U = M.toG g0 + (FieldModel.toNat b0) • M.toG uScaled := by
    dsimp only [g0PlusB0U]
    rw [M.jacToAffine_toG _ (M.jacAdd_onCurve _ _ (M.affineToJac_onCurve g0 hg0_on)
        (M.affineScalarMul_onCurve uScaled b0 huScaled_on)),
      M.jacAdd_toG _ _ (M.affineToJac_onCurve g0 hg0_on) (M.affineScalarMul_onCurve uScaled b0 huScaled_on),
      M.affineToJac_toG g0 hg0_on, M.affineScalarMul_toG uScaled b0 huScaled_on]
  let rSchnorr := M.ops.jacToAffine
    (M.ops.jacAdd (M.ops.affineScalarMul g0PlusB0U rand.schnorrD) (M.ops.affineScalarMul ckH rand.schnorrS))
  have hrSchnorr_on : M.ops.affineIsOnCurve rSchnorr = true :=
    M.jacToAffine_onCurve _ (M.jacAdd_onCurve _ _
      (M.affineScalarMul_onCurve g0PlusB0U rand.schnorrD hg0PlusB0U_on)
      (M.affineScalarMul_onCurve ckH rand.schnorrS hckH))
  have hrSchnorr_G : M.toG rSchnorr =
      (FieldModel.toNat rand.schnorrD) • M.toG g0 +
      (FieldModel.toNat (rand.schnorrD * b0)) • M.toG uScaled +
      (FieldModel.toNat rand.schnorrS) • M.toG ckH := by
    dsimp only [rSchnorr]
    rw [M.jacToAffine_toG _ (M.jacAdd_onCurve _ _
        (M.affineScalarMul_onCurve g0PlusB0U rand.schnorrD hg0PlusB0U_on)
        (M.affineScalarMul_onCurve ckH rand.schnorrS hckH)),
      M.jacAdd_toG _ _ (M.affineScalarMul_onCurve g0PlusB0U rand.schnorrD hg0PlusB0U_on)
        (M.affineScalarMul_onCurve ckH rand.schnorrS hckH),
      M.affineScalarMul_toG g0PlusB0U rand.schnorrD hg0PlusB0U_on,
      M.affineScalarMul_toG ckH rand.schnorrS hckH,
      hg0PlusB0U_G, smul_add, toNat_mul_smul_ipa M.order_dvd]
  let tr7 := M.ops.absorbPoint tr6 "ipa_schnorr" rSchnorr
  let sqC := sq tr7 "ipa_schnorr"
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
  have hprove_ok : @IPACore.proveWith Affine Jacobian Scalar tf0 M.ops side deriveU? gens ckH tr C rPoint vEval a rA rand =
      Except.ok (proof, tr8) := by
    unfold IPACore.proveWith
    have hk0 : (rPoint.size == 0) = false := beq_false_of_ne (by omega)
    have hk62 : ¬ rPoint.size > 62 := by omega
    have ha_chk : (a.size != 2 ^ rPoint.size) = false := by simp [ha_sz]
    have hgens_chk : ¬ 2 ^ rPoint.size > gens.size := by omega
    have hckH_chk : (!M.ops.affineIsOnCurve ckH) = false := by simp [hckH]
    have hw_beq := tf_beq_zero_eq_false_mk abs absArr sq sqNZ i2 i6 hw_nz
    simp only [hk0, Bool.false_eq_true, ↓reduceIte, hk62, ha_chk, hgens_chk, hU, hckH_chk]
    have hpairW : sqNZ tr4 "ipa_u_scale" = (w, tr5) := Prod.mk.eta.symm
    change (match sqNZ tr4 "ipa_u_scale" with
      | (w', tr5') =>
        if (w' == 0) = true then _ else _) = _
    rw [hpairW]
    dsimp only
    rw [hw_beq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (do
      let __x ← @IPACore.proveRoundsLoop Affine Jacobian Scalar tf0 M.ops uScaled ckH rand k 0 tr5 a b g rA
        (Array.emptyWithCapacity k) (Array.emptyWithCapacity k)
      match __x with
      | (ls, rs, aFinal, bFinal, gFinal, rAFinal, tr6) =>
        if ha : 0 < aFinal.size then
          if hb : 0 < bFinal.size then
            if hg : 0 < gFinal.size then
              have a0 := aFinal[0]
              have b0 := bFinal[0]
              have g0 := gFinal[0]
              have g0PlusB0U := M.ops.jacToAffine (M.ops.jacAdd (M.ops.affineToJac g0) (M.ops.affineScalarMul uScaled b0))
              have rSchnorr := M.ops.jacToAffine
                (M.ops.jacAdd (M.ops.affineScalarMul g0PlusB0U rand.schnorrD) (M.ops.affineScalarMul ckH rand.schnorrS))
              have tr7 := M.ops.absorbPoint tr6 "ipa_schnorr" rSchnorr
              match sq tr7 "ipa_schnorr" with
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
    have hpairC : sq tr7 "ipa_schnorr" = (c, tr8) := Prod.mk.eta.symm
    rw [hpairC]
    rfl
  have hrep_ok : @IPACore.replayVerifyTranscript Affine Scalar tf0 M.ops.absorbPoint side tr U C rPoint vEval proof =
      Except.ok (w, us, c, tr8) := by
    unfold IPACore.replayVerifyTranscript
    have hw_beq := tf_beq_zero_eq_false_mk abs absArr sq sqNZ i2 i6 hw_nz
    have hpairW : sqNZ tr4 "ipa_u_scale" = (w, tr5) := Prod.mk.eta.symm
    change (match sqNZ tr4 "ipa_u_scale" with
      | (w', tr5') =>
        if (w' == 0) = true then _ else _) = _
    rw [hpairW]
    dsimp only
    rw [hw_beq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (do
      let __x ← @IPACore.replayRoundsLoop Affine Scalar tf0 M.ops.absorbPoint side ls rs 0 tr5
        (Array.emptyWithCapacity ls.size)
      match __x with
      | (us, tr6) =>
        let tr7 := M.ops.absorbPoint tr6 "ipa_schnorr" rSchnorr
        match sq tr7 "ipa_schnorr" with
        | (c, tr') => pure (w, us, c, tr')) = Except.ok (w, us, c, tr8)
    have hcapL : Array.emptyWithCapacity ls.size = (#[] : Array Scalar) := Array.toList_inj.mp rfl
    rw [hcapL, hrep_loop]
    simp only [Bind.bind, Except.bind]
    have hpairC : sq tr7 "ipa_schnorr" = (c, tr8) := Prod.mk.eta.symm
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
        (FieldModel.toNat c) • ((FieldModel.toNat a0) • M.toG g0 + (FieldModel.toNat (a0 * b0)) • M.toG uScaled +
            (FieldModel.toNat rAFinal) • M.toG ckH) + M.toG proof.rSchnorr =
          (FieldModel.toNat proof.z1) • M.toG g0 + (FieldModel.toNat (proof.z1 * b0)) • M.toG uScaled +
            (FieldModel.toNat proof.z2) • M.toG ckH := by
      have h1 : (FieldModel.toNat proof.z1) • M.toG g0 =
          (FieldModel.toNat c) • ((FieldModel.toNat a0) • M.toG g0) + (FieldModel.toNat rand.schnorrD) • M.toG g0 := by
        change (FieldModel.toNat (c * a0 + rand.schnorrD)) • M.toG g0 = _
        rw [toNat_add_smul_ipa M.order_dvd, toNat_mul_smul_ipa M.order_dvd]
      have h2 : (FieldModel.toNat (proof.z1 * b0)) • M.toG uScaled =
          (FieldModel.toNat c) • ((FieldModel.toNat (a0 * b0)) • M.toG uScaled) +
            (FieldModel.toNat (rand.schnorrD * b0)) • M.toG uScaled := by
        change (FieldModel.toNat ((c * a0 + rand.schnorrD) * b0)) • M.toG uScaled = _
        have hmul : (c * a0 + rand.schnorrD) * b0 = c * (a0 * b0) + rand.schnorrD * b0 := by ring
        rw [hmul, toNat_add_smul_ipa M.order_dvd, toNat_mul_smul_ipa M.order_dvd]
      have h3 : (FieldModel.toNat proof.z2) • M.toG ckH =
          (FieldModel.toNat c) • ((FieldModel.toNat rAFinal) • M.toG ckH) + (FieldModel.toNat rand.schnorrS) • M.toG ckH := by
        change (FieldModel.toNat (c * rAFinal + rand.schnorrS)) • M.toG ckH = _
        rw [toNat_add_smul_ipa M.order_dvd, toNat_mul_smul_ipa M.order_dvd]
      change _ + M.toG rSchnorr = _
      rw [hrSchnorr_G, h1, h2, h3, smul_add, smul_add]
      abel
    refine ⟨hschnorr_eq, ?_⟩
    have hP_final :
        (FieldModel.toNat a0) • M.toG g0 + (FieldModel.toNat (a0 * b0)) • M.toG uScaled +
            (FieldModel.toNat rAFinal) • M.toG ckH =
          (M.toG C + (FieldModel.toNat vEval) • M.toG uScaled) +
            ∑ t : Fin k,
              ((FieldModel.toNat (us[t.val]'(hus_sz.symm ▸ t.isLt) * us[t.val]'(hus_sz.symm ▸ t.isLt))) •
                  M.toG (ls[t.val]'(hls_sz.symm ▸ t.isLt)) +
               (FieldModel.toNat ((us[t.val]'(hus_sz.symm ▸ t.isLt))⁻¹ * (us[t.val]'(hus_sz.symm ▸ t.isLt))⁻¹)) •
                  M.toG (rs[t.val]'(hrs_sz.symm ▸ t.isLt))) := by
      have hhalg := halg_loop (by omega) (by omega) (by omega) hls_sz hrs_sz hus_sz
      have hinit_sum :
          (∑ i : Fin (2 ^ k),
            (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) • M.toG (g[i.val]'(hg_sz.symm ▸ i.isLt))) +
            (FieldModel.toNat (MLE.innerProd a b)) • M.toG uScaled +
            (FieldModel.toNat rA) • M.toG ckH =
          M.toG C + (FieldModel.toNat vEval) • M.toG uScaled := by
        have hg_sum :
            (∑ i : Fin (2 ^ k),
              (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) • M.toG (g[i.val]'(hg_sz.symm ▸ i.isLt))) =
            ∑ i : Fin (2 ^ k),
              (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) •
                M.toG (gens[i.val]'(by omega)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hg_i : g[i.val]'(hg_sz.symm ▸ i.isLt) =
              gens[i.val]'(by omega) := by
            simp [g, Array.getElem_extract]
          rw [hg_i]
        rw [hg_sum, ← hv_eq, hC_open]
        abel
      rw [hhalg, hinit_sum]
    have hc_dist :
        (FieldModel.toNat c) • ((M.toG C + (FieldModel.toNat vEval) • M.toG uScaled) +
            ∑ t : Fin k,
              ((FieldModel.toNat (us[t.val]'(hus_sz.symm ▸ t.isLt) * us[t.val]'(hus_sz.symm ▸ t.isLt))) •
                  M.toG (ls[t.val]'(hls_sz.symm ▸ t.isLt)) +
               (FieldModel.toNat ((us[t.val]'(hus_sz.symm ▸ t.isLt))⁻¹ * (us[t.val]'(hus_sz.symm ▸ t.isLt))⁻¹)) •
                  M.toG (rs[t.val]'(hrs_sz.symm ▸ t.isLt)))) =
          (FieldModel.toNat c) • (M.toG C + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • M.toG U)) +
          ∑ t : Fin rPoint.size,
            ((FieldModel.toNat (c * (us[t.val]'(hu.symm ▸ t.isLt) * us[t.val]'(hu.symm ▸ t.isLt)))) •
                M.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
             (FieldModel.toNat (c * ((batchInvert us)[t.val]'(by rw [batchInvert_size, hu]; exact t.isLt) *
                  (batchInvert us)[t.val]'(by rw [batchInvert_size, hu]; exact t.isLt)))) •
                M.toG (proof.R[t.val]'(hR.symm ▸ t.isLt))) := by
      rw [smul_add, huScaled_G, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have huInv_t : (batchInvert us)[t.val]'(by rw [batchInvert_size, hu]; exact t.isLt) =
          (us[t.val]'(hu.symm ▸ t.isLt))⁻¹ := by
        simp only [huInvs_eq, Array.getElem_map]
      rw [huInv_t, smul_add, ← toNat_mul_smul_ipa M.order_dvd, ← toNat_mul_smul_ipa M.order_dvd]
    have hg0_fold :
        (FieldModel.toNat proof.z1) • M.toG g0 =
          ∑ i : Fin (2 ^ rPoint.size),
            (FieldModel.toNat ((foldGenScalars proof.z1 us (batchInvert us))[i.val]'(by
              rw [foldGenScalars_size, batchInvert_size, min_self, hu]; exact i.isLt))) •
              M.toG (gens[i.val]'(by omega)) := by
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
    rw [← hc_dist, ← hP_final, hschnorr_eq, hg0_fold, huScaled_G]

theorem proveWith_complete {Affine Jacobian Scalar G : Type}
    [FieldModel Scalar] [AddCommGroup G]
    (M : IPACoreModel Affine Jacobian Scalar G)
    (side : String) (deriveU? : Option Affine) (U : Affine)
    (hU : deriveU? = some U) (hU_on : M.ops.affineIsOnCurve U = true)
    (gens : Array Affine) (ckH : Affine) (tr : ByteTranscript) (C : Affine)
    (rPoint : Array Scalar) (vEval : Scalar) (a : Array Scalar) (rA : Scalar)
    (rand : @IPARandomness Scalar M.tf.toZero)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ gens.size)
    (hmax : 2 ^ rPoint.size ≤ M.maxLen)
    (hgens_on : ∀ i (hi : i < 2 ^ rPoint.size), M.ops.affineIsOnCurve (gens[i]'(by omega)) = true)
    (hckH : M.ops.affineIsOnCurve ckH = true)
    (hC_on : M.ops.affineIsOnCurve C = true)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint))
    (hC_open : M.toG C =
      ∑ i : Fin (2 ^ rPoint.size),
        (FieldModel.toNat (a[i.val]'(ha_sz.symm ▸ i.isLt))) • M.toG (gens[i.val]'(by omega)) +
      (FieldModel.toNat rA) • M.toG ckH) :
    let tr1 := M.ops.absorbPoint tr "ipa_U" U
    let tr2 := M.ops.absorbPoint tr1 "ipa_C" C
    let tr3 := M.tf.absorbArray tr2 "ipa_r" rPoint
    let tr4 := M.tf.absorb tr3 "ipa_v" vEval
    let (w, _) := M.tf.squeezeNonZero tr4 "ipa_u_scale"
    let uScaled := M.ops.jacToAffine (M.ops.affineScalarMul U w)
    ∃ (proof : IPAProof Affine Scalar) (trOut : ByteTranscript) (us : Array Scalar)
      (c a0 b0 rAFinal : Scalar) (g0 : Affine),
      @IPACore.proveWith Affine Jacobian Scalar M.tf M.ops side deriveU? gens ckH tr C rPoint vEval a rA rand =
        Except.ok (proof, trOut) ∧
      @IPACore.replayVerifyTranscript Affine Scalar M.tf M.ops.absorbPoint side tr U C rPoint vEval proof =
        Except.ok (w, us, c, trOut) ∧
      proof.L.size = rPoint.size ∧
      proof.R.size = rPoint.size ∧
      us.size = rPoint.size ∧
      (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size) (hR : i < proof.R.size) (hu : i < us.size),
        M.ops.affineIsOnCurve proof.L[i] = true ∧
        M.ops.affineIsOnCurve proof.R[i] = true ∧
        us[i] ≠ 0) ∧
      M.ops.affineIsOnCurve proof.rSchnorr = true ∧
      M.ops.affineIsOnCurve g0 = true ∧
      b0 = computeFinalB rPoint us (batchInvert us) ∧
      proof.z1 = c * a0 + @IPARandomness.schnorrD Scalar M.tf.toZero rand ∧
      proof.z2 = c * rAFinal + @IPARandomness.schnorrS Scalar M.tf.toZero rand ∧
      M.toG uScaled = (FieldModel.toNat w) • M.toG U ∧
      (∀ (z : Scalar) (hu : us.size = rPoint.size),
        (FieldModel.toNat z) • M.toG g0 =
          ∑ i : Fin (2 ^ rPoint.size),
            (FieldModel.toNat ((foldGenScalars z us (batchInvert us))[i.val]'(by
              rw [foldGenScalars_size, batchInvert_size, min_self, hu]; exact i.isLt))) •
              M.toG (gens[i.val]'(by omega))) ∧
      (∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hu : us.size = rPoint.size),
        let uInvs := batchInvert us
        (FieldModel.toNat c) • ((FieldModel.toNat a0) • M.toG g0 + (FieldModel.toNat (a0 * b0)) • M.toG uScaled +
            (FieldModel.toNat rAFinal) • M.toG ckH) + M.toG proof.rSchnorr =
          (FieldModel.toNat proof.z1) • M.toG g0 + (FieldModel.toNat (proof.z1 * b0)) • M.toG uScaled +
            (FieldModel.toNat proof.z2) • M.toG ckH ∧
        (FieldModel.toNat c) • (M.toG C + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • M.toG U)) +
          (∑ t : Fin rPoint.size,
            ((FieldModel.toNat (c * (us[t.val]'(hu.symm ▸ t.isLt) * us[t.val]'(hu.symm ▸ t.isLt)))) •
                M.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
             (FieldModel.toNat (c * (uInvs[t.val]'(by rw [batchInvert_size, hu]; exact t.isLt) *
                  uInvs[t.val]'(by rw [batchInvert_size, hu]; exact t.isLt)))) •
                M.toG (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
          M.toG proof.rSchnorr =
          (∑ i : Fin (2 ^ rPoint.size),
            (FieldModel.toNat ((foldGenScalars proof.z1 us uInvs)[i.val]'(by
              rw [foldGenScalars_size, batchInvert_size, min_self, hu]; exact i.isLt))) •
              M.toG (gens[i.val]'(by omega))) +
          (FieldModel.toNat (proof.z1 * b0)) • ((FieldModel.toNat w) • M.toG U) +
          (FieldModel.toNat proof.z2) • M.toG ckH) := by
  revert rand
  rcases htf : M.tf with @⟨pf, abs, absArr, sq, sqNZ, i2, i6⟩
  have hpf : pf = Fp.fieldModelToPrimeField Scalar := by
    have h := M.primeField_eq; rw [htf] at h; exact h
  have hsqNZ : ∀ tr label, (sqNZ tr label).1 ≠ 0 := by
    intro tr' label
    have h := M.squeezeNonZero_ne_zero tr' label
    rw [htf] at h
    exact h
  rw [hpf]
  intro rand
  exact proveWith_complete_aux M abs absArr sq sqNZ i2 i6 hsqNZ side deriveU? U hU hU_on
    gens ckH tr C rPoint vEval a rA rand hk_pos hk_le ha_sz hgens_le hmax hgens_on hckH hC_on
    hv_eq hC_open

private theorem of_if_bool_throw_ok {α : Type} (c : Bool) (msg : String)
    (k : Unit → Except String α) (r : α)
    (h : (if c = true then (do let __r ← (throw msg : Except String Unit); k __r) else k ()) = Except.ok r) :
    c = false ∧ k () = Except.ok r := by
  cases c
  · exact ⟨rfl, h⟩
  · simp [Bind.bind, Except.bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at h

private theorem of_if_prop_throw_ok {α : Type} (P : Prop) [Decidable P] (msg : String)
    (k : Unit → Except String α) (r : α)
    (h : (if P then (do let __r ← (throw msg : Except String Unit); k __r) else k ()) = Except.ok r) :
    ¬ P ∧ k () = Except.ok r := by
  by_cases hp : P
  · simp [hp, Bind.bind, Except.bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at h
  · exact ⟨hp, by simp only [hp, ↓reduceIte] at h; exact h⟩

private theorem of_if_last_throw_ok (c : Bool) (msg : String)
    (tr' trOut : ByteTranscript)
    (h : (if c = true then (do let __r ← (throw msg : Except String Unit); pure tr') else pure tr') =
      Except.ok trOut) :
    c = false ∧ tr' = trOut := by
  cases c
  · exact ⟨rfl, by simpa [Pure.pure, Except.pure] using h⟩
  · simp [Bind.bind, Except.bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at h

private theorem if_bool_false_eq {α : Type} {c : Bool} (hc : c = false) (t f : α) :
    (if c = true then t else f) = f := by
  rw [hc]; simp

private theorem if_prop_false_eq {α : Type} {P : Prop} [Decidable P] (hp : ¬ P) (t f : α) :
    (if P then t else f) = f := by
  simp [hp]

private theorem if_not_bang_eq {α : Type} {b : Bool} (hb : b = true) (t f : α) :
    (if (!b) = true then t else f) = f := by
  rw [hb]; simp

private theorem verifyWith_lhs_rhs_G {Affine Jacobian Scalar G : Type}
    [FieldModel Scalar] [AddCommGroup G]
    (M : IPACoreModel Affine Jacobian Scalar G)
    (ckH U C : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (w c : Scalar) (us : Array Scalar) (gAcc : Jacobian)
    (hU_on : M.ops.affineIsOnCurve U = true)
    (hck_on : M.ops.affineIsOnCurve ckH = true)
    (hC_on : M.ops.affineIsOnCurve C = true)
    (hrS_on : M.ops.affineIsOnCurve proof.rSchnorr = true)
    (hL : proof.L.size = rPoint.size)
    (hR : proof.R.size = rPoint.size)
    (hus : us.size = rPoint.size)
    (hL_on : ∀ i (_hi : i < rPoint.size) (hLi : i < proof.L.size), M.ops.affineIsOnCurve proof.L[i] = true)
    (hR_on : ∀ i (_hi : i < rPoint.size) (hRi : i < proof.R.size), M.ops.affineIsOnCurve proof.R[i] = true)
    (hgAcc_on : M.isOnJac gAcc) :
    let uInvs := batchInvert us
    let b0 := computeFinalB rPoint us uInvs
    let uScaled := M.ops.jacToAffine (M.ops.affineScalarMul U w)
    let lhsBase := M.ops.jacAdd (M.ops.affineScalarMul C c) (M.ops.affineScalarMul uScaled (c * vEval))
    let lhs := M.ops.jacAdd (IPACore.verifyLhsLoop M.ops proof.L proof.R us uInvs c 0 lhsBase)
      (M.ops.affineToJac proof.rSchnorr)
    let rhs := M.ops.jacAdd (M.ops.jacAdd gAcc (M.ops.affineScalarMul uScaled (proof.z1 * b0)))
      (M.ops.affineScalarMul ckH proof.z2)
    M.isOnJac lhs ∧
    M.isOnJac rhs ∧
    M.toGJ lhs =
      (FieldModel.toNat c) • (M.toG C + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • M.toG U)) +
      ∑ t : Fin rPoint.size,
        ((FieldModel.toNat (c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt)))) •
            M.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
         (FieldModel.toNat (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
              uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt)))) •
            M.toG (proof.R[t.val]'(hR.symm ▸ t.isLt))) +
      M.toG proof.rSchnorr ∧
    M.toGJ rhs =
      M.toGJ gAcc + (FieldModel.toNat (proof.z1 * b0)) • ((FieldModel.toNat w) • M.toG U) +
        (FieldModel.toNat proof.z2) • M.toG ckH := by
  intro uInvs b0 uScaled lhsBase lhs rhs
  have huInvs_sz : uInvs.size = rPoint.size := by
    dsimp only [uInvs]; rw [batchInvert_size, hus]
  have huScaled_on : M.ops.affineIsOnCurve uScaled = true :=
    M.jacToAffine_onCurve _ (M.affineScalarMul_onCurve U w hU_on)
  have huScaled_G : M.toG uScaled = (FieldModel.toNat w) • M.toG U := by
    dsimp only [uScaled]
    rw [M.jacToAffine_toG _ (M.affineScalarMul_onCurve U w hU_on),
      M.affineScalarMul_toG U w hU_on]
  have hlhsBase_on : M.isOnJac lhsBase :=
    M.jacAdd_onCurve _ _ (M.affineScalarMul_onCurve C c hC_on)
      (M.affineScalarMul_onCurve uScaled (c * vEval) huScaled_on)
  have hlhsBase_G : M.toGJ lhsBase =
      (FieldModel.toNat c) • (M.toG C + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • M.toG U)) := by
    dsimp only [lhsBase]
    rw [M.jacAdd_toG _ _ (M.affineScalarMul_onCurve C c hC_on)
        (M.affineScalarMul_onCurve uScaled (c * vEval) huScaled_on),
      M.affineScalarMul_toG C c hC_on,
      M.affineScalarMul_toG uScaled (c * vEval) huScaled_on,
      huScaled_G, toNat_mul_smul_ipa M.order_dvd, smul_add]
  obtain ⟨hloop_on, hloop_G⟩ := verifyLhsLoop_spec M proof.L proof.R us uInvs c
    hL hR hus huInvs_sz
    (fun i hi => hL_on i hi (hL.symm ▸ hi))
    (fun i hi => hR_on i hi (hR.symm ▸ hi))
    rPoint.size 0 (Nat.sub_zero _).symm (Nat.zero_le _) lhsBase hlhsBase_on
  have hlhs_on : M.isOnJac lhs :=
    M.jacAdd_onCurve _ _ hloop_on (M.affineToJac_onCurve _ hrS_on)
  have hrhs_on : M.isOnJac rhs :=
    M.jacAdd_onCurve _ _
      (M.jacAdd_onCurve _ _ hgAcc_on
        (M.affineScalarMul_onCurve uScaled (proof.z1 * b0) huScaled_on))
      (M.affineScalarMul_onCurve ckH proof.z2 hck_on)
  refine ⟨hlhs_on, hrhs_on, ?_, ?_⟩
  · dsimp only [lhs]
    rw [M.jacAdd_toG _ _ hloop_on (M.affineToJac_onCurve _ hrS_on),
      M.affineToJac_toG _ hrS_on, hloop_G, hlhsBase_G]
    simp only [Nat.zero_add]
  · dsimp only [rhs]
    rw [M.jacAdd_toG _ _
        (M.jacAdd_onCurve _ _ hgAcc_on
          (M.affineScalarMul_onCurve uScaled (proof.z1 * b0) huScaled_on))
        (M.affineScalarMul_onCurve ckH proof.z2 hck_on),
      M.jacAdd_toG _ _ hgAcc_on
        (M.affineScalarMul_onCurve uScaled (proof.z1 * b0) huScaled_on),
      M.affineScalarMul_toG uScaled (proof.z1 * b0) huScaled_on,
      M.affineScalarMul_toG ckH proof.z2 hck_on, huScaled_G]

private theorem verifyWith_eq_ok_iff_aux {Affine Jacobian Scalar G : Type}
    [FieldModel Scalar] [AddCommGroup G]
    (M : IPACoreModel Affine Jacobian Scalar G)
    (abs : ByteTranscript → String → Scalar → ByteTranscript)
    (absArr : ByteTranscript → String → Array Scalar → ByteTranscript)
    (sq sqNZ : ByteTranscript → String → Scalar × ByteTranscript) (i2 i6 : Scalar)
    (hsqNZ : ∀ tr label, (sqNZ tr label).1 ≠ 0)
    (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ByteTranscript) (C : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (trOut : ByteTranscript)
    (hcommit_ok : ∀ s' : Array Scalar, s'.size = 2 ^ rPoint.size → 2 ^ rPoint.size ≤ gensCount →
      ∃ gAcc, commitChecked s' = Except.ok gAcc ∧ M.isOnJac gAcc) :
    let tf0 : TranscriptField Scalar :=
      { toPrimeField := Fp.fieldModelToPrimeField Scalar,
        absorb := abs, absorbArray := absArr, squeeze := sq, squeezeNonZero := sqNZ,
        inv2 := i2, inv6 := i6 }
    (@IPACore.verifyWith Affine Jacobian Scalar tf0 M.ops side deriveU? gensCount ckH commitChecked tr C rPoint vEval proof =
      Except.ok trOut) ↔
      1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ gensCount ∧
      proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
      (∃ U, deriveU? = some U ∧
        M.ops.affineIsOnCurve U = true ∧
        M.ops.affineIsOnCurve ckH = true ∧
        M.ops.affineIsOnCurve C = true ∧
        M.ops.affineIsOnCurve proof.rSchnorr = true ∧
        (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), M.ops.affineIsOnCurve proof.L[i] = true) ∧
        (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), M.ops.affineIsOnCurve proof.R[i] = true) ∧
        ∃ (w : Scalar) (us : Array Scalar) (c : Scalar) (gAcc : Jacobian),
          @IPACore.replayVerifyTranscript Affine Scalar tf0 M.ops.absorbPoint side tr U C rPoint vEval proof =
            Except.ok (w, us, c, trOut) ∧
          us.size = rPoint.size ∧
          commitChecked (foldGenScalars proof.z1 us (batchInvert us)) = Except.ok gAcc ∧
          ∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
            let uInvs := batchInvert us
            let b0 := computeFinalB rPoint us uInvs
            (FieldModel.toNat c) • (M.toG C + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • M.toG U)) +
              (∑ t : Fin rPoint.size,
                ((FieldModel.toNat (c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt)))) •
                    M.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
                 (FieldModel.toNat (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
                      uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt)))) •
                    M.toG (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
              M.toG proof.rSchnorr =
              M.toGJ gAcc + (FieldModel.toNat (proof.z1 * b0)) • ((FieldModel.toNat w) • M.toG U) +
                (FieldModel.toNat proof.z2) • M.toG ckH) := by
  let tf0 : TranscriptField Scalar :=
    { toPrimeField := Fp.fieldModelToPrimeField Scalar,
      absorb := abs, absorbArray := absArr, squeeze := sq, squeezeNonZero := sqNZ,
      inv2 := i2, inv6 := i6 }
  let M' : IPACoreModel Affine Jacobian Scalar G :=
    { M with tf := tf0, primeField_eq := rfl, squeezeNonZero_ne_zero := hsqNZ }
  constructor
  · intro hv
    unfold IPACore.verifyWith at hv
    obtain ⟨hk0, hv⟩ := of_if_bool_throw_ok _ _ _ _ hv
    have hk_pos : 1 ≤ rPoint.size := by
      have : rPoint.size ≠ 0 := by simpa [beq_eq_false_iff_ne] using hk0
      omega
    obtain ⟨hk62, hv⟩ := of_if_prop_throw_ok _ _ _ _ hv
    have hk_le : rPoint.size ≤ 62 := by omega
    obtain ⟨hgens, hv⟩ := of_if_prop_throw_ok _ _ _ _ hv
    have hgens_le : 2 ^ rPoint.size ≤ gensCount := by omega
    obtain ⟨hLsz, hv⟩ := of_if_bool_throw_ok _ _ _ _ hv
    have hL : proof.L.size = rPoint.size := by simpa [bne_eq_false_iff_eq] using hLsz
    obtain ⟨hRsz, hv⟩ := of_if_bool_throw_ok _ _ _ _ hv
    have hR : proof.R.size = rPoint.size := by simpa [bne_eq_false_iff_eq] using hRsz
    cases hU : deriveU? with
    | none =>
        rw [hU] at hv
        cases hv
    | some U =>
        rw [hU] at hv
        dsimp only at hv
        obtain ⟨hUon, hv⟩ := of_if_bool_throw_ok _ _ _ _ hv
        have hU_on : M.ops.affineIsOnCurve U = true := by simpa using hUon
        obtain ⟨hckon, hv⟩ := of_if_bool_throw_ok _ _ _ _ hv
        have hck_on : M.ops.affineIsOnCurve ckH = true := by simpa using hckon
        obtain ⟨hCon, hv⟩ := of_if_bool_throw_ok _ _ _ _ hv
        have hC_on : M.ops.affineIsOnCurve C = true := by simpa using hCon
        obtain ⟨hrSon, hv⟩ := of_if_bool_throw_ok _ _ _ _ hv
        have hrS_on : M.ops.affineIsOnCurve proof.rSchnorr = true := by simpa using hrSon
        obtain ⟨hLall, hv⟩ := of_if_bool_throw_ok _ _ _ _ hv
        have hL_all : proof.L.all M.ops.affineIsOnCurve = true := by simpa using hLall
        have hL_on : ∀ i (_hi : i < rPoint.size) (hLi : i < proof.L.size),
            M.ops.affineIsOnCurve proof.L[i] = true := fun i _ hLi =>
          (Array.all_eq_true.mp hL_all) i hLi
        obtain ⟨hRall, hv⟩ := of_if_bool_throw_ok _ _ _ _ hv
        have hR_all : proof.R.all M.ops.affineIsOnCurve = true := by simpa using hRall
        have hR_on : ∀ i (_hi : i < rPoint.size) (hRi : i < proof.R.size),
            M.ops.affineIsOnCurve proof.R[i] = true := fun i _ hRi =>
          (Array.all_eq_true.mp hR_all) i hRi
        obtain ⟨w, us, c, tr', hrep, _hw_nz, hus_szL, _hus_nz⟩ :=
          replayVerifyTranscript_spec M' side tr U C rPoint vEval proof (hL.trans hR.symm)
        have hus_sz : us.size = rPoint.size := hus_szL.trans hL
        have hrep0 : @IPACore.replayVerifyTranscript Affine Scalar tf0 M.ops.absorbPoint
            side tr U C rPoint vEval proof = Except.ok (w, us, c, tr') := hrep
        rw [hrep0] at hv
        dsimp only [Bind.bind, Except.bind] at hv
        let uInvs := batchInvert us
        let b0 := computeFinalB rPoint us uInvs
        let s' := foldGenScalars proof.z1 us uInvs
        have hs'_sz : s'.size = 2 ^ rPoint.size := by
          dsimp only [s']
          rw [foldGenScalars_size, batchInvert_size, min_self, hus_sz]
        obtain ⟨gAcc, hgAcc_ok, hgAcc_on⟩ := hcommit_ok s' hs'_sz hgens_le
        change (commitChecked s' >>= fun gAcc => _) = Except.ok trOut at hv
        rw [hgAcc_ok] at hv
        dsimp only [Bind.bind, Except.bind] at hv
        let uScaled := M.ops.jacToAffine (M.ops.affineScalarMul U w)
        let lhsBase := M.ops.jacAdd (M.ops.affineScalarMul C c) (M.ops.affineScalarMul uScaled (c * vEval))
        let lhs := M.ops.jacAdd (IPACore.verifyLhsLoop M.ops proof.L proof.R us uInvs c 0 lhsBase)
          (M.ops.affineToJac proof.rSchnorr)
        let rhs := M.ops.jacAdd (M.ops.jacAdd gAcc (M.ops.affineScalarMul uScaled (proof.z1 * b0)))
          (M.ops.affineScalarMul ckH proof.z2)
        obtain ⟨heq_cond, htr⟩ := of_if_last_throw_ok _ _ _ _ hv
        have hjac_eq : M.ops.jacEq lhs rhs = true := by simpa using heq_cond
        subst htr
        refine ⟨hk_pos, hk_le, hgens_le, hL, hR, U, rfl, hU_on, hck_on, hC_on, hrS_on,
          hL_on, hR_on, w, us, c, gAcc, hrep0, hus_sz, hgAcc_ok, ?_⟩
        intro hL' hR' hus'
        dsimp only
        obtain ⟨hlhs_on, hrhs_on, hlhs_G, hrhs_G⟩ := verifyWith_lhs_rhs_G M ckH U C rPoint vEval
          proof w c us gAcc hU_on hck_on hC_on hrS_on hL' hR' hus' hL_on hR_on hgAcc_on
        have heq_G := (M.jacEq_iff lhs rhs hlhs_on hrhs_on).mp hjac_eq
        rw [← hlhs_G, ← hrhs_G]
        exact heq_G
  · rintro ⟨hk_pos, hk_le, hgens_le, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
      w, us, c, gAcc, hrep, hus_sz, hgAcc_ok, halg⟩
    have hL_all : proof.L.all M.ops.affineIsOnCurve = true :=
      Array.all_eq_true.mpr fun i hi => hL_on i (by omega) hi
    have hR_all : proof.R.all M.ops.affineIsOnCurve = true :=
      Array.all_eq_true.mpr fun i hi => hR_on i (by omega) hi
    have hk0 : (rPoint.size == 0) = false := beq_false_of_ne (by omega)
    have hk62 : ¬ rPoint.size > 62 := by omega
    have hgens_chk : ¬ 2 ^ rPoint.size > gensCount := by omega
    have hLsz : (proof.L.size != rPoint.size) = false := by simp [hL]
    have hRsz : (proof.R.size != rPoint.size) = false := by simp [hR]
    unfold IPACore.verifyWith
    dsimp (config := { zetaHave := true }) only
    rw [if_bool_false_eq hk0, if_prop_false_eq hk62, if_prop_false_eq hgens_chk,
      if_bool_false_eq hLsz, if_bool_false_eq hRsz, hU]
    dsimp only
    rw [if_not_bang_eq hU_on, if_not_bang_eq hck_on, if_not_bang_eq hC_on,
      if_not_bang_eq hrS_on, if_not_bang_eq hL_all, if_not_bang_eq hR_all, hrep]
    dsimp only [Bind.bind, Except.bind]
    let uInvs := batchInvert us
    let b0 := computeFinalB rPoint us uInvs
    let s' := foldGenScalars proof.z1 us uInvs
    have hs'_sz : s'.size = 2 ^ rPoint.size := by
      dsimp only [s']; rw [foldGenScalars_size, batchInvert_size, min_self, hus_sz]
    obtain ⟨gAcc', hgAcc'_ok, hgAcc'_on⟩ := hcommit_ok s' hs'_sz hgens_le
    have hg_eq : gAcc = gAcc' := by
      have h : Except.ok gAcc = Except.ok gAcc' := hgAcc_ok.symm.trans hgAcc'_ok
      simpa using h
    subst hg_eq
    change (commitChecked s' >>= fun gAcc => _) = Except.ok trOut
    rw [hgAcc_ok]
    dsimp only [Bind.bind, Except.bind]
    let uScaled := M.ops.jacToAffine (M.ops.affineScalarMul U w)
    let lhsBase := M.ops.jacAdd (M.ops.affineScalarMul C c) (M.ops.affineScalarMul uScaled (c * vEval))
    let lhs := M.ops.jacAdd (IPACore.verifyLhsLoop M.ops proof.L proof.R us uInvs c 0 lhsBase)
      (M.ops.affineToJac proof.rSchnorr)
    let rhs := M.ops.jacAdd (M.ops.jacAdd gAcc (M.ops.affineScalarMul uScaled (proof.z1 * b0)))
      (M.ops.affineScalarMul ckH proof.z2)
    obtain ⟨hlhs_on, hrhs_on, hlhs_G, hrhs_G⟩ := verifyWith_lhs_rhs_G M ckH U C rPoint vEval
      proof w c us gAcc hU_on hck_on hC_on hrS_on hL hR hus_sz hL_on hR_on hgAcc'_on
    have hjac_eq : M.ops.jacEq lhs rhs = true :=
      (M.jacEq_iff lhs rhs hlhs_on hrhs_on).mpr (by
        rw [hlhs_G, hrhs_G]
        exact halg hL hR hus_sz)
    rw [if_not_bang_eq hjac_eq]
    rfl

theorem verifyWith_eq_ok_iff {Affine Jacobian Scalar G : Type}
    [FieldModel Scalar] [AddCommGroup G]
    (M : IPACoreModel Affine Jacobian Scalar G)
    (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ByteTranscript) (C : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (trOut : ByteTranscript)
    (hcommit_ok : ∀ s' : Array Scalar, s'.size = 2 ^ rPoint.size → 2 ^ rPoint.size ≤ gensCount →
      ∃ gAcc, commitChecked s' = Except.ok gAcc ∧ M.isOnJac gAcc) :
    (@IPACore.verifyWith Affine Jacobian Scalar M.tf M.ops side deriveU? gensCount ckH commitChecked tr C rPoint vEval proof =
      Except.ok trOut) ↔
      1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ gensCount ∧
      proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
      (∃ U, deriveU? = some U ∧
        M.ops.affineIsOnCurve U = true ∧
        M.ops.affineIsOnCurve ckH = true ∧
        M.ops.affineIsOnCurve C = true ∧
        M.ops.affineIsOnCurve proof.rSchnorr = true ∧
        (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), M.ops.affineIsOnCurve proof.L[i] = true) ∧
        (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), M.ops.affineIsOnCurve proof.R[i] = true) ∧
        ∃ (w : Scalar) (us : Array Scalar) (c : Scalar) (gAcc : Jacobian),
          @IPACore.replayVerifyTranscript Affine Scalar M.tf M.ops.absorbPoint side tr U C rPoint vEval proof =
            Except.ok (w, us, c, trOut) ∧
          us.size = rPoint.size ∧
          commitChecked (foldGenScalars proof.z1 us (batchInvert us)) = Except.ok gAcc ∧
          ∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
            let uInvs := batchInvert us
            let b0 := computeFinalB rPoint us uInvs
            (FieldModel.toNat c) • (M.toG C + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • M.toG U)) +
              (∑ t : Fin rPoint.size,
                ((FieldModel.toNat (c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt)))) •
                    M.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
                 (FieldModel.toNat (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
                      uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt)))) •
                    M.toG (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
              M.toG proof.rSchnorr =
              M.toGJ gAcc + (FieldModel.toNat (proof.z1 * b0)) • ((FieldModel.toNat w) • M.toG U) +
                (FieldModel.toNat proof.z2) • M.toG ckH) := by
  rcases htf : M.tf with @⟨pf, abs, absArr, sq, sqNZ, i2, i6⟩
  have hpf : pf = Fp.fieldModelToPrimeField Scalar := by
    have h := M.primeField_eq; rw [htf] at h; exact h
  have hsqNZ : ∀ tr label, (sqNZ tr label).1 ≠ 0 := by
    intro tr' label
    have h := M.squeezeNonZero_ne_zero tr' label
    rw [htf] at h
    exact h
  rw [hpf]
  exact verifyWith_eq_ok_iff_aux M abs absArr sq sqNZ i2 i6 hsqNZ side deriveU? gensCount ckH
    commitChecked tr C rPoint vEval proof trOut hcommit_ok

theorem verifyWith_toMathlib_of_ok {Affine Jacobian Scalar G : Type}
    [FieldModel Scalar] [AddCommGroup G]
    (M : IPACoreModel Affine Jacobian Scalar G)
    (side : String) (deriveU? : Option Affine) (gensCount : Nat) (ckH : Affine)
    (commitChecked : Array Scalar → Except String Jacobian)
    (tr : ByteTranscript) (C : Affine) (rPoint : Array Scalar) (vEval : Scalar)
    (proof : IPAProof Affine Scalar) (trOut : ByteTranscript)
    (hcommit_ok : ∀ s' : Array Scalar, s'.size = 2 ^ rPoint.size → 2 ^ rPoint.size ≤ gensCount →
      ∃ gAcc, commitChecked s' = Except.ok gAcc ∧ M.isOnJac gAcc)
    (hv : @IPACore.verifyWith Affine Jacobian Scalar M.tf M.ops side deriveU? gensCount ckH
      commitChecked tr C rPoint vEval proof = Except.ok trOut) :
    1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ gensCount ∧
    proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
    (∃ U, deriveU? = some U ∧
      M.ops.affineIsOnCurve U = true ∧
      M.ops.affineIsOnCurve ckH = true ∧
      M.ops.affineIsOnCurve C = true ∧
      M.ops.affineIsOnCurve proof.rSchnorr = true ∧
      (∀ i (_hi : i < rPoint.size) (hL : i < proof.L.size), M.ops.affineIsOnCurve proof.L[i] = true) ∧
      (∀ i (_hi : i < rPoint.size) (hR : i < proof.R.size), M.ops.affineIsOnCurve proof.R[i] = true) ∧
      ∃ (w : Scalar) (us : Array Scalar) (c : Scalar) (gAcc : Jacobian),
        @IPACore.replayVerifyTranscript Affine Scalar M.tf M.ops.absorbPoint side tr U C rPoint vEval proof =
          Except.ok (w, us, c, trOut) ∧
        us.size = rPoint.size ∧
        commitChecked (foldGenScalars proof.z1 us (batchInvert us)) = Except.ok gAcc ∧
        ∀ (hL : proof.L.size = rPoint.size) (hR : proof.R.size = rPoint.size) (hus : us.size = rPoint.size),
          let uInvs := batchInvert us
          let b0 := computeFinalB rPoint us uInvs
          (FieldModel.toNat c) • (M.toG C + (FieldModel.toNat vEval) • ((FieldModel.toNat w) • M.toG U)) +
            (∑ t : Fin rPoint.size,
              ((FieldModel.toNat (c * (us[t.val]'(hus.symm ▸ t.isLt) * us[t.val]'(hus.symm ▸ t.isLt)))) •
                  M.toG (proof.L[t.val]'(hL.symm ▸ t.isLt)) +
               (FieldModel.toNat (c * (uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt) *
                    uInvs[t.val]'(by rw [batchInvert_size, hus]; exact t.isLt)))) •
                  M.toG (proof.R[t.val]'(hR.symm ▸ t.isLt)))) +
            M.toG proof.rSchnorr =
            M.toGJ gAcc + (FieldModel.toNat (proof.z1 * b0)) • ((FieldModel.toNat w) • M.toG U) +
              (FieldModel.toNat proof.z2) • M.toG ckH) :=
  (verifyWith_eq_ok_iff M side deriveU? gensCount ckH commitChecked tr C rPoint vEval proof trOut hcommit_ok).mp hv

end IPACoreModelSection

/-! ## Section 6: Concrete `Pallas.IPA` and `Vesta.IPA` Verification -/

section ConcreteIPA

private theorem pallas_commitChecked_eq_commit_of_le (ck : Lurk.Pallas.GeneratorParams)
    (vals : Array VestaFp) (hlen : vals.size ≤ ck.gens.size) :
    Lurk.Pallas.commitChecked ck vals = Except.ok (Lurk.Pallas.commit ck vals) := by
  unfold Lurk.Pallas.commitChecked Lurk.Pallas.commit
  have hnot : ¬ vals.size > ck.gens.size := by omega
  simp only [hnot, ↓reduceIte]
  by_cases hpb : (ck.packedBases.size == ck.gens.size * 64) = true
  · simp only [hpb, ↓reduceIte]
    have hsz : ck.packedBases.size = ck.gens.size * 64 := by simpa [beq_iff_eq] using hpb
    unfold Lurk.Pallas.msmPrepackedChecked
    have hmod : (ck.packedBases.size % 64 != 0) = false := by
      simp [hsz]
    have hdiv : ¬ vals.size > ck.packedBases.size / 64 := by
      rw [hsz, Nat.mul_div_cancel _ (by omega)]; omega
    simp [hmod, hdiv]
    rfl
  · simp only [hpb, Bool.false_eq_true, ↓reduceIte]
    unfold Lurk.Pallas.msmChecked
    have hgt : ¬ vals.size > ck.gens.size := by omega
    simp [hgt]
    rfl

private theorem pallas_scalarMul_zero_isInf (p : Lurk.Pallas.Affine) (hp : p.isOnCurve = true) :
    (p.scalarMul 0).isInf = true := by
  have hjon : (p.scalarMul 0).isOnCurve = true := Lurk.Pallas.Affine.isOnCurve_scalarMul hp 0
  have haon : (p.scalarMul 0).toAffine.isOnCurve = true := Lurk.Pallas.Jacobian.isOnCurve_toAffine hjon
  have hw : (p.scalarMul 0).toAffine.toWeierstrass haon =
      Lurk.Pallas.Affine.inf.toWeierstrass Lurk.Pallas.Affine.isOnCurve_inf := by
    rw [Lurk.Pallas.Jacobian.toWeierstrass_toAffine _ hjon, Lurk.Pallas.Affine.toWeierstrass_scalarMul hp 0,
      Lurk.Pallas.Affine.toWeierstrass_inf]
    have hz : (0 : VestaFp).toNat = 0 := rfl
    rw [hz, zero_smul]
  have haff : (p.scalarMul 0).toAffine = Lurk.Pallas.Affine.inf :=
    Lurk.Pallas.Affine.toWeierstrass_injective haon Lurk.Pallas.Affine.isOnCurve_inf hw
  have hinf : (p.scalarMul 0).toAffine.isInf = true := by rw [haff]; rfl
  unfold Lurk.Pallas.Jacobian.toAffine at hinf
  by_cases hi : (p.scalarMul 0).isInf = true
  · exact hi
  · simp [hi] at hinf

private theorem pallas_commitBlinded_zero_eq_commit (ck : Lurk.Pallas.GeneratorParams)
    (vals : Array VestaFp) (hh : ck.h.isOnCurve = true) :
    Lurk.Pallas.commitBlinded ck vals 0 = Lurk.Pallas.commit ck vals := by
  unfold Lurk.Pallas.commitBlinded Lurk.Pallas.Jacobian.add
  simp [pallas_scalarMul_zero_isInf ck.h hh]

private theorem pallas_commitBlindedAffine_zero_eq (ck : Lurk.Pallas.GeneratorParams)
    (vals : Array VestaFp) (hh : ck.h.isOnCurve = true) :
    Lurk.Pallas.commitBlindedAffine ck vals 0 = (Lurk.Pallas.commit ck vals).toAffine := by
  unfold Lurk.Pallas.commitBlindedAffine
  rw [pallas_commitBlinded_zero_eq_commit ck vals hh]

private theorem pallas_jacobian_isOnCurve_iff_toAffine (p : Lurk.Pallas.Jacobian) :
    p.isOnCurve = true ↔ p.toAffine.isOnCurve = true := by
  constructor
  · exact Lurk.Pallas.Jacobian.isOnCurve_toAffine
  · intro ha
    have hc := (Lurk.Pallas.Affine.isOnCurve_iff_onCurve p.toAffine).mp ha
    rw [Lurk.Pallas.Jacobian.toCurvePoint_toAffine] at hc
    exact (Lurk.Pallas.Jacobian.isOnCurve_iff p).mpr (Lurk.jacOnCurve_iff_onCurve_toCurvePoint.mpr hc.2)

private theorem pallas_commit_isOnCurve_of_pedersen {ck : Lurk.Pallas.GeneratorParams}
    (hck : Pallas.PedersenHomomorphic ck) (vals : Array VestaFp) (hlen : vals.size ≤ ck.gens.size) :
    (Lurk.Pallas.commit ck vals).isOnCurve = true := by
  rw [pallas_jacobian_isOnCurve_iff_toAffine, ← pallas_commitBlindedAffine_zero_eq ck vals hck.h_onCurve]
  exact hck.commitBlindedAffine_isOnCurve vals 0 hlen

private theorem pallas_commitBlindedAffine_toMathlib_fin {ck : Lurk.Pallas.GeneratorParams}
    (hck : Pallas.PedersenHomomorphic ck) (v : Array VestaFp) {n : Nat}
    (hn : v.size = n) (r : VestaFp) (hv : n ≤ ck.gens.size) :
    Pallas.toMathlib (Lurk.Pallas.commitBlindedAffine ck v r) =
      (∑ i : Fin n, (v[i.val]'(hn.symm ▸ i.isLt)).toNat •
        Pallas.toMathlib (ck.gens[i.val]'(by omega))) +
        r.toNat • Pallas.toMathlib ck.h := by
  rw [hck.commitBlindedAffine_toMathlib v r (by omega), ← Fin.sum_univ_eq_sum_range]
  refine congrArg (· + r.toNat • Pallas.toMathlib ck.h) ?_
  exact Fintype.sum_equiv (finCongr hn) _ _ fun i => by
    dsimp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]
    rw [getD_of_lt_ipa v 0 i.isLt, getD_of_lt_ipa ck.gens Lurk.Pallas.Affine.inf (by omega)]
    rfl

private theorem pallas_commitBlindedAffine_zero_toMathlib_fin {ck : Lurk.Pallas.GeneratorParams}
    (hck : Pallas.PedersenHomomorphic ck) (v : Array VestaFp) {n : Nat}
    (hn : v.size = n) (hv : n ≤ ck.gens.size) :
    Pallas.toMathlib (Lurk.Pallas.commitBlindedAffine ck v 0) =
      ∑ i : Fin n, (v[i.val]'(hn.symm ▸ i.isLt)).toNat •
        Pallas.toMathlib (ck.gens[i.val]'(by omega)) := by
  rw [pallas_commitBlindedAffine_toMathlib_fin hck v hn 0 hv]
  have hz0 : (0 : VestaFp).toNat = 0 := rfl
  rw [hz0, zero_smul, add_zero]

private theorem pallas_foldGenScalars_eq :
    Pallas.IPA.foldGenScalars = @Lurk.Nova.foldGenScalars VestaFp (Fp.fieldModelToPrimeField VestaFp) := rfl

private theorem pallas_computeFinalB_eq :
    Pallas.IPA.computeFinalB = @Lurk.Nova.computeFinalB VestaFp (Fp.fieldModelToPrimeField VestaFp) := rfl

private theorem pallas_foldGenHalves_size (gL gR : Array Lurk.Pallas.Affine) (uInv u : VestaFp) :
    (IPACore.foldGenHalves Pallas.IPA.ops gL gR uInv u).size = min gL.size gR.size := by
  unfold IPACore.foldGenHalves
  rw [show Pallas.IPA.ops.batchToAffine = Lurk.Pallas.batchToAffine from rfl,
    Lurk.Pallas.batchToAffine_size]
  have hlist := foldGenHalves_jacPts_toList Pallas.IPA.ops gL gR uInv u
  dsimp only at hlist
  rw [← Array.length_toList, hlist, List.length_map, List.length_range']

/-- Build an `IPACoreModel` instance for `Pallas.IPA` from `Pallas.CurveHomomorphic` and a `maxLen`
bound satisfying `maxLen * 64 < USize.size`. -/
noncomputable def Pallas.IPA.mkCoreModel (hch : Pallas.CurveHomomorphic) (maxLen : Nat)
    (hUS : maxLen * 64 < USize.size) :
    IPACoreModel Lurk.Pallas.Affine Lurk.Pallas.Jacobian VestaFp Pallas.PallasCurve where
  ops := Pallas.IPA.ops
  tf := inferInstance
  primeField_eq := rfl
  squeezeNonZero_ne_zero := squeezeNonZeroVesta_ne_zero
  maxLen := maxLen
  isOnJac := fun J => J.isOnCurve = true
  toG := Pallas.toMathlib
  toGJ := fun J => Pallas.toMathlib J.toAffine
  order_dvd := hch.order_dvd
  inf_onCurve := Lurk.Pallas.Affine.isOnCurve_inf
  inf_toG := by
    change Pallas.toMathlib Lurk.Pallas.Affine.inf = 0
    rw [Pallas.toMathlib_eq_toWeierstrass Lurk.Pallas.Affine.isOnCurve_inf,
      Lurk.Pallas.Affine.toWeierstrass_inf]
  affineToJac_onCurve := fun _ hP => Lurk.Pallas.Jacobian.isOnCurve_ofAffine hP
  affineToJac_toG := by
    intro P hP
    change Pallas.toMathlib P.toJacobian.toAffine = Pallas.toMathlib P
    have hj := Lurk.Pallas.Jacobian.isOnCurve_ofAffine hP
    have ha := Lurk.Pallas.Jacobian.isOnCurve_toAffine hj
    rw [Pallas.toMathlib_eq_toWeierstrass ha, Pallas.toMathlib_eq_toWeierstrass hP,
      Lurk.Pallas.Jacobian.toWeierstrass_toAffine _ hj, Lurk.Pallas.Jacobian.toWeierstrass_ofAffine P hP]
  jacToAffine_onCurve := fun _ hJ => Lurk.Pallas.Jacobian.isOnCurve_toAffine hJ
  jacToAffine_toG := fun _ _ => rfl
  jacAdd_onCurve := fun _ _ h1 h2 => Lurk.Pallas.Jacobian.isOnCurve_add h1 h2
  jacAdd_toG := by
    intro J1 J2 h1 h2
    change Pallas.toMathlib (J1.add J2).toAffine = Pallas.toMathlib J1.toAffine + Pallas.toMathlib J2.toAffine
    have ha12 := Lurk.Pallas.Jacobian.isOnCurve_toAffine (Lurk.Pallas.Jacobian.isOnCurve_add h1 h2)
    have ha1 := Lurk.Pallas.Jacobian.isOnCurve_toAffine h1
    have ha2 := Lurk.Pallas.Jacobian.isOnCurve_toAffine h2
    rw [Pallas.toMathlib_eq_toWeierstrass ha12, Pallas.toMathlib_eq_toWeierstrass ha1,
      Pallas.toMathlib_eq_toWeierstrass ha2,
      Lurk.Pallas.Jacobian.toWeierstrass_toAffine _ (Lurk.Pallas.Jacobian.isOnCurve_add h1 h2),
      Lurk.Pallas.Jacobian.toWeierstrass_toAffine _ h1,
      Lurk.Pallas.Jacobian.toWeierstrass_toAffine _ h2,
      Lurk.Pallas.Jacobian.toWeierstrass_add h1 h2]
  jacEq_iff := by
    intro J1 J2 h1 h2
    change J1.eq J2 = true ↔ Pallas.toMathlib J1.toAffine = Pallas.toMathlib J2.toAffine
    have ha1 := Lurk.Pallas.Jacobian.isOnCurve_toAffine h1
    have ha2 := Lurk.Pallas.Jacobian.isOnCurve_toAffine h2
    rw [Lurk.Pallas.Jacobian.eq_iff_toWeierstrass h1 h2, Pallas.toMathlib_eq_toWeierstrass ha1,
      Pallas.toMathlib_eq_toWeierstrass ha2, Lurk.Pallas.Jacobian.toWeierstrass_toAffine _ h1,
      Lurk.Pallas.Jacobian.toWeierstrass_toAffine _ h2]
  affineScalarMul_onCurve := fun _ s hP => Lurk.Pallas.Affine.isOnCurve_scalarMul hP s
  affineScalarMul_toG := fun P s hP => hch.scalarMul_toMathlib P s hP
  batchToAffine_size := Lurk.Pallas.batchToAffine_size
  batchToAffine_onCurve := fun js i hi hj => Lurk.Pallas.batchToAffine_isOnCurve js i hi hj
  batchToAffine_toG := by
    intro js i hi hj
    change Pallas.toMathlib ((Lurk.Pallas.batchToAffine js)[i]'(Lurk.Pallas.batchToAffine_size js ▸ hi)) =
      Pallas.toMathlib js[i].toAffine
    have hbi := Lurk.Pallas.batchToAffine_isOnCurve js i hi hj
    have hai := Lurk.Pallas.Jacobian.isOnCurve_toAffine hj
    rw [Pallas.toMathlib_eq_toWeierstrass hbi, Pallas.toMathlib_eq_toWeierstrass hai,
      Lurk.Pallas.Jacobian.toWeierstrass_toAffine _ hj,
      Lurk.Pallas.batchToAffine_toWeierstrass js i hi hj]
  msm_onCurve := fun bs ss hlen hb =>
    Lurk.Pallas.msm_isOnCurve bs ss (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hlen) hUS) hb
  msm_toG := by
    intro bs ss hlen hb
    change Pallas.toMathlib (Lurk.Pallas.msm bs ss).toAffine = _
    have hUS' : min bs.size ss.size * 64 < USize.size :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hlen) hUS
    have hm_on := Lurk.Pallas.msm_isOnCurve bs ss hUS' hb
    have hm_aff := Lurk.Pallas.Jacobian.isOnCurve_toAffine hm_on
    rw [Pallas.toMathlib_eq_toWeierstrass hm_aff, Lurk.Pallas.Jacobian.toWeierstrass_toAffine _ hm_on,
      Lurk.Pallas.msm_toWeierstrass bs ss hUS' hb]
    dsimp only [Lurk.Pallas.msmSpecSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pallas.toMathlib_eq_toWeierstrass (hb i.val (lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))]
    rfl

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

/-- Algebraic one-round halving invariant for `Pallas.IPA` over Mathlib's `PallasCurve`. -/
theorem Pallas.IPA.proveRoundsLoop_round_step (hch : Pallas.CurveHomomorphic)
    (uScaled ckH : Lurk.Pallas.Affine) (rand : IPARandomness VestaFp) (j : Nat)
    (aCur bCur : Array VestaFp) (gCur : Array Lurk.Pallas.Affine) (rACur uj : VestaFp)
    {half : Nat} (ha : aCur.size = 2 * half) (hb : bCur.size = 2 * half) (hg : gCur.size = 2 * half)
    (hUS : half * 64 < USize.size)
    (huScaled : uScaled.isOnCurve = true) (hckH : ckH.isOnCurve = true)
    (hg_on : ∀ i (hi : i < gCur.size), gCur[i].isOnCurve = true)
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
    let msmL := Lurk.Pallas.msm gR aL
    let msmR := Lurk.Pallas.msm gL aR
    let ljJ := (msmL.add (uScaled.scalarMul cL)).add (ckH.scalarMul rLj)
    let rjJ := (msmR.add (uScaled.scalarMul cR)).add (ckH.scalarMul rRj)
    let lrAff := Lurk.Pallas.batchToAffine #[ljJ, rjJ]
    let lj := lrAff.getD 0 Lurk.Pallas.Affine.inf
    let rj := lrAff.getD 1 Lurk.Pallas.Affine.inf
    let uInvj := uj⁻¹
    let aNext := IPACore.foldScalarHalves aL aR uj uInvj
    let bNext := IPACore.foldScalarHalves bL bR uInvj uj
    let gNext := IPACore.foldGenHalves Pallas.IPA.ops gL gR uInvj uj
    let rANext := rACur + (uj * uj) * rLj + (uInvj * uInvj) * rRj
    lj.isOnCurve = true ∧
    rj.isOnCurve = true ∧
    aNext.size = half ∧
    bNext.size = half ∧
    gNext.size = half ∧
    (∀ i (hi : i < gNext.size), gNext[i].isOnCurve = true) ∧
    (∀ i (hi : i < half),
      Pallas.toMathlib (gNext[i]'(by
        have hgN : gNext.size = half := by
          dsimp only [gNext]
          rw [pallas_foldGenHalves_size, Array.size_extract, Array.size_extract, hg]; omega
        omega)) =
        uInvj.toNat • Pallas.toMathlib (gL[i]'(by simp [gL, Array.size_extract, hg]; omega)) +
        uj.toNat • Pallas.toMathlib (gR[i]'(by simp [gR, Array.size_extract, hg]; omega))) ∧
    (∑ i : Fin half,
      (aNext[i.val]'(by
        have haN : aNext.size = half := by
          dsimp only [aNext]
          rw [IPACore.foldScalarHalves_size, Array.size_extract, Array.size_extract, ha]; omega
        omega)).toNat •
        Pallas.toMathlib (gNext[i.val]'(by
          have hgN : gNext.size = half := by
            dsimp only [gNext]
            rw [pallas_foldGenHalves_size, Array.size_extract, Array.size_extract, hg]; omega
          omega)) +
      (MLE.innerProd aNext bNext).toNat • Pallas.toMathlib uScaled +
      rANext.toNat • Pallas.toMathlib ckH =
      (∑ i : Fin (2 * half),
        (aCur[i.val]'(ha.symm ▸ i.isLt)).toNat • Pallas.toMathlib (gCur[i.val]'(hg.symm ▸ i.isLt)) +
        (MLE.innerProd aCur bCur).toNat • Pallas.toMathlib uScaled +
        rACur.toNat • Pallas.toMathlib ckH) +
      (uj * uj).toNat • Pallas.toMathlib lj +
      (uInvj * uInvj).toNat • Pallas.toMathlib rj) := by
  rcases Lurk.Nova.proveRoundsLoop_round_step (Pallas.IPA.mkCoreModel hch half hUS) uScaled ckH rand j
      aCur bCur gCur rACur uj ha hb hg (le_refl half) huScaled hckH hg_on huj with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Exact iff characterization of `Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut`
over Mathlib's `PallasCurve` under `Pallas.PedersenHomomorphic ck`. -/
theorem Pallas.IPA.verify_eq_ok_iff {ck : Lurk.Pallas.GeneratorParams}
    (hck : Pallas.PedersenHomomorphic ck)
    (tr : ByteTranscript) (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp)
    (vEval : VestaFp) (proof : IPAProof Lurk.Pallas.Affine VestaFp) (trOut : ByteTranscript) :
    Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ↔
      1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ ck.gens.size ∧
      proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
      (∃ U, Pallas.IPA.deriveU? = some U ∧
        U.isOnCurve = true ∧
        ck.h.isOnCurve = true ∧
        C.isOnCurve = true ∧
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
                proof.z2.toNat • Pallas.toMathlib ck.h) := by
  let M := Pallas.IPA.mkCoreModel hck.toCurveHomomorphic 0 (Nat.zero_mul 64 ▸ USize.size_pos)
  have hcommit_ok : ∀ s' : Array VestaFp, s'.size = 2 ^ rPoint.size → 2 ^ rPoint.size ≤ ck.gens.size →
      ∃ gAcc, Lurk.Pallas.commitChecked ck s' = Except.ok gAcc ∧ M.isOnJac gAcc := by
    intro s' hs' hgens
    exact ⟨Lurk.Pallas.commit ck s', pallas_commitChecked_eq_commit_of_le ck s' (by omega),
      pallas_commit_isOnCurve_of_pedersen hck s' (by omega)⟩
  have hcore := verifyWith_eq_ok_iff M "Pallas" Pallas.IPA.deriveU? ck.gens.size ck.h
    (Lurk.Pallas.commitChecked ck) tr C rPoint vEval proof trOut hcommit_ok
  change Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ↔ _ at hcore
  rw [hcore]
  constructor
  · rintro ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
      w, us, c, gAcc, hrep, hus, hgAcc_ok, halg⟩
    refine ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
      w, us, c, hrep, hus, ?_⟩
    intro hL' hR' hus'
    dsimp only
    rw [pallas_foldGenScalars_eq, pallas_computeFinalB_eq]
    have hs'_sz : (@Lurk.Nova.foldGenScalars VestaFp (Fp.fieldModelToPrimeField VestaFp) proof.z1 us (batchInvert us)).size ≤ ck.gens.size := by
      rw [Lurk.Nova.foldGenScalars_size, batchInvert_size, min_self, hus']; exact hgens
    have hg_eq : gAcc = Lurk.Pallas.commit ck (@Lurk.Nova.foldGenScalars VestaFp (Fp.fieldModelToPrimeField VestaFp) proof.z1 us (batchInvert us)) := by
      have h1 : Except.ok gAcc = Except.ok (Lurk.Pallas.commit ck _) :=
        hgAcc_ok.symm.trans (pallas_commitChecked_eq_commit_of_le ck _ hs'_sz)
      cases h1; rfl
    have hg_mathlib : M.toGJ gAcc =
        Pallas.toMathlib (Lurk.Pallas.commitBlindedAffine ck (@Lurk.Nova.foldGenScalars VestaFp (Fp.fieldModelToPrimeField VestaFp) proof.z1 us (batchInvert us)) 0) := by
      rw [hg_eq, pallas_commitBlindedAffine_zero_eq ck _ hck.h_onCurve]; rfl
    have h0 := halg hL' hR' hus'
    rw [hg_mathlib] at h0
    exact h0
  · rintro ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
      w, us, c, hrep, hus, halg⟩
    have hs'_sz : (@Lurk.Nova.foldGenScalars VestaFp (Fp.fieldModelToPrimeField VestaFp) proof.z1 us (batchInvert us)).size ≤ ck.gens.size := by
      rw [Lurk.Nova.foldGenScalars_size, batchInvert_size, min_self, hus]; exact hgens
    refine ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
      w, us, c, Lurk.Pallas.commit ck (@Lurk.Nova.foldGenScalars VestaFp (Fp.fieldModelToPrimeField VestaFp) proof.z1 us (batchInvert us)),
      hrep, hus, pallas_commitChecked_eq_commit_of_le ck _ hs'_sz, ?_⟩
    intro hL' hR' hus'
    have hg_mathlib : M.toGJ (Lurk.Pallas.commit ck (@Lurk.Nova.foldGenScalars VestaFp (Fp.fieldModelToPrimeField VestaFp) proof.z1 us (batchInvert us))) =
        Pallas.toMathlib (Lurk.Pallas.commitBlindedAffine ck (@Lurk.Nova.foldGenScalars VestaFp (Fp.fieldModelToPrimeField VestaFp) proof.z1 us (batchInvert us)) 0) := by
      rw [pallas_commitBlindedAffine_zero_eq ck _ hck.h_onCurve]; rfl
    rw [hg_mathlib]
    have h0 := halg hL' hR' hus'
    dsimp only at h0 ⊢
    rw [pallas_foldGenScalars_eq, pallas_computeFinalB_eq] at h0
    exact h0

/-- Extraction corollary: when `Pallas.IPA.verify` succeeds, the Schnorr verification equation
holds in Mathlib's `PallasCurve` with `commitBlindedAffine ck s' 0` expanded to the folded
generator sum. -/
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
              proof.z2.toNat • Pallas.toMathlib ck.h) := by
  obtain ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
    w, us, c, hrep, hus, halg⟩ :=
    (Pallas.IPA.verify_eq_ok_iff hck tr C rPoint vEval proof trOut).mp hv
  refine ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
    w, us, c, hrep, hus, ?_⟩
  intro _hgens hL' hR' hus'
  dsimp only
  simp only [pallas_foldGenScalars_eq, pallas_computeFinalB_eq]
  have hs'_sz : (@Lurk.Nova.foldGenScalars VestaFp (Fp.fieldModelToPrimeField VestaFp) proof.z1 us (batchInvert us)).size =
      2 ^ rPoint.size := by
    rw [Lurk.Nova.foldGenScalars_size, batchInvert_size, min_self, hus']
  have hc_fin := pallas_commitBlindedAffine_zero_toMathlib_fin hck
    (@Lurk.Nova.foldGenScalars VestaFp (Fp.fieldModelToPrimeField VestaFp) proof.z1 us (batchInvert us)) hs'_sz hgens
  have h0 := halg hL' hR' hus'
  dsimp only at h0
  rw [pallas_foldGenScalars_eq, pallas_computeFinalB_eq, hc_fin] at h0
  exact h0

/-- Exact iff characterization of `Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut`
discharged directly from `ck.Valid`, `USize` bound, and Pallas group order via `PedersenBridge`. -/
theorem Pallas.IPA.verify_eq_ok_iff_of_valid {ck : Lurk.Pallas.GeneratorParams}
    (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    (tr : ByteTranscript) (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp)
    (vEval : VestaFp) (proof : IPAProof Lurk.Pallas.Affine VestaFp) (trOut : ByteTranscript) :
    Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ↔
      1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ ck.gens.size ∧
      proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
      (∃ U, Pallas.IPA.deriveU? = some U ∧
        U.isOnCurve = true ∧
        ck.h.isOnCurve = true ∧
        C.isOnCurve = true ∧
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

/-- Extraction corollary from `ck.Valid` when `Pallas.IPA.verify` succeeds. -/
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

/-- Completeness of `Pallas.IPA.prove` wrt `Pallas.IPA.verify`, the Schnorr base check, and the
folded Pedersen commitment identity `z1 • G0 = commitBlindedAffine ck (foldGenScalars z1 u uInv) 0`
under `Pallas.PedersenHomomorphic ck` and any Mathlib opening of `C`. -/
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
    let tr1 := ByteTranscript.absorbPallasPoint tr "ipa_U" U
    let tr2 := ByteTranscript.absorbPallasPoint tr1 "ipa_C" C
    let tr3 := TranscriptField.absorbArray tr2 "ipa_r" rPoint
    let tr4 := TranscriptField.absorb tr3 "ipa_v" vEval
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
  let M := Pallas.IPA.mkCoreModel hck.toCurveHomomorphic (2 ^ rPoint.size) hUS
  obtain ⟨proof, trOut, us, c, a0, b0, rAFinal, g0,
    hprove_ok, hrep_ok, hL_sz, hR_sz, hus_sz, htail_on, hrS_on, hg0_on,
    hb0_eq, hz1_eq, hz2_eq, _huScaled_G, hgen_fold, halg_pair⟩ :=
    proveWith_complete M "Pallas" Pallas.IPA.deriveU? Pallas.IPA.deriveU hU_eq hU_on ck.gens ck.h tr C rPoint
      vEval a rA rand hk_pos hk_le ha_sz hgens_le (le_refl _)
      (fun i hi => hck.gens_onCurve i (by omega)) hck.h_onCurve hC_on hv_eq hC_open
  obtain ⟨hschnorr, hverify_alg⟩ := halg_pair hL_sz hR_sz hus_sz
  have hgen_commit : ∀ (z : VestaFp) (hu : us.size = rPoint.size),
      z.toNat • Pallas.toMathlib g0 =
        Pallas.toMathlib (Lurk.Pallas.commitBlindedAffine ck (Pallas.IPA.foldGenScalars z us (batchInvert us)) 0) := by
    intro z hu
    rw [pallas_foldGenScalars_eq]
    have hs_sz : (@Lurk.Nova.foldGenScalars VestaFp (Fp.fieldModelToPrimeField VestaFp) z us (batchInvert us)).size =
        2 ^ rPoint.size := by
      rw [Lurk.Nova.foldGenScalars_size, batchInvert_size, min_self, hu]
    rw [pallas_commitBlindedAffine_zero_toMathlib_fin hck _ hs_sz hgens_le]
    exact hgen_fold z hu
  have hverify_ok : Pallas.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut := by
    refine (Pallas.IPA.verify_eq_ok_iff hck tr C rPoint vEval proof trOut).mpr
      ⟨hk_pos, hk_le, hgens_le, hL_sz, hR_sz, Pallas.IPA.deriveU, hU_eq, hU_on, hck.h_onCurve, hC_on, hrS_on,
        fun i hi hLi => (htail_on i hi hLi (by omega) (by omega)).1,
        fun i hi hRi => (htail_on i hi (by omega) hRi (by omega)).2.1,
        _, us, c, hrep_ok, hus_sz, ?_⟩
    intro hL' hR' hus'
    dsimp only
    rw [pallas_foldGenScalars_eq, pallas_computeFinalB_eq]
    have hs_sz : (@Lurk.Nova.foldGenScalars VestaFp (Fp.fieldModelToPrimeField VestaFp) proof.z1 us (batchInvert us)).size =
        2 ^ rPoint.size := by
      rw [Lurk.Nova.foldGenScalars_size, batchInvert_size, min_self, hus']
    rw [pallas_commitBlindedAffine_zero_toMathlib_fin hck _ hs_sz hgens_le]
    rw [hb0_eq] at hverify_alg
    exact hverify_alg
  change Pallas.IPA.prove ck tr C rPoint vEval a rA rand = Except.ok (proof, trOut) at hprove_ok
  exact ⟨proof, trOut, us, c, a0, b0, rAFinal, g0, hprove_ok, hverify_ok, hrep_ok,
    hL_sz, hR_sz, hus_sz, hg0_on, hb0_eq, hz1_eq, hz2_eq, hschnorr, hgen_commit⟩

/-- Completeness of `Pallas.IPA.prove` when `C = Lurk.Pallas.commitBlindedAffine ck a rA`. -/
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
    let tr1 := ByteTranscript.absorbPallasPoint tr "ipa_U" U
    let tr2 := ByteTranscript.absorbPallasPoint tr1 "ipa_C" C
    let tr3 := TranscriptField.absorbArray tr2 "ipa_r" rPoint
    let tr4 := TranscriptField.absorb tr3 "ipa_v" vEval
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
  have hC_on : C.isOnCurve = true := by
    rw [hC]; exact hck.commitBlindedAffine_isOnCurve a rA (by omega)
  have hC_open : Pallas.toMathlib C =
      (∑ i : Fin (2 ^ rPoint.size),
        (a[i.val]'(ha_sz.symm ▸ i.isLt)).toNat • Pallas.toMathlib (ck.gens[i.val]'(by omega))) +
      rA.toNat • Pallas.toMathlib ck.h := by
    rw [hC, pallas_commitBlindedAffine_toMathlib_fin hck a ha_sz rA hgens_le]
  exact Pallas.IPA.prove_complete_toMathlib hck hU tr C rPoint vEval a rA rand
    hk_pos hk_le ha_sz hgens_le hUS hC_on hv_eq hC_open

/-- Completeness of `Pallas.IPA.prove` discharged directly from `ck.Valid`, `USize` bound, and
Pallas group order via `PedersenBridge`. -/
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
    let tr1 := ByteTranscript.absorbPallasPoint tr "ipa_U" U
    let tr2 := ByteTranscript.absorbPallasPoint tr1 "ipa_C" C
    let tr3 := TranscriptField.absorbArray tr2 "ipa_r" rPoint
    let tr4 := TranscriptField.absorb tr3 "ipa_v" vEval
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

/-- Completeness of `Pallas.IPA.prove` discharged from explicit valid packed bases, on-curve
generators, `USize` bound, and Pallas group order via `PedersenBridge`. -/
theorem Pallas.IPA.prove_complete_of_generators {ck : Lurk.Pallas.GeneratorParams}
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true), Pasta.q • P.toWeierstrass hP = 0)
    (hU : Pallas.IPA.deriveU?.isSome = true)
    (tr : ByteTranscript) (C : Lurk.Pallas.Affine) (rPoint : Array VestaFp)
    (vEval : VestaFp) (a : Array VestaFp) (rA : VestaFp) (rand : IPARandomness VestaFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size)
    (hC : C = Lurk.Pallas.commitBlindedAffine ck a rA)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint)) :
    let U := Pallas.IPA.deriveU
    let tr1 := ByteTranscript.absorbPallasPoint tr "ipa_U" U
    let tr2 := ByteTranscript.absorbPallasPoint tr1 "ipa_C" C
    let tr3 := TranscriptField.absorbArray tr2 "ipa_r" rPoint
    let tr4 := TranscriptField.absorb tr3 "ipa_v" vEval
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

private theorem vesta_commitChecked_eq_commit_of_le (ck : Lurk.Vesta.GeneratorParams)
    (vals : Array PallasFp) (hlen : vals.size ≤ ck.gens.size) :
    Lurk.Vesta.commitChecked ck vals = Except.ok (Lurk.Vesta.commit ck vals) := by
  unfold Lurk.Vesta.commitChecked Lurk.Vesta.commit
  have hnot : ¬ vals.size > ck.gens.size := by omega
  simp only [hnot, ↓reduceIte]
  by_cases hpb : (ck.packedBases.size == ck.gens.size * 64) = true
  · simp only [hpb, ↓reduceIte]
    have hsz : ck.packedBases.size = ck.gens.size * 64 := by simpa [beq_iff_eq] using hpb
    unfold Lurk.Vesta.msmPrepackedChecked
    have hmod : (ck.packedBases.size % 64 != 0) = false := by
      simp [hsz]
    have hdiv : ¬ vals.size > ck.packedBases.size / 64 := by
      rw [hsz, Nat.mul_div_cancel _ (by omega)]; omega
    simp [hmod, hdiv]
    rfl
  · simp only [hpb, Bool.false_eq_true, ↓reduceIte]
    unfold Lurk.Vesta.msmChecked
    have hgt : ¬ vals.size > ck.gens.size := by omega
    simp [hgt]
    rfl

private theorem vesta_scalarMul_zero_isInf (p : Lurk.Vesta.Affine) (hp : p.isOnCurve = true) :
    (p.scalarMul 0).isInf = true := by
  have hjon : (p.scalarMul 0).isOnCurve = true := Lurk.Vesta.Affine.isOnCurve_scalarMul hp 0
  have haon : (p.scalarMul 0).toAffine.isOnCurve = true := Lurk.Vesta.Jacobian.isOnCurve_toAffine hjon
  have hw : (p.scalarMul 0).toAffine.toWeierstrass haon =
      Lurk.Vesta.Affine.inf.toWeierstrass Lurk.Vesta.Affine.isOnCurve_inf := by
    rw [Lurk.Vesta.Jacobian.toWeierstrass_toAffine _ hjon, Lurk.Vesta.Affine.toWeierstrass_scalarMul hp 0,
      Lurk.Vesta.Affine.toWeierstrass_inf]
    have hz : (0 : PallasFp).toNat = 0 := rfl
    rw [hz, zero_smul]
  have haff : (p.scalarMul 0).toAffine = Lurk.Vesta.Affine.inf :=
    Lurk.Vesta.Affine.toWeierstrass_injective haon Lurk.Vesta.Affine.isOnCurve_inf hw
  have hinf : (p.scalarMul 0).toAffine.isInf = true := by rw [haff]; rfl
  unfold Lurk.Vesta.Jacobian.toAffine at hinf
  by_cases hi : (p.scalarMul 0).isInf = true
  · exact hi
  · simp [hi] at hinf

private theorem vesta_commitBlinded_zero_eq_commit (ck : Lurk.Vesta.GeneratorParams)
    (vals : Array PallasFp) (hh : ck.h.isOnCurve = true) :
    Lurk.Vesta.commitBlinded ck vals 0 = Lurk.Vesta.commit ck vals := by
  unfold Lurk.Vesta.commitBlinded Lurk.Vesta.Jacobian.add
  simp [vesta_scalarMul_zero_isInf ck.h hh]

private theorem vesta_commitBlindedAffine_zero_eq (ck : Lurk.Vesta.GeneratorParams)
    (vals : Array PallasFp) (hh : ck.h.isOnCurve = true) :
    Lurk.Vesta.commitBlindedAffine ck vals 0 = (Lurk.Vesta.commit ck vals).toAffine := by
  unfold Lurk.Vesta.commitBlindedAffine
  rw [vesta_commitBlinded_zero_eq_commit ck vals hh]

private theorem vesta_jacobian_isOnCurve_iff_toAffine (p : Lurk.Vesta.Jacobian) :
    p.isOnCurve = true ↔ p.toAffine.isOnCurve = true := by
  constructor
  · exact Lurk.Vesta.Jacobian.isOnCurve_toAffine
  · intro ha
    have hc := (Lurk.Vesta.Affine.isOnCurve_iff_onCurve p.toAffine).mp ha
    rw [Lurk.Vesta.Jacobian.toCurvePoint_toAffine] at hc
    exact (Lurk.Vesta.Jacobian.isOnCurve_iff p).mpr (Lurk.jacOnCurve_iff_onCurve_toCurvePoint.mpr hc.2)

private theorem vesta_commit_isOnCurve_of_pedersen {ck : Lurk.Vesta.GeneratorParams}
    (hck : Vesta.PedersenHomomorphic ck) (vals : Array PallasFp) (hlen : vals.size ≤ ck.gens.size) :
    (Lurk.Vesta.commit ck vals).isOnCurve = true := by
  rw [vesta_jacobian_isOnCurve_iff_toAffine, ← vesta_commitBlindedAffine_zero_eq ck vals hck.h_onCurve]
  exact hck.commitBlindedAffine_isOnCurve vals 0 hlen

private theorem vesta_commitBlindedAffine_toMathlib_fin {ck : Lurk.Vesta.GeneratorParams}
    (hck : Vesta.PedersenHomomorphic ck) (v : Array PallasFp) {n : Nat}
    (hn : v.size = n) (r : PallasFp) (hv : n ≤ ck.gens.size) :
    Vesta.toMathlib (Lurk.Vesta.commitBlindedAffine ck v r) =
      (∑ i : Fin n, (v[i.val]'(hn.symm ▸ i.isLt)).toNat •
        Vesta.toMathlib (ck.gens[i.val]'(by omega))) +
        r.toNat • Vesta.toMathlib ck.h := by
  rw [hck.commitBlindedAffine_toMathlib v r (by omega), ← Fin.sum_univ_eq_sum_range]
  refine congrArg (· + r.toNat • Vesta.toMathlib ck.h) ?_
  exact Fintype.sum_equiv (finCongr hn) _ _ fun i => by
    dsimp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]
    rw [getD_of_lt_ipa v 0 i.isLt, getD_of_lt_ipa ck.gens Lurk.Vesta.Affine.inf (by omega)]
    rfl

private theorem vesta_commitBlindedAffine_zero_toMathlib_fin {ck : Lurk.Vesta.GeneratorParams}
    (hck : Vesta.PedersenHomomorphic ck) (v : Array PallasFp) {n : Nat}
    (hn : v.size = n) (hv : n ≤ ck.gens.size) :
    Vesta.toMathlib (Lurk.Vesta.commitBlindedAffine ck v 0) =
      ∑ i : Fin n, (v[i.val]'(hn.symm ▸ i.isLt)).toNat •
        Vesta.toMathlib (ck.gens[i.val]'(by omega)) := by
  rw [vesta_commitBlindedAffine_toMathlib_fin hck v hn 0 hv]
  have hz0 : (0 : PallasFp).toNat = 0 := rfl
  rw [hz0, zero_smul, add_zero]

private theorem vesta_foldGenScalars_eq :
    Vesta.IPA.foldGenScalars = @Lurk.Nova.foldGenScalars PallasFp (Fp.fieldModelToPrimeField PallasFp) := rfl

private theorem vesta_computeFinalB_eq :
    Vesta.IPA.computeFinalB = @Lurk.Nova.computeFinalB PallasFp (Fp.fieldModelToPrimeField PallasFp) := rfl

private theorem vesta_foldGenHalves_size (gL gR : Array Lurk.Vesta.Affine) (uInv u : PallasFp) :
    (IPACore.foldGenHalves Vesta.IPA.ops gL gR uInv u).size = min gL.size gR.size := by
  unfold IPACore.foldGenHalves
  rw [show Vesta.IPA.ops.batchToAffine = Lurk.Vesta.batchToAffine from rfl,
    Lurk.Vesta.batchToAffine_size]
  have hlist := foldGenHalves_jacPts_toList Vesta.IPA.ops gL gR uInv u
  dsimp only at hlist
  rw [← Array.length_toList, hlist, List.length_map, List.length_range']

/-- Build an `IPACoreModel` instance for `Vesta.IPA` from `Vesta.CurveHomomorphic` and a `maxLen`
bound satisfying `maxLen * 64 < USize.size`. -/
noncomputable def Vesta.IPA.mkCoreModel (hch : Vesta.CurveHomomorphic) (maxLen : Nat)
    (hUS : maxLen * 64 < USize.size) :
    IPACoreModel Lurk.Vesta.Affine Lurk.Vesta.Jacobian PallasFp Vesta.VestaCurve where
  ops := Vesta.IPA.ops
  tf := inferInstance
  primeField_eq := rfl
  squeezeNonZero_ne_zero := squeezeNonZeroPallas_ne_zero
  maxLen := maxLen
  isOnJac := fun J => J.isOnCurve = true
  toG := Vesta.toMathlib
  toGJ := fun J => Vesta.toMathlib J.toAffine
  order_dvd := hch.order_dvd
  inf_onCurve := Lurk.Vesta.Affine.isOnCurve_inf
  inf_toG := by
    change Vesta.toMathlib Lurk.Vesta.Affine.inf = 0
    rw [Vesta.toMathlib_eq_toWeierstrass Lurk.Vesta.Affine.isOnCurve_inf,
      Lurk.Vesta.Affine.toWeierstrass_inf]
  affineToJac_onCurve := fun _ hP => Lurk.Vesta.Jacobian.isOnCurve_ofAffine hP
  affineToJac_toG := by
    intro P hP
    change Vesta.toMathlib P.toJacobian.toAffine = Vesta.toMathlib P
    have hj := Lurk.Vesta.Jacobian.isOnCurve_ofAffine hP
    have ha := Lurk.Vesta.Jacobian.isOnCurve_toAffine hj
    rw [Vesta.toMathlib_eq_toWeierstrass ha, Vesta.toMathlib_eq_toWeierstrass hP,
      Lurk.Vesta.Jacobian.toWeierstrass_toAffine _ hj, Lurk.Vesta.Jacobian.toWeierstrass_ofAffine P hP]
  jacToAffine_onCurve := fun _ hJ => Lurk.Vesta.Jacobian.isOnCurve_toAffine hJ
  jacToAffine_toG := fun _ _ => rfl
  jacAdd_onCurve := fun _ _ h1 h2 => Lurk.Vesta.Jacobian.isOnCurve_add h1 h2
  jacAdd_toG := by
    intro J1 J2 h1 h2
    change Vesta.toMathlib (J1.add J2).toAffine = Vesta.toMathlib J1.toAffine + Vesta.toMathlib J2.toAffine
    have ha12 := Lurk.Vesta.Jacobian.isOnCurve_toAffine (Lurk.Vesta.Jacobian.isOnCurve_add h1 h2)
    have ha1 := Lurk.Vesta.Jacobian.isOnCurve_toAffine h1
    have ha2 := Lurk.Vesta.Jacobian.isOnCurve_toAffine h2
    rw [Vesta.toMathlib_eq_toWeierstrass ha12, Vesta.toMathlib_eq_toWeierstrass ha1,
      Vesta.toMathlib_eq_toWeierstrass ha2,
      Lurk.Vesta.Jacobian.toWeierstrass_toAffine _ (Lurk.Vesta.Jacobian.isOnCurve_add h1 h2),
      Lurk.Vesta.Jacobian.toWeierstrass_toAffine _ h1,
      Lurk.Vesta.Jacobian.toWeierstrass_toAffine _ h2,
      Lurk.Vesta.Jacobian.toWeierstrass_add h1 h2]
  jacEq_iff := by
    intro J1 J2 h1 h2
    change J1.eq J2 = true ↔ Vesta.toMathlib J1.toAffine = Vesta.toMathlib J2.toAffine
    have ha1 := Lurk.Vesta.Jacobian.isOnCurve_toAffine h1
    have ha2 := Lurk.Vesta.Jacobian.isOnCurve_toAffine h2
    rw [Lurk.Vesta.Jacobian.eq_iff_toWeierstrass h1 h2, Vesta.toMathlib_eq_toWeierstrass ha1,
      Vesta.toMathlib_eq_toWeierstrass ha2, Lurk.Vesta.Jacobian.toWeierstrass_toAffine _ h1,
      Lurk.Vesta.Jacobian.toWeierstrass_toAffine _ h2]
  affineScalarMul_onCurve := fun _ s hP => Lurk.Vesta.Affine.isOnCurve_scalarMul hP s
  affineScalarMul_toG := fun P s hP => hch.scalarMul_toMathlib P s hP
  batchToAffine_size := Lurk.Vesta.batchToAffine_size
  batchToAffine_onCurve := fun js i hi hj => Lurk.Vesta.batchToAffine_isOnCurve js i hi hj
  batchToAffine_toG := by
    intro js i hi hj
    change Vesta.toMathlib ((Lurk.Vesta.batchToAffine js)[i]'(Lurk.Vesta.batchToAffine_size js ▸ hi)) =
      Vesta.toMathlib js[i].toAffine
    have hbi := Lurk.Vesta.batchToAffine_isOnCurve js i hi hj
    have hai := Lurk.Vesta.Jacobian.isOnCurve_toAffine hj
    rw [Vesta.toMathlib_eq_toWeierstrass hbi, Vesta.toMathlib_eq_toWeierstrass hai,
      Lurk.Vesta.Jacobian.toWeierstrass_toAffine _ hj,
      Lurk.Vesta.batchToAffine_toWeierstrass js i hi hj]
  msm_onCurve := fun bs ss hlen hb =>
    Lurk.Vesta.msm_isOnCurve bs ss (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hlen) hUS) hb
  msm_toG := by
    intro bs ss hlen hb
    change Vesta.toMathlib (Lurk.Vesta.msm bs ss).toAffine = _
    have hUS' : min bs.size ss.size * 64 < USize.size :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 64 hlen) hUS
    have hm_on := Lurk.Vesta.msm_isOnCurve bs ss hUS' hb
    have hm_aff := Lurk.Vesta.Jacobian.isOnCurve_toAffine hm_on
    rw [Vesta.toMathlib_eq_toWeierstrass hm_aff, Lurk.Vesta.Jacobian.toWeierstrass_toAffine _ hm_on,
      Lurk.Vesta.msm_toWeierstrass bs ss hUS' hb]
    dsimp only [Lurk.Vesta.msmSpecSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Vesta.toMathlib_eq_toWeierstrass (hb i.val (lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))]
    rfl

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

/-- Algebraic one-round halving invariant for `Vesta.IPA` over Mathlib's `VestaCurve`. -/
theorem Vesta.IPA.proveRoundsLoop_round_step (hch : Vesta.CurveHomomorphic)
    (uScaled ckH : Lurk.Vesta.Affine) (rand : IPARandomness PallasFp) (j : Nat)
    (aCur bCur : Array PallasFp) (gCur : Array Lurk.Vesta.Affine) (rACur uj : PallasFp)
    {half : Nat} (ha : aCur.size = 2 * half) (hb : bCur.size = 2 * half) (hg : gCur.size = 2 * half)
    (hUS : half * 64 < USize.size)
    (huScaled : uScaled.isOnCurve = true) (hckH : ckH.isOnCurve = true)
    (hg_on : ∀ i (hi : i < gCur.size), gCur[i].isOnCurve = true)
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
    let msmL := Lurk.Vesta.msm gR aL
    let msmR := Lurk.Vesta.msm gL aR
    let ljJ := (msmL.add (uScaled.scalarMul cL)).add (ckH.scalarMul rLj)
    let rjJ := (msmR.add (uScaled.scalarMul cR)).add (ckH.scalarMul rRj)
    let lrAff := Lurk.Vesta.batchToAffine #[ljJ, rjJ]
    let lj := lrAff.getD 0 Lurk.Vesta.Affine.inf
    let rj := lrAff.getD 1 Lurk.Vesta.Affine.inf
    let uInvj := uj⁻¹
    let aNext := IPACore.foldScalarHalves aL aR uj uInvj
    let bNext := IPACore.foldScalarHalves bL bR uInvj uj
    let gNext := IPACore.foldGenHalves Vesta.IPA.ops gL gR uInvj uj
    let rANext := rACur + (uj * uj) * rLj + (uInvj * uInvj) * rRj
    lj.isOnCurve = true ∧
    rj.isOnCurve = true ∧
    aNext.size = half ∧
    bNext.size = half ∧
    gNext.size = half ∧
    (∀ i (hi : i < gNext.size), gNext[i].isOnCurve = true) ∧
    (∀ i (hi : i < half),
      Vesta.toMathlib (gNext[i]'(by
        have hgN : gNext.size = half := by
          dsimp only [gNext]
          rw [vesta_foldGenHalves_size, Array.size_extract, Array.size_extract, hg]; omega
        omega)) =
        uInvj.toNat • Vesta.toMathlib (gL[i]'(by simp [gL, Array.size_extract, hg]; omega)) +
        uj.toNat • Vesta.toMathlib (gR[i]'(by simp [gR, Array.size_extract, hg]; omega))) ∧
    (∑ i : Fin half,
      (aNext[i.val]'(by
        have haN : aNext.size = half := by
          dsimp only [aNext]
          rw [IPACore.foldScalarHalves_size, Array.size_extract, Array.size_extract, ha]; omega
        omega)).toNat •
        Vesta.toMathlib (gNext[i.val]'(by
          have hgN : gNext.size = half := by
            dsimp only [gNext]
            rw [vesta_foldGenHalves_size, Array.size_extract, Array.size_extract, hg]; omega
          omega)) +
      (MLE.innerProd aNext bNext).toNat • Vesta.toMathlib uScaled +
      rANext.toNat • Vesta.toMathlib ckH =
      (∑ i : Fin (2 * half),
        (aCur[i.val]'(ha.symm ▸ i.isLt)).toNat • Vesta.toMathlib (gCur[i.val]'(hg.symm ▸ i.isLt)) +
        (MLE.innerProd aCur bCur).toNat • Vesta.toMathlib uScaled +
        rACur.toNat • Vesta.toMathlib ckH) +
      (uj * uj).toNat • Vesta.toMathlib lj +
      (uInvj * uInvj).toNat • Vesta.toMathlib rj) := by
  rcases Lurk.Nova.proveRoundsLoop_round_step (Vesta.IPA.mkCoreModel hch half hUS) uScaled ckH rand j
      aCur bCur gCur rACur uj ha hb hg (le_refl half) huScaled hckH hg_on huj with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Exact iff characterization of `Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut`
over Mathlib's `VestaCurve` under `Vesta.PedersenHomomorphic ck`. -/
theorem Vesta.IPA.verify_eq_ok_iff {ck : Lurk.Vesta.GeneratorParams}
    (hck : Vesta.PedersenHomomorphic ck)
    (tr : ByteTranscript) (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp)
    (vEval : PallasFp) (proof : IPAProof Lurk.Vesta.Affine PallasFp) (trOut : ByteTranscript) :
    Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ↔
      1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ ck.gens.size ∧
      proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
      (∃ U, Vesta.IPA.deriveU? = some U ∧
        U.isOnCurve = true ∧
        ck.h.isOnCurve = true ∧
        C.isOnCurve = true ∧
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
                proof.z2.toNat • Vesta.toMathlib ck.h) := by
  let M := Vesta.IPA.mkCoreModel hck.toCurveHomomorphic 0 (Nat.zero_mul 64 ▸ USize.size_pos)
  have hcommit_ok : ∀ s' : Array PallasFp, s'.size = 2 ^ rPoint.size → 2 ^ rPoint.size ≤ ck.gens.size →
      ∃ gAcc, Lurk.Vesta.commitChecked ck s' = Except.ok gAcc ∧ M.isOnJac gAcc := by
    intro s' hs' hgens
    exact ⟨Lurk.Vesta.commit ck s', vesta_commitChecked_eq_commit_of_le ck s' (by omega),
      vesta_commit_isOnCurve_of_pedersen hck s' (by omega)⟩
  have hcore := verifyWith_eq_ok_iff M "Vesta" Vesta.IPA.deriveU? ck.gens.size ck.h
    (Lurk.Vesta.commitChecked ck) tr C rPoint vEval proof trOut hcommit_ok
  change Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ↔ _ at hcore
  rw [hcore]
  constructor
  · rintro ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
      w, us, c, gAcc, hrep, hus, hgAcc_ok, halg⟩
    refine ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
      w, us, c, hrep, hus, ?_⟩
    intro hL' hR' hus'
    dsimp only
    rw [vesta_foldGenScalars_eq, vesta_computeFinalB_eq]
    have hs'_sz : (@Lurk.Nova.foldGenScalars PallasFp (Fp.fieldModelToPrimeField PallasFp) proof.z1 us (batchInvert us)).size =
        2 ^ rPoint.size := by
      rw [Lurk.Nova.foldGenScalars_size, batchInvert_size, min_self, hus']
    have hg_eq : gAcc = Lurk.Vesta.commit ck (@Lurk.Nova.foldGenScalars PallasFp (Fp.fieldModelToPrimeField PallasFp) proof.z1 us (batchInvert us)) := by
      have h1 : Except.ok gAcc = Except.ok (Lurk.Vesta.commit ck _) :=
        hgAcc_ok.symm.trans (vesta_commitChecked_eq_commit_of_le ck _ (by omega))
      cases h1; rfl
    have hg_mathlib : M.toGJ gAcc =
        Vesta.toMathlib (Lurk.Vesta.commitBlindedAffine ck (@Lurk.Nova.foldGenScalars PallasFp (Fp.fieldModelToPrimeField PallasFp) proof.z1 us (batchInvert us)) 0) := by
      rw [hg_eq, vesta_commitBlindedAffine_zero_eq ck _ hck.h_onCurve]; rfl
    have h0 := halg hL' hR' hus'
    rw [hg_mathlib] at h0
    exact h0
  · rintro ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
      w, us, c, hrep, hus, halg⟩
    have hs'_sz : (@Lurk.Nova.foldGenScalars PallasFp (Fp.fieldModelToPrimeField PallasFp) proof.z1 us (batchInvert us)).size ≤ ck.gens.size := by
      rw [Lurk.Nova.foldGenScalars_size, batchInvert_size, min_self, hus]; exact hgens
    refine ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
      w, us, c, Lurk.Vesta.commit ck (@Lurk.Nova.foldGenScalars PallasFp (Fp.fieldModelToPrimeField PallasFp) proof.z1 us (batchInvert us)),
      hrep, hus, vesta_commitChecked_eq_commit_of_le ck _ hs'_sz, ?_⟩
    intro hL' hR' hus'
    have hg_mathlib : M.toGJ (Lurk.Vesta.commit ck (@Lurk.Nova.foldGenScalars PallasFp (Fp.fieldModelToPrimeField PallasFp) proof.z1 us (batchInvert us))) =
        Vesta.toMathlib (Lurk.Vesta.commitBlindedAffine ck (@Lurk.Nova.foldGenScalars PallasFp (Fp.fieldModelToPrimeField PallasFp) proof.z1 us (batchInvert us)) 0) := by
      rw [vesta_commitBlindedAffine_zero_eq ck _ hck.h_onCurve]; rfl
    rw [hg_mathlib]
    have h0 := halg hL' hR' hus'
    dsimp only at h0 ⊢
    rw [vesta_foldGenScalars_eq, vesta_computeFinalB_eq] at h0
    exact h0

/-- Exact iff characterization of `Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut`
discharged directly from `ck.Valid`, `USize` bound, and Vesta group order via `PedersenBridge`. -/
theorem Vesta.IPA.verify_eq_ok_iff_of_valid {ck : Lurk.Vesta.GeneratorParams}
    (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    (tr : ByteTranscript) (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp)
    (vEval : PallasFp) (proof : IPAProof Lurk.Vesta.Affine PallasFp) (trOut : ByteTranscript) :
    Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut ↔
      1 ≤ rPoint.size ∧ rPoint.size ≤ 62 ∧ 2 ^ rPoint.size ≤ ck.gens.size ∧
      proof.L.size = rPoint.size ∧ proof.R.size = rPoint.size ∧
      (∃ U, Vesta.IPA.deriveU? = some U ∧
        U.isOnCurve = true ∧
        ck.h.isOnCurve = true ∧
        C.isOnCurve = true ∧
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

/-- Extraction corollary: when `Vesta.IPA.verify` succeeds, the Schnorr verification equation
holds in Mathlib's `VestaCurve` with `commitBlindedAffine ck s' 0` expanded to the folded
generator sum. -/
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
              proof.z2.toNat • Vesta.toMathlib ck.h) := by
  obtain ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
    w, us, c, hrep, hus, halg⟩ :=
    (Vesta.IPA.verify_eq_ok_iff hck tr C rPoint vEval proof trOut).mp hv
  refine ⟨hk1, hk2, hgens, hL, hR, U, hU, hU_on, hck_on, hC_on, hrS_on, hL_on, hR_on,
    w, us, c, hrep, hus, ?_⟩
  intro _hgens hL' hR' hus'
  dsimp only
  simp only [vesta_foldGenScalars_eq, vesta_computeFinalB_eq]
  have hs'_sz : (@Lurk.Nova.foldGenScalars PallasFp (Fp.fieldModelToPrimeField PallasFp) proof.z1 us (batchInvert us)).size =
      2 ^ rPoint.size := by
    rw [Lurk.Nova.foldGenScalars_size, batchInvert_size, min_self, hus']
  have hc_fin := vesta_commitBlindedAffine_zero_toMathlib_fin hck
    (@Lurk.Nova.foldGenScalars PallasFp (Fp.fieldModelToPrimeField PallasFp) proof.z1 us (batchInvert us)) hs'_sz hgens
  have h0 := halg hL' hR' hus'
  dsimp only at h0
  rw [vesta_foldGenScalars_eq, vesta_computeFinalB_eq, hc_fin] at h0
  exact h0

/-- Extraction corollary from `ck.Valid` when `Vesta.IPA.verify` succeeds. -/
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

/-- Completeness of `Vesta.IPA.prove` wrt `Vesta.IPA.verify`, the Schnorr base check, and the
folded Pedersen commitment identity `z1 • G0 = commitBlindedAffine ck (foldGenScalars z1 u uInv) 0`
under `Vesta.PedersenHomomorphic ck` and any Mathlib opening of `C`. -/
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
    let tr1 := ByteTranscript.absorbVestaPoint tr "ipa_U" U
    let tr2 := ByteTranscript.absorbVestaPoint tr1 "ipa_C" C
    let tr3 := TranscriptField.absorbArray tr2 "ipa_r" rPoint
    let tr4 := TranscriptField.absorb tr3 "ipa_v" vEval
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
  let M := Vesta.IPA.mkCoreModel hck.toCurveHomomorphic (2 ^ rPoint.size) hUS
  obtain ⟨proof, trOut, us, c, a0, b0, rAFinal, g0,
    hprove_ok, hrep_ok, hL_sz, hR_sz, hus_sz, htail_on, hrS_on, hg0_on,
    hb0_eq, hz1_eq, hz2_eq, _huScaled_G, hgen_fold, halg_pair⟩ :=
    proveWith_complete M "Vesta" Vesta.IPA.deriveU? Vesta.IPA.deriveU hU_eq hU_on ck.gens ck.h tr C rPoint
      vEval a rA rand hk_pos hk_le ha_sz hgens_le (le_refl _)
      (fun i hi => hck.gens_onCurve i (by omega)) hck.h_onCurve hC_on hv_eq hC_open
  obtain ⟨hschnorr, hverify_alg⟩ := halg_pair hL_sz hR_sz hus_sz
  have hgen_commit : ∀ (z : PallasFp) (hu : us.size = rPoint.size),
      z.toNat • Vesta.toMathlib g0 =
        Vesta.toMathlib (Lurk.Vesta.commitBlindedAffine ck (Vesta.IPA.foldGenScalars z us (batchInvert us)) 0) := by
    intro z hu
    rw [vesta_foldGenScalars_eq]
    have hs_sz : (@Lurk.Nova.foldGenScalars PallasFp (Fp.fieldModelToPrimeField PallasFp) z us (batchInvert us)).size =
        2 ^ rPoint.size := by
      rw [Lurk.Nova.foldGenScalars_size, batchInvert_size, min_self, hu]
    rw [vesta_commitBlindedAffine_zero_toMathlib_fin hck _ hs_sz hgens_le]
    exact hgen_fold z hu
  have hverify_ok : Vesta.IPA.verify ck tr C rPoint vEval proof = Except.ok trOut := by
    refine (Vesta.IPA.verify_eq_ok_iff hck tr C rPoint vEval proof trOut).mpr
      ⟨hk_pos, hk_le, hgens_le, hL_sz, hR_sz, Vesta.IPA.deriveU, hU_eq, hU_on, hck.h_onCurve, hC_on, hrS_on,
        fun i hi hLi => (htail_on i hi hLi (by omega) (by omega)).1,
        fun i hi hRi => (htail_on i hi (by omega) hRi (by omega)).2.1,
        _, us, c, hrep_ok, hus_sz, ?_⟩
    intro hL' hR' hus'
    dsimp only
    rw [vesta_foldGenScalars_eq, vesta_computeFinalB_eq]
    have hs_sz : (@Lurk.Nova.foldGenScalars PallasFp (Fp.fieldModelToPrimeField PallasFp) proof.z1 us (batchInvert us)).size =
        2 ^ rPoint.size := by
      rw [Lurk.Nova.foldGenScalars_size, batchInvert_size, min_self, hus']
    rw [vesta_commitBlindedAffine_zero_toMathlib_fin hck _ hs_sz hgens_le]
    rw [hb0_eq] at hverify_alg
    exact hverify_alg
  change Vesta.IPA.prove ck tr C rPoint vEval a rA rand = Except.ok (proof, trOut) at hprove_ok
  exact ⟨proof, trOut, us, c, a0, b0, rAFinal, g0, hprove_ok, hverify_ok, hrep_ok,
    hL_sz, hR_sz, hus_sz, hg0_on, hb0_eq, hz1_eq, hz2_eq, hschnorr, hgen_commit⟩

/-- Completeness of `Vesta.IPA.prove` when `C = Lurk.Vesta.commitBlindedAffine ck a rA`. -/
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
    let tr1 := ByteTranscript.absorbVestaPoint tr "ipa_U" U
    let tr2 := ByteTranscript.absorbVestaPoint tr1 "ipa_C" C
    let tr3 := TranscriptField.absorbArray tr2 "ipa_r" rPoint
    let tr4 := TranscriptField.absorb tr3 "ipa_v" vEval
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
  have hC_on : C.isOnCurve = true := by
    rw [hC]; exact hck.commitBlindedAffine_isOnCurve a rA (by omega)
  have hC_open : Vesta.toMathlib C =
      (∑ i : Fin (2 ^ rPoint.size),
        (a[i.val]'(ha_sz.symm ▸ i.isLt)).toNat • Vesta.toMathlib (ck.gens[i.val]'(by omega))) +
      rA.toNat • Vesta.toMathlib ck.h := by
    rw [hC, vesta_commitBlindedAffine_toMathlib_fin hck a ha_sz rA hgens_le]
  exact Vesta.IPA.prove_complete_toMathlib hck hU tr C rPoint vEval a rA rand
    hk_pos hk_le ha_sz hgens_le hUS hC_on hv_eq hC_open

/-- Completeness of `Vesta.IPA.prove` discharged directly from `ck.Valid`, `USize` bound, and
Vesta group order via `PedersenBridge`. -/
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
    let tr1 := ByteTranscript.absorbVestaPoint tr "ipa_U" U
    let tr2 := ByteTranscript.absorbVestaPoint tr1 "ipa_C" C
    let tr3 := TranscriptField.absorbArray tr2 "ipa_r" rPoint
    let tr4 := TranscriptField.absorb tr3 "ipa_v" vEval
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

/-- Completeness of `Vesta.IPA.prove` discharged from explicit valid packed bases, on-curve
generators, `USize` bound, and Vesta group order via `PedersenBridge`. -/
theorem Vesta.IPA.prove_complete_of_generators {ck : Lurk.Vesta.GeneratorParams}
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true), Pasta.p • P.toWeierstrass hP = 0)
    (hU : Vesta.IPA.deriveU?.isSome = true)
    (tr : ByteTranscript) (C : Lurk.Vesta.Affine) (rPoint : Array PallasFp)
    (vEval : PallasFp) (a : Array PallasFp) (rA : PallasFp) (rand : IPARandomness PallasFp)
    (hk_pos : 1 ≤ rPoint.size) (hk_le : rPoint.size ≤ 62)
    (ha_sz : a.size = 2 ^ rPoint.size) (hgens_le : 2 ^ rPoint.size ≤ ck.gens.size)
    (hC : C = Lurk.Vesta.commitBlindedAffine ck a rA)
    (hv_eq : vEval = MLE.innerProd a (EqPoly.evals rPoint)) :
    let U := Vesta.IPA.deriveU
    let tr1 := ByteTranscript.absorbVestaPoint tr "ipa_U" U
    let tr2 := ByteTranscript.absorbVestaPoint tr1 "ipa_C" C
    let tr3 := TranscriptField.absorbArray tr2 "ipa_r" rPoint
    let tr4 := TranscriptField.absorb tr3 "ipa_v" vEval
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
