module

public import Lurk.Nova.MLE
public import LurkProofs.PastaField
public import LurkProofs.Nova.RelaxedR1CS

/-!
# Formal Verification of MSB-First Multilinear Extensions (`Lurk/Nova/MLE.lean`)

Proves the algebraic specifications for big-endian (MSB-first) multilinear polynomial operations
and sparse Spartan matrix evaluation over any `[Lurk.FieldModel F]`:
1. `EqPoly`: closed-form products, Boolean Lagrange/delta properties, `evals_size`, `evals_getElem_eq_evalBits`, `sum_evals`.
2. `MLE`: `innerProd` closed forms/linearity/zero-padding, `eval_eq_dot_evals`, `eval_bindFirst`, `eval_bits`, `eval_padPow2Zero`.
3. Split-`Z` and sparse matrices: `R1CSShape` pow2 lemmas, `evalUX_eq`, `eval_splitZ`, `assembleSplitZ_getElem_spartanCol`,
   `evalSparseMatrix_eq`, `evalSparseABC_eq`, `buildBoundMatrixRowComb` bridges, `sparseMat_sum_eq`, `eval_sparseABC_mul_splitZ`,
   and `satRelaxed_outerSum_eq_zero`.
-/

@[expose] public section

namespace Lurk.Nova

section Helpers

private theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)

private theorem testBit_lt_two_pow {n k : Nat} (h : n < 2 ^ k) : n.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; simp [Nat.div_eq_of_lt h]

private theorem testBit_add_two_pow_lt {m s k : Nat} (h : k < s) :
    (2 ^ s + m).testBit k = m.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      show 2 ^ s = 2 ^ k * (2 * 2 ^ (s - k - 1)) by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega,
      Nat.mul_add_div (two_pow_pos k)]
  simp [Nat.add_mod]

private theorem testBit_ge_two_pow_lt {n s : Nat} (hlo : 2 ^ s ≤ n) (hhi : n < 2 ^ (s + 1)) :
    n.testBit s = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; rw [Nat.pow_succ'] at hhi
  have hdiv : n / 2 ^ s = 1 := Nat.div_eq_of_lt_le (by simpa using hlo) (by omega)
  simp [hdiv]

private theorem eq_of_testBit_eq_lt {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ j, j < k → a.testBit j = b.testBit j) : a = b := by
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < k
  · exact h j hj
  · rw [testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
        testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem list_sum_map_const_mul {F : Type} [CommSemiring F] (c : F) (l : List F) :
    (l.map (c * ·)).sum = c * l.sum := by induction l <;> simp [*, mul_add]

private theorem ico_succ {i n : Nat} (h : i < n) :
    Finset.Ico i n = insert i (Finset.Ico (i + 1) n) := by
  ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega

private theorem fin_prod_eq_ico_zero {M : Type} [CommMonoid M] (n : Nat) (f : ∀ k, k < n → M) :
    (∏ i : Fin n, f i.val i.isLt) = ∏ k ∈ Finset.Ico 0 n, if hk : k < n then f k hk else 1 := by
  rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => by simp [i.isLt]

private theorem fin_sum_eq_ico_zero {M : Type} [AddCommMonoid M] (n : Nat) (f : ∀ k, k < n → M) :
    (∑ i : Fin n, f i.val i.isLt) = ∑ k ∈ Finset.Ico 0 n, if hk : k < n then f k hk else 0 := by
  rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]

private theorem fin_sum_cast {M : Type} [AddCommMonoid M] {m n : Nat} (h : m = n) (f : Fin n → M) :
    (∑ i : Fin m, f (i.cast h)) = ∑ j : Fin n, f j := Fintype.sum_equiv (finCongr h) _ _ fun _ => rfl

private theorem fin_sum_array_eq_toList_sum {M : Type} [AddCommMonoid M] (a : Array M) :
    (∑ i : Fin a.size, a[i]) = a.toList.sum := by
  rcases a with ⟨l⟩; induction l with | nil => simp | cons x xs ih => rw [List.sum_cons, ← ih]; exact Fin.sum_univ_succ _

private theorem array_getD_lt {α : Type} (a : Array α) {i : Nat} (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by simp [Array.getD, h]

private theorem array_getD_ge {α : Type} (a : Array α) {i : Nat} (d : α) (h : ¬ i < a.size) :
    a.getD i d = d := by simp [Array.getD, h]

private theorem array_getD_append {α : Type} (a b : Array α) (d : α) (i : Nat) :
    (a ++ b).getD i d = if i < a.size then a.getD i d else b.getD (i - a.size) d := by
  simp only [Array.getD]; split_ifs <;> grind

end Helpers

/-! ## Section 1: Equality Polynomial (`EqPoly`) -/

section EqPolyProofs

variable {F : Type} [FieldModel F]

private theorem eqPoly_evalLoop_eq (r x : Array F) (hsz : r.size = x.size) (j : Nat) (acc : F) :
    EqPoly.evalLoop r x j acc =
      acc * ∏ k ∈ Finset.Ico j r.size,
        if hk : k < r.size then r[k] * x[k]'(hsz ▸ hk) + (1 - r[k]) * (1 - x[k]'(hsz ▸ hk)) else 1 := by
  generalize hn : r.size - j = n
  induction n generalizing j acc with
  | zero => rw [EqPoly.evalLoop, Finset.Ico_eq_empty_of_le (show r.size ≤ j by omega)]; simp [show ¬ j < r.size by omega]
  | succ n ih =>
    have hj : j < r.size := by omega
    rw [EqPoly.evalLoop]; simp only [hj, hsz ▸ hj, ↓reduceDIte]
    rw [ih (j + 1) _ (by omega), ico_succ hj, Finset.prod_insert (by simp)]; simp only [hj, ↓reduceDIte]; ring

/-- Closed-form product expression for `EqPoly.eval r x` when `r.size = x.size`. -/
theorem EqPoly.eval_eq_prod (r x : Array F) (hsz : r.size = x.size) :
    EqPoly.eval r x =
      ∏ i : Fin r.size, (r[i.val] * x[i.val]'(hsz ▸ i.isLt) + (1 - r[i.val]) * (1 - x[i.val]'(hsz ▸ i.isLt))) := by
  unfold EqPoly.eval
  simp only [show (r.size != x.size) = false by simp [hsz], Bool.false_eq_true, ↓reduceIte]
  rw [eqPoly_evalLoop_eq r x hsz 0 1, one_mul, ← fin_prod_eq_ico_zero]

private theorem eqPoly_evalBitsLoop_eq (r : Array F) (idx j : Nat) (acc : F) :
    EqPoly.evalBitsLoop r idx j acc =
      acc * ∏ k ∈ Finset.Ico j r.size,
        if hk : k < r.size then if idx.testBit (r.size - 1 - k) then r[k] else 1 - r[k] else 1 := by
  generalize hn : r.size - j = n
  induction n generalizing j acc with
  | zero => rw [EqPoly.evalBitsLoop, Finset.Ico_eq_empty_of_le (show r.size ≤ j by omega)]; simp [show ¬ j < r.size by omega]
  | succ n ih =>
    have hj : j < r.size := by omega
    rw [EqPoly.evalBitsLoop]; simp only [hj, ↓reduceDIte]
    rw [ih (j + 1) _ (by omega), ico_succ hj, Finset.prod_insert (by simp)]; simp only [hj, ↓reduceDIte]; ring

/-- Closed-form product expression for `EqPoly.evalBits r idx`. -/
theorem EqPoly.evalBits_eq_prod (r : Array F) (idx : Nat) :
    EqPoly.evalBits r idx =
      ∏ j : Fin r.size, (if idx.testBit (r.size - 1 - j.val) then r[j.val] else 1 - r[j.val]) := by
  unfold EqPoly.evalBits; rw [eqPoly_evalBitsLoop_eq r idx 0 1, one_mul, ← fin_prod_eq_ico_zero]

/-- MSB-first bit array representation of a natural number `idx` at `s` bits. -/
def bitVecMSB (s idx : Nat) : Array F :=
  Array.ofFn (n := s) fun j : Fin s => if idx.testBit (s - 1 - j.val) then 1 else 0

@[simp] theorem bitVecMSB_size (s idx : Nat) : (bitVecMSB (F := F) s idx).size = s := by simp [bitVecMSB]

@[simp] theorem bitVecMSB_getElem (s idx : Nat) {j : Nat} (hj : j < s) :
    (bitVecMSB (F := F) s idx)[j]'(by simp [hj]) = if idx.testBit (s - 1 - j) then 1 else 0 := by simp [bitVecMSB]

/-- `EqPoly.evalBits r idx` equals `EqPoly.eval r (bitVecMSB r.size idx)`. -/
theorem EqPoly.eval_bitVecMSB_eq_evalBits (r : Array F) (idx : Nat) :
    EqPoly.eval r (bitVecMSB r.size idx) = EqPoly.evalBits r idx := by
  rw [EqPoly.eval_eq_prod r (bitVecMSB r.size idx) (by simp), EqPoly.evalBits_eq_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [bitVecMSB_getElem r.size idx j.isLt]; cases idx.testBit (r.size - 1 - j.val) <;> simp

/-- Boolean hypercube Lagrange property for `EqPoly.eval`. -/
theorem EqPoly.eval_bool (r x : Array F) (hsz : r.size = x.size)
    (hr : ∀ i (hi : i < r.size), r[i] = 0 ∨ r[i] = 1)
    (hx : ∀ i (hi : i < x.size), x[i] = 0 ∨ x[i] = 1) :
    EqPoly.eval r x = if r = x then 1 else 0 := by
  rw [EqPoly.eval_eq_prod r x hsz]
  by_cases hreq : r = x
  · subst hreq; simp only [↓reduceIte]
    exact Finset.prod_eq_one fun i _ => by rcases hr i.val i.isLt with h | h <;> simp [h]
  · simp only [hreq, ↓reduceIte]
    have ⟨i0, hi0⟩ : ∃ i : Fin r.size, r[i.val] ≠ x[i.val]'(hsz ▸ i.isLt) := by
      by_contra hall; push Not at hall; exact hreq (Array.ext_iff.mpr ⟨hsz, fun i h1 _ => hall ⟨i, h1⟩⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    rcases hr i0.val i0.isLt with h1 | h1 <;> rcases hx i0.val (hsz ▸ i0.isLt) with h2 | h2 <;> simp_all

/-- Boolean hypercube delta property for `EqPoly.evalBits`. -/
theorem EqPoly.evalBits_bool {s idx idx' : Nat} (hidx : idx < 2 ^ s) (hidx' : idx' < 2 ^ s) :
    EqPoly.evalBits (bitVecMSB (F := F) s idx') idx = if idx = idx' then 1 else 0 := by
  rw [← EqPoly.eval_bitVecMSB_eq_evalBits]; simp only [bitVecMSB_size]
  rw [EqPoly.eval_bool (bitVecMSB s idx') (bitVecMSB s idx) (by simp)
    (fun i hi => by simp only [bitVecMSB_size] at hi; rw [bitVecMSB_getElem s idx' hi]; split_ifs <;> simp)
    (fun i hi => by simp only [bitVecMSB_size] at hi; rw [bitVecMSB_getElem s idx hi]; split_ifs <;> simp)]
  by_cases heq : idx = idx'
  · subst heq; simp
  · have hneq : bitVecMSB (F := F) s idx' ≠ bitVecMSB (F := F) s idx := fun harr => heq <|
      eq_of_testBit_eq_lt hidx hidx' fun b hb => by
        have hget := congrArg (fun a : Array F => a.getD (s - 1 - b) 0) harr
        rw [array_getD_lt _ _ (by simp; omega), array_getD_lt _ _ (by simp; omega),
            bitVecMSB_getElem s idx' (by omega), bitVecMSB_getElem s idx (by omega),
            show s - 1 - (s - 1 - b) = b by omega] at hget
        cases h1 : idx.testBit b <;> cases h2 : idx'.testBit b <;> simp_all [zero_ne_one]
    simp [heq, hneq]

/-- Length of `EqPoly.evalsFrom r j`: `2 ^ (r.size - j)`. -/
theorem EqPoly.evalsFrom_size (r : Array F) (j : Nat) :
    (EqPoly.evalsFrom r j).size = 2 ^ (r.size - j) := by
  generalize hn : r.size - j = n
  induction n generalizing j with
  | zero => rw [EqPoly.evalsFrom]; simp [show ¬ j < r.size by omega]
  | succ n ih => rw [EqPoly.evalsFrom]; simp [show j < r.size by omega, ih (j + 1) (by omega), Nat.pow_succ']; omega

/-- Length of `EqPoly.evals r`: `2 ^ r.size`. -/
@[simp] theorem EqPoly.evals_size (r : Array F) : (EqPoly.evals r).size = 2 ^ r.size := by
  simpa [EqPoly.evals] using EqPoly.evalsFrom_size r 0

private theorem evalsFrom_getElem_aux (n : Nat) (r : Array F) (j idx : Nat)
    (hn : r.size - j = n) (hidx : idx < 2 ^ n) :
    (EqPoly.evalsFrom r j)[idx]'(by rw [EqPoly.evalsFrom_size, hn]; exact hidx) =
      EqPoly.evalBitsLoop r idx j 1 := by
  induction n generalizing j idx with
  | zero =>
    have h0 : idx = 0 := by simpa using hidx
    subst h0; unfold EqPoly.evalsFrom EqPoly.evalBitsLoop; simp [show ¬ j < r.size by omega]
  | succ n ih =>
    have hj : j < r.size := by omega
    have hn' : r.size - (j + 1) = n := by omega
    have hsub_sz : (EqPoly.evalsFrom r (j + 1)).size = 2 ^ n := by rw [EqPoly.evalsFrom_size, hn']
    conv_lhs => unfold EqPoly.evalsFrom
    simp only [hj, ↓reduceDIte]
    rw [show EqPoly.evalBitsLoop r idx j 1 =
        (if idx.testBit n then r[j] else 1 - r[j]) * EqPoly.evalBitsLoop r idx (j + 1) 1 by
      rw [eqPoly_evalBitsLoop_eq, eqPoly_evalBitsLoop_eq, ico_succ hj, Finset.prod_insert (by simp)]
      simp only [hj, ↓reduceDIte, one_mul, show r.size - 1 - j = n by omega]]
    by_cases hhalf : idx < 2 ^ n
    · rw [Array.getElem_append_left (by simp [hsub_sz, hhalf]), Array.getElem_map,
        ih (j + 1) idx hn' hhalf, testBit_lt_two_pow hhalf]; simp
    · have hge : 2 ^ n ≤ idx := Nat.le_of_not_lt hhalf
      rw [Array.getElem_append_right (by simp [hsub_sz, hge]), Array.getElem_map]
      simp only [Array.size_map, hsub_sz]
      rw [ih (j + 1) (idx - 2 ^ n) hn' (by rw [Nat.pow_succ'] at hidx; omega),
        testBit_ge_two_pow_lt hge hidx]; simp only [↓reduceIte]
      congr 1; rw [eqPoly_evalBitsLoop_eq, eqPoly_evalBitsLoop_eq, one_mul, one_mul]
      refine Finset.prod_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk; simp only [hk.2, ↓reduceDIte]
      conv_rhs => rw [(Nat.add_sub_cancel' hge).symm]
      rw [testBit_add_two_pow_lt (by omega)]

/-- Entry `idx < 2 ^ (r.size - j)` of `EqPoly.evalsFrom r j` equals `EqPoly.evalBitsLoop r idx j 1`. -/
theorem EqPoly.evalsFrom_getElem (r : Array F) (j : Nat) {idx : Nat} (hidx : idx < 2 ^ (r.size - j)) :
    (EqPoly.evalsFrom r j)[idx]'(by rw [EqPoly.evalsFrom_size]; exact hidx) = EqPoly.evalBitsLoop r idx j 1 :=
  evalsFrom_getElem_aux (r.size - j) r j idx rfl hidx

/-- Entry `idx < 2 ^ r.size` of `EqPoly.evals r` equals `EqPoly.evalBits r idx` (MSB-first). -/
theorem EqPoly.evals_getElem_eq_evalBits (r : Array F) {idx : Nat} (hidx : idx < 2 ^ r.size) :
    (EqPoly.evals r)[idx]'(by rw [EqPoly.evals_size]; exact hidx) = EqPoly.evalBits r idx :=
  EqPoly.evalsFrom_getElem r 0 (by simpa using hidx)

/-- MSB-first Boolean hypercube evaluation formula for `EqPoly.evals r`. -/
theorem EqPoly.evals_get_bool (r : Array F) {idx : Nat} (hidx : idx < 2 ^ r.size) :
    (EqPoly.evals r)[idx]'(by rw [EqPoly.evals_size]; exact hidx) = EqPoly.eval r (bitVecMSB r.size idx) := by
  rw [EqPoly.evals_getElem_eq_evalBits r hidx, EqPoly.eval_bitVecMSB_eq_evalBits]

private theorem evalsFrom_toList_sum (r : Array F) (j : Nat) : (EqPoly.evalsFrom r j).toList.sum = 1 := by
  generalize hn : r.size - j = n
  induction n generalizing j with
  | zero => rw [EqPoly.evalsFrom]; simp [show ¬ j < r.size by omega]
  | succ n ih =>
    rw [EqPoly.evalsFrom]
    simp only [show j < r.size by omega, ↓reduceDIte, Array.toList_append, List.sum_append,
      Array.toList_map, list_sum_map_const_mul, ih (j + 1) (by omega), mul_one]; ring

/-- The hypercube Lagrange table sums to `1`: `(EqPoly.evals r).toList.sum = 1`. -/
theorem EqPoly.sum_evals_toList (r : Array F) : (EqPoly.evals r).toList.sum = 1 := evalsFrom_toList_sum r 0

/-- Sum of all entries in `EqPoly.evals r` over `Fin (EqPoly.evals r).size` equals `1`. -/
theorem EqPoly.sum_evals (r : Array F) : ∑ i : Fin (EqPoly.evals r).size, (EqPoly.evals r)[i] = 1 := by
  rw [fin_sum_array_eq_toList_sum]; exact EqPoly.sum_evals_toList r

end EqPolyProofs

/-! ## Section 2: `MLE` Evaluation, `bindFirst`, `innerProd`, and Zero-Padding -/

section MLEProofs

variable {F : Type} [FieldModel F]

private theorem innerProdLoop_eq (a b : Array F) (i : Nat) (acc : F) :
    MLE.innerProdLoop a b i acc =
      acc + ∑ k ∈ Finset.Ico i (min a.size b.size),
        if hk : k < min a.size b.size then
          a[k]'(lt_of_lt_of_le hk (min_le_left _ _)) * b[k]'(lt_of_lt_of_le hk (min_le_right _ _))
        else 0 := by
  generalize hn : min a.size b.size - i = n
  induction n generalizing i acc with
  | zero => rw [MLE.innerProdLoop, Finset.Ico_eq_empty_of_le (show min a.size b.size ≤ i by omega)]; simp [show ¬ i < min a.size b.size by omega]
  | succ n ih =>
    have hi : i < min a.size b.size := by omega
    rw [MLE.innerProdLoop, ico_succ hi, Finset.sum_insert (by simp)]; simp only [hi, ↓reduceDIte]
    split_ifs with hzero
    · rw [ih (i + 1) acc (by omega)]; rcases by simpa using hzero with h | h <;> simp [h]
    · rw [ih (i + 1) _ (by omega)]; ring

/-- Closed-form sum expression for `MLE.innerProd a b` over `Finset.range (min a.size b.size)`. -/
theorem MLE.innerProd_eq_sum_range (a b : Array F) :
    MLE.innerProd a b = ∑ k ∈ Finset.range (min a.size b.size), a.getD k 0 * b.getD k 0 := by
  unfold MLE.innerProd; rw [innerProdLoop_eq a b 0 0, zero_add, Nat.Ico_zero_eq_range]
  refine Finset.sum_congr rfl fun k hk => ?_; rw [Finset.mem_range] at hk
  simp [hk, Array.getD, lt_of_lt_of_le hk (min_le_left _ _), lt_of_lt_of_le hk (min_le_right _ _)]

/-- Closed-form sum expression for `MLE.innerProd a b` over `Fin (min a.size b.size)`. -/
theorem MLE.innerProd_eq_sum (a b : Array F) :
    MLE.innerProd a b =
      ∑ k : Fin (min a.size b.size),
        a[k.val]'(lt_of_lt_of_le k.isLt (min_le_left _ _)) * b[k.val]'(lt_of_lt_of_le k.isLt (min_le_right _ _)) := by
  rw [MLE.innerProd_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ => by
    simp [Array.getD, lt_of_lt_of_le k.isLt (min_le_left _ _), lt_of_lt_of_le k.isLt (min_le_right _ _)]

/-- `MLE.innerProd a b` for equal-length vectors `a.size = n` and `b.size = n`. -/
theorem MLE.innerProd_eq_sum_of_size {n : Nat} {a b : Array F} (ha : a.size = n) (hb : b.size = n) :
    MLE.innerProd a b = ∑ k : Fin n, a[k.val]'(ha ▸ k.isLt) * b[k.val]'(hb ▸ k.isLt) := by
  rw [MLE.innerProd_eq_sum_range, ha, hb, min_self, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ => by rw [array_getD_lt a 0 (ha ▸ k.isLt), array_getD_lt b 0 (hb ▸ k.isLt)]

/-- `MLE.innerProd` is commutative. -/
theorem MLE.innerProd_comm (a b : Array F) : MLE.innerProd a b = MLE.innerProd b a := by
  rw [MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range, min_comm]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

@[simp] theorem MLE.innerProd_replicate_zero_right (a : Array F) (n : Nat) :
    MLE.innerProd a (Array.replicate n (0 : F)) = 0 := by
  rw [MLE.innerProd_eq_sum]; exact Finset.sum_eq_zero fun _ _ => by simp

@[simp] theorem MLE.innerProd_replicate_zero_left (n : Nat) (b : Array F) :
    MLE.innerProd (Array.replicate n (0 : F)) b = 0 := by
  rw [MLE.innerProd_comm, MLE.innerProd_replicate_zero_right]

/-- `MLE.innerProd` splits across equal-length appends `a₁ ++ a₂` and `b₁ ++ b₂`. -/
theorem MLE.innerProd_append {a₁ a₂ b₁ b₂ : Array F} (h1 : a₁.size = b₁.size) :
    MLE.innerProd (a₁ ++ a₂) (b₁ ++ b₂) = MLE.innerProd a₁ b₁ + MLE.innerProd a₂ b₂ := by
  rw [MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range,
      show min a₁.size b₁.size = b₁.size by omega,
      show min (a₁ ++ a₂).size (b₁ ++ b₂).size = b₁.size + min a₂.size b₂.size by simp; omega,
      Finset.sum_range_add]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun k hk => by rw [Finset.mem_range] at hk; rw [array_getD_append, array_getD_append]; simp [h1, hk])
    (Finset.sum_congr rfl fun k _ => by rw [array_getD_append, array_getD_append]; simp [h1])

/-- Appending trailing zeros on the right preserves `MLE.innerProd` unconditionally. -/
theorem MLE.innerProd_append_replicate_zero_right (a b : Array F) (m : Nat) :
    MLE.innerProd a (b ++ Array.replicate m (0 : F)) = MLE.innerProd a b := by
  rw [MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range,
      show min a.size (b ++ Array.replicate m (0 : F)).size =
        min a.size b.size + (min a.size (b ++ Array.replicate m (0 : F)).size - min a.size b.size) by simp,
      Finset.sum_range_add]
  have hright : ∑ i ∈ Finset.range (min a.size (b ++ Array.replicate m (0 : F)).size - min a.size b.size),
      a.getD (min a.size b.size + i) 0 * (b ++ Array.replicate m 0).getD (min a.size b.size + i) 0 = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [Finset.mem_range, Array.size_append, Array.size_replicate] at hi
      rw [array_getD_append]; simp [show ¬ min a.size b.size + i < b.size by omega, Array.getD]
  rw [hright, add_zero]
  exact Finset.sum_congr rfl fun k hk => by
    rw [Finset.mem_range] at hk; rw [array_getD_append]; simp only [lt_of_lt_of_le hk (min_le_right _ _), ↓reduceIte]

/-- Appending trailing zeros on the left does not change `MLE.innerProd a b`. -/
theorem MLE.innerProd_padPow2Zero_left (a b : Array F) (targetLen : Nat) (_h1 : a.size ≤ b.size) :
    MLE.innerProd (MLE.padPow2Zero a targetLen) b = MLE.innerProd a b := by
  unfold MLE.padPow2Zero; split_ifs
  · rw [MLE.innerProd_comm, MLE.innerProd_append_replicate_zero_right, MLE.innerProd_comm]
  · rfl

/-- `MLE.innerProd` scales in the left argument under `Array.map (c * ·)`. -/
theorem MLE.innerProd_map_left (c : F) (a b : Array F) :
    MLE.innerProd (a.map (c * ·)) b = c * MLE.innerProd a b := by
  rw [MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range, Finset.mul_sum, Array.size_map]
  refine Finset.sum_congr rfl fun k hk => ?_; rw [Finset.mem_range] at hk
  have hka := lt_of_lt_of_le hk (min_le_left _ _)
  rw [array_getD_lt _ _ (by simp [hka]), array_getD_lt a 0 hka, Array.getElem_map]; ring

/-- `MLE.innerProd` scales in the right argument under `Array.map (c * ·)`. -/
theorem MLE.innerProd_map_right (c : F) (a b : Array F) :
    MLE.innerProd a (b.map (c * ·)) = c * MLE.innerProd a b := by
  rw [MLE.innerProd_comm, MLE.innerProd_map_left, MLE.innerProd_comm]

@[simp] theorem MLE.padPow2Zero_size (v : Array F) (targetLen : Nat) :
    (MLE.padPow2Zero v targetLen).size = max v.size targetLen := by
  unfold MLE.padPow2Zero; split_ifs <;> simp <;> omega

theorem MLE.padPow2Zero_getElem_lt (v : Array F) (targetLen : Nat) {i : Nat} (hi : i < v.size) :
    (MLE.padPow2Zero v targetLen)[i]'(by simp; omega) = v[i] := by
  unfold MLE.padPow2Zero; split_ifs <;> [exact Array.getElem_append_left hi; rfl]

theorem MLE.padPow2Zero_getElem_ge (v : Array F) (targetLen : Nat) {i : Nat}
    (hlo : v.size ≤ i) (hhi : i < targetLen) :
    (MLE.padPow2Zero v targetLen)[i]'(by simp; omega) = 0 := by
  unfold MLE.padPow2Zero; simp only [show v.size < targetLen by omega, ↓reduceIte]
  rw [Array.getElem_append_right hlo]; simp

@[simp] theorem MLE.bindFirst_size (v : Array F) (r0 : F) : (MLE.bindFirst v r0).size = v.size / 2 := by
  simp [MLE.bindFirst]

theorem MLE.bindFirst_getElem (v : Array F) (r0 : F) {j : Nat} (hj : j < v.size / 2) :
    (MLE.bindFirst v r0)[j]'(by simp [hj]) =
      (1 - r0) * v[j]'(by omega) + r0 * v[j + v.size / 2]'(by omega) := by
  simp only [MLE.bindFirst, Array.getElem_ofFn]; ring

private theorem eqPoly_evalsFrom_shift (r0 : F) (r : Array F) (j : Nat) :
    EqPoly.evalsFrom (#[r0] ++ r) (j + 1) = EqPoly.evalsFrom r j := by
  generalize hn : r.size - j = n
  induction n generalizing j with
  | zero =>
    conv_lhs => rw [EqPoly.evalsFrom]
    conv_rhs => rw [EqPoly.evalsFrom]
    simp only [show ¬ j < r.size by omega, show ¬ j + 1 < (#[r0] ++ r).size by simp; omega, ↓reduceDIte]
  | succ n ih =>
    have hj : j < r.size := by omega
    have hj1 : j + 1 < (#[r0] ++ r).size := by simp; omega
    conv_lhs => rw [EqPoly.evalsFrom]
    conv_rhs => rw [EqPoly.evalsFrom]
    simp only [hj1, hj, ↓reduceDIte, show (#[r0] ++ r)[j + 1]'hj1 = r[j]'hj by rw [Array.getElem_append_right (by simp)]; simp,
      ih (j + 1) (by omega)]

/-- MSB split identity for `EqPoly.evals`. -/
theorem EqPoly.evals_cons (r0 : F) (r : Array F) :
    EqPoly.evals (#[r0] ++ r) =
      (EqPoly.evals r).map ((1 - r0) * ·) ++ (EqPoly.evals r).map (r0 * ·) := by
  unfold EqPoly.evals; conv_lhs => rw [EqPoly.evalsFrom]; simp [eqPoly_evalsFrom_shift]

/-- `MLE.innerProd` with `EqPoly.evals (#[r0] ++ rRest)` reduces to `MLE.innerProd` after `MLE.bindFirst v r0`. -/
theorem MLE.innerProd_bindFirst (v : Array F) (r0 : F) (rRest : Array F) (hv : v.size = 2 * 2 ^ rRest.size) :
    MLE.innerProd (MLE.bindFirst v r0) (EqPoly.evals rRest) = MLE.innerProd v (EqPoly.evals (#[r0] ++ rRest)) := by
  have hhalf : v.size / 2 = 2 ^ rRest.size := by omega
  have heq_sz := EqPoly.evals_size rRest
  rw [EqPoly.evals_cons, MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range,
      show min (MLE.bindFirst v r0).size (EqPoly.evals rRest).size = 2 ^ rRest.size by simp [hhalf, heq_sz],
      show min v.size ((EqPoly.evals rRest).map ((1 - r0) * ·) ++ (EqPoly.evals rRest).map (r0 * ·)).size =
        2 ^ rRest.size + 2 ^ rRest.size by simp [heq_sz, hv]; omega,
      Finset.sum_range_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_; rw [Finset.mem_range] at hj
  rw [array_getD_lt _ _ (by simp [hhalf, hj]), array_getD_lt _ _ (heq_sz ▸ hj),
      array_getD_lt v 0 (by omega), array_getD_lt v 0 (by omega),
      array_getD_append, array_getD_append, MLE.bindFirst_getElem v r0 (by omega)]
  simp only [Array.size_map, heq_sz, hj, ↓reduceIte, show ¬ 2 ^ rRest.size + j < 2 ^ rRest.size by omega, Nat.add_sub_cancel_left]
  rw [array_getD_lt _ _ (by simp [heq_sz, hj]), array_getD_lt _ _ (by simp [heq_sz, hj]),
      Array.getElem_map, Array.getElem_map,
      show v[j + v.size / 2]'(by omega) = v[2 ^ rRest.size + j]'(by omega) from by congr 1; omega]; ring

private theorem foldl_bindFirst_getD_eq_innerProd_of_pow2 (l : List F) (v : Array F) (hv : v.size = 2 ^ l.length) :
    (l.foldl MLE.bindFirst v).getD 0 0 = MLE.innerProd v (EqPoly.evals l.toArray) := by
  induction l generalizing v with
  | nil =>
    simp only [List.length_nil, pow_zero, List.foldl_nil] at hv ⊢
    rw [show EqPoly.evals (([] : List F).toArray) = #[1] by unfold EqPoly.evals; rw [EqPoly.evalsFrom]; simp,
        MLE.innerProd_eq_sum_of_size hv (by simp)]; simp [Array.getD, show 0 < v.size by omega]
  | cons r0 rs ih =>
    simp only [List.length_cons, Nat.pow_succ'] at hv
    rw [List.foldl_cons, ih (MLE.bindFirst v r0) (by simp; omega),
      show (r0 :: rs).toArray = #[r0] ++ rs.toArray by simp, MLE.innerProd_bindFirst v r0 rs.toArray (by simpa using hv)]

/-- **Fundamental bridge theorem**: whenever `v.size ≤ 2 ^ r.size`, `MLE.eval v r = MLE.innerProd v (EqPoly.evals r)`. -/
theorem MLE.eval_eq_dot_evals (v r : Array F) (hv : v.size ≤ 2 ^ r.size) :
    MLE.eval v r = MLE.innerProd v (EqPoly.evals r) := by
  unfold MLE.eval
  by_cases hemp : v.isEmpty
  · simp [MLE.innerProd_eq_sum_range, Array.isEmpty_iff.mp hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hlt
    · rw [← Array.foldl_toList, foldl_bindFirst_getD_eq_innerProd_of_pow2 r.toList _ (by simp; omega)]
      simpa only [Array.toArray_toList] using
        MLE.innerProd_padPow2Zero_left v (EqPoly.evals r) (2 ^ r.size) (by rw [EqPoly.evals_size]; exact hv)
    · rw [← Array.foldl_toList]; exact foldl_bindFirst_getD_eq_innerProd_of_pow2 r.toList v (by simp; omega)

/-- Binding the first (MSB) coordinate of `v` reduces `MLE.eval` by one variable. -/
theorem MLE.eval_bindFirst (v : Array F) (r0 : F) (rRest : Array F) (hv : v.size = 2 ^ (1 + rRest.size)) :
    MLE.eval (MLE.bindFirst v r0) rRest = MLE.eval v (#[r0] ++ rRest) := by
  have hv' : v.size = 2 * 2 ^ rRest.size := by rw [hv, Nat.add_comm 1, Nat.pow_succ']
  rw [MLE.eval_eq_dot_evals _ _ (by simp; omega),
      MLE.eval_eq_dot_evals _ _ (by simp [hv', Nat.add_comm 1, Nat.pow_succ'])]
  exact MLE.innerProd_bindFirst v r0 rRest hv'

/-- Evaluating `MLE.eval v` at a Boolean point `bitVecMSB s idx` recovers `v.getD idx 0`. -/
theorem MLE.eval_bits (v : Array F) {s idx : Nat} (hv : v.size ≤ 2 ^ s) (hidx : idx < 2 ^ s) :
    MLE.eval v (bitVecMSB s idx) = v.getD idx 0 := by
  rw [MLE.eval_eq_dot_evals v (bitVecMSB s idx) (by simpa using hv), MLE.innerProd_eq_sum_range,
      show min v.size (EqPoly.evals (bitVecMSB (F := F) s idx)).size = v.size by
        rw [EqPoly.evals_size, bitVecMSB_size]; exact min_eq_left hv]
  have hterm : ∀ k ∈ Finset.range v.size,
      v.getD k 0 * (EqPoly.evals (bitVecMSB (F := F) s idx)).getD k 0 = if k = idx then v.getD k 0 else 0 := fun k hk => by
    rw [Finset.mem_range] at hk
    have hk_lt : k < 2 ^ (bitVecMSB (F := F) s idx).size := by rw [bitVecMSB_size]; omega
    have hkeq : k < (EqPoly.evals (bitVecMSB (F := F) s idx)).size := by rw [EqPoly.evals_size]; exact hk_lt
    rw [array_getD_lt _ _ hkeq, EqPoly.evals_getElem_eq_evalBits _ hk_lt,
        EqPoly.evalBits_bool (s := s) (lt_of_lt_of_le hk hv) hidx]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hkv : idx < v.size
  · rw [Finset.sum_eq_single idx (fun _ _ hb => by simp [hb]) (fun h => by simp [Finset.mem_range, hkv] at h)]; simp
  · rw [Finset.sum_eq_zero fun k hk => by rw [Finset.mem_range] at hk; simp [show k ≠ idx by omega], array_getD_ge v 0 hkv]

private theorem eqPoly_evals_prepend_replicate_zero (m : Nat) (r : Array F) :
    EqPoly.evals (Array.replicate m (0 : F) ++ r) =
      EqPoly.evals r ++ Array.replicate ((2 ^ m - 1) * 2 ^ r.size) (0 : F) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Array.replicate (m + 1) (0 : F) = #[(0 : F)] ++ Array.replicate m (0 : F) by
        apply Array.ext (by simp; omega); intro i _ _; cases i <;> simp [Array.getElem_append_right],
      Array.append_assoc, EqPoly.evals_cons, ih]
    simp only [sub_zero, one_mul, zero_mul]
    rw [show (EqPoly.evals r ++ Array.replicate ((2 ^ m - 1) * 2 ^ r.size) (0 : F)).map (fun x : F => x) =
          EqPoly.evals r ++ Array.replicate ((2 ^ m - 1) * 2 ^ r.size) (0 : F) by apply Array.ext (by simp); intro i _ _; simp,
        show (EqPoly.evals r ++ Array.replicate ((2 ^ m - 1) * 2 ^ r.size) (0 : F)).map (fun _ : F => (0 : F)) =
          Array.replicate (2 ^ r.size + (2 ^ m - 1) * 2 ^ r.size) (0 : F) by
          apply Array.ext (by simp [EqPoly.evals_size]); intro i _ _; rw [Array.getElem_map, Array.getElem_replicate],
        Array.append_assoc,
        show ∀ a b, Array.replicate a (0 : F) ++ Array.replicate b (0 : F) = Array.replicate (a + b) (0 : F) from fun a b => by
          apply Array.ext (by simp); intro i _ _; by_cases hi : i < a
          · rw [Array.getElem_append_left (by simp [hi])]; simp
          · rw [Array.getElem_append_right (by simp; omega)]; simp]
    congr 2; have hm := two_pow_pos m
    rw [show (2 ^ m - 1) * 2 ^ r.size + (2 ^ r.size + (2 ^ m - 1) * 2 ^ r.size) =
      ((2 ^ m - 1) + 1 + (2 ^ m - 1)) * 2 ^ r.size by ring, Nat.pow_succ']; congr 1; omega

/-- Prepending MSB zero coordinates via `MLE.liftPointMSB` preserves `MLE.eval`. -/
theorem MLE.eval_padPow2Zero (v r : Array F) (k targetLen : Nat)
    (hv : v.size ≤ 2 ^ r.size) (hrk : r.size ≤ k) (ht : targetLen ≤ 2 ^ k) :
    MLE.eval (MLE.padPow2Zero v targetLen) (MLE.liftPointMSB k r) = MLE.eval v r := by
  have hpad_sz : (MLE.padPow2Zero v targetLen).size ≤ 2 ^ (MLE.liftPointMSB k r).size := by
    unfold MLE.liftPointMSB; simp only [MLE.padPow2Zero_size]
    split_ifs with hlt
    · simp only [Array.size_append, Array.size_replicate, Nat.sub_add_cancel hrk]
      exact max_le (le_trans hv (Nat.pow_le_pow_right (by decide) hrk)) ht
    · rw [show r.size = k by omega]; exact max_le (le_trans hv (Nat.pow_le_pow_right (by decide) hrk)) ht
  rw [MLE.eval_eq_dot_evals _ _ hpad_sz, MLE.eval_eq_dot_evals _ _ hv]; unfold MLE.liftPointMSB
  split_ifs
  · rw [eqPoly_evals_prepend_replicate_zero, MLE.innerProd_append_replicate_zero_right]
    exact MLE.innerProd_padPow2Zero_left v (EqPoly.evals r) targetLen (by rw [EqPoly.evals_size]; exact hv)
  · exact MLE.innerProd_padPow2Zero_left v (EqPoly.evals r) targetLen (by rw [EqPoly.evals_size]; exact hv)

end MLEProofs

/-! ## Section 3: Split-`Z` and Sparse R1CS Matrix Identities -/

section SparseMatrixProofs

private theorem nextPow2_eq_two_pow_log2Pow2 (n : Nat) : nextPow2 n = 2 ^ log2Pow2 (nextPow2 n) := by
  have hlog : ∀ k, Nat.log2 (2 ^ k) = k := fun k => by rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]
  unfold nextPow2 log2Pow2; split_ifs <;> simp [hlog]

/-- `shape.paddedCons = 2 ^ shape.numRoundsX` and `shape.numCons ≤ shape.paddedCons`. -/
theorem R1CSShape.paddedCons_eq_pow2 {F : Type} (shape : R1CSShape F) :
    shape.paddedCons = 2 ^ shape.numRoundsX ∧ shape.numCons ≤ shape.paddedCons ∧ 2 ≤ shape.paddedCons :=
  ⟨nextPow2_eq_two_pow_log2Pow2 _, ArrayLemmas.numCons_le_paddedCons shape, ArrayLemmas.two_le_paddedCons shape⟩

/-- `shape.paddedVarsHalf = 2 ^ shape.numRoundsW`, with `shape.numAux ≤ paddedVarsHalf` and `1 + shape.numPub ≤ paddedVarsHalf`. -/
theorem R1CSShape.paddedVarsHalf_eq_pow2 {F : Type} (shape : R1CSShape F) :
    shape.paddedVarsHalf = 2 ^ shape.numRoundsW ∧ shape.numAux ≤ shape.paddedVarsHalf ∧
    1 + shape.numPub ≤ shape.paddedVarsHalf ∧ 2 ≤ shape.paddedVarsHalf :=
  ⟨nextPow2_eq_two_pow_log2Pow2 _, ArrayLemmas.numAux_le_paddedVarsHalf shape,
    ArrayLemmas.one_add_numPub_le_paddedVarsHalf shape, ArrayLemmas.two_le_paddedVarsHalf shape⟩

/-- `2 * shape.paddedVarsHalf = 2 ^ shape.numRoundsY`. -/
theorem R1CSShape.two_paddedVarsHalf_eq_pow2 {F : Type} (shape : R1CSShape F) :
    2 * shape.paddedVarsHalf = 2 ^ shape.numRoundsY := by
  rw [R1CSShape.numRoundsY, Nat.pow_succ', shape.paddedVarsHalf_eq_pow2.1]

variable {F : Type} [FieldModel F]

private theorem evalUXLoop_eq (X r'y : Array F) (k : Nat) (acc : F) :
    MLE.evalUXLoop X r'y k acc =
      acc + ∑ i ∈ Finset.Ico k X.size, if hi : i < X.size then X[i] * EqPoly.evalBits r'y (i + 1) else 0 := by
  generalize hn : X.size - k = n
  induction n generalizing k acc with
  | zero => rw [MLE.evalUXLoop, Finset.Ico_eq_empty_of_le (show X.size ≤ k by omega)]; simp [show ¬ k < X.size by omega]
  | succ n ih =>
    have hk : k < X.size := by omega
    rw [MLE.evalUXLoop, ico_succ hk, Finset.sum_insert (by simp)]; simp only [hk, ↓reduceDIte]
    rw [ih (k + 1) _ (by omega)]; ring

/-- Closed-form sum for `MLE.evalUX u X r'y`. -/
theorem MLE.evalUX_eq (u : F) (X r'y : Array F) :
    MLE.evalUX u X r'y = u * EqPoly.evalBits r'y 0 + ∑ i : Fin X.size, X[i.val] * EqPoly.evalBits r'y (i.val + 1) := by
  unfold MLE.evalUX; rw [evalUXLoop_eq, ← fin_sum_eq_ico_zero]

/-- `MLE.eval (#[u] ++ X) r'y = MLE.evalUX u X r'y` whenever `1 + X.size ≤ 2 ^ r'y.size`. -/
theorem MLE.eval_ux_eq_evalUX (u : F) (X r'y : Array F) (hsz : 1 + X.size ≤ 2 ^ r'y.size) :
    MLE.eval (#[u] ++ X) r'y = MLE.evalUX u X r'y := by
  rw [MLE.eval_eq_dot_evals (#[u] ++ X) r'y (by simpa using hsz), MLE.evalUX_eq, MLE.innerProd_eq_sum_range,
      show min (#[u] ++ X).size (EqPoly.evals r'y).size = X.size + 1 by simp [EqPoly.evals_size]; omega,
      ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · have h0 := two_pow_pos r'y.size
    simp only [Fin.val_zero]; rw [array_getD_lt _ _ (by simp), array_getD_lt _ _ (by rw [EqPoly.evals_size]; exact h0),
        EqPoly.evals_getElem_eq_evalBits r'y h0, Array.getElem_append_left (by simp)]; rfl
  · have hi : i.val + 1 < 2 ^ r'y.size := by omega
    rw [Fin.val_succ, array_getD_lt _ _ (by simp; omega), array_getD_lt _ _ (by rw [EqPoly.evals_size]; exact hi),
        EqPoly.evals_getElem_eq_evalBits r'y hi, Array.getElem_append_right (by simp)]; simp

/-- **Split-`Z` MLE identity**. -/
theorem MLE.eval_splitZ (shape : R1CSShape F) (W : Array F) (u : F) (X r_y : Array F)
    (hW : W.size ≤ shape.paddedVarsHalf) (hUX : 1 + X.size ≤ shape.paddedVarsHalf)
    (hry : r_y.size = shape.numRoundsY) :
    let r0 := r_y[0]'(by rw [hry, R1CSShape.numRoundsY]; omega)
    let r'y := r_y.extract 1 r_y.size
    MLE.eval (MLE.assembleSplitZ shape W u X) r_y = (1 - r0) * MLE.eval W r'y + r0 * MLE.evalUX u X r'y := by
  dsimp only; set r0 := r_y[0]'(by rw [hry, R1CSShape.numRoundsY]; omega); set r'y := r_y.extract 1 r_y.size
  have hr'y_sz : r'y.size = shape.numRoundsW := by simp [r'y, hry, R1CSShape.numRoundsY]
  have hr_decomp : r_y = #[r0] ++ r'y := by
    apply Array.ext (by simp [hr'y_sz, hry, R1CSShape.numRoundsY]; omega); intro i _ _
    cases i with | zero => simp [r0] | succ k => rw [Array.getElem_append_right (by simp)]; simp [r'y, Nat.add_comm]
  have hnw_pow : shape.paddedVarsHalf = 2 ^ r'y.size := by rw [hr'y_sz]; exact shape.paddedVarsHalf_eq_pow2.1
  have hZ_sz : (MLE.assembleSplitZ shape W u X).size = 2 ^ r_y.size := by
    unfold MLE.assembleSplitZ
    simp only [Array.size_append, MLE.padPow2Zero_size, hry, ← shape.two_paddedVarsHalf_eq_pow2, List.size_toArray, List.length_singleton]
    rw [max_eq_right hW, max_eq_right hUX]; omega
  rw [MLE.eval_eq_dot_evals _ _ (le_of_eq hZ_sz)]
  conv_lhs => rw [hr_decomp, EqPoly.evals_cons]
  unfold MLE.assembleSplitZ
  rw [MLE.innerProd_append (by simp [EqPoly.evals_size, ← hnw_pow, max_eq_right hW]),
      MLE.innerProd_map_right, MLE.innerProd_map_right,
      MLE.innerProd_padPow2Zero_left W _ _ (by rw [EqPoly.evals_size, ← hnw_pow]; exact hW),
      MLE.innerProd_padPow2Zero_left (#[u] ++ X) _ _ (by rw [EqPoly.evals_size, ← hnw_pow]; simpa using hUX),
      ← MLE.eval_eq_dot_evals W r'y (by rw [← hnw_pow]; exact hW),
      ← MLE.eval_eq_dot_evals (#[u] ++ X) r'y (by rw [← hnw_pow]; simpa using hUX),
      MLE.eval_ux_eq_evalUX u X r'y (by rw [← hnw_pow]; exact hUX)]

/-- `R1CSShape.spartanCol` maps any column `j < numAux + 1 + numPub` into `< 2 * paddedVarsHalf`. -/
theorem R1CSShape.spartanCol_lt (numAux paddedVarsHalf numPub j : Nat)
    (haux_le : numAux ≤ paddedVarsHalf) (hpub : 1 + numPub ≤ paddedVarsHalf) (hj : j < numAux + 1 + numPub) :
    R1CSShape.spartanCol numAux paddedVarsHalf j < 2 * paddedVarsHalf := by
  unfold R1CSShape.spartanCol; split_ifs <;> omega

/-- Evaluating `assembleSplitZ` at `spartanCol` matches `assembleRelaxed` for every valid variable. -/
theorem R1CSShape.assembleSplitZ_getElem_spartanCol (shape : R1CSShape F) (W : Array F) (u : F) (X : Array F)
    (hW : W.size = shape.numAux) (hW_le : shape.numAux ≤ shape.paddedVarsHalf)
    (hX_le : 1 + X.size ≤ shape.paddedVarsHalf) {j : Nat} (hj : j < shape.numAux + 1 + X.size) :
    (MLE.assembleSplitZ shape W u X)[R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j]'(by
      unfold MLE.assembleSplitZ; simp only [Array.size_append, MLE.padPow2Zero_size]
      have := R1CSShape.spartanCol_lt shape.numAux shape.paddedVarsHalf X.size j hW_le hX_le hj; omega) =
      (R1CSShape.assembleRelaxed W u X)[j]'(by simp [hW]; exact hj) := by
  have hl_lt : R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j < (MLE.assembleSplitZ shape W u X).size := by
    unfold MLE.assembleSplitZ; simp only [Array.size_append, MLE.padPow2Zero_size]
    have := R1CSShape.spartanCol_lt shape.numAux shape.paddedVarsHalf X.size j hW_le hX_le hj; omega
  rw [← array_getD_lt _ 0 hl_lt, ← array_getD_lt _ 0 (by simp [hW]; exact hj)]
  unfold R1CSShape.spartanCol MLE.assembleSplitZ R1CSShape.assembleRelaxed
  split_ifs with haux
  · have hleft : j < (MLE.padPow2Zero W shape.paddedVarsHalf).size := by simp [hW, hW_le]; omega
    rw [array_getD_append]; simp only [hleft, ↓reduceIte]
    rw [array_getD_lt _ 0 hleft, MLE.padPow2Zero_getElem_lt _ _ (by omega), array_getD_append]
    simp only [show j < (W.push u).size by simp [hW]; omega, ↓reduceIte]
    rw [array_getD_lt _ 0 (by simp [hW]; omega), Array.getElem_push_lt (by omega)]
  · have hnw : (MLE.padPow2Zero W shape.paddedVarsHalf).size = shape.paddedVarsHalf := by simp [hW, hW_le]
    have hlt_ux : j - shape.numAux < (#[u] ++ X).size := by simp; omega
    have hlt_r : j - shape.numAux < (MLE.padPow2Zero (#[u] ++ X) shape.paddedVarsHalf).size := by rw [MLE.padPow2Zero_size]; simp; omega
    rw [array_getD_append, hnw]
    simp only [show ¬ shape.paddedVarsHalf + (j - shape.numAux) < shape.paddedVarsHalf by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [array_getD_lt _ 0 hlt_r, MLE.padPow2Zero_getElem_lt _ _ hlt_ux, ← array_getD_lt _ 0 hlt_ux,
        array_getD_append #[u] X, array_getD_append (W.push u) X]
    simp only [Array.size_push, hW, List.size_toArray, List.length_singleton]
    by_cases hju : j = shape.numAux
    · subst hju; simp only [Nat.sub_self, Nat.one_pos, ↓reduceIte, show shape.numAux < shape.numAux + 1 by omega]
      rw [array_getD_lt #[u] 0 (by simp), array_getD_lt (W.push u) 0 (by simp [hW]),
          show (W.push u)[shape.numAux]'(by simp [hW]) = (W.push u)[W.size]'(by simp) from by congr 1; exact hW.symm,
          Array.getElem_push_eq]; rfl
    · simp only [show ¬ j - shape.numAux < 1 by omega, show ¬ j < shape.numAux + 1 by omega, ↓reduceIte]; congr 1

/-- Remapped sparse row dot product under `R1CSShape.spartanCol`. -/
def spartanRowEval (numAux paddedVarsHalf : Nat) (row : Row F) (v : Array F) : F :=
  rowListEval (row.toList.map fun (j, c) => (R1CSShape.spartanCol numAux paddedVarsHalf j, c)) v

theorem spartanRowEval_assembleSplitZ (shape : R1CSShape F) (row : Row F) (W : Array F) (u : F) (X : Array F)
    (hW : W.size = shape.numAux) (hX : X.size = shape.numPub) (hbounds : ∀ p ∈ row.toList, p.1 < shape.numVars) :
    spartanRowEval shape.numAux shape.paddedVarsHalf row (MLE.assembleSplitZ shape W u X) =
      row.eval (R1CSShape.assembleRelaxed W u X) := by
  have hW_le := shape.paddedVarsHalf_eq_pow2.2.1
  have hX_le : 1 + X.size ≤ shape.paddedVarsHalf := hX ▸ shape.paddedVarsHalf_eq_pow2.2.2.1
  unfold spartanRowEval; rw [Row.eval_eq_list]
  suffices ∀ l : List (Nat × F), (∀ p ∈ l, p.1 < shape.numVars) →
      rowListEval (l.map fun (j, c) => (R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j, c))
        (MLE.assembleSplitZ shape W u X) = rowListEval l (R1CSShape.assembleRelaxed W u X) from this row.toList hbounds
  intro l; induction l with
  | nil => intro _; simp
  | cons p tl ih =>
    intro hl; have hp : p.1 < shape.numAux + 1 + X.size := hX ▸ hl p (List.mem_cons_self ..)
    have hcol_lt : R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf p.1 < (MLE.assembleSplitZ shape W u X).size := by
      unfold MLE.assembleSplitZ; simp only [Array.size_append, MLE.padPow2Zero_size]
      have := R1CSShape.spartanCol_lt shape.numAux shape.paddedVarsHalf X.size p.1 hW_le hX_le hp; omega
    simp only [List.map_cons, rowListEval_cons, ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
    rw [array_getD_lt _ _ hcol_lt, array_getD_lt _ _ (by simp [hW]; exact hp),
        R1CSShape.assembleSplitZ_getElem_spartanCol shape W u X hW hW_le hX_le hp]

private theorem evalSparseRowLoop_eq (numAux nW : Nat) (row : Row F) (eqRy : Array F) (k : Nat) (acc : F) :
    MLE.evalSparseRowLoop numAux nW row eqRy (-(1 : F)) k acc =
      acc + rowListEval ((row.toList.drop k).map fun (j, c) => (R1CSShape.spartanCol numAux nW j, c)) eqRy := by
  generalize hn : row.size - k = n
  induction n generalizing k acc with
  | zero => rw [MLE.evalSparseRowLoop]; simp [show ¬ k < row.size by omega, List.drop_eq_nil_iff.mpr (show row.toList.length ≤ k by simp; omega)]
  | succ n ih =>
    have hk : k < row.size := by omega
    rw [MLE.evalSparseRowLoop, show row.toList.drop k = row[k] :: row.toList.drop (k + 1) from List.drop_eq_getElem_cons (by simpa using hk)]
    simp only [hk, ↓reduceDIte]; rcases hrowk : row[k] with ⟨j, c⟩
    simp only [List.map_cons, rowListEval_cons, ih (k + 1) _ (by omega)]
    have hstep :
        (if hcol : R1CSShape.spartanCol numAux nW j < eqRy.size then
          let ry := eqRy[R1CSShape.spartanCol numAux nW j]
          if (c == 1) = true then acc + ry else if (c == -1) = true then acc - ry
          else if (ry != 0) = true then acc + c * ry else acc
        else acc) = acc + c * eqRy.getD (R1CSShape.spartanCol numAux nW j) 0 := by
      by_cases hcol : R1CSShape.spartanCol numAux nW j < eqRy.size
      · simp only [hcol, ↓reduceDIte, Array.getD]; split_ifs <;> simp_all; grind
      · simp [Array.getD, hcol]
    rw [hstep, add_assoc]

private theorem evalSparseMatrixLoop_eq (numAux nW : Nat) (M : Array (Row F)) (eqRx eqRy : Array F) (i : Nat) (acc : F) :
    MLE.evalSparseMatrixLoop numAux nW M eqRx eqRy (-(1 : F)) i acc =
      acc + ∑ k ∈ Finset.Ico i (min M.size eqRx.size),
        if hk : k < min M.size eqRx.size then
          eqRx[k]'(lt_of_lt_of_le hk (min_le_right _ _)) *
          spartanRowEval numAux nW (M[k]'(lt_of_lt_of_le hk (min_le_left _ _))) eqRy
        else 0 := by
  generalize hn : min M.size eqRx.size - i = n
  induction n generalizing i acc with
  | zero => rw [MLE.evalSparseMatrixLoop, Finset.Ico_eq_empty_of_le (show min M.size eqRx.size ≤ i by omega)]; simp [show ¬ i < min M.size eqRx.size by omega]
  | succ n ih =>
    have hi : i < min M.size eqRx.size := by omega
    rw [MLE.evalSparseMatrixLoop, ico_succ hi, Finset.sum_insert (by simp)]; simp only [hi, ↓reduceDIte]
    have hrow : MLE.evalSparseRowLoop numAux nW M[i] eqRy (-(1 : F)) 0 0 = spartanRowEval numAux nW M[i] eqRy := by
      rw [evalSparseRowLoop_eq, List.drop_zero, zero_add]; rfl
    split_ifs with h1 h2
    · rw [ih (i + 1) acc (by omega)]; simp [show eqRx[i]'(lt_of_lt_of_le hi (min_le_right _ _)) = 0 by simpa using h1]
    · rw [ih (i + 1) acc (by omega), ← hrow, show MLE.evalSparseRowLoop numAux nW M[i] eqRy (-1) 0 0 = 0 by simpa using h2]; simp
    · rw [ih (i + 1) _ (by omega), hrow]; ring

/-- Closed-form sum for `MLE.evalSparseMatrix`. -/
theorem MLE.evalSparseMatrix_eq (numAux nW : Nat) (M : Array (Row F)) (eqRx eqRy : Array F) :
    MLE.evalSparseMatrix numAux nW M eqRx eqRy =
      ∑ i : Fin (min M.size eqRx.size),
        eqRx[i.val]'(lt_of_lt_of_le i.isLt (min_le_right _ _)) *
        spartanRowEval numAux nW (M[i.val]'(lt_of_lt_of_le i.isLt (min_le_left _ _))) eqRy := by
  unfold MLE.evalSparseMatrix; rw [evalSparseMatrixLoop_eq, zero_add, ← fin_sum_eq_ico_zero]

/-- `MLE.evalSparseABC` agrees identically with three `MLE.evalSparseMatrix` calls. -/
theorem MLE.evalSparseABC_eq (shape : R1CSShape F) (r_x r_y : Array F) :
    MLE.evalSparseABC shape r_x r_y =
      (MLE.evalSparseMatrix shape.numAux shape.paddedVarsHalf shape.r1cs.a (EqPoly.evals r_x) (EqPoly.evals r_y),
       MLE.evalSparseMatrix shape.numAux shape.paddedVarsHalf shape.r1cs.b (EqPoly.evals r_x) (EqPoly.evals r_y),
       MLE.evalSparseMatrix shape.numAux shape.paddedVarsHalf shape.r1cs.c (EqPoly.evals r_x) (EqPoly.evals r_y)) := by
  unfold MLE.evalSparseABC; split_ifs <;> rfl

private theorem accumBoundRowLoop_size (numAux nW : Nat) (row : Row F) (scale negOne : F) (k : Nat) (acc : Array F) :
    (MLE.accumBoundRowLoop numAux nW row scale negOne k acc).size = acc.size := by
  generalize hn : row.size - k = n
  induction n generalizing k acc with
  | zero => rw [MLE.accumBoundRowLoop]; simp [show ¬ k < row.size by omega]
  | succ n ih => rw [MLE.accumBoundRowLoop]; simp only [show k < row.size by omega, ↓reduceDIte]; rw [ih (k + 1) _ (by omega)]; simp [Array.size_modify]

private theorem buildBoundMatrixLoop_size (numAux nW : Nat) (matA matB matC : Array (Row F))
    (eqRx : Array F) (rIn rIn2 negOne : F) (m i : Nat) (acc : Array F) :
    (MLE.buildBoundMatrixLoop numAux nW matA matB matC eqRx rIn rIn2 negOne m i acc).size = acc.size := by
  generalize hn : m - i = n
  induction n generalizing i acc with
  | zero => rw [MLE.buildBoundMatrixLoop]; simp [show ¬ i < m by omega]
  | succ n ih =>
    rw [MLE.buildBoundMatrixLoop]; simp only [show i < m by omega, ↓reduceDIte]
    split_ifs <;> simp only [ih (i + 1) _ (by omega), accumBoundRowLoop_size]

/-- `MLE.buildBoundMatrixRowComb` returns an array of length `2 * shape.paddedVarsHalf`. -/
@[simp] theorem MLE.buildBoundMatrixRowComb_size (shape : R1CSShape F) (eqRx : Array F) (rIn : F) :
    (MLE.buildBoundMatrixRowComb shape eqRx rIn).size = 2 * shape.paddedVarsHalf := by
  unfold MLE.buildBoundMatrixRowComb; rw [buildBoundMatrixLoop_size]; simp

private theorem innerProd_modify_left (acc z : Array F) (hsz : acc.size = z.size) (col : Nat) (delta : F) :
    MLE.innerProd (acc.modify col (· + delta)) z = MLE.innerProd acc z + delta * z.getD col 0 := by
  rw [MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range,
      show min (acc.modify col (· + delta)).size z.size = acc.size by simp [Array.size_modify, hsz],
      show min acc.size z.size = acc.size by simp [hsz]]
  by_cases hcol : col < acc.size
  · have hsum : ∀ i ∈ Finset.range acc.size,
        (acc.modify col (· + delta)).getD i 0 * z.getD i 0 =
        acc.getD i 0 * z.getD i 0 + (if i = col then delta * z.getD i 0 else 0) := fun i hi => by
      rw [Finset.mem_range] at hi
      rw [array_getD_lt _ _ (by simp [Array.size_modify, hi]), array_getD_lt acc 0 hi, array_getD_lt z 0 (hsz ▸ hi), Array.getElem_modify]
      split_ifs <;> grind
    rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_eq_single col (fun _ _ hb => by simp [hb]) (fun h => by simp [Finset.mem_range, hcol] at h)]; simp
  · rw [show acc.modify col (· + delta) = acc by
        apply Array.ext (by simp [Array.size_modify]); intro i _ _; rw [Array.getElem_modify]; split_ifs <;> [omega; rfl],
      array_getD_ge z 0 (by omega), mul_zero, add_zero]

private theorem innerProd_accumBoundRowLoop (numAux nW : Nat) (row : Row F) (scale : F)
    (k : Nat) (acc z : Array F) (hsz : acc.size = z.size) :
    MLE.innerProd (MLE.accumBoundRowLoop numAux nW row scale (-(1 : F)) k acc) z =
      MLE.innerProd acc z + scale * rowListEval ((row.toList.drop k).map fun (j, c) => (R1CSShape.spartanCol numAux nW j, c)) z := by
  generalize hn : row.size - k = n
  induction n generalizing k acc with
  | zero => rw [MLE.accumBoundRowLoop]; simp [show ¬ k < row.size by omega, List.drop_eq_nil_iff.mpr (show row.toList.length ≤ k by simp; omega)]
  | succ n ih =>
    have hk : k < row.size := by omega
    rw [MLE.accumBoundRowLoop, show row.toList.drop k = row[k] :: row.toList.drop (k + 1) from List.drop_eq_getElem_cons (by simpa using hk)]
    simp only [hk, ↓reduceDIte]; rcases hrowk : row[k] with ⟨j, c⟩
    simp only [List.map_cons, rowListEval_cons,
      show (if (c == 1) = true then scale else if (c == -1) = true then -scale else scale * c) = scale * c by split_ifs <;> simp_all]
    rw [ih (k + 1) _ (by simpa [Array.size_modify] using hsz) (by omega), innerProd_modify_left acc z hsz]; ring

private theorem innerProd_accumRow_step (numAux nW : Nat) (M : Array (Row F)) (rx c : F)
    (i : Nat) (acc z : Array F) (hsz : acc.size = z.size) :
    let acc' := if (c == 0) = true then acc
      else if h : i < M.size then MLE.accumBoundRowLoop numAux nW M[i] (rx * c) (-1) 0 acc else acc
    acc'.size = z.size ∧
    MLE.innerProd acc' z = MLE.innerProd acc z +
      if h : i < M.size then (rx * c) * spartanRowEval numAux nW M[i] z else 0 := by
  dsimp only; refine ⟨by split_ifs <;> simp [accumBoundRowLoop_size, hsz], ?_⟩
  by_cases hc : c = 0
  · simp [hc]
  · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · rw [innerProd_accumBoundRowLoop _ _ _ _ _ _ _ hsz, List.drop_zero]; rfl
    · ring

private theorem innerProd_buildBoundMatrixLoop (numAux nW : Nat) (matA matB matC : Array (Row F))
    (eqRx : Array F) (rIn : F) (m i : Nat) (hm : m ≤ eqRx.size) (acc z : Array F) (hsz : acc.size = z.size) :
    MLE.innerProd (MLE.buildBoundMatrixLoop numAux nW matA matB matC eqRx rIn (rIn * rIn) (-(1 : F)) m i acc) z =
      MLE.innerProd acc z +
        ∑ k ∈ Finset.Ico i m,
          if hk : k < m then
            let rx := eqRx[k]'(lt_of_lt_of_le hk hm)
            (if ha : k < matA.size then rx * spartanRowEval numAux nW matA[k] z else 0) +
            (if hb : k < matB.size then (rx * rIn) * spartanRowEval numAux nW matB[k] z else 0) +
            (if hc : k < matC.size then (rx * (rIn * rIn)) * spartanRowEval numAux nW matC[k] z else 0)
          else 0 := by
  generalize hn : m - i = n
  induction n generalizing i acc with
  | zero => rw [MLE.buildBoundMatrixLoop, Finset.Ico_eq_empty_of_le (show m ≤ i by omega)]; simp [show ¬ i < m by omega]
  | succ n ih =>
    have hi : i < m := by omega
    have hirx : i < eqRx.size := lt_of_lt_of_le hi hm
    rw [MLE.buildBoundMatrixLoop, ico_succ hi, Finset.sum_insert (by simp)]; simp only [hi, hirx, ↓reduceDIte]
    by_cases hrx0 : eqRx[i]'hirx = 0
    · simp [hrx0, ih (i + 1) acc hsz (by omega)]
    · simp only [beq_false_of_ne hrx0, Bool.false_eq_true, ↓reduceIte]
      set acc1 := if ha : i < matA.size then MLE.accumBoundRowLoop numAux nW matA[i] (eqRx[i]'hirx) (-1) 0 acc else acc
      have hsz1 : acc1.size = z.size := by dsimp [acc1]; split_ifs <;> simp [accumBoundRowLoop_size, hsz]
      have h1 : MLE.innerProd acc1 z = MLE.innerProd acc z +
          if ha : i < matA.size then (eqRx[i]'hirx) * spartanRowEval numAux nW matA[i] z else 0 := by
        dsimp [acc1]; split_ifs with ha
        · rw [innerProd_accumBoundRowLoop _ _ _ _ _ _ _ hsz, List.drop_zero]; rfl
        · ring
      have ⟨hsz2, h2⟩ := innerProd_accumRow_step numAux nW matB (eqRx[i]'hirx) rIn i acc1 z hsz1
      have ⟨hsz3, h3⟩ := innerProd_accumRow_step numAux nW matC (eqRx[i]'hirx) (rIn * rIn) i _ z hsz2
      rw [ih (i + 1) _ hsz3 (by omega), h3, h2, h1]; ring

/-- **Generic bound-matrix inner-product decomposition**. -/
theorem MLE.innerProd_buildBoundMatrixRowComb (shape : R1CSShape F) (eqRx : Array F) (rIn : F)
    (z : Array F) (hwf : shape.isWellFormed = true) (hcons : shape.numCons ≤ eqRx.size)
    (hz : z.size = 2 * shape.paddedVarsHalf) :
    MLE.innerProd (MLE.buildBoundMatrixRowComb shape eqRx rIn) z =
      (∑ i : Fin shape.numCons, eqRx[i.val]'(lt_of_lt_of_le i.isLt hcons) *
        spartanRowEval shape.numAux shape.paddedVarsHalf (shape.r1cs.a.getD i.val #[]) z) +
      rIn * (∑ i : Fin shape.numCons, eqRx[i.val]'(lt_of_lt_of_le i.isLt hcons) *
        spartanRowEval shape.numAux shape.paddedVarsHalf (shape.r1cs.b.getD i.val #[]) z) +
      rIn ^ 2 * (∑ i : Fin shape.numCons, eqRx[i.val]'(lt_of_lt_of_le i.isLt hcons) *
        spartanRowEval shape.numAux shape.paddedVarsHalf (shape.r1cs.c.getD i.val #[]) z) := by
  obtain ⟨_, _, _, _, hab, hac, _⟩ := (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf
  have hb_sz : shape.r1cs.b.size = shape.numCons := hab.symm
  have hc_sz : shape.r1cs.c.size = shape.numCons := hac.symm
  have hm_eq : min (max shape.r1cs.a.size (max shape.r1cs.b.size shape.r1cs.c.size)) eqRx.size = shape.numCons := by
    rw [show shape.r1cs.a.size = shape.numCons from rfl, hb_sz, hc_sz]; simp [min_eq_left hcons]
  unfold MLE.buildBoundMatrixRowComb
  rw [innerProd_buildBoundMatrixLoop _ _ _ _ _ _ _ _ 0 (min_le_right _ _) _ z (by simp [hz]),
      MLE.innerProd_replicate_zero_left, zero_add, Nat.Ico_zero_eq_range,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Fin.sum_univ_eq_sum_range, ← fin_sum_cast hm_eq.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha : i.val < shape.r1cs.a.size := i.isLt
  have hb : i.val < shape.r1cs.b.size := by rw [hb_sz]; exact i.isLt
  have hc : i.val < shape.r1cs.c.size := by rw [hc_sz]; exact i.isLt
  have hm' : i.val < min (max shape.r1cs.a.size (max shape.r1cs.b.size shape.r1cs.c.size)) eqRx.size :=
    hm_eq.symm ▸ i.isLt
  simp only [Fin.val_cast, hm', ha, hb, hc, ↓reduceDIte,
    array_getD_lt _ #[] ha, array_getD_lt _ #[] hb, array_getD_lt _ #[] hc]; ring

/-- **Sparse-matrix / bound-matrix bridge against `EqPoly.evals r_y`** (Spartan inner sumcheck). -/
theorem MLE.eval_buildBoundMatrixRowComb (shape : R1CSShape F) (r_x r_y : Array F) (rIn : F)
    (hwf : shape.isWellFormed = true) (hrx : r_x.size = shape.numRoundsX) (hry : r_y.size = shape.numRoundsY) :
    let abc := MLE.evalSparseABC shape r_x r_y
    MLE.eval (MLE.buildBoundMatrixRowComb shape (EqPoly.evals r_x) rIn) r_y =
      abc.1 + rIn * abc.2.1 + rIn ^ 2 * abc.2.2 := by
  dsimp only
  obtain ⟨_, _, _, _, hab, hac, _⟩ := (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf
  have hcons : shape.numCons ≤ (EqPoly.evals r_x).size := by rw [EqPoly.evals_size, hrx]; have := shape.paddedCons_eq_pow2; omega
  have hz : (EqPoly.evals r_y).size = 2 * shape.paddedVarsHalf := by rw [EqPoly.evals_size, hry, shape.two_paddedVarsHalf_eq_pow2]
  rw [MLE.eval_eq_dot_evals _ _ (by rw [MLE.buildBoundMatrixRowComb_size, hry, shape.two_paddedVarsHalf_eq_pow2]),
      MLE.innerProd_buildBoundMatrixRowComb shape _ rIn _ hwf hcons hz, MLE.evalSparseABC_eq]
  dsimp only
  have hmat : ∀ M : Array (Row F), M.size = shape.numCons →
      (∑ i : Fin shape.numCons, (EqPoly.evals r_x)[i.val]'(lt_of_lt_of_le i.isLt hcons) *
        spartanRowEval shape.numAux shape.paddedVarsHalf (M.getD i.val #[]) (EqPoly.evals r_y)) =
      MLE.evalSparseMatrix shape.numAux shape.paddedVarsHalf M (EqPoly.evals r_x) (EqPoly.evals r_y) := fun M hM => by
    rw [MLE.evalSparseMatrix_eq, ← fin_sum_cast (show shape.numCons = min M.size (EqPoly.evals r_x).size by rw [hM]; exact (min_eq_left hcons).symm)]
    exact Finset.sum_congr rfl fun i _ => by simp only [Fin.val_cast]; rw [array_getD_lt M #[] (by rw [hM]; exact i.isLt)]
  rw [hmat _ rfl, hmat _ hab.symm, hmat _ hac.symm]

private theorem eval_mulVec_eq (shape : R1CSShape F) (M : Array (Row F)) (z r_x : Array F)
    (hm : M.size = shape.numCons) (hrx : r_x.size = shape.numRoundsX) :
    MLE.eval (R1CSShape.mulVec M z) r_x =
      ∑ i : Fin shape.numCons,
        (EqPoly.evals r_x)[i.val]'(by rw [EqPoly.evals_size, hrx]; have := shape.paddedCons_eq_pow2; omega) *
        (M.getD i.val #[]).eval z := by
  have hcons : shape.numCons ≤ (EqPoly.evals r_x).size := by rw [EqPoly.evals_size, hrx]; have := shape.paddedCons_eq_pow2; omega
  have hmv_sz : (R1CSShape.mulVec M z).size = shape.numCons := by rw [R1CSShape.mulVec_size, hm]
  rw [MLE.eval_eq_dot_evals _ _ (by rw [hmv_sz, hrx]; have := shape.paddedCons_eq_pow2; omega),
      MLE.innerProd_eq_sum_range, show min (R1CSShape.mulVec M z).size (EqPoly.evals r_x).size = shape.numCons by rw [hmv_sz]; exact min_eq_left hcons,
      ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiMV : i.val < (R1CSShape.mulVec M z).size := by rw [hmv_sz]; exact i.isLt
  rw [array_getD_lt _ 0 hiMV, array_getD_lt _ 0 (lt_of_lt_of_le i.isLt hcons),
      R1CSShape.mulVec_getElem M z hiMV, array_getD_lt M #[] (by rw [hm]; exact i.isLt), mul_comm]

/-- **Main Spartan sparse-matrix sumcheck bridge**. -/
theorem MLE.sparseMat_sum_eq (shape : R1CSShape F) (W : Array F) (u : F) (X r_x : Array F)
    (rIn : F) (hwf : shape.isWellFormed = true)
    (hW : W.size = shape.numAux) (hX : X.size = shape.numPub) (hrx : r_x.size = shape.numRoundsX) :
    let Z_pad := MLE.assembleSplitZ shape W u X
    let z := R1CSShape.assembleRelaxed W u X
    MLE.innerProd (MLE.buildBoundMatrixRowComb shape (EqPoly.evals r_x) rIn) Z_pad =
      MLE.eval (R1CSShape.mulVec shape.r1cs.a z) r_x +
      rIn * MLE.eval (R1CSShape.mulVec shape.r1cs.b z) r_x +
      rIn ^ 2 * MLE.eval (R1CSShape.mulVec shape.r1cs.c z) r_x := by
  dsimp only
  obtain ⟨_, _, _, _, hab, hac, hba, hbb, hbc⟩ := (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf
  have hcons : shape.numCons ≤ (EqPoly.evals r_x).size := by rw [EqPoly.evals_size, hrx]; have := shape.paddedCons_eq_pow2; omega
  have hZ_sz : (MLE.assembleSplitZ shape W u X).size = 2 * shape.paddedVarsHalf := by
    unfold MLE.assembleSplitZ; simp only [Array.size_append, MLE.padPow2Zero_size, hW, hX, List.size_toArray, List.length_singleton]
    have := shape.paddedVarsHalf_eq_pow2; omega
  rw [MLE.innerProd_buildBoundMatrixRowComb shape _ rIn _ hwf hcons hZ_sz]
  have hsum : ∀ M : Array (Row F), M.size = shape.numCons → (∀ row ∈ M.toList, ∀ p ∈ row.toList, p.1 < shape.numVars) →
      (∑ i : Fin shape.numCons, (EqPoly.evals r_x)[i.val]'(lt_of_lt_of_le i.isLt hcons) *
        spartanRowEval shape.numAux shape.paddedVarsHalf (M.getD i.val #[]) (MLE.assembleSplitZ shape W u X)) =
      MLE.eval (R1CSShape.mulVec M (R1CSShape.assembleRelaxed W u X)) r_x := fun M hM hbM => by
    rw [eval_mulVec_eq shape M _ r_x hM hrx]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiM : i.val < M.size := by rw [hM]; exact i.isLt
    rw [array_getD_lt M #[] hiM, spartanRowEval_assembleSplitZ shape _ W u X hW hX (hbM _ (Array.mem_toList_iff.mpr (Array.getElem_mem _)))]
  rw [hsum _ rfl hba, hsum _ hab.symm hbb, hsum _ hac.symm hbc]

/-- **Spartan inner sumcheck target identity**. -/
theorem MLE.eval_sparseABC_mul_splitZ (shape : R1CSShape F) (W : Array F) (u : F)
    (X r_x r_y : Array F) (rIn : F) (hwf : shape.isWellFormed = true)
    (hW : W.size ≤ shape.paddedVarsHalf) (hUX : 1 + X.size ≤ shape.paddedVarsHalf)
    (hrx : r_x.size = shape.numRoundsX) (hry : r_y.size = shape.numRoundsY) :
    let abc := MLE.evalSparseABC shape r_x r_y
    let r0 := r_y[0]'(by rw [hry, R1CSShape.numRoundsY]; omega)
    let r'y := r_y.extract 1 r_y.size
    let evalZ := (1 - r0) * MLE.eval W r'y + r0 * MLE.evalUX u X r'y
    (abc.1 + rIn * abc.2.1 + rIn ^ 2 * abc.2.2) * evalZ =
      MLE.eval (MLE.buildBoundMatrixRowComb shape (EqPoly.evals r_x) rIn) r_y *
        MLE.eval (MLE.assembleSplitZ shape W u X) r_y := by
  dsimp only
  rw [MLE.eval_buildBoundMatrixRowComb shape r_x r_y rIn hwf hrx hry, MLE.eval_splitZ shape W u X r_y hW hUX hry]

/-- **Outer Spartan zero-sum identity**. -/
theorem MLE.satRelaxed_outerSum_eq_zero (shape : R1CSShape F) (W E : Array F) (u : F) (X τ : Array F)
    (hsat : shape.SatRelaxedConstraints W E u X) (htau : τ.size = shape.numRoundsX) :
    let z := R1CSShape.assembleRelaxed W u X
    let Az := R1CSShape.mulVec shape.r1cs.a z
    let Bz := R1CSShape.mulVec shape.r1cs.b z
    let Cz := R1CSShape.mulVec shape.r1cs.c z
    ∑ i : Fin (2 ^ shape.numRoundsX),
      (EqPoly.evals τ)[i.val]'(by rw [EqPoly.evals_size, htau]; exact i.isLt) *
        (Az.getD i.val 0 * Bz.getD i.val 0 - u * Cz.getD i.val 0 - E.getD i.val 0) = 0 := by
  dsimp only
  obtain ⟨hwf, _, hE, _, hrows⟩ := hsat
  obtain ⟨_, _, _, _, hab, hac, _⟩ := (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf
  have hmv : ∀ (M : Array (Row F)) (hM : M.size = shape.numCons) (i : Nat),
      (R1CSShape.mulVec M (R1CSShape.assembleRelaxed W u X)).getD i 0 =
        if i < shape.numCons then (M.getD i #[]).eval (R1CSShape.assembleRelaxed W u X) else 0 := fun M hM i => by
    have hsz : (R1CSShape.mulVec M (R1CSShape.assembleRelaxed W u X)).size = shape.numCons := by rw [R1CSShape.mulVec_size, hM]
    split_ifs with hi
    · rw [array_getD_lt _ 0 (by rw [hsz]; exact hi), R1CSShape.mulVec_getElem M _ (by rw [hsz]; exact hi),
          array_getD_lt M #[] (by rw [hM]; exact hi)]
    · exact array_getD_ge _ 0 (by rw [hsz]; exact hi)
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hmv _ rfl i.val, hmv _ hab.symm i.val, hmv _ hac.symm i.val]
  by_cases hi : i.val < shape.numCons
  · have hrow := hrows i.val hi; unfold R1CSShape.RowSatRelaxed at hrow; simp only [hi, ↓reduceIte, hrow]; ring
  · simp only [hi, ↓reduceIte, array_getD_ge E 0 (show ¬ i.val < E.size by omega)]; ring

end SparseMatrixProofs
end Lurk.Nova
end
