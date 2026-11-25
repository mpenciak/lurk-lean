module

public import Lurk.Nova.MLE
public import LurkProofs.PastaField
public import LurkProofs.Nova.RelaxedR1CS

/-!
# Formal Verification of MSB-First Multilinear Extensions (`Lurk/Nova/MLE.lean`)

Proves the algebraic specifications for big-endian (MSB-first) multilinear polynomial operations
and sparse Spartan matrix evaluation over any `[Lurk.FieldModel F]`:

1. **`EqPoly`**: `eval_eq_prod`, `evalBits_eq_prod`, `eval_bits_eq_evalBits`, `eval_bool`,
   `evalBits_bool`, `evals_size`, `evals_getElem_eq_evalBits`, `evals_get_bool`, `sum_evals`.
2. **`MLE`**: `innerProd_eq_sum`, linearity/symmetry of `innerProd`, `eval_eq_dot_evals`,
   `eval_bindFirst`, `eval_bits`, `eval_padPow2Zero`, `eval_liftPointMSB`.
3. **Split-`Z` and sparse matrices**: `R1CSShape` power-of-two round/width lemmas,
   `evalUX_eq`, `eval_splitZ`, `spartanCol_lt`, `assembleSplitZ_spartanCol`, `evalSparseMatrix_eq`,
   `evalSparseABC_eq`, `buildBoundMatrixRowComb_size`, `innerProd_buildBoundMatrixRowComb`,
   `MLE.sparseMat_sum_eq`, and `MLE.eval_buildBoundMatrixRowComb`.
-/

@[expose] public section

namespace Lurk.Nova

section Helpers

private theorem two_pow_pos (k : Nat) : 0 < 2 ^ k :=
  Nat.pow_pos (by decide : 0 < 2)

private theorem testBit_lt_two_pow {n k : Nat} (h : n < 2 ^ k) :
    n.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp [Nat.div_eq_of_lt h]

private theorem testBit_add_two_pow_lt {m s k : Nat} (h : k < s) :
    (2 ^ s + m).testBit k = m.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ s = 2 ^ (s - k) * 2 ^ k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt h)]
  have hsk : 1 ≤ s - k := Nat.sub_pos_of_lt h
  have h2 : 2 ∣ 2 ^ (s - k) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s - k ≠ 0)
    rw [hd, Nat.pow_succ]
    exact dvd_mul_left 2 _
  obtain ⟨q, hq⟩ := h2
  have hq' : 2 ^ s + m = 2 ^ k * (2 * q) + m := by rw [hpow, hq]; ring
  rw [hq', Nat.mul_add_div (two_pow_pos k)]
  simp [Nat.add_mod]

private theorem testBit_ge_two_pow_lt {n s : Nat} (hlo : 2 ^ s ≤ n) (hhi : n < 2 ^ (s + 1)) :
    n.testBit s = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : n / 2 ^ s = 1 := by
    rw [Nat.pow_succ'] at hhi
    exact Nat.div_eq_of_lt_le (by simpa using hlo) (by omega)
  simp [hdiv]

private theorem eq_of_testBit_eq_lt {a b k : Nat}
    (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ j, j < k → a.testBit j = b.testBit j) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · exact h j hj
  · have ha' : a < 2 ^ j := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
    have hb' : b < 2 ^ j := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
    rw [testBit_lt_two_pow ha', testBit_lt_two_pow hb']

private theorem list_sum_map_const_mul {F : Type} [CommSemiring F] (c : F) (l : List F) :
    (l.map (c * ·)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem list_sum_map_mul_const {F : Type} [CommSemiring F] (c : F) (l : List F) :
    (l.map (· * c)).sum = l.sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul]

private theorem fin_prod_eq_ico_zero {M : Type} [CommMonoid M] (n : Nat) (f : ∀ k, k < n → M) :
    (∏ i : Fin n, f i.val i.isLt) =
      ∏ k ∈ Finset.Ico 0 n, if hk : k < n then f k hk else 1 := by
  rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [i.isLt]

private theorem fin_sum_eq_ico_zero {M : Type} [AddCommMonoid M] (n : Nat) (f : ∀ k, k < n → M) :
    (∑ i : Fin n, f i.val i.isLt) =
      ∑ k ∈ Finset.Ico 0 n, if hk : k < n then f k hk else 0 := by
  rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.isLt]

private theorem fin_sum_cast {M : Type} [AddCommMonoid M] {m n : Nat} (h : m = n)
    (f : Fin n → M) : (∑ i : Fin m, f (i.cast h)) = ∑ j : Fin n, f j :=
  Fintype.sum_equiv (finCongr h) _ _ fun _ => rfl

private theorem fin_sum_array_eq_toList_sum {M : Type} [AddCommMonoid M] (a : Array M) :
    (∑ i : Fin a.size, a[i]) = a.toList.sum := by
  rcases a with ⟨l⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.sum_cons, ← ih]
      change (∑ i : Fin (xs.length + 1), ({ toList := x :: xs } : Array M)[i.val]) =
        x + ∑ i : Fin xs.length, ({ toList := xs } : Array M)[i.val]
      rw [Fin.sum_univ_succ]
      rfl

private theorem array_getD_lt {α : Type} (a : Array α) {i : Nat} (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  unfold Array.getD
  split_ifs
  rfl

private theorem array_getD_ge {α : Type} (a : Array α) {i : Nat} (d : α) (h : ¬ i < a.size) :
    a.getD i d = d := by
  unfold Array.getD
  split_ifs
  rfl

private theorem nat_log2_two_pow (k : Nat) : Nat.log2 (2 ^ k) = k := by
  rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]

end Helpers

/-! ## Section 1: Equality Polynomial (`EqPoly`) -/

section EqPolyProofs

variable {F : Type} [FieldModel F]

private theorem eqPoly_evalLoop_acc (r x : Array F) (j : Nat) (acc : F) :
    EqPoly.evalLoop r x j acc = acc * EqPoly.evalLoop r x j 1 := by
  generalize hn : r.size - j = n
  induction n generalizing j acc with
  | zero =>
      have hj : ¬ j < r.size := by omega
      rw [EqPoly.evalLoop, EqPoly.evalLoop]
      simp [hj]
  | succ n ih =>
      have hj : j < r.size := by omega
      rw [EqPoly.evalLoop, EqPoly.evalLoop]
      simp only [hj, ↓reduceDIte]
      by_cases hx : j < x.size
      · simp only [hx, ↓reduceDIte]
        rw [ih (j + 1) _ (by omega), ih (j + 1) (1 * _) (by omega)]
        ring
      · simp [hx]

private theorem eqPoly_evalLoop_eq_prod_ico (r x : Array F) (hsz : r.size = x.size)
    (j : Nat) :
    EqPoly.evalLoop r x j 1 =
      ∏ k ∈ Finset.Ico j r.size,
        if hk : k < r.size then
          let rk := r[k]
          let xk := x[k]'(hsz ▸ hk)
          rk * xk + (1 - rk) * (1 - xk)
        else 1 := by
  generalize hn : r.size - j = n
  induction n generalizing j with
  | zero =>
      have hj : ¬ j < r.size := by omega
      have hge : r.size ≤ j := Nat.le_of_not_lt hj
      rw [EqPoly.evalLoop]
      simp [hj, Finset.Ico_eq_empty_of_le hge]
  | succ n ih =>
      have hj : j < r.size := by omega
      have hx : j < x.size := hsz ▸ hj
      rw [EqPoly.evalLoop]
      simp only [hj, hx, ↓reduceDIte, one_mul]
      rw [eqPoly_evalLoop_acc, ih (j + 1) (by omega)]
      have hico : Finset.Ico j r.size = insert j (Finset.Ico (j + 1) r.size) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hico, Finset.prod_insert (by simp)]
      simp only [hj, ↓reduceDIte]

/-- Closed-form product expression for `EqPoly.eval r x` when `r.size = x.size`. -/
theorem EqPoly.eval_eq_prod (r x : Array F) (hsz : r.size = x.size) :
    EqPoly.eval r x =
      ∏ i : Fin r.size, (r[i.val] * x[i.val]'(hsz ▸ i.isLt) + (1 - r[i.val]) * (1 - x[i.val]'(hsz ▸ i.isLt))) := by
  unfold EqPoly.eval
  have hbeq : (r.size != x.size) = false := by simp [hsz]
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  rw [eqPoly_evalLoop_eq_prod_ico r x hsz 0, ← fin_prod_eq_ico_zero]

private theorem eqPoly_evalBitsLoop_acc (r : Array F) (idx j : Nat) (acc : F) :
    EqPoly.evalBitsLoop r idx j acc = acc * EqPoly.evalBitsLoop r idx j 1 := by
  generalize hn : r.size - j = n
  induction n generalizing j acc with
  | zero =>
      have hj : ¬ j < r.size := by omega
      rw [EqPoly.evalBitsLoop, EqPoly.evalBitsLoop]
      simp [hj]
  | succ n ih =>
      have hj : j < r.size := by omega
      rw [EqPoly.evalBitsLoop, EqPoly.evalBitsLoop]
      simp only [hj, ↓reduceDIte]
      rw [ih (j + 1) _ (by omega), ih (j + 1) (1 * _) (by omega)]
      ring

private theorem eqPoly_evalBitsLoop_step (r : Array F) (idx j : Nat) (hj : j < r.size) :
    EqPoly.evalBitsLoop r idx j 1 =
      (if idx.testBit (r.size - 1 - j) then r[j] else 1 - r[j]) *
        EqPoly.evalBitsLoop r idx (j + 1) 1 := by
  conv_lhs => rw [EqPoly.evalBitsLoop]
  simp only [hj, ↓reduceDIte, one_mul]
  exact eqPoly_evalBitsLoop_acc r idx (j + 1) _

private theorem eqPoly_evalBitsLoop_eq_prod_ico (r : Array F) (idx j : Nat) :
    EqPoly.evalBitsLoop r idx j 1 =
      ∏ k ∈ Finset.Ico j r.size,
        if hk : k < r.size then
          if idx.testBit (r.size - 1 - k) then r[k] else 1 - r[k]
        else 1 := by
  generalize hn : r.size - j = n
  induction n generalizing j with
  | zero =>
      have hj : ¬ j < r.size := by omega
      have hge : r.size ≤ j := Nat.le_of_not_lt hj
      rw [EqPoly.evalBitsLoop]
      simp [hj, Finset.Ico_eq_empty_of_le hge]
  | succ n ih =>
      have hj : j < r.size := by omega
      rw [eqPoly_evalBitsLoop_step r idx j hj, ih (j + 1) (by omega)]
      have hico : Finset.Ico j r.size = insert j (Finset.Ico (j + 1) r.size) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hico, Finset.prod_insert (by simp)]
      simp only [hj, ↓reduceDIte]

/-- Closed-form product expression for `EqPoly.evalBits r idx`. -/
theorem EqPoly.evalBits_eq_prod (r : Array F) (idx : Nat) :
    EqPoly.evalBits r idx =
      ∏ j : Fin r.size, (if idx.testBit (r.size - 1 - j.val) then r[j.val] else 1 - r[j.val]) := by
  unfold EqPoly.evalBits
  rw [eqPoly_evalBitsLoop_eq_prod_ico r idx 0, ← fin_prod_eq_ico_zero]

/-- MSB-first bit array representation of a natural number `idx` at `s` bits. -/
def bitVecMSB (s idx : Nat) : Array F :=
  Array.ofFn (n := s) fun j : Fin s => if idx.testBit (s - 1 - j.val) then 1 else 0

@[simp] theorem bitVecMSB_size (s idx : Nat) : (bitVecMSB (F := F) s idx).size = s := by
  simp [bitVecMSB]

@[simp] theorem bitVecMSB_getElem (s idx : Nat) {j : Nat} (hj : j < s) :
    (bitVecMSB (F := F) s idx)[j]'(by simp [hj]) =
      if idx.testBit (s - 1 - j) then 1 else 0 := by
  simp [bitVecMSB]

/-- `EqPoly.evalBits r idx` equals `EqPoly.eval r (bitVecMSB r.size idx)`. -/
theorem EqPoly.eval_bitVecMSB_eq_evalBits (r : Array F) (idx : Nat) :
    EqPoly.eval r (bitVecMSB r.size idx) = EqPoly.evalBits r idx := by
  rw [EqPoly.eval_eq_prod r (bitVecMSB r.size idx) (by simp), EqPoly.evalBits_eq_prod]
  refine Finset.prod_congr rfl ?_
  intro j _
  simp only [bitVecMSB_getElem r.size idx j.isLt]
  cases idx.testBit (r.size - 1 - j.val) <;> simp

/-- Boolean hypercube Lagrange property for `EqPoly.eval`: for Boolean vectors `r, x : Array F`
of the same size, `EqPoly.eval r x = if r = x then 1 else 0`. -/
theorem EqPoly.eval_bool (r x : Array F) (hsz : r.size = x.size)
    (hr : ∀ i (hi : i < r.size), r[i] = 0 ∨ r[i] = 1)
    (hx : ∀ i (hi : i < x.size), x[i] = 0 ∨ x[i] = 1) :
    EqPoly.eval r x = if r = x then 1 else 0 := by
  rw [EqPoly.eval_eq_prod r x hsz]
  by_cases hreq : r = x
  · subst hreq
    simp only [↓reduceIte]
    refine Finset.prod_eq_one ?_
    intro i _
    rcases hr i.val i.isLt with hzero | hone
    · simp [hzero]
    · simp [hone]
  · simp only [hreq, ↓reduceIte]
    have hdiff : ∃ i : Fin r.size, r[i.val] ≠ x[i.val]'(hsz ▸ i.isLt) := by
      by_contra hall
      push Not at hall
      exact hreq (Array.ext_iff.mpr ⟨hsz, fun i h1 _ => hall ⟨i, h1⟩⟩)
    obtain ⟨i0, hi0⟩ := hdiff
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    rcases hr i0.val i0.isLt with hr0 | hr1 <;>
      rcases hx i0.val (hsz ▸ i0.isLt) with hx0 | hx1 <;>
      simp_all

/-- Boolean hypercube delta property for `EqPoly.evalBits`: for `idx, idx' < 2 ^ s`,
`EqPoly.evalBits (bitVecMSB s idx') idx = if idx = idx' then 1 else 0`. -/
theorem EqPoly.evalBits_bool {s idx idx' : Nat}
    (hidx : idx < 2 ^ s) (hidx' : idx' < 2 ^ s) :
    EqPoly.evalBits (bitVecMSB (F := F) s idx') idx = if idx = idx' then 1 else 0 := by
  rw [← EqPoly.eval_bitVecMSB_eq_evalBits]
  simp only [bitVecMSB_size]
  rw [EqPoly.eval_bool (bitVecMSB s idx') (bitVecMSB s idx) (by simp)
    (fun i hi => by simp only [bitVecMSB_size] at hi; rw [bitVecMSB_getElem s idx' hi]; split_ifs <;> simp)
    (fun i hi => by simp only [bitVecMSB_size] at hi; rw [bitVecMSB_getElem s idx hi]; split_ifs <;> simp)]
  by_cases heq : idx = idx'
  · subst heq; simp
  · have hneq : bitVecMSB (F := F) s idx' ≠ bitVecMSB (F := F) s idx := by
      intro harr
      apply heq
      apply eq_of_testBit_eq_lt hidx hidx'
      intro b hb
      have hidx_rev : s - 1 - b < s := by omega
      have hget := congrArg (fun a : Array F => a.getD (s - 1 - b) 0) harr
      rw [array_getD_lt _ _ (by simp [hidx_rev]), array_getD_lt _ _ (by simp [hidx_rev]),
        bitVecMSB_getElem s idx' hidx_rev, bitVecMSB_getElem s idx hidx_rev,
        show s - 1 - (s - 1 - b) = b by omega] at hget
      by_cases hb1 : idx.testBit b = true <;> by_cases hb2 : idx'.testBit b = true <;>
        simp_all [zero_ne_one]
    simp [heq, hneq]

/-- Length of `EqPoly.evalsFrom r j`: `2 ^ (r.size - j)`. -/
theorem EqPoly.evalsFrom_size (r : Array F) (j : Nat) :
    (EqPoly.evalsFrom r j).size = 2 ^ (r.size - j) := by
  generalize hn : r.size - j = n
  induction n generalizing j with
  | zero =>
      have hj : ¬ j < r.size := by omega
      rw [EqPoly.evalsFrom]
      simp [hj]
  | succ n ih =>
      have hj : j < r.size := by omega
      rw [EqPoly.evalsFrom]
      simp only [hj, ↓reduceDIte, Array.size_append, Array.size_map]
      rw [ih (j + 1) (by omega), Nat.pow_succ']
      omega

/-- Length of `EqPoly.evals r`: `2 ^ r.size`. -/
@[simp] theorem EqPoly.evals_size (r : Array F) :
    (EqPoly.evals r).size = 2 ^ r.size := by
  simpa [EqPoly.evals] using EqPoly.evalsFrom_size r 0

private theorem evalBitsLoop_congr_bits (r : Array F) (a b j : Nat)
    (hbits : ∀ k, j ≤ k → k < r.size →
      a.testBit (r.size - 1 - k) = b.testBit (r.size - 1 - k)) :
    EqPoly.evalBitsLoop r a j 1 = EqPoly.evalBitsLoop r b j 1 := by
  rw [eqPoly_evalBitsLoop_eq_prod_ico, eqPoly_evalBitsLoop_eq_prod_ico]
  refine Finset.prod_congr rfl ?_
  intro k hk
  simp only [Finset.mem_Ico] at hk
  simp only [hk.2, ↓reduceDIte, hbits k hk.1 hk.2]

private theorem evalsFrom_getElem_aux (n : Nat) (r : Array F) (j idx : Nat)
    (hn : r.size - j = n) (hidx : idx < 2 ^ n) :
    (EqPoly.evalsFrom r j)[idx]'(by rw [EqPoly.evalsFrom_size, hn]; exact hidx) =
      EqPoly.evalBitsLoop r idx j 1 := by
  induction n generalizing j idx with
  | zero =>
      have hj : ¬ j < r.size := by omega
      have h0 : idx = 0 := by simpa using hidx
      subst h0
      unfold EqPoly.evalsFrom EqPoly.evalBitsLoop
      simp [hj]
  | succ n ih =>
      have hj : j < r.size := by omega
      have hn' : r.size - (j + 1) = n := by omega
      have hbitpos : r.size - 1 - j = n := by omega
      conv_lhs => unfold EqPoly.evalsFrom
      simp only [hj, ↓reduceDIte]
      rw [eqPoly_evalBitsLoop_step r idx j hj, hbitpos]
      have hsub_sz : (EqPoly.evalsFrom r (j + 1)).size = 2 ^ n := by
        rw [EqPoly.evalsFrom_size, hn']
      by_cases hhalf : idx < 2 ^ n
      · have hleft : idx < ((EqPoly.evalsFrom r (j + 1)).map ((1 - r[j]) * ·)).size := by
          simpa [hsub_sz] using hhalf
        rw [Array.getElem_append_left hleft, Array.getElem_map]
        rw [ih (j + 1) idx hn' hhalf, testBit_lt_two_pow hhalf]
        simp
      · have hge : 2 ^ n ≤ idx := Nat.le_of_not_lt hhalf
        have hlt_sub : idx - 2 ^ n < 2 ^ n := by
          rw [Nat.pow_succ'] at hidx
          omega
        have hright : ((EqPoly.evalsFrom r (j + 1)).map ((1 - r[j]) * ·)).size ≤ idx := by
          simpa [hsub_sz] using hge
        rw [Array.getElem_append_right hright, Array.getElem_map]
        simp only [Array.size_map, hsub_sz]
        rw [ih (j + 1) (idx - 2 ^ n) hn' hlt_sub, testBit_ge_two_pow_lt hge hidx]
        simp only [↓reduceIte]
        congr 1
        apply evalBitsLoop_congr_bits
        intro k hk1 hk2
        have hbk : r.size - 1 - k < n := by omega
        have hidx_eq : idx = 2 ^ n + (idx - 2 ^ n) := (Nat.add_sub_cancel' hge).symm
        conv_rhs => rw [hidx_eq]
        exact (testBit_add_two_pow_lt hbk).symm

/-- Entry `idx < 2 ^ (r.size - j)` of `EqPoly.evalsFrom r j` equals `EqPoly.evalBitsLoop r idx j 1`. -/
theorem EqPoly.evalsFrom_getElem (r : Array F) (j : Nat) {idx : Nat}
    (hidx : idx < 2 ^ (r.size - j)) :
    (EqPoly.evalsFrom r j)[idx]'(by rw [EqPoly.evalsFrom_size]; exact hidx) =
      EqPoly.evalBitsLoop r idx j 1 :=
  evalsFrom_getElem_aux (r.size - j) r j idx rfl hidx

/-- Entry `idx < 2 ^ r.size` of `EqPoly.evals r` equals `EqPoly.evalBits r idx` (MSB-first). -/
theorem EqPoly.evals_getElem_eq_evalBits (r : Array F) {idx : Nat} (hidx : idx < 2 ^ r.size) :
    (EqPoly.evals r)[idx]'(by rw [EqPoly.evals_size]; exact hidx) =
      EqPoly.evalBits r idx :=
  EqPoly.evalsFrom_getElem r 0 (by simpa using hidx)

/-- MSB-first Boolean hypercube evaluation formula for `EqPoly.evals r`:
entry `idx` equals `EqPoly.eval r (bitVecMSB r.size idx)`. -/
theorem EqPoly.evals_get_bool (r : Array F) {idx : Nat} (hidx : idx < 2 ^ r.size) :
    (EqPoly.evals r)[idx]'(by rw [EqPoly.evals_size]; exact hidx) =
      EqPoly.eval r (bitVecMSB r.size idx) := by
  rw [EqPoly.evals_getElem_eq_evalBits r hidx, EqPoly.eval_bitVecMSB_eq_evalBits]

private theorem evalsFrom_toList_sum (r : Array F) (j : Nat) :
    (EqPoly.evalsFrom r j).toList.sum = 1 := by
  generalize hn : r.size - j = n
  induction n generalizing j with
  | zero =>
      have hj : ¬ j < r.size := by omega
      rw [EqPoly.evalsFrom]
      simp [hj]
  | succ n ih =>
      have hj : j < r.size := by omega
      rw [EqPoly.evalsFrom]
      simp only [hj, ↓reduceDIte, Array.toList_append, List.sum_append, Array.toList_map,
        list_sum_map_const_mul, ih (j + 1) (by omega), mul_one]
      ring

/-- The hypercube Lagrange table sums to `1`: `(EqPoly.evals r).toList.sum = 1`. -/
theorem EqPoly.sum_evals_toList (r : Array F) :
    (EqPoly.evals r).toList.sum = 1 :=
  evalsFrom_toList_sum r 0

/-- Sum of all entries in `EqPoly.evals r` over `Fin (EqPoly.evals r).size` equals `1`. -/
theorem EqPoly.sum_evals (r : Array F) :
    ∑ i : Fin (EqPoly.evals r).size, (EqPoly.evals r)[i] = 1 := by
  rw [fin_sum_array_eq_toList_sum]
  exact EqPoly.sum_evals_toList r

end EqPolyProofs

/-! ## Section 2: `MLE` Evaluation, `bindFirst`, `innerProd`, and Zero-Padding -/

section MLEProofs

variable {F : Type} [FieldModel F]

private theorem innerProdLoop_acc (a b : Array F) (i : Nat) (acc : F) :
    MLE.innerProdLoop a b i acc = acc + MLE.innerProdLoop a b i 0 := by
  generalize hn : min a.size b.size - i = n
  induction n generalizing i acc with
  | zero =>
      have hi : ¬ i < min a.size b.size := by omega
      rw [MLE.innerProdLoop, MLE.innerProdLoop]
      simp [hi]
  | succ n ih =>
      have hi : i < min a.size b.size := by omega
      rw [MLE.innerProdLoop, MLE.innerProdLoop]
      simp only [hi, ↓reduceDIte]
      by_cases hzero : (a[i] == 0 || b[i] == 0) = true
      · simp only [hzero, ↓reduceIte]
        exact ih (i + 1) acc (by omega)
      · have hf : (a[i] == 0 || b[i] == 0) = false := Bool.eq_false_iff.mpr hzero
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [ih (i + 1) _ (by omega), ih (i + 1) (0 + _) (by omega)]
        ring

private theorem innerProdLoop_eq_sum_ico (a b : Array F) (i : Nat) :
    MLE.innerProdLoop a b i 0 =
      ∑ k ∈ Finset.Ico i (min a.size b.size),
        if hk : k < min a.size b.size then
          a[k]'(lt_of_lt_of_le hk (min_le_left _ _)) *
          b[k]'(lt_of_lt_of_le hk (min_le_right _ _))
        else 0 := by
  generalize hn : min a.size b.size - i = n
  induction n generalizing i with
  | zero =>
      have hi : ¬ i < min a.size b.size := by omega
      have hge : min a.size b.size ≤ i := Nat.le_of_not_lt hi
      rw [MLE.innerProdLoop]
      simp [hi, Finset.Ico_eq_empty_of_le hge]
  | succ n ih =>
      have hi : i < min a.size b.size := by omega
      rw [MLE.innerProdLoop]
      simp only [hi, ↓reduceDIte]
      have hico : Finset.Ico i (min a.size b.size) =
          insert i (Finset.Ico (i + 1) (min a.size b.size)) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hico, Finset.sum_insert (by simp)]
      simp only [hi, ↓reduceDIte]
      by_cases hzero : a[i]'(lt_of_lt_of_le hi (min_le_left _ _)) = 0 ∨
          b[i]'(lt_of_lt_of_le hi (min_le_right _ _)) = 0
      · have htrue : ((a[i] == 0) || (b[i] == 0)) = true := by
          rcases hzero with hval | hval <;> simp [hval]
        simp only [htrue, ↓reduceIte, ih (i + 1) (by omega)]
        rcases hzero with hval | hval <;> simp [hval]
      · push Not at hzero
        have hfalse : ((a[i] == 0) || (b[i] == 0)) = false := by
          simp [beq_false_of_ne hzero.1, beq_false_of_ne hzero.2]
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        rw [innerProdLoop_acc, zero_add, ih (i + 1) (by omega)]

/-- Closed-form sum expression for `MLE.innerProd a b` over `Finset.range (min a.size b.size)`. -/
theorem MLE.innerProd_eq_sum_range (a b : Array F) :
    MLE.innerProd a b = ∑ k ∈ Finset.range (min a.size b.size), a.getD k 0 * b.getD k 0 := by
  unfold MLE.innerProd
  rw [innerProdLoop_eq_sum_ico a b 0, Nat.Ico_zero_eq_range]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  have hka : k < a.size := lt_of_lt_of_le hk (min_le_left _ _)
  have hkb : k < b.size := lt_of_lt_of_le hk (min_le_right _ _)
  simp [hk, Array.getD, hka, hkb]

/-- Closed-form sum expression for `MLE.innerProd a b` over `Fin (min a.size b.size)`. -/
theorem MLE.innerProd_eq_sum (a b : Array F) :
    MLE.innerProd a b =
      ∑ k : Fin (min a.size b.size),
        a[k.val]'(lt_of_lt_of_le k.isLt (min_le_left _ _)) *
        b[k.val]'(lt_of_lt_of_le k.isLt (min_le_right _ _)) := by
  rw [MLE.innerProd_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hka : k.val < a.size := lt_of_lt_of_le k.isLt (min_le_left _ _)
  have hkb : k.val < b.size := lt_of_lt_of_le k.isLt (min_le_right _ _)
  simp [Array.getD, hka, hkb]

/-- `MLE.innerProd a b` for equal-length vectors `a.size = n` and `b.size = n`. -/
theorem MLE.innerProd_eq_sum_of_size {n : Nat} {a b : Array F}
    (ha : a.size = n) (hb : b.size = n) :
    MLE.innerProd a b = ∑ k : Fin n, a[k.val]'(ha ▸ k.isLt) * b[k.val]'(hb ▸ k.isLt) := by
  rw [MLE.innerProd_eq_sum_range, ha, hb, min_self, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [array_getD_lt a 0 (ha ▸ k.isLt), array_getD_lt b 0 (hb ▸ k.isLt)]

/-- `MLE.innerProd` is commutative. -/
theorem MLE.innerProd_comm (a b : Array F) :
    MLE.innerProd a b = MLE.innerProd b a := by
  rw [MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range, min_comm]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- `MLE.innerProd` with `Array.replicate n 0` on the right is `0`. -/
@[simp] theorem MLE.innerProd_replicate_zero_right (a : Array F) (n : Nat) :
    MLE.innerProd a (Array.replicate n (0 : F)) = 0 := by
  rw [MLE.innerProd_eq_sum]
  exact Finset.sum_eq_zero fun k _ => by simp

/-- `MLE.innerProd` with `Array.replicate n 0` on the left is `0`. -/
@[simp] theorem MLE.innerProd_replicate_zero_left (n : Nat) (b : Array F) :
    MLE.innerProd (Array.replicate n (0 : F)) b = 0 := by
  rw [MLE.innerProd_comm, MLE.innerProd_replicate_zero_right]

/-- `MLE.innerProd` splits across equal-length appends `a₁ ++ a₂` and `b₁ ++ b₂`. -/
theorem MLE.innerProd_append {a₁ a₂ b₁ b₂ : Array F} (h1 : a₁.size = b₁.size) :
    MLE.innerProd (a₁ ++ a₂) (b₁ ++ b₂) = MLE.innerProd a₁ b₁ + MLE.innerProd a₂ b₂ := by
  rw [MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range]
  have hmin1 : min a₁.size b₁.size = b₁.size := by omega
  have hmin_tot : min (a₁ ++ a₂).size (b₁ ++ b₂).size = b₁.size + min a₂.size b₂.size := by
    simp only [Array.size_append]; omega
  rw [hmin1, hmin_tot, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hk1 : k < a₁.size := by omega
    have hk1' : k < (a₁ ++ a₂).size := by simp; omega
    have hk2' : k < (b₁ ++ b₂).size := by simp; omega
    rw [array_getD_lt _ _ hk1', array_getD_lt _ _ hk2', array_getD_lt a₁ 0 hk1,
      array_getD_lt b₁ 0 hk, Array.getElem_append_left hk1, Array.getElem_append_left hk]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hk1 : k < a₂.size := lt_of_lt_of_le hk (min_le_left _ _)
    have hk2 : k < b₂.size := lt_of_lt_of_le hk (min_le_right _ _)
    have hge1 : a₁.size ≤ b₁.size + k := by omega
    have hge2 : b₁.size ≤ b₁.size + k := by omega
    have hlt1 : b₁.size + k < (a₁ ++ a₂).size := by simp; omega
    have hlt2 : b₁.size + k < (b₁ ++ b₂).size := by simp; omega
    rw [array_getD_lt _ _ hlt1, array_getD_lt _ _ hlt2, array_getD_lt a₂ 0 hk1,
      array_getD_lt b₂ 0 hk2, Array.getElem_append_right hge1, Array.getElem_append_right hge2]
    simp [h1]

/-- Appending trailing zeros on the left does not change `MLE.innerProd a b` whenever `a.size ≤ b.size`. -/
theorem MLE.innerProd_padPow2Zero_left (a b : Array F) (targetLen : Nat)
    (h1 : a.size ≤ b.size) :
    MLE.innerProd (MLE.padPow2Zero a targetLen) b = MLE.innerProd a b := by
  unfold MLE.padPow2Zero
  split_ifs with hlt
  · rw [MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range]
    have hsz_pad : (a ++ Array.replicate (targetLen - a.size) (0 : F)).size = targetLen := by
      simp only [Array.size_append, Array.size_replicate]; omega
    have hm1 : min (a ++ Array.replicate (targetLen - a.size) (0 : F)).size b.size = min targetLen b.size := by
      rw [hsz_pad]
    have hm2 : min a.size b.size = a.size := min_eq_left h1
    have hle : a.size ≤ min targetLen b.size := le_min (le_of_lt hlt) h1
    rw [hm1, hm2, show min targetLen b.size = a.size + (min targetLen b.size - a.size) by omega,
      Finset.sum_range_add]
    have hright : ∑ i ∈ Finset.range (min targetLen b.size - a.size),
        (a ++ Array.replicate (targetLen - a.size) 0).getD (a.size + i) 0 * b.getD (a.size + i) 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_range] at hi
      have hlt_pad : a.size + i < (a ++ Array.replicate (targetLen - a.size) (0 : F)).size := by
        rw [hsz_pad]; omega
      rw [array_getD_lt _ _ hlt_pad, Array.getElem_append_right (by omega : a.size ≤ a.size + i)]
      simp
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hlt_pad : i < (a ++ Array.replicate (targetLen - a.size) (0 : F)).size := by
      rw [hsz_pad]; omega
    rw [array_getD_lt _ _ hlt_pad, array_getD_lt a 0 hi, Array.getElem_append_left hi]
  · rfl

/-- Appending trailing zeros on the right preserves `MLE.innerProd` unconditionally. -/
theorem MLE.innerProd_append_replicate_zero_right (a b : Array F) (m : Nat) :
    MLE.innerProd a (b ++ Array.replicate m (0 : F)) = MLE.innerProd a b := by
  rw [MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range]
  have hm_le : min a.size b.size ≤ min a.size (b ++ Array.replicate m (0 : F)).size := by
    simp only [Array.size_append, Array.size_replicate]; omega
  rw [show min a.size (b ++ Array.replicate m (0 : F)).size =
      min a.size b.size + (min a.size (b ++ Array.replicate m (0 : F)).size - min a.size b.size) by omega,
    Finset.sum_range_add]
  have hright : ∑ i ∈ Finset.range (min a.size (b ++ Array.replicate m (0 : F)).size - min a.size b.size),
      a.getD (min a.size b.size + i) 0 * (b ++ Array.replicate m 0).getD (min a.size b.size + i) 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_range, Array.size_append, Array.size_replicate] at hi
    have hb_ge : b.size ≤ min a.size b.size + i := by omega
    have hlt_b : min a.size b.size + i < (b ++ Array.replicate m (0 : F)).size := by
      simp only [Array.size_append, Array.size_replicate]; omega
    rw [array_getD_lt _ _ hlt_b, Array.getElem_append_right hb_ge]
    simp
  rw [hright, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  have hkb : k < b.size := lt_of_lt_of_le hk (min_le_right _ _)
  have hkb' : k < (b ++ Array.replicate m (0 : F)).size := by simp; omega
  rw [array_getD_lt _ _ hkb', array_getD_lt b 0 hkb, Array.getElem_append_left hkb]

/-- `MLE.innerProd` scales in the left argument under `Array.map (c * ·)`. -/
theorem MLE.innerProd_map_left (c : F) (a b : Array F) :
    MLE.innerProd (a.map (c * ·)) b = c * MLE.innerProd a b := by
  rw [MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range, Finset.mul_sum]
  have hm : min (a.map (c * ·)).size b.size = min a.size b.size := by simp
  rw [hm]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  have hka : k < a.size := lt_of_lt_of_le hk (min_le_left _ _)
  have hkm : k < (a.map (c * ·)).size := by simp [hka]
  rw [array_getD_lt _ _ hkm, array_getD_lt a 0 hka, Array.getElem_map]
  ring

/-- `MLE.innerProd` scales in the right argument under `Array.map (c * ·)`. -/
theorem MLE.innerProd_map_right (c : F) (a b : Array F) :
    MLE.innerProd a (b.map (c * ·)) = c * MLE.innerProd a b := by
  rw [MLE.innerProd_comm, MLE.innerProd_map_left, MLE.innerProd_comm]

@[simp] theorem MLE.padPow2Zero_size (v : Array F) (targetLen : Nat) :
    (MLE.padPow2Zero v targetLen).size = max v.size targetLen := by
  unfold MLE.padPow2Zero
  split_ifs <;> simp <;> omega

theorem MLE.padPow2Zero_getElem_lt (v : Array F) (targetLen : Nat) {i : Nat}
    (hi : i < v.size) :
    (MLE.padPow2Zero v targetLen)[i]'(by simp; omega) = v[i] := by
  unfold MLE.padPow2Zero
  split_ifs
  · exact Array.getElem_append_left hi
  · rfl

theorem MLE.padPow2Zero_getElem_ge (v : Array F) (targetLen : Nat) {i : Nat}
    (hlo : v.size ≤ i) (hhi : i < targetLen) :
    (MLE.padPow2Zero v targetLen)[i]'(by simp; omega) = 0 := by
  unfold MLE.padPow2Zero
  have hlt : v.size < targetLen := by omega
  simp only [hlt, ↓reduceIte]
  rw [Array.getElem_append_right hlo]
  simp

@[simp] theorem MLE.bindFirst_size (v : Array F) (r0 : F) :
    (MLE.bindFirst v r0).size = v.size / 2 := by
  simp [MLE.bindFirst]

theorem MLE.bindFirst_getElem (v : Array F) (r0 : F) {j : Nat} (hj : j < v.size / 2) :
    (MLE.bindFirst v r0)[j]'(by simp [hj]) =
      (1 - r0) * v[j]'(by omega) + r0 * v[j + v.size / 2]'(by omega) := by
  have hget : (MLE.bindFirst v r0)[j]'(by simp [hj]) =
      v[j]'(by omega) + r0 * (v[j + v.size / 2]'(by omega) - v[j]'(by omega)) := by
    simp [MLE.bindFirst]
  rw [hget]
  ring

private theorem eqPoly_evalsFrom_shift (r0 : F) (r : Array F) (j : Nat) :
    EqPoly.evalsFrom (#[r0] ++ r) (j + 1) = EqPoly.evalsFrom r j := by
  generalize hn : r.size - j = n
  induction n generalizing j with
  | zero =>
      have hj : ¬ j < r.size := by omega
      have hj1 : ¬ j + 1 < (#[r0] ++ r).size := by
        simp only [Array.size_append, List.size_toArray, List.length_singleton]; omega
      conv_lhs => rw [EqPoly.evalsFrom]
      conv_rhs => rw [EqPoly.evalsFrom]
      split_ifs; rfl
  | succ n ih =>
      have hj : j < r.size := by omega
      have hj1 : j + 1 < (#[r0] ++ r).size := by
        simp only [Array.size_append, List.size_toArray, List.length_singleton]; omega
      conv_lhs => rw [EqPoly.evalsFrom]
      conv_rhs => rw [EqPoly.evalsFrom]
      simp only [hj1, ↓reduceDIte, hj]
      have hget : (#[r0] ++ r)[j + 1]'hj1 = r[j]'hj := by
        rw [Array.getElem_append_right (by simp)]
        simp
      rw [show j + 1 + 1 = (j + 1) + 1 from rfl, ih (j + 1) (by omega), hget]

/-- MSB split identity for `EqPoly.evals`: prepending coordinate `r0` doubles the table into
`((1 - r0) * ·)` on the first half and `(r0 * ·)` on the second half. -/
theorem EqPoly.evals_cons (r0 : F) (r : Array F) :
    EqPoly.evals (#[r0] ++ r) =
      (EqPoly.evals r).map ((1 - r0) * ·) ++ (EqPoly.evals r).map (r0 * ·) := by
  unfold EqPoly.evals
  conv_lhs => rw [EqPoly.evalsFrom]
  have h0 : 0 < (#[r0] ++ r).size := by simp
  simp only [h0, ↓reduceDIte]
  have hfirst : (#[r0] ++ r)[0]'h0 = r0 := by simp
  rw [hfirst, eqPoly_evalsFrom_shift r0 r 0]

/-- `MLE.innerProd` with `EqPoly.evals (#[r0] ++ rRest)` reduces to `MLE.innerProd` after
`MLE.bindFirst v r0`, when `v.size = 2 * 2 ^ rRest.size`. -/
theorem MLE.innerProd_bindFirst (v : Array F) (r0 : F) (rRest : Array F)
    (hv : v.size = 2 * 2 ^ rRest.size) :
    MLE.innerProd (MLE.bindFirst v r0) (EqPoly.evals rRest) =
      MLE.innerProd v (EqPoly.evals (#[r0] ++ rRest)) := by
  have hhalf : v.size / 2 = 2 ^ rRest.size := by omega
  have heq_sz : (EqPoly.evals rRest).size = 2 ^ rRest.size := EqPoly.evals_size rRest
  rw [EqPoly.evals_cons, MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range]
  have hm1 : min (MLE.bindFirst v r0).size (EqPoly.evals rRest).size = 2 ^ rRest.size := by
    simp [hhalf, heq_sz]
  have hm2 : min v.size ((EqPoly.evals rRest).map ((1 - r0) * ·) ++
      (EqPoly.evals rRest).map (r0 * ·)).size = 2 ^ rRest.size + 2 ^ rRest.size := by
    simp only [Array.size_append, Array.size_map, heq_sz, hv]
    omega
  rw [hm1, hm2, Finset.sum_range_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  have hjb : j < (MLE.bindFirst v r0).size := by simp [hhalf, hj]
  have hjr : j < (EqPoly.evals rRest).size := heq_sz ▸ hj
  have hjv : j < v.size := by omega
  have hjv2 : 2 ^ rRest.size + j < v.size := by omega
  have hj_l : j < ((EqPoly.evals rRest).map ((1 - r0) * ·) ++
      (EqPoly.evals rRest).map (r0 * ·)).size := by simp [heq_sz]; omega
  have hj_r : 2 ^ rRest.size + j < ((EqPoly.evals rRest).map ((1 - r0) * ·) ++
      (EqPoly.evals rRest).map (r0 * ·)).size := by simp [heq_sz]; omega
  have hmap_l : j < ((EqPoly.evals rRest).map ((1 - r0) * ·)).size := by simp [heq_sz, hj]
  have hmap_r : ((EqPoly.evals rRest).map ((1 - r0) * ·)).size ≤ 2 ^ rRest.size + j := by
    simp [heq_sz]
  rw [array_getD_lt _ _ hjb, array_getD_lt _ _ hjr, array_getD_lt v 0 hjv,
    array_getD_lt v 0 hjv2, array_getD_lt _ _ hj_l, array_getD_lt _ _ hj_r]
  rw [MLE.bindFirst_getElem v r0 (by omega),
    Array.getElem_append_left hmap_l, Array.getElem_append_right hmap_r,
    Array.getElem_map, Array.getElem_map]
  simp only [Array.size_map, heq_sz, Nat.add_sub_cancel_left, hhalf]
  rw [show v[j + 2 ^ rRest.size]'(by omega) = v[2 ^ rRest.size + j]'(by omega) from by
    congr 1; exact Nat.add_comm j (2 ^ rRest.size)]
  ring

private theorem foldl_bindFirst_getD_eq_innerProd_of_pow2 (l : List F) (v : Array F)
    (hv : v.size = 2 ^ l.length) :
    (l.foldl MLE.bindFirst v).getD 0 0 = MLE.innerProd v (EqPoly.evals l.toArray) := by
  induction l generalizing v with
  | nil =>
      simp only [List.length_nil, pow_zero, List.foldl_nil] at hv ⊢
      have h0 : 0 < v.size := by omega
      have hev : EqPoly.evals (([] : List F).toArray) = #[1] := by
        unfold EqPoly.evals
        rw [EqPoly.evalsFrom]
        simp
      rw [hev, MLE.innerProd_eq_sum_of_size hv (by simp)]
      simp [Array.getD, h0]
  | cons r0 rs ih =>
      simp only [List.length_cons, Nat.pow_succ'] at hv
      rw [List.foldl_cons, ih (MLE.bindFirst v r0) (by simp; omega)]
      have hcons : (r0 :: rs).toArray = #[r0] ++ rs.toArray := by simp
      rw [hcons, MLE.innerProd_bindFirst v r0 rs.toArray (by simpa using hv)]

/-- **Fundamental bridge theorem**: whenever `v.size ≤ 2 ^ r.size`,
`MLE.eval v r = MLE.innerProd v (EqPoly.evals r)`. -/
theorem MLE.eval_eq_dot_evals (v r : Array F) (hv : v.size ≤ 2 ^ r.size) :
    MLE.eval v r = MLE.innerProd v (EqPoly.evals r) := by
  unfold MLE.eval
  by_cases hemp : v.isEmpty
  · have hv0 : v.size = 0 := by simp [Array.isEmpty_iff.mp hemp]
    simp only [hemp, ↓reduceIte]
    rw [MLE.innerProd_eq_sum_range]
    simp [hv0]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hvpos : 0 < v.size := Nat.pos_of_ne_zero fun h =>
      hemp (Array.isEmpty_iff.mpr (Array.eq_empty_of_size_eq_zero h))
    by_cases hlt : v.size < 2 ^ r.size
    · simp only [hlt, ↓reduceIte]
      have hsz : (MLE.padPow2Zero v (2 ^ r.size)).size = 2 ^ r.toList.length := by
        simp; omega
      rw [← Array.foldl_toList, foldl_bindFirst_getD_eq_innerProd_of_pow2 r.toList _ hsz]
      simp only [Array.toArray_toList]
      exact MLE.innerProd_padPow2Zero_left v (EqPoly.evals r) (2 ^ r.size)
        (by rw [EqPoly.evals_size]; exact hv)
    · have hveq : v.size = 2 ^ r.size := by omega
      simp only [hlt, ↓reduceIte]
      rw [← Array.foldl_toList]
      have hsz : v.size = 2 ^ r.toList.length := by simpa using hveq
      exact foldl_bindFirst_getD_eq_innerProd_of_pow2 r.toList v hsz

/-- Binding the first (MSB) coordinate of `v` reduces `MLE.eval` by one variable:
`MLE.eval (MLE.bindFirst v r0) rRest = MLE.eval v (#[r0] ++ rRest)` for `v.size = 2 ^ (1 + rRest.size)`. -/
theorem MLE.eval_bindFirst (v : Array F) (r0 : F) (rRest : Array F)
    (hv : v.size = 2 ^ (1 + rRest.size)) :
    MLE.eval (MLE.bindFirst v r0) rRest = MLE.eval v (#[r0] ++ rRest) := by
  have hv' : v.size = 2 * 2 ^ rRest.size := by
    rw [hv, Nat.add_comm 1 rRest.size, Nat.pow_succ']
  have hbf_sz : (MLE.bindFirst v r0).size ≤ 2 ^ rRest.size := by
    simp; omega
  have hv_le : v.size ≤ 2 ^ (#[r0] ++ rRest).size := by
    simp only [Array.size_append, List.size_toArray, List.length_singleton, hv']
    rw [Nat.add_comm 1 rRest.size, Nat.pow_succ']
  rw [MLE.eval_eq_dot_evals _ _ hbf_sz, MLE.eval_eq_dot_evals _ _ hv_le]
  exact MLE.innerProd_bindFirst v r0 rRest hv'

/-- Evaluating `MLE.eval v` at a Boolean point `bitVecMSB r_len idx` recovers `v.getD idx 0`. -/
theorem MLE.eval_bits (v : Array F) {s idx : Nat}
    (hv : v.size ≤ 2 ^ s) (hidx : idx < 2 ^ s) :
    MLE.eval v (bitVecMSB s idx) = v.getD idx 0 := by
  rw [MLE.eval_eq_dot_evals v (bitVecMSB s idx) (by simpa using hv), MLE.innerProd_eq_sum_range]
  have hmin : min v.size (EqPoly.evals (bitVecMSB (F := F) s idx)).size = v.size := by
    rw [EqPoly.evals_size, bitVecMSB_size]
    exact min_eq_left hv
  rw [hmin]
  have hterm : ∀ k ∈ Finset.range v.size,
      v.getD k 0 * (EqPoly.evals (bitVecMSB (F := F) s idx)).getD k 0 =
      if k = idx then v.getD k 0 else 0 := by
    intro k hk
    simp only [Finset.mem_range] at hk
    have hk_lt : k < 2 ^ (bitVecMSB (F := F) s idx).size := by
      rw [bitVecMSB_size]; exact lt_of_lt_of_le hk hv
    have hkeq : k < (EqPoly.evals (bitVecMSB (F := F) s idx)).size := by
      rw [EqPoly.evals_size]; exact hk_lt
    rw [array_getD_lt _ _ hkeq]
    rw [EqPoly.evals_getElem_eq_evalBits (bitVecMSB (F := F) s idx) hk_lt]
    rw [EqPoly.evalBits_bool (s := s) (lt_of_lt_of_le hk hv) hidx]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hkv : idx < v.size
  · rw [Finset.sum_eq_single idx]
    · simp
    · intro b _ hb; simp [hb]
    · intro hmem; simp [Finset.mem_range, hkv] at hmem
  · have hzero : ∑ k ∈ Finset.range v.size, (if k = idx then v.getD k 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_range] at hk
      have hk_ne : k ≠ idx := by omega
      simp [hk_ne]
    rw [hzero, array_getD_ge v 0 hkv]

private theorem replicate_succ_eq_append {α : Type} (m : Nat) (x : α) :
    Array.replicate (m + 1) x = #[x] ++ Array.replicate m x := by
  rw [Array.ext_iff]
  refine ⟨by simp; omega, ?_⟩
  intro i hi1 hi2
  cases i with
  | zero => simp
  | succ j =>
      rw [Array.getElem_append_right (by simp)]
      simp

private theorem replicate_append_replicate {α : Type} (a b : Nat) (x : α) :
    Array.replicate a x ++ Array.replicate b x = Array.replicate (a + b) x := by
  rw [Array.ext_iff]
  refine ⟨by simp, ?_⟩
  intro i hi1 hi2
  by_cases h : i < a
  · rw [Array.getElem_append_left (by simp [h])]; simp
  · rw [Array.getElem_append_right (by simp; omega)]; simp

private theorem eqPoly_evals_prepend_replicate_zero (m : Nat) (r : Array F) :
    EqPoly.evals (Array.replicate m (0 : F) ++ r) =
      EqPoly.evals r ++ Array.replicate ((2 ^ m - 1) * 2 ^ r.size) (0 : F) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [replicate_succ_eq_append m (0 : F), Array.append_assoc, EqPoly.evals_cons, ih]
      simp only [sub_zero, one_mul, zero_mul]
      have hmap1 : (EqPoly.evals r ++ Array.replicate ((2 ^ m - 1) * 2 ^ r.size) (0 : F)).map
          (fun x : F => x) =
          EqPoly.evals r ++ Array.replicate ((2 ^ m - 1) * 2 ^ r.size) (0 : F) := by
        rw [Array.ext_iff]
        refine ⟨by simp, ?_⟩
        intro i hi1 hi2
        rw [Array.getElem_map]
      have hmap0 : ((EqPoly.evals r ++ Array.replicate ((2 ^ m - 1) * 2 ^ r.size) (0 : F)).map
          (fun (_ : F) => (0 : F))) =
          Array.replicate (2 ^ r.size + (2 ^ m - 1) * 2 ^ r.size) (0 : F) := by
        rw [Array.ext_iff]
        refine ⟨by simp [EqPoly.evals_size], ?_⟩
        intro i hi1 hi2
        rw [Array.getElem_map, Array.getElem_replicate]
      rw [hmap1, hmap0, Array.append_assoc, replicate_append_replicate]
      congr 1
      have hpow : (2 ^ m - 1) * 2 ^ r.size + (2 ^ r.size + (2 ^ m - 1) * 2 ^ r.size) =
          (2 ^ (m + 1) - 1) * 2 ^ r.size := by
        have hm : 1 ≤ 2 ^ m := two_pow_pos m
        have hcalc : (2 ^ m - 1) * 2 ^ r.size + (2 ^ r.size + (2 ^ m - 1) * 2 ^ r.size) =
            ((2 ^ m - 1) + 1 + (2 ^ m - 1)) * 2 ^ r.size := by ring
        rw [hcalc, Nat.pow_succ']
        congr 1
        omega
      rw [hpow]

/-- Prepending MSB zero coordinates via `MLE.liftPointMSB` preserves `MLE.eval` for any
zero-padded table `MLE.padPow2Zero v targetLen` (with `v.size ≤ 2 ^ r.size`, `r.size ≤ k`,
`targetLen ≤ 2 ^ k`). -/
theorem MLE.eval_padPow2Zero (v r : Array F) (k targetLen : Nat)
    (hv : v.size ≤ 2 ^ r.size) (hrk : r.size ≤ k) (ht : targetLen ≤ 2 ^ k) :
    MLE.eval (MLE.padPow2Zero v targetLen) (MLE.liftPointMSB k r) = MLE.eval v r := by
  have hpad_sz : (MLE.padPow2Zero v targetLen).size ≤ 2 ^ (MLE.liftPointMSB k r).size := by
    unfold MLE.liftPointMSB
    simp only [MLE.padPow2Zero_size]
    split_ifs with hlt
    · simp only [Array.size_append, Array.size_replicate, Nat.sub_add_cancel hrk]
      exact max_le (le_trans hv (Nat.pow_le_pow_right (by decide) hrk)) ht
    · have : r.size = k := by omega
      rw [this]
      exact max_le (le_trans hv (Nat.pow_le_pow_right (by decide) hrk)) ht
  rw [MLE.eval_eq_dot_evals _ _ hpad_sz, MLE.eval_eq_dot_evals _ _ hv]
  unfold MLE.liftPointMSB
  split_ifs with hlt
  · rw [eqPoly_evals_prepend_replicate_zero]
    rw [MLE.innerProd_append_replicate_zero_right]
    exact MLE.innerProd_padPow2Zero_left v (EqPoly.evals r) targetLen
      (by rw [EqPoly.evals_size]; exact hv)
  · have : k = r.size := by omega
    subst this
    exact MLE.innerProd_padPow2Zero_left v (EqPoly.evals r) targetLen
      (by rw [EqPoly.evals_size]; exact hv)

end MLEProofs

/-! ## Section 3: Split-`Z` and Sparse R1CS Matrix Identities -/

section SparseMatrixProofs

private theorem nextPow2_ge (n : Nat) : n ≤ nextPow2 n := by
  unfold nextPow2
  split_ifs with h
  · exact h
  · have hlt : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by decide) (n - 1)
    omega

private theorem nextPow2_eq_two_pow_log2Pow2 (n : Nat) :
    nextPow2 n = 2 ^ log2Pow2 (nextPow2 n) := by
  unfold nextPow2 log2Pow2
  split_ifs with h
  · simp
  · rw [nat_log2_two_pow]

/-- `shape.paddedCons = 2 ^ shape.numRoundsX` and `shape.numCons ≤ shape.paddedCons`. -/
theorem R1CSShape.paddedCons_eq_pow2 {F : Type} (shape : R1CSShape F) :
    shape.paddedCons = 2 ^ shape.numRoundsX ∧ shape.numCons ≤ shape.paddedCons ∧ 2 ≤ shape.paddedCons := by
  refine ⟨nextPow2_eq_two_pow_log2Pow2 _, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (nextPow2_ge _)
  · exact le_trans (le_max_right _ _) (nextPow2_ge _)

/-- `shape.paddedVarsHalf = 2 ^ shape.numRoundsW`, with `shape.numAux ≤ paddedVarsHalf` and
`1 + shape.numPub ≤ paddedVarsHalf`. -/
theorem R1CSShape.paddedVarsHalf_eq_pow2 {F : Type} (shape : R1CSShape F) :
    shape.paddedVarsHalf = 2 ^ shape.numRoundsW ∧
    shape.numAux ≤ shape.paddedVarsHalf ∧
    1 + shape.numPub ≤ shape.paddedVarsHalf ∧
    2 ≤ shape.paddedVarsHalf := by
  refine ⟨nextPow2_eq_two_pow_log2Pow2 _, ?_, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (nextPow2_ge _)
  · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (nextPow2_ge _)
  · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (nextPow2_ge _)

/-- `2 * shape.paddedVarsHalf = 2 ^ shape.numRoundsY`. -/
theorem R1CSShape.two_paddedVarsHalf_eq_pow2 {F : Type} (shape : R1CSShape F) :
    2 * shape.paddedVarsHalf = 2 ^ shape.numRoundsY := by
  rw [R1CSShape.numRoundsY, Nat.pow_succ', shape.paddedVarsHalf_eq_pow2.1]

variable {F : Type} [FieldModel F]

private theorem evalUXLoop_acc (X r'y : Array F) (k : Nat) (acc : F) :
    MLE.evalUXLoop X r'y k acc = acc + MLE.evalUXLoop X r'y k 0 := by
  generalize hn : X.size - k = n
  induction n generalizing k acc with
  | zero =>
      have hk : ¬ k < X.size := by omega
      rw [MLE.evalUXLoop, MLE.evalUXLoop]
      simp [hk]
  | succ n ih =>
      have hk : k < X.size := by omega
      rw [MLE.evalUXLoop, MLE.evalUXLoop]
      simp only [hk, ↓reduceDIte]
      rw [ih (k + 1) _ (by omega), ih (k + 1) (0 + _) (by omega)]
      ring

private theorem evalUXLoop_eq_sum_ico (X r'y : Array F) (k : Nat) :
    MLE.evalUXLoop X r'y k 0 =
      ∑ i ∈ Finset.Ico k X.size,
        if hi : i < X.size then X[i] * EqPoly.evalBits r'y (i + 1) else 0 := by
  generalize hn : X.size - k = n
  induction n generalizing k with
  | zero =>
      have hk : ¬ k < X.size := by omega
      rw [MLE.evalUXLoop]
      simp [hk, Finset.Ico_eq_empty_of_le (Nat.le_of_not_lt hk)]
  | succ n ih =>
      have hk : k < X.size := by omega
      rw [MLE.evalUXLoop]
      simp only [hk, ↓reduceDIte, zero_add]
      rw [evalUXLoop_acc, ih (k + 1) (by omega)]
      have hico : Finset.Ico k X.size = insert k (Finset.Ico (k + 1) X.size) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      simp only [hk, ↓reduceDIte]

/-- Closed-form sum for `MLE.evalUX u X r'y`, and equality with `MLE.eval (#[u] ++ X) r'y` when
`1 + X.size ≤ 2 ^ r'y.size`. -/
theorem MLE.evalUX_eq (u : F) (X r'y : Array F) :
    MLE.evalUX u X r'y =
      u * EqPoly.evalBits r'y 0 + ∑ i : Fin X.size, X[i.val] * EqPoly.evalBits r'y (i.val + 1) := by
  unfold MLE.evalUX
  rw [evalUXLoop_acc, evalUXLoop_eq_sum_ico X r'y 0, ← fin_sum_eq_ico_zero]

/-- `MLE.eval (#[u] ++ X) r'y = MLE.evalUX u X r'y` whenever `1 + X.size ≤ 2 ^ r'y.size`. -/
theorem MLE.eval_ux_eq_evalUX (u : F) (X r'y : Array F) (hsz : 1 + X.size ≤ 2 ^ r'y.size) :
    MLE.eval (#[u] ++ X) r'y = MLE.evalUX u X r'y := by
  rw [MLE.eval_eq_dot_evals (#[u] ++ X) r'y (by simpa using hsz), MLE.evalUX_eq]
  rw [MLE.innerProd_eq_sum_range]
  have hmin : min (#[u] ++ X).size (EqPoly.evals r'y).size = X.size + 1 := by
    rw [EqPoly.evals_size]
    simp only [Array.size_append, List.size_toArray, List.length_singleton]
    omega
  rw [hmin, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ]
  congr 1
  · have h0 : 0 < 2 ^ r'y.size := two_pow_pos r'y.size
    have h0_eq : 0 < (EqPoly.evals r'y).size := by rw [EqPoly.evals_size]; exact h0
    simp only [Fin.val_zero]
    rw [array_getD_lt _ _ (by simp : 0 < (#[u] ++ X).size), array_getD_lt _ _ h0_eq]
    rw [EqPoly.evals_getElem_eq_evalBits r'y h0, Array.getElem_append_left (by simp)]
    rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val + 1 < 2 ^ r'y.size := by omega
    have hi_eq : i.val + 1 < (EqPoly.evals r'y).size := by rw [EqPoly.evals_size]; exact hi
    have hi_ux : i.val + 1 < (#[u] ++ X).size := by simp; omega
    simp only [Fin.val_succ]
    rw [array_getD_lt _ _ hi_ux, array_getD_lt _ _ hi_eq]
    rw [EqPoly.evals_getElem_eq_evalBits r'y hi, Array.getElem_append_right (by simp)]
    simp only [List.size_toArray, List.length_singleton, Nat.add_sub_cancel]

/-- **Split-`Z` MLE identity**: for `W.size ≤ shape.paddedVarsHalf`, `1 + X.size ≤ shape.paddedVarsHalf`,
and `r_y.size = shape.numRoundsY`, writing `r0 = r_y[0]` and `r'y = r_y.extract 1 r_y.size`,
`MLE.eval (MLE.assembleSplitZ shape W u X) r_y = (1 - r0) * MLE.eval W r'y + r0 * MLE.evalUX u X r'y`. -/
theorem MLE.eval_splitZ (shape : R1CSShape F) (W : Array F) (u : F) (X r_y : Array F)
    (hW : W.size ≤ shape.paddedVarsHalf)
    (hUX : 1 + X.size ≤ shape.paddedVarsHalf)
    (hry : r_y.size = shape.numRoundsY) :
    let r0 := r_y[0]'(by rw [hry, R1CSShape.numRoundsY]; omega)
    let r'y := r_y.extract 1 r_y.size
    MLE.eval (MLE.assembleSplitZ shape W u X) r_y =
      (1 - r0) * MLE.eval W r'y + r0 * MLE.evalUX u X r'y := by
  dsimp only
  set r0 := r_y[0]'(by rw [hry, R1CSShape.numRoundsY]; omega)
  set r'y := r_y.extract 1 r_y.size
  have hr'y_sz : r'y.size = shape.numRoundsW := by
    simp only [r'y, Array.size_extract, min_self, hry, R1CSShape.numRoundsY]; omega
  have hr_decomp : r_y = #[r0] ++ r'y := by
    rw [Array.ext_iff]
    refine ⟨by simp [hr'y_sz, hry, R1CSShape.numRoundsY]; omega, ?_⟩
    intro i hi1 hi2
    cases i with
    | zero => simp [r0]
    | succ k =>
        rw [Array.getElem_append_right (by simp)]
        simp only [List.size_toArray, List.length_singleton, r'y, Array.getElem_extract]
        congr 1
        omega
  have hnw_pow : shape.paddedVarsHalf = 2 ^ r'y.size := by
    rw [hr'y_sz]; exact shape.paddedVarsHalf_eq_pow2.1
  have hZ_sz : (MLE.assembleSplitZ shape W u X).size = 2 ^ r_y.size := by
    unfold MLE.assembleSplitZ
    simp only [Array.size_append, MLE.padPow2Zero_size]
    have hp := shape.two_paddedVarsHalf_eq_pow2
    rw [hry, ← hp]
    simp only [List.size_toArray, List.length_cons, List.length_nil, zero_add] at *
    rw [max_eq_right hW, max_eq_right hUX]
    omega
  rw [MLE.eval_eq_dot_evals _ _ (le_of_eq hZ_sz)]
  conv_lhs => rw [hr_decomp, EqPoly.evals_cons]
  unfold MLE.assembleSplitZ
  rw [MLE.innerProd_append (by
    simp only [MLE.padPow2Zero_size, Array.size_map, EqPoly.evals_size, ← hnw_pow]
    exact max_eq_right hW)]
  rw [MLE.innerProd_map_right, MLE.innerProd_map_right]
  rw [MLE.innerProd_padPow2Zero_left W (EqPoly.evals r'y) shape.paddedVarsHalf
    (by rw [EqPoly.evals_size, ← hnw_pow]; exact hW)]
  rw [MLE.innerProd_padPow2Zero_left (#[u] ++ X) (EqPoly.evals r'y) shape.paddedVarsHalf
    (by rw [EqPoly.evals_size, ← hnw_pow]; simpa using hUX)]
  rw [← MLE.eval_eq_dot_evals W r'y (by rw [← hnw_pow]; exact hW)]
  rw [← MLE.eval_eq_dot_evals (#[u] ++ X) r'y (by rw [← hnw_pow]; simpa using hUX)]
  rw [MLE.eval_ux_eq_evalUX u X r'y (by rw [← hnw_pow]; exact hUX)]

/-- `R1CSShape.spartanCol` maps any column `j < numAux + 1 + numPub` into `< 2 * paddedVarsHalf`,
given `1 + numPub ≤ paddedVarsHalf`. -/
theorem R1CSShape.spartanCol_lt (numAux paddedVarsHalf numPub j : Nat)
    (haux_le : numAux ≤ paddedVarsHalf) (hpub : 1 + numPub ≤ paddedVarsHalf)
    (hj : j < numAux + 1 + numPub) :
    R1CSShape.spartanCol numAux paddedVarsHalf j < 2 * paddedVarsHalf := by
  unfold R1CSShape.spartanCol
  split_ifs with haux
  · omega
  · omega

private theorem array_getD_append {α : Type} (a b : Array α) (d : α) (i : Nat) :
    (a ++ b).getD i d = if i < a.size then a.getD i d else b.getD (i - a.size) d := by
  by_cases h1 : i < a.size
  · have h : i < (a ++ b).size := by simp; omega
    rw [array_getD_lt _ d h, array_getD_lt a d h1, Array.getElem_append_left h1]
    simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i < (a ++ b).size
    · have hge : a.size ≤ i := by omega
      have hb : i - a.size < b.size := by simp only [Array.size_append] at h2; omega
      rw [array_getD_lt _ d h2, array_getD_lt b d hb, Array.getElem_append_right hge]
    · have hb : ¬ i - a.size < b.size := by simp only [Array.size_append] at h2; omega
      rw [array_getD_ge _ d h2, array_getD_ge b d hb]

private theorem array_getD_push_lt {α : Type} (a : Array α) (x d : α) {i : Nat} (hi : i < a.size) :
    (a.push x).getD i d = a.getD i d := by
  have h : i < (a.push x).size := by simp; omega
  rw [array_getD_lt _ d h, array_getD_lt a d hi, Array.getElem_push_lt hi]

/-- Evaluating `assembleSplitZ` at `spartanCol` matches `assembleRelaxed` for every valid variable
index `j < W.size + 1 + X.size`. -/
theorem R1CSShape.assembleSplitZ_getElem_spartanCol (shape : R1CSShape F)
    (W : Array F) (u : F) (X : Array F)
    (hW : W.size = shape.numAux) (hW_le : shape.numAux ≤ shape.paddedVarsHalf)
    (hX_le : 1 + X.size ≤ shape.paddedVarsHalf)
    {j : Nat} (hj : j < shape.numAux + 1 + X.size) :
    (MLE.assembleSplitZ shape W u X)[R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j]'(by
      unfold MLE.assembleSplitZ
      simp only [Array.size_append, MLE.padPow2Zero_size]
      have h1 : R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j < 2 * shape.paddedVarsHalf :=
        R1CSShape.spartanCol_lt shape.numAux shape.paddedVarsHalf X.size j hW_le hX_le hj
      omega) =
      (R1CSShape.assembleRelaxed W u X)[j]'(by simp [hW]; exact hj) := by
  have hl_lt : R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j <
      (MLE.assembleSplitZ shape W u X).size := by
    unfold MLE.assembleSplitZ
    simp only [Array.size_append, MLE.padPow2Zero_size]
    have h1 := R1CSShape.spartanCol_lt shape.numAux shape.paddedVarsHalf X.size j hW_le hX_le hj
    omega
  have hr_lt : j < (R1CSShape.assembleRelaxed W u X).size := by simp [hW]; exact hj
  rw [← array_getD_lt _ 0 hl_lt, ← array_getD_lt _ 0 hr_lt]
  unfold R1CSShape.spartanCol MLE.assembleSplitZ R1CSShape.assembleRelaxed
  split_ifs with haux
  · have hleft : j < (MLE.padPow2Zero W shape.paddedVarsHalf).size := by
      simp [hW, hW_le]; omega
    rw [array_getD_append]
    simp only [hleft, ↓reduceIte]
    rw [array_getD_lt _ 0 hleft, MLE.padPow2Zero_getElem_lt _ _ (by omega),
      array_getD_append]
    simp only [show j < (W.push u).size from by simp [hW]; omega, ↓reduceIte]
    rw [array_getD_push_lt W u 0 (by omega), array_getD_lt W 0 (by omega)]
  · have hnw : (MLE.padPow2Zero W shape.paddedVarsHalf).size = shape.paddedVarsHalf := by
      simp [hW, hW_le]
    rw [array_getD_append, hnw, Nat.add_sub_cancel_left]
    simp only [show ¬ shape.paddedVarsHalf + (j - shape.numAux) < shape.paddedVarsHalf from by omega,
      ↓reduceIte]
    have hux_sz : (#[u] ++ X).size = 1 + X.size := by simp
    have hlt_ux : j - shape.numAux < (#[u] ++ X).size := by omega
    have hlt_r_pad : j - shape.numAux < (MLE.padPow2Zero (#[u] ++ X) shape.paddedVarsHalf).size := by
      rw [MLE.padPow2Zero_size, hux_sz]; omega
    rw [array_getD_lt _ 0 hlt_r_pad, MLE.padPow2Zero_getElem_lt _ _ hlt_ux,
      ← array_getD_lt _ 0 hlt_ux, array_getD_append #[u] X, array_getD_append (W.push u) X]
    simp only [Array.size_push, hW, List.size_toArray, List.length_singleton]
    by_cases hju : j = shape.numAux
    · subst hju
      simp only [Nat.sub_self, show (0 : Nat) < 1 from Nat.one_pos,
        show shape.numAux < shape.numAux + 1 from by omega, ↓reduceIte]
      rw [array_getD_lt #[u] 0 (by simp), array_getD_lt (W.push u) 0 (by simp [hW]),
        show (W.push u)[shape.numAux]'(by simp [hW]) = (W.push u)[W.size]'(by simp) from by
          congr 1; exact hW.symm,
        Array.getElem_push_eq]
      rfl
    · have hj_gt : shape.numAux < j := by omega
      simp only [show ¬ j - shape.numAux < 1 from by omega,
        show ¬ j < shape.numAux + 1 from by omega, ↓reduceIte]
      congr 1

/-- Remapped sparse row dot product under `R1CSShape.spartanCol`. -/
def spartanRowEval (numAux paddedVarsHalf : Nat) (row : Row F) (v : Array F) : F :=
  rowListEval (row.toList.map fun (j, c) => (R1CSShape.spartanCol numAux paddedVarsHalf j, c)) v

theorem spartanRowEval_assembleSplitZ (shape : R1CSShape F) (row : Row F)
    (W : Array F) (u : F) (X : Array F)
    (hW : W.size = shape.numAux) (hX : X.size = shape.numPub)
    (hbounds : ∀ p ∈ row.toList, p.1 < shape.numVars) :
    spartanRowEval shape.numAux shape.paddedVarsHalf row (MLE.assembleSplitZ shape W u X) =
      row.eval (R1CSShape.assembleRelaxed W u X) := by
  have hvars : shape.numVars = shape.numAux + 1 + shape.numPub := rfl
  have hW_le : shape.numAux ≤ shape.paddedVarsHalf := shape.paddedVarsHalf_eq_pow2.2.1
  have hX_le : 1 + X.size ≤ shape.paddedVarsHalf := by
    rw [hX]; exact shape.paddedVarsHalf_eq_pow2.2.2.1
  unfold spartanRowEval
  rw [Row.eval_eq_list]
  have hlist : ∀ l : List (Nat × F), (∀ p ∈ l, p.1 < shape.numVars) →
      rowListEval (l.map fun (j, c) => (R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf j, c))
        (MLE.assembleSplitZ shape W u X) =
      rowListEval l (R1CSShape.assembleRelaxed W u X) := by
    intro l hl
    induction l with
    | nil => simp
    | cons p tl ih =>
        simp only [List.map_cons, rowListEval_cons]
        have hp : p.1 < shape.numAux + 1 + X.size := by
          rw [hX, ← hvars]; exact hl p (List.mem_cons_self ..)
        have htail : ∀ q ∈ tl, q.1 < shape.numVars := fun q hq =>
          hl q (List.mem_cons_of_mem _ hq)
        rw [ih htail]
        have hcol_lt : R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf p.1 <
            (MLE.assembleSplitZ shape W u X).size := by
          unfold MLE.assembleSplitZ
          simp only [Array.size_append, MLE.padPow2Zero_size]
          have := R1CSShape.spartanCol_lt shape.numAux shape.paddedVarsHalf X.size p.1 hW_le hX_le hp
          omega
        have hz_lt : p.1 < (R1CSShape.assembleRelaxed W u X).size := by simp [hW]; exact hp
        have hget : (MLE.assembleSplitZ shape W u X).getD
            (R1CSShape.spartanCol shape.numAux shape.paddedVarsHalf p.1) 0 =
            (R1CSShape.assembleRelaxed W u X).getD p.1 0 := by
          rw [array_getD_lt _ _ hcol_lt, array_getD_lt _ _ hz_lt]
          exact R1CSShape.assembleSplitZ_getElem_spartanCol shape W u X hW hW_le hX_le hp
        rw [hget]
  exact hlist row.toList hbounds

private theorem evalSparseRowLoop_eq (numAux nW : Nat) (row : Row F) (eqRy : Array F)
    (k : Nat) (acc : F) :
    MLE.evalSparseRowLoop numAux nW row eqRy (-(1 : F)) k acc =
      acc + rowListEval ((row.toList.drop k).map fun (j, c) =>
        (R1CSShape.spartanCol numAux nW j, c)) eqRy := by
  generalize hn : row.size - k = n
  induction n generalizing k acc with
  | zero =>
      have hk : ¬ k < row.size := by omega
      rw [MLE.evalSparseRowLoop]
      simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = [] :=
        List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hk)
      rw [hdrop, List.map_nil, rowListEval_nil, add_zero]
  | succ n ih =>
      have hk : k < row.size := by omega
      rw [MLE.evalSparseRowLoop]
      simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = row[k] :: row.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hk)]
        rfl
      rw [hdrop, List.map_cons, rowListEval_cons]
      rcases hrowk : row[k] with ⟨j, c⟩
      dsimp only
      rw [ih (k + 1) _ (by omega)]
      have hstep :
          (if hcol : R1CSShape.spartanCol numAux nW j < eqRy.size then
            let ry := eqRy[R1CSShape.spartanCol numAux nW j]
            if (c == 1) = true then acc + ry
            else if (c == -1) = true then acc - ry
            else if (ry != 0) = true then acc + c * ry
            else acc
          else acc) = acc + c * eqRy.getD (R1CSShape.spartanCol numAux nW j) 0 := by
        by_cases hcol : R1CSShape.spartanCol numAux nW j < eqRy.size
        · simp only [hcol, ↓reduceDIte, Array.getD]
          by_cases hc1 : c = 1
          · simp [hc1]
          · have hc1f : (c == 1) = false := beq_false_of_ne hc1
            simp only [hc1f, Bool.false_eq_true, ↓reduceIte]
            by_cases hcm1 : c = -1
            · simp [hcm1, sub_eq_add_neg]
            · have hcm1f : (c == -1) = false := beq_false_of_ne hcm1
              simp only [hcm1f, Bool.false_eq_true, ↓reduceIte]
              by_cases hry : eqRy[R1CSShape.spartanCol numAux nW j] = 0
              · simp [hry]
              · have hne : (eqRy[R1CSShape.spartanCol numAux nW j] != 0) = true :=
                  bne_iff_ne.mpr hry
                simp [hne]
        · simp [Array.getD, hcol]
      rw [hstep, add_assoc]

private theorem evalSparseMatrixLoop_acc (numAux nW : Nat) (M : Array (Row F))
    (eqRx eqRy : Array F) (i : Nat) (acc : F) :
    MLE.evalSparseMatrixLoop numAux nW M eqRx eqRy (-(1 : F)) i acc =
      acc + MLE.evalSparseMatrixLoop numAux nW M eqRx eqRy (-(1 : F)) i 0 := by
  generalize hn : min M.size eqRx.size - i = n
  induction n generalizing i acc with
  | zero =>
      have hi : ¬ i < min M.size eqRx.size := by omega
      rw [MLE.evalSparseMatrixLoop, MLE.evalSparseMatrixLoop]
      simp [hi]
  | succ n ih =>
      have hi : i < min M.size eqRx.size := by omega
      rw [MLE.evalSparseMatrixLoop, MLE.evalSparseMatrixLoop]
      simp only [hi, ↓reduceDIte]
      by_cases hrx : eqRx[i]'(lt_of_lt_of_le hi (min_le_right _ _)) = 0
      · simp only [hrx, beq_self_eq_true, ↓reduceIte]
        exact ih (i + 1) acc (by omega)
      · have hrxf : (eqRx[i]'(lt_of_lt_of_le hi (min_le_right _ _)) == 0) = false :=
          beq_false_of_ne hrx
        simp only [hrxf, Bool.false_eq_true, ↓reduceIte]
        by_cases hrv : MLE.evalSparseRowLoop numAux nW M[i] eqRy (-(1 : F)) 0 0 = 0
        · simp only [hrv, beq_self_eq_true, ↓reduceIte]
          exact ih (i + 1) acc (by omega)
        · have hrvf : (MLE.evalSparseRowLoop numAux nW M[i] eqRy (-(1 : F)) 0 0 == 0) = false :=
            beq_false_of_ne hrv
          simp only [hrvf, Bool.false_eq_true, ↓reduceIte]
          rw [ih (i + 1) _ (by omega), ih (i + 1) (0 + _) (by omega)]
          ring

private theorem evalSparseMatrixLoop_eq_sum_ico (numAux nW : Nat) (M : Array (Row F))
    (eqRx eqRy : Array F) (i : Nat) :
    MLE.evalSparseMatrixLoop numAux nW M eqRx eqRy (-(1 : F)) i 0 =
      ∑ k ∈ Finset.Ico i (min M.size eqRx.size),
        if hk : k < min M.size eqRx.size then
          eqRx[k]'(lt_of_lt_of_le hk (min_le_right _ _)) *
          spartanRowEval numAux nW (M[k]'(lt_of_lt_of_le hk (min_le_left _ _))) eqRy
        else 0 := by
  generalize hn : min M.size eqRx.size - i = n
  induction n generalizing i with
  | zero =>
      have hi : ¬ i < min M.size eqRx.size := by omega
      rw [MLE.evalSparseMatrixLoop]
      simp [hi, Finset.Ico_eq_empty_of_le (Nat.le_of_not_lt hi)]
  | succ n ih =>
      have hi : i < min M.size eqRx.size := by omega
      rw [MLE.evalSparseMatrixLoop]
      simp only [hi, ↓reduceDIte]
      have hico : Finset.Ico i (min M.size eqRx.size) =
          insert i (Finset.Ico (i + 1) (min M.size eqRx.size)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      simp only [hi, ↓reduceDIte]
      have hrow : MLE.evalSparseRowLoop numAux nW M[i] eqRy (-(1 : F)) 0 0 =
          spartanRowEval numAux nW M[i] eqRy := by
        rw [evalSparseRowLoop_eq, List.drop_zero, zero_add]; rfl
      by_cases hrx : eqRx[i]'(lt_of_lt_of_le hi (min_le_right _ _)) = 0
      · simp only [hrx, beq_self_eq_true, ↓reduceIte, zero_mul, zero_add]
        exact ih (i + 1) (by omega)
      · have hrxf : (eqRx[i]'(lt_of_lt_of_le hi (min_le_right _ _)) == 0) = false :=
          beq_false_of_ne hrx
        simp only [hrxf, Bool.false_eq_true, ↓reduceIte]
        by_cases hrv : MLE.evalSparseRowLoop numAux nW M[i] eqRy (-(1 : F)) 0 0 = 0
        · simp only [hrv, beq_self_eq_true, ↓reduceIte, ih (i + 1) (by omega)]
          rw [← hrow, hrv, mul_zero, zero_add]
        · have hrvf : (MLE.evalSparseRowLoop numAux nW M[i] eqRy (-(1 : F)) 0 0 == 0) = false :=
            beq_false_of_ne hrv
          simp only [hrvf, Bool.false_eq_true, ↓reduceIte]
          rw [evalSparseMatrixLoop_acc, zero_add, ih (i + 1) (by omega), hrow]

/-- Closed-form sum for `MLE.evalSparseMatrix`:
`∑ i : Fin (min M.size eqRx.size), eqRx[i] * spartanRowEval numAux nW M[i] eqRy`. -/
theorem MLE.evalSparseMatrix_eq (numAux nW : Nat) (M : Array (Row F)) (eqRx eqRy : Array F) :
    MLE.evalSparseMatrix numAux nW M eqRx eqRy =
      ∑ i : Fin (min M.size eqRx.size),
        eqRx[i.val]'(lt_of_lt_of_le i.isLt (min_le_right _ _)) *
        spartanRowEval numAux nW (M[i.val]'(lt_of_lt_of_le i.isLt (min_le_left _ _))) eqRy := by
  unfold MLE.evalSparseMatrix
  rw [evalSparseMatrixLoop_eq_sum_ico, ← fin_sum_eq_ico_zero]

/-- `MLE.evalSparseABC` agrees identically with three `MLE.evalSparseMatrix` calls on
`(EqPoly.evals r_x, EqPoly.evals r_y)` regardless of `shape.ipaKeySize < 128`. -/
theorem MLE.evalSparseABC_eq (shape : R1CSShape F) (r_x r_y : Array F) :
    MLE.evalSparseABC shape r_x r_y =
      (MLE.evalSparseMatrix shape.numAux shape.paddedVarsHalf shape.r1cs.a
          (EqPoly.evals r_x) (EqPoly.evals r_y),
       MLE.evalSparseMatrix shape.numAux shape.paddedVarsHalf shape.r1cs.b
          (EqPoly.evals r_x) (EqPoly.evals r_y),
       MLE.evalSparseMatrix shape.numAux shape.paddedVarsHalf shape.r1cs.c
          (EqPoly.evals r_x) (EqPoly.evals r_y)) := by
  unfold MLE.evalSparseABC
  split_ifs <;> rfl

private theorem accumBoundRowLoop_size (numAux nW : Nat) (row : Row F) (scale negOne : F)
    (k : Nat) (acc : Array F) :
    (MLE.accumBoundRowLoop numAux nW row scale negOne k acc).size = acc.size := by
  generalize hn : row.size - k = n
  induction n generalizing k acc with
  | zero =>
      have hk : ¬ k < row.size := by omega
      rw [MLE.accumBoundRowLoop]
      simp [hk]
  | succ n ih =>
      have hk : k < row.size := by omega
      rw [MLE.accumBoundRowLoop]
      simp only [hk, ↓reduceDIte]
      rw [ih (k + 1) _ (by omega)]
      simp [Array.size_modify]

private theorem buildBoundMatrixLoop_size (numAux nW : Nat) (matA matB matC : Array (Row F))
    (eqRx : Array F) (rIn rIn2 negOne : F) (m i : Nat) (acc : Array F) :
    (MLE.buildBoundMatrixLoop numAux nW matA matB matC eqRx rIn rIn2 negOne m i acc).size = acc.size := by
  generalize hn : m - i = n
  induction n generalizing i acc with
  | zero =>
      have hi : ¬ i < m := by omega
      rw [MLE.buildBoundMatrixLoop]
      simp [hi]
  | succ n ih =>
      have hi : i < m := by omega
      rw [MLE.buildBoundMatrixLoop]
      simp only [hi, ↓reduceDIte]
      split_ifs <;> simp only [ih (i + 1) _ (by omega), accumBoundRowLoop_size]

/-- `MLE.buildBoundMatrixRowComb` returns an array of length `2 * shape.paddedVarsHalf`. -/
@[simp] theorem MLE.buildBoundMatrixRowComb_size (shape : R1CSShape F)
    (eqRx : Array F) (rIn : F) :
    (MLE.buildBoundMatrixRowComb shape eqRx rIn).size = 2 * shape.paddedVarsHalf := by
  unfold MLE.buildBoundMatrixRowComb
  rw [buildBoundMatrixLoop_size]
  simp

private theorem innerProd_modify_left (acc z : Array F) (hsz : acc.size = z.size)
    (col : Nat) (delta : F) :
    MLE.innerProd (acc.modify col (· + delta)) z =
      MLE.innerProd acc z + delta * z.getD col 0 := by
  rw [MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range]
  have hm1 : min (acc.modify col (· + delta)).size z.size = acc.size := by
    simp [Array.size_modify, hsz]
  have hm2 : min acc.size z.size = acc.size := by simp [hsz]
  rw [hm1, hm2]
  by_cases hcol : col < acc.size
  · have hsum_diff : ∀ i ∈ Finset.range acc.size,
        (acc.modify col (· + delta)).getD i 0 * z.getD i 0 =
        acc.getD i 0 * z.getD i 0 + (if i = col then delta * z.getD i 0 else 0) := by
      intro i hi
      simp only [Finset.mem_range] at hi
      have him : i < (acc.modify col (· + delta)).size := by simp [Array.size_modify, hi]
      have hiz : i < z.size := hsz ▸ hi
      rw [array_getD_lt _ _ him, array_getD_lt acc 0 hi, array_getD_lt z 0 hiz, Array.getElem_modify]
      by_cases hci : col = i
      · subst hci; simp only [↓reduceIte]; ring
      · simp only [hci, Ne.symm hci, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hsum_diff, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single col]
    · simp
    · intro b _ hb; simp [hb]
    · intro hmem; simp [Finset.mem_range, hcol] at hmem
  · have hmod : acc.modify col (· + delta) = acc := by
      rw [Array.ext_iff]
      refine ⟨by simp [Array.size_modify], ?_⟩
      intro i hi1 hi2
      rw [Array.getElem_modify]
      split_ifs with heq
      · omega
      · rfl
    have hz_ge : z.getD col 0 = 0 := array_getD_ge z 0 (by omega)
    rw [hmod, hz_ge, mul_zero, add_zero]

private theorem innerProd_accumBoundRowLoop (numAux nW : Nat) (row : Row F) (scale : F)
    (k : Nat) (acc z : Array F) (hsz : acc.size = z.size) :
    MLE.innerProd (MLE.accumBoundRowLoop numAux nW row scale (-(1 : F)) k acc) z =
      MLE.innerProd acc z + scale * rowListEval ((row.toList.drop k).map fun (j, c) =>
        (R1CSShape.spartanCol numAux nW j, c)) z := by
  generalize hn : row.size - k = n
  induction n generalizing k acc with
  | zero =>
      have hk : ¬ k < row.size := by omega
      rw [MLE.accumBoundRowLoop]
      simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = [] :=
        List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hk)
      rw [hdrop, List.map_nil, rowListEval_nil, mul_zero, add_zero]
  | succ n ih =>
      have hk : k < row.size := by omega
      rw [MLE.accumBoundRowLoop]
      simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = row[k] :: row.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hk)]
        rfl
      rw [hdrop, List.map_cons, rowListEval_cons]
      rcases hrowk : row[k] with ⟨j, c⟩
      dsimp only
      have hdelta :
          (if (c == 1) = true then scale
           else if (c == -1) = true then -scale
           else scale * c) = scale * c := by
        by_cases hc1 : c = 1
        · simp [hc1]
        · have hc1f : (c == 1) = false := beq_false_of_ne hc1
          simp only [hc1f, Bool.false_eq_true, ↓reduceIte]
          by_cases hcm1 : c = -1
          · simp [hcm1]
          · have hcm1f : (c == -1) = false := beq_false_of_ne hcm1
            simp [hcm1f]
      rw [hdelta, ih (k + 1) _ (by simpa [Array.size_modify] using hsz) (by omega)]
      rw [innerProd_modify_left acc z hsz]
      ring

private theorem innerProd_buildBoundMatrixLoop (numAux nW : Nat)
    (matA matB matC : Array (Row F)) (eqRx : Array F) (rIn : F)
    (m i : Nat) (hm : m ≤ eqRx.size) (acc z : Array F) (hsz : acc.size = z.size) :
    MLE.innerProd
        (MLE.buildBoundMatrixLoop numAux nW matA matB matC eqRx rIn (rIn * rIn) (-(1 : F)) m i acc) z =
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
  | zero =>
      have hi : ¬ i < m := by omega
      rw [MLE.buildBoundMatrixLoop]
      simp [hi, Finset.Ico_eq_empty_of_le (Nat.le_of_not_lt hi)]
  | succ n ih =>
      have hi : i < m := by omega
      have hirx : i < eqRx.size := lt_of_lt_of_le hi hm
      rw [MLE.buildBoundMatrixLoop]
      simp only [hi, hirx, ↓reduceDIte]
      have hico : Finset.Ico i m = insert i (Finset.Ico (i + 1) m) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      simp only [hi, ↓reduceDIte]
      by_cases hrx0 : eqRx[i]'hirx = 0
      · simp only [hrx0, beq_self_eq_true, ↓reduceIte, zero_mul]
        rw [ih (i + 1) acc hsz (by omega)]
        simp
      · have hrxf : (eqRx[i]'hirx == 0) = false := beq_false_of_ne hrx0
        simp only [hrxf, Bool.false_eq_true, ↓reduceIte]
        set acc1 := if ha : i < matA.size then
            MLE.accumBoundRowLoop numAux nW matA[i] (eqRx[i]'hirx) (-1) 0 acc else acc
        have hsz1 : acc1.size = z.size := by
          dsimp [acc1]; split_ifs <;> simp [accumBoundRowLoop_size, hsz]
        have h1 : MLE.innerProd acc1 z = MLE.innerProd acc z +
            if ha : i < matA.size then (eqRx[i]'hirx) * spartanRowEval numAux nW matA[i] z else 0 := by
          dsimp [acc1]
          split_ifs with ha
          · rw [innerProd_accumBoundRowLoop _ _ _ _ _ _ _ hsz, List.drop_zero]; rfl
          · ring
        set acc2 := if (rIn == 0) = true then acc1 else
            if hb : i < matB.size then
              MLE.accumBoundRowLoop numAux nW matB[i] ((eqRx[i]'hirx) * rIn) (-1) 0 acc1 else acc1
        have hsz2 : acc2.size = z.size := by
          dsimp [acc2]; split_ifs <;> simp [accumBoundRowLoop_size, hsz1]
        have h2 : MLE.innerProd acc2 z = MLE.innerProd acc1 z +
            if hb : i < matB.size then ((eqRx[i]'hirx) * rIn) * spartanRowEval numAux nW matB[i] z else 0 := by
          dsimp [acc2]
          by_cases hr0 : rIn = 0
          · simp [hr0]
          · have hrf : (rIn == 0) = false := beq_false_of_ne hr0
            simp only [hrf, Bool.false_eq_true, ↓reduceIte]
            split_ifs with hb
            · rw [innerProd_accumBoundRowLoop _ _ _ _ _ _ _ hsz1, List.drop_zero]; rfl
            · ring
        set acc3 := if (rIn * rIn == 0) = true then acc2 else
            if hc : i < matC.size then
              MLE.accumBoundRowLoop numAux nW matC[i] ((eqRx[i]'hirx) * (rIn * rIn)) (-1) 0 acc2 else acc2
        have hsz3 : acc3.size = z.size := by
          dsimp [acc3]; split_ifs <;> simp [accumBoundRowLoop_size, hsz2]
        have h3 : MLE.innerProd acc3 z = MLE.innerProd acc2 z +
            if hc : i < matC.size then
              ((eqRx[i]'hirx) * (rIn * rIn)) * spartanRowEval numAux nW matC[i] z else 0 := by
          dsimp [acc3]
          by_cases hr20 : rIn * rIn = 0
          · simp [hr20]
          · have hr2f : (rIn * rIn == 0) = false := beq_false_of_ne hr20
            simp only [hr2f, Bool.false_eq_true, ↓reduceIte]
            split_ifs with hc
            · rw [innerProd_accumBoundRowLoop _ _ _ _ _ _ _ hsz2, List.drop_zero]; rfl
            · ring
        rw [ih (i + 1) acc3 hsz3 (by omega), h3, h2, h1]
        ring

/-- **Generic bound-matrix inner-product decomposition**: for ANY vector `z : Array F` of length
`2 * shape.paddedVarsHalf`, `MLE.innerProd (MLE.buildBoundMatrixRowComb shape eqRx rIn) z` decomposes
into the weighted sparse sums of `A`, `B`, `C` over `i < shape.numCons` whenever
`shape.isWellFormed = true` and `shape.numCons ≤ eqRx.size`. -/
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
  have hwf' := (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf
  rcases hwf' with ⟨_, _, _, _, hab, hac, _⟩
  have ha_sz : shape.r1cs.a.size = shape.numCons := rfl
  have hb_sz : shape.r1cs.b.size = shape.numCons := hab.symm.trans ha_sz
  have hc_sz : shape.r1cs.c.size = shape.numCons := hac.symm.trans ha_sz
  have hm_eq : min (max shape.r1cs.a.size (max shape.r1cs.b.size shape.r1cs.c.size)) eqRx.size =
      shape.numCons := by
    rw [ha_sz, hb_sz, hc_sz]
    simp [min_eq_left hcons]
  unfold MLE.buildBoundMatrixRowComb
  rw [innerProd_buildBoundMatrixLoop shape.numAux shape.paddedVarsHalf
    shape.r1cs.a shape.r1cs.b shape.r1cs.c eqRx rIn _ 0 (min_le_right _ _) _ z (by simp [hz])]
  rw [MLE.innerProd_replicate_zero_left, zero_add, Nat.Ico_zero_eq_range]
  set m := min (max shape.r1cs.a.size (max shape.r1cs.b.size shape.r1cs.c.size)) eqRx.size
  have hrew : ∀ k ∈ Finset.range m,
      (if hk : k < m then
        let rx := eqRx[k]'(lt_of_lt_of_le hk (min_le_right _ _))
        (if ha : k < shape.r1cs.a.size then rx * spartanRowEval shape.numAux shape.paddedVarsHalf shape.r1cs.a[k] z else 0) +
        (if hb : k < shape.r1cs.b.size then (rx * rIn) * spartanRowEval shape.numAux shape.paddedVarsHalf shape.r1cs.b[k] z else 0) +
        (if hc : k < shape.r1cs.c.size then (rx * (rIn * rIn)) * spartanRowEval shape.numAux shape.paddedVarsHalf shape.r1cs.c[k] z else 0)
      else 0) =
      (eqRx.getD k 0 * spartanRowEval shape.numAux shape.paddedVarsHalf (shape.r1cs.a.getD k #[]) z +
       rIn * (eqRx.getD k 0 * spartanRowEval shape.numAux shape.paddedVarsHalf (shape.r1cs.b.getD k #[]) z) +
       rIn ^ 2 * (eqRx.getD k 0 * spartanRowEval shape.numAux shape.paddedVarsHalf (shape.r1cs.c.getD k #[]) z)) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    have hm' : k < shape.numCons := hm_eq ▸ hk
    have ha : k < shape.r1cs.a.size := ha_sz ▸ hm'
    have hb : k < shape.r1cs.b.size := hb_sz ▸ hm'
    have hc : k < shape.r1cs.c.size := hc_sz ▸ hm'
    have hrx : k < eqRx.size := lt_of_lt_of_le hm' hcons
    simp only [hk, ha, hb, hc, ↓reduceDIte]
    rw [array_getD_lt eqRx 0 hrx, array_getD_lt shape.r1cs.a #[] ha,
      array_getD_lt shape.r1cs.b #[] hb, array_getD_lt shape.r1cs.c #[] hc]
    ring
  rw [Finset.sum_congr rfl hrew, hm_eq, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [← Finset.mul_sum]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [array_getD_lt eqRx 0 (lt_of_lt_of_le i.isLt hcons)]
    · congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [array_getD_lt eqRx 0 (lt_of_lt_of_le i.isLt hcons)]
  · congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [array_getD_lt eqRx 0 (lt_of_lt_of_le i.isLt hcons)]

/-- **Sparse-matrix / bound-matrix bridge against `EqPoly.evals r_y`** (Spartan inner sumcheck):
evaluating the MLE of `MLE.buildBoundMatrixRowComb shape (EqPoly.evals r_x) rIn` at `r_y` equals
`evA + rIn * evB + rIn ^ 2 * evC` where `(evA, evB, evC) = MLE.evalSparseABC shape r_x r_y`. -/
theorem MLE.eval_buildBoundMatrixRowComb (shape : R1CSShape F) (r_x r_y : Array F) (rIn : F)
    (hwf : shape.isWellFormed = true)
    (hrx : r_x.size = shape.numRoundsX) (hry : r_y.size = shape.numRoundsY) :
    let abc := MLE.evalSparseABC shape r_x r_y
    MLE.eval (MLE.buildBoundMatrixRowComb shape (EqPoly.evals r_x) rIn) r_y =
      abc.1 + rIn * abc.2.1 + rIn ^ 2 * abc.2.2 := by
  dsimp only
  have hwf' := (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf
  rcases hwf' with ⟨_, _, _, _, hab, hac, _⟩
  have ha_sz : shape.r1cs.a.size = shape.numCons := rfl
  have hb_sz : shape.r1cs.b.size = shape.numCons := hab.symm.trans ha_sz
  have hc_sz : shape.r1cs.c.size = shape.numCons := hac.symm.trans ha_sz
  have hcons : shape.numCons ≤ (EqPoly.evals r_x).size := by
    rw [EqPoly.evals_size, hrx]
    have hp := shape.paddedCons_eq_pow2
    omega
  have hz : (EqPoly.evals r_y).size = 2 * shape.paddedVarsHalf := by
    rw [EqPoly.evals_size, hry, shape.two_paddedVarsHalf_eq_pow2]
  have hbm_sz : (MLE.buildBoundMatrixRowComb shape (EqPoly.evals r_x) rIn).size ≤ 2 ^ r_y.size := by
    rw [MLE.buildBoundMatrixRowComb_size, hry, shape.two_paddedVarsHalf_eq_pow2]
  rw [MLE.eval_eq_dot_evals _ _ hbm_sz]
  rw [MLE.innerProd_buildBoundMatrixRowComb shape (EqPoly.evals r_x) rIn (EqPoly.evals r_y)
    hwf hcons hz]
  rw [MLE.evalSparseABC_eq]
  dsimp only
  rw [MLE.evalSparseMatrix_eq, MLE.evalSparseMatrix_eq, MLE.evalSparseMatrix_eq]
  have ha_min : min shape.r1cs.a.size (EqPoly.evals r_x).size = shape.numCons := by
    rw [ha_sz]; exact min_eq_left hcons
  have hb_min : min shape.r1cs.b.size (EqPoly.evals r_x).size = shape.numCons := by
    rw [hb_sz]; exact min_eq_left hcons
  have hc_min : min shape.r1cs.c.size (EqPoly.evals r_x).size = shape.numCons := by
    rw [hc_sz]; exact min_eq_left hcons
  congr 1
  · congr 1
    · rw [← fin_sum_cast ha_min.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_a : i.val < shape.r1cs.a.size := by rw [ha_sz]; exact i.isLt
      simp only [Fin.val_cast]
      rw [array_getD_lt shape.r1cs.a #[] hi_a]
    · congr 1
      rw [← fin_sum_cast hb_min.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_b : i.val < shape.r1cs.b.size := by rw [hb_sz]; exact i.isLt
      simp only [Fin.val_cast]
      rw [array_getD_lt shape.r1cs.b #[] hi_b]
  · congr 1
    rw [← fin_sum_cast hc_min.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi_c : i.val < shape.r1cs.c.size := by rw [hc_sz]; exact i.isLt
    simp only [Fin.val_cast]
    rw [array_getD_lt shape.r1cs.c #[] hi_c]

private theorem eval_mulVec_eq (shape : R1CSShape F) (M : Array (Row F)) (z r_x : Array F)
    (hm : M.size = shape.numCons) (hrx : r_x.size = shape.numRoundsX) :
    MLE.eval (R1CSShape.mulVec M z) r_x =
      ∑ i : Fin shape.numCons,
        (EqPoly.evals r_x)[i.val]'(by
          rw [EqPoly.evals_size, hrx]
          have hp := shape.paddedCons_eq_pow2
          omega) *
        (M.getD i.val #[]).eval z := by
  have hcons : shape.numCons ≤ (EqPoly.evals r_x).size := by
    rw [EqPoly.evals_size, hrx]
    have hp := shape.paddedCons_eq_pow2
    omega
  have hmv_sz : (R1CSShape.mulVec M z).size = shape.numCons := by
    rw [R1CSShape.mulVec_size, hm]
  rw [MLE.eval_eq_dot_evals _ _ (by
    rw [hmv_sz, hrx]
    have hp := shape.paddedCons_eq_pow2
    omega)]
  rw [MLE.innerProd_eq_sum_range]
  have hmin : min (R1CSShape.mulVec M z).size (EqPoly.evals r_x).size = shape.numCons := by
    rw [hmv_sz]; exact min_eq_left hcons
  rw [hmin, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiM : i.val < M.size := by rw [hm]; exact i.isLt
  have hiMV : i.val < (R1CSShape.mulVec M z).size := by rw [hmv_sz]; exact i.isLt
  have hiRx : i.val < (EqPoly.evals r_x).size := lt_of_lt_of_le i.isLt hcons
  rw [array_getD_lt _ 0 hiMV, array_getD_lt _ 0 hiRx, R1CSShape.mulVec_getElem M z hiMV,
    array_getD_lt M #[] hiM, mul_comm]

/-- **Main Spartan sparse-matrix sumcheck bridge**: for a well-formed `R1CSShape` with witness
`(W, u, X)` (`W.size = shape.numAux`, `X.size = shape.numPub`) and `r_x.size = shape.numRoundsX`,
the inner product of `buildBoundMatrixRowComb shape (EqPoly.evals r_x) rIn` with
`Z_pad = MLE.assembleSplitZ shape W u X` equals the `rIn`-weighted sum of the MLEs of
`A·z`, `B·z`, `C·z` at `r_x` (where `z = shape.assembleRelaxed W u X`). -/
theorem MLE.sparseMat_sum_eq (shape : R1CSShape F) (W : Array F) (u : F) (X r_x : Array F)
    (rIn : F) (hwf : shape.isWellFormed = true)
    (hW : W.size = shape.numAux) (hX : X.size = shape.numPub)
    (hrx : r_x.size = shape.numRoundsX) :
    let Z_pad := MLE.assembleSplitZ shape W u X
    let z := R1CSShape.assembleRelaxed W u X
    MLE.innerProd (MLE.buildBoundMatrixRowComb shape (EqPoly.evals r_x) rIn) Z_pad =
      MLE.eval (R1CSShape.mulVec shape.r1cs.a z) r_x +
      rIn * MLE.eval (R1CSShape.mulVec shape.r1cs.b z) r_x +
      rIn ^ 2 * MLE.eval (R1CSShape.mulVec shape.r1cs.c z) r_x := by
  dsimp only
  have hwf' := (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf
  rcases hwf' with ⟨_, _, _, _, hab, hac, hba, hbb, hbc⟩
  have ha_sz : shape.r1cs.a.size = shape.numCons := rfl
  have hb_sz : shape.r1cs.b.size = shape.numCons := hab.symm.trans ha_sz
  have hc_sz : shape.r1cs.c.size = shape.numCons := hac.symm.trans ha_sz
  have hcons : shape.numCons ≤ (EqPoly.evals r_x).size := by
    rw [EqPoly.evals_size, hrx]
    have hp := shape.paddedCons_eq_pow2
    omega
  have hZ_sz : (MLE.assembleSplitZ shape W u X).size = 2 * shape.paddedVarsHalf := by
    unfold MLE.assembleSplitZ
    simp only [Array.size_append, MLE.padPow2Zero_size, hW, hX, List.size_toArray,
      List.length_cons, List.length_nil, zero_add]
    have hp := shape.paddedVarsHalf_eq_pow2
    omega
  rw [MLE.innerProd_buildBoundMatrixRowComb shape (EqPoly.evals r_x) rIn _ hwf hcons hZ_sz]
  rw [eval_mulVec_eq shape shape.r1cs.a _ r_x ha_sz hrx,
    eval_mulVec_eq shape shape.r1cs.b _ r_x hb_sz hrx,
    eval_mulVec_eq shape shape.r1cs.c _ r_x hc_sz hrx]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hiA : i.val < shape.r1cs.a.size := by rw [ha_sz]; exact i.isLt
      rw [array_getD_lt shape.r1cs.a #[] hiA,
        spartanRowEval_assembleSplitZ shape _ W u X hW hX
          (hba _ (Array.mem_toList_iff.mpr (Array.getElem_mem _)))]
    · congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      have hiB : i.val < shape.r1cs.b.size := by rw [hb_sz]; exact i.isLt
      rw [array_getD_lt shape.r1cs.b #[] hiB,
        spartanRowEval_assembleSplitZ shape _ W u X hW hX
          (hbb _ (Array.mem_toList_iff.mpr (Array.getElem_mem _)))]
  · congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hiC : i.val < shape.r1cs.c.size := by rw [hc_sz]; exact i.isLt
    rw [array_getD_lt shape.r1cs.c #[] hiC,
      spartanRowEval_assembleSplitZ shape _ W u X hW hX
        (hbc _ (Array.mem_toList_iff.mpr (Array.getElem_mem _)))]

/-- **Spartan inner sumcheck target identity**: for `W.size ≤ shape.paddedVarsHalf`,
`1 + X.size ≤ shape.paddedVarsHalf`, `r_x.size = shape.numRoundsX`, and `r_y.size = shape.numRoundsY`,
the product `(evA + rIn * evB + rIn ^ 2 * evC) * evalZ` computed by `MLE.evalSparseABC`,
`MLE.eval W`, and `MLE.evalUX` equals
`MLE.eval (MLE.buildBoundMatrixRowComb shape (EqPoly.evals r_x) rIn) r_y * MLE.eval (MLE.assembleSplitZ shape W u X) r_y`. -/
theorem MLE.eval_sparseABC_mul_splitZ (shape : R1CSShape F) (W : Array F) (u : F)
    (X r_x r_y : Array F) (rIn : F)
    (hwf : shape.isWellFormed = true)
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
  rw [MLE.eval_buildBoundMatrixRowComb shape r_x r_y rIn hwf hrx hry]
  rw [MLE.eval_splitZ shape W u X r_y hW hUX hry]

/-- **Outer Spartan zero-sum identity**: for any satisfying relaxed R1CS witness `(W, E, u, X)`
and any `τ : Array F` of length `shape.numRoundsX`, every entry of the outer sumcheck summand
`EqPoly.evals τ * (Az * Bz - u * Cz - E)` is identically `0`, so the hypercube sum over
`Fin (2 ^ shape.numRoundsX)` equals `0`. -/
theorem MLE.satRelaxed_outerSum_eq_zero (shape : R1CSShape F) (W E : Array F) (u : F)
    (X τ : Array F)
    (hsat : shape.SatRelaxedConstraints W E u X) (htau : τ.size = shape.numRoundsX) :
    let z := R1CSShape.assembleRelaxed W u X
    let Az := R1CSShape.mulVec shape.r1cs.a z
    let Bz := R1CSShape.mulVec shape.r1cs.b z
    let Cz := R1CSShape.mulVec shape.r1cs.c z
    ∑ i : Fin (2 ^ shape.numRoundsX),
      (EqPoly.evals τ)[i.val]'(by rw [EqPoly.evals_size, htau]; exact i.isLt) *
        (Az.getD i.val 0 * Bz.getD i.val 0 - u * Cz.getD i.val 0 - E.getD i.val 0) = 0 := by
  dsimp only
  rcases hsat with ⟨hwf, _, hE, _, hrows⟩
  have hwf' := (R1CSShape.isWellFormed_eq_true_iff shape).mp hwf
  rcases hwf' with ⟨_, _, _, _, hab, hac, _⟩
  have ha_sz : shape.r1cs.a.size = shape.numCons := rfl
  have hb_sz : shape.r1cs.b.size = shape.numCons := hab.symm.trans ha_sz
  have hc_sz : shape.r1cs.c.size = shape.numCons := hac.symm.trans ha_sz
  have haz_sz : (R1CSShape.mulVec shape.r1cs.a (R1CSShape.assembleRelaxed W u X)).size = shape.numCons := by
    rw [R1CSShape.mulVec_size, ha_sz]
  have hbz_sz : (R1CSShape.mulVec shape.r1cs.b (R1CSShape.assembleRelaxed W u X)).size = shape.numCons := by
    rw [R1CSShape.mulVec_size, hb_sz]
  have hcz_sz : (R1CSShape.mulVec shape.r1cs.c (R1CSShape.assembleRelaxed W u X)).size = shape.numCons := by
    rw [R1CSShape.mulVec_size, hc_sz]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i.val < shape.numCons
  · have hrow := hrows i.val hi
    unfold R1CSShape.RowSatRelaxed at hrow
    have ha_get : (R1CSShape.mulVec shape.r1cs.a (R1CSShape.assembleRelaxed W u X)).getD i.val 0 =
        (shape.r1cs.a.getD i.val #[]).eval (R1CSShape.assembleRelaxed W u X) := by
      have hiA : i.val < shape.r1cs.a.size := by rw [ha_sz]; exact hi
      have hiMV : i.val < (R1CSShape.mulVec shape.r1cs.a (R1CSShape.assembleRelaxed W u X)).size := by
        rw [haz_sz]; exact hi
      rw [array_getD_lt _ 0 hiMV, R1CSShape.mulVec_getElem shape.r1cs.a _ hiMV,
        array_getD_lt shape.r1cs.a #[] hiA]
    have hb_get : (R1CSShape.mulVec shape.r1cs.b (R1CSShape.assembleRelaxed W u X)).getD i.val 0 =
        (shape.r1cs.b.getD i.val #[]).eval (R1CSShape.assembleRelaxed W u X) := by
      have hiB : i.val < shape.r1cs.b.size := by rw [hb_sz]; exact hi
      have hiMV : i.val < (R1CSShape.mulVec shape.r1cs.b (R1CSShape.assembleRelaxed W u X)).size := by
        rw [hbz_sz]; exact hi
      rw [array_getD_lt _ 0 hiMV, R1CSShape.mulVec_getElem shape.r1cs.b _ hiMV,
        array_getD_lt shape.r1cs.b #[] hiB]
    have hc_get : (R1CSShape.mulVec shape.r1cs.c (R1CSShape.assembleRelaxed W u X)).getD i.val 0 =
        (shape.r1cs.c.getD i.val #[]).eval (R1CSShape.assembleRelaxed W u X) := by
      have hiC : i.val < shape.r1cs.c.size := by rw [hc_sz]; exact hi
      have hiMV : i.val < (R1CSShape.mulVec shape.r1cs.c (R1CSShape.assembleRelaxed W u X)).size := by
        rw [hcz_sz]; exact hi
      rw [array_getD_lt _ 0 hiMV, R1CSShape.mulVec_getElem shape.r1cs.c _ hiMV,
        array_getD_lt shape.r1cs.c #[] hiC]
    rw [ha_get, hb_get, hc_get, hrow]
    ring
  · have ha0 : (R1CSShape.mulVec shape.r1cs.a (R1CSShape.assembleRelaxed W u X)).getD i.val 0 = 0 :=
      array_getD_ge _ 0 (by omega)
    have hb0 : (R1CSShape.mulVec shape.r1cs.b (R1CSShape.assembleRelaxed W u X)).getD i.val 0 = 0 :=
      array_getD_ge _ 0 (by omega)
    have hc0 : (R1CSShape.mulVec shape.r1cs.c (R1CSShape.assembleRelaxed W u X)).getD i.val 0 = 0 :=
      array_getD_ge _ 0 (by omega)
    have he0 : E.getD i.val 0 = 0 := array_getD_ge E 0 (by omega)
    rw [ha0, hb0, hc0, he0]
    ring

end SparseMatrixProofs

end Lurk.Nova

end
