module

public import Lurk.Nova.Sumcheck
public import LurkProofs.Nova.MLE
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Formal Verification of Compressed Univariate Sumcheck (`Lurk/Nova/Sumcheck.lean`)

Verifies the compressed degree-2 and degree-3 Sumcheck provers, verifiers, and univariate
round-polynomial interpolators (`UniPolyDeg2`, `UniPolyDeg3`) over any `[LawfulTranscriptField F]`,
with concrete instances for `VestaFp` and `PallasFp`:
1. `LawfulTranscriptField`, `UniPolyDeg2`/`UniPolyDeg3.fromEvals_spec` & `toPolynomial_fromEvals_eq`.
2. `MLE.eval_eqPoly_evals` (`MLE.eval (EqPoly.evals q) r = EqPoly.eval q r`).
3. Verifier trace characterizations `verifyDeg2_eq_ok_iff` / `verifyDeg3_eq_ok_iff`.
4. Prover completeness `proveProductDeg2_complete`, `proveBatchDeg2_complete`, `proveOuterDeg3_complete`.
5. Soundness round-disjuncts (`soundness_step_disjunct_{deg2,deg3}`, `soundness_step_disjunct`,
   `batchDeg2_soundness_step_disjunct`, `outerDeg3_soundness_step_disjunct`).
-/

@[expose] public section

namespace Lurk.Nova

open Polynomial

/-! ## Section 1: `LawfulTranscriptField` and Pasta Instances -/

section LawfulTF

/-- Bridges a runtime `[TranscriptField F]` instance with `[FieldModel F]`, certifying that
`inv2`, `inv6` are exact multiplicative inverses of `2` and `6` in `F`. -/
class LawfulTranscriptField (F : Type) [FieldModel F] [tf : TranscriptField F] : Prop where
  two_mul_inv2 : (2 : F) * tf.inv2 = 1
  six_mul_inv6 : (6 : F) * tf.inv6 = 1

namespace LawfulTranscriptField

theorem two_ne_zero {F : Type} [FieldModel F] [TranscriptField F] [h : LawfulTranscriptField F] : (2 : F) ≠ 0 := by
  intro hz; have h1 := h.two_mul_inv2; rw [hz, zero_mul] at h1; exact zero_ne_one h1

theorem three_ne_zero {F : Type} [FieldModel F] [TranscriptField F] [h : LawfulTranscriptField F] : (3 : F) ≠ 0 := by
  intro hz; have h1 := h.six_mul_inv6; rw [show (6 : F) = 3 * 2 by ring, hz, zero_mul, zero_mul] at h1; exact zero_ne_one h1

end LawfulTranscriptField

instance : LawfulTranscriptField VestaFp where
  two_mul_inv2 := by rw [show (2 : VestaFp) = ((2 : Nat) : VestaFp) by simp]; exact vesta_two_mul_inv2
  six_mul_inv6 := by rw [show (6 : VestaFp) = ((6 : Nat) : VestaFp) by simp]; exact vesta_six_mul_inv6

instance : LawfulTranscriptField PallasFp where
  two_mul_inv2 := by rw [show (2 : PallasFp) = ((2 : Nat) : PallasFp) by simp]; exact pallas_two_mul_inv2
  six_mul_inv6 := by rw [show (6 : PallasFp) = ((6 : Nat) : PallasFp) by simp]; exact pallas_six_mul_inv6

end LawfulTF

/-! ## Section 2: `UniPolyDeg2` & `UniPolyDeg3` Interpolation & Polynomial Bridges -/

section UniPolyProofs

variable {F : Type} [FieldModel F] [tf : TranscriptField F] [hLaw : LawfulTranscriptField F]

/-- `UniPolyDeg2.fromEvals y0 y1 y2` interpolates `(0 ↦ y0, 1 ↦ y1, 2 ↦ y2)` under claim `y0 + y1`. -/
theorem UniPolyDeg2.fromEvals_spec (y0 y1 y2 : F) :
    let p := UniPolyDeg2.fromEvals y0 y1 y2
    let claim := y0 + y1
    p.eval claim 0 = y0 ∧ p.eval claim 1 = y1 ∧ p.eval claim 2 = y2 := by
  dsimp only [UniPolyDeg2.fromEvals, UniPolyDeg2.eval, UniPolyDeg2.c1]
  have h2 := hLaw.two_mul_inv2
  exact ⟨by ring, by ring, by linear_combination (y2 - 2 * y1 + y0) * h2⟩

/-- `UniPolyDeg3.fromEvals y0 y1 y2 y3` interpolates `(0 ↦ y0, 1 ↦ y1, 2 ↦ y2, 3 ↦ y3)` under claim `y0 + y1`. -/
theorem UniPolyDeg3.fromEvals_spec (y0 y1 y2 y3 : F) :
    let p := UniPolyDeg3.fromEvals y0 y1 y2 y3
    let claim := y0 + y1
    p.eval claim 0 = y0 ∧ p.eval claim 1 = y1 ∧ p.eval claim 2 = y2 ∧ p.eval claim 3 = y3 := by
  dsimp only [UniPolyDeg3.fromEvals, UniPolyDeg3.eval, UniPolyDeg3.c1]
  have h2 := hLaw.two_mul_inv2; have h6 := hLaw.six_mul_inv6
  exact ⟨by ring, by ring, by linear_combination (y2 - 2 * y1 + y0) * h2,
    by linear_combination 3 * (y2 - 2 * y1 + y0) * h2 + (y3 - 3 * y2 + 3 * y1 - y0) * h6⟩

end UniPolyProofs

section PolynomialBridges

variable {F : Type} [FieldModel F]

noncomputable def UniPolyDeg2.toPolynomial (p : UniPolyDeg2 F) (claim : F) : Polynomial F :=
  C p.c0 + C (p.c1 claim) * X + C p.c2 * X ^ 2

noncomputable def UniPolyDeg3.toPolynomial (p : UniPolyDeg3 F) (claim : F) : Polynomial F :=
  C p.c0 + C (p.c1 claim) * X + C p.c2 * X ^ 2 + C p.c3 * X ^ 3

theorem UniPolyDeg2.toPolynomial_eval (p : UniPolyDeg2 F) (claim x : F) :
    (p.toPolynomial claim).eval x = p.eval claim x := by
  dsimp only [UniPolyDeg2.toPolynomial, UniPolyDeg2.eval, UniPolyDeg2.c1]; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring

theorem UniPolyDeg3.toPolynomial_eval (p : UniPolyDeg3 F) (claim x : F) :
    (p.toPolynomial claim).eval x = p.eval claim x := by
  dsimp only [UniPolyDeg3.toPolynomial, UniPolyDeg3.eval, UniPolyDeg3.c1]; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring

theorem UniPolyDeg2.toPolynomial_eval_zero_add_one (p : UniPolyDeg2 F) (claim : F) :
    (p.toPolynomial claim).eval 0 + (p.toPolynomial claim).eval 1 = claim := by
  rw [UniPolyDeg2.toPolynomial_eval, UniPolyDeg2.toPolynomial_eval]; dsimp only [UniPolyDeg2.eval, UniPolyDeg2.c1]; ring

theorem UniPolyDeg3.toPolynomial_eval_zero_add_one (p : UniPolyDeg3 F) (claim : F) :
    (p.toPolynomial claim).eval 0 + (p.toPolynomial claim).eval 1 = claim := by
  rw [UniPolyDeg3.toPolynomial_eval, UniPolyDeg3.toPolynomial_eval]; dsimp only [UniPolyDeg3.eval, UniPolyDeg3.c1]; ring

theorem UniPolyDeg2.toPolynomial_natDegree_le (p : UniPolyDeg2 F) (claim : F) :
    (p.toPolynomial claim).natDegree ≤ 2 := by
  unfold UniPolyDeg2.toPolynomial
  exact le_trans (natDegree_add_le _ _) (max_le
    (le_trans (natDegree_add_le _ _) (max_le (by simp) (le_trans (natDegree_C_mul_le _ _) (by simp))))
    (le_trans (natDegree_C_mul_le _ _) (by simp)))

theorem UniPolyDeg3.toPolynomial_natDegree_le (p : UniPolyDeg3 F) (claim : F) :
    (p.toPolynomial claim).natDegree ≤ 3 := by
  unfold UniPolyDeg3.toPolynomial
  exact le_trans (natDegree_add_le _ _) (max_le
    (le_trans (natDegree_add_le _ _) (max_le
      (le_trans (natDegree_add_le _ _) (max_le (by simp) (le_trans (natDegree_C_mul_le _ _) (by simp))))
      (le_trans (natDegree_C_mul_le _ _) (by simp))))
    (le_trans (natDegree_C_mul_le _ _) (by simp)))

private theorem poly_eq_of_eval_finset {p g : Polynomial F} {d : Nat} (S : Finset F)
    (hp : p.natDegree ≤ d) (hg : g.natDegree ≤ d) (hcard : d < S.card)
    (heq : ∀ z ∈ S, p.eval z = g.eval z) : p = g := by
  by_contra hne
  have hdiff : p - g ≠ 0 := sub_ne_zero.mpr hne
  have hsub : S ⊆ (p - g).roots.toFinset := fun z hz => by
    rw [Multiset.mem_toFinset, mem_roots hdiff, Polynomial.IsRoot, eval_sub, heq z hz, sub_self]
  have hle : S.card ≤ (p - g).natDegree := le_trans (Finset.card_le_card hsub) (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
  have hdeg : (p - g).natDegree ≤ d := le_trans (natDegree_sub_le p g) (max_le hp hg); omega

theorem UniPolyDeg2.toPolynomial_fromEvals_eq [tf : TranscriptField F] [hLaw : LawfulTranscriptField F]
    (g : Polynomial F) (hdeg : g.natDegree ≤ 2) :
    (UniPolyDeg2.fromEvals (g.eval 0) (g.eval 1) (g.eval 2)).toPolynomial (g.eval 0 + g.eval 1) = g := by
  obtain ⟨he0, he1, he2⟩ := UniPolyDeg2.fromEvals_spec (g.eval 0) (g.eval 1) (g.eval 2)
  have h2ne : (2 : F) ≠ 0 := LawfulTranscriptField.two_ne_zero
  have hcard : ({0, 1, 2} : Finset F).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [zero_ne_one, h2ne.symm]),
        Finset.card_insert_of_notMem (by simp; intro h; exact one_ne_zero (by linear_combination -h : (1 : F) = 0)),
        Finset.card_singleton]
  refine poly_eq_of_eval_finset ({0, 1, 2} : Finset F) (UniPolyDeg2.toPolynomial_natDegree_le _ _) hdeg (by omega) fun z hz => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> rw [UniPolyDeg2.toPolynomial_eval] <;> assumption

theorem UniPolyDeg3.toPolynomial_fromEvals_eq [tf : TranscriptField F] [hLaw : LawfulTranscriptField F]
    (g : Polynomial F) (hdeg : g.natDegree ≤ 3) :
    (UniPolyDeg3.fromEvals (g.eval 0) (g.eval 1) (g.eval 2) (g.eval 3)).toPolynomial (g.eval 0 + g.eval 1) = g := by
  obtain ⟨he0, he1, he2, he3⟩ := UniPolyDeg3.fromEvals_spec (g.eval 0) (g.eval 1) (g.eval 2) (g.eval 3)
  have h2ne : (2 : F) ≠ 0 := LawfulTranscriptField.two_ne_zero
  have h3ne : (3 : F) ≠ 0 := LawfulTranscriptField.three_ne_zero
  have hcard : ({0, 1, 2, 3} : Finset F).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [zero_ne_one, h2ne.symm, h3ne.symm]),
        Finset.card_insert_of_notMem (by simp; exact ⟨fun h => one_ne_zero (by linear_combination -h : (1 : F) = 0),
          fun h => h2ne (by linear_combination -h : (2 : F) = 0)⟩),
        Finset.card_insert_of_notMem (by simp; intro h; exact one_ne_zero (by linear_combination -h : (1 : F) = 0)),
        Finset.card_singleton]
  refine poly_eq_of_eval_finset ({0, 1, 2, 3} : Finset F) (UniPolyDeg3.toPolynomial_natDegree_le _ _) hdeg (by omega) fun z hz => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> rw [UniPolyDeg3.toPolynomial_eval] <;> assumption

/-- Any distinct polynomials `p ≠ q` agree on at most `max p.natDegree q.natDegree` challenges. -/
theorem Sumcheck.deg_le_root_mem {p q : Polynomial F} (hne : p ≠ q) {r : F} (hr : p.eval r = q.eval r) :
    r ∈ (p - q).roots ∧ (p - q).roots.card ≤ max p.natDegree q.natDegree :=
  ⟨by rw [mem_roots (sub_ne_zero.mpr hne), Polynomial.IsRoot, eval_sub, hr, sub_self],
   le_trans (Polynomial.card_roots' (p - q)) (natDegree_sub_le p q)⟩

end PolynomialBridges

/-! ## Section 3: Stage 3 & Array Helpers -/

section ArrayAndEqPolyHelpers

variable {F : Type} [FieldModel F]

private theorem array_getD_lt {α : Type} (a : Array α) {i : Nat} (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by simp [Array.getD, h]

private theorem array_extract_full {α : Type} (a : Array α) : a.extract 0 a.size = a := by
  apply Array.ext (by simp); intro i _ _; simp

private theorem array_extract_cons {α : Type} (a : Array α) {j : Nat} (hj : j < a.size) :
    a.extract j a.size = #[a[j]] ++ a.extract (j + 1) a.size := by
  apply Array.ext (by simp; omega); intro i _ _
  cases i with | zero => simp | succ k => rw [Array.getElem_append_right (by simp)]; simp [Array.getElem_extract]; congr 1; omega

private theorem ico_succ {i n : Nat} (h : i < n) : Finset.Ico i n = insert i (Finset.Ico (i + 1) n) := by
  ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega

private theorem mle_eval_of_size_one (v : Array F) (hv : v.size = 1) :
    MLE.eval v (#[] : Array F) = v[0]'(by omega) := by
  rw [MLE.eval_eq_dot_evals v #[] (by simp [hv]),
      show EqPoly.evals (#[] : Array F) = #[1] by rw [EqPoly.evals, EqPoly.evalsFrom]; simp,
      MLE.innerProd_eq_sum_of_size hv rfl]; simp

private theorem eqPoly_eval_eq_prod_getD (q r : Array F) (hsz : q.size = r.size) :
    EqPoly.eval q r = ∏ k ∈ Finset.range q.size, (q.getD k 0 * r.getD k 0 + (1 - q.getD k 0) * (1 - r.getD k 0)) := by
  rw [EqPoly.eval_eq_prod q r hsz, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun k _ => by rw [array_getD_lt q 0 k.isLt, array_getD_lt r 0 (hsz ▸ k.isLt)]

private theorem eqPoly_eval_cons (q0 r0 : F) (q r : Array F) (hsz : q.size = r.size) :
    EqPoly.eval (#[q0] ++ q) (#[r0] ++ r) = (q0 * r0 + (1 - q0) * (1 - r0)) * EqPoly.eval q r := by
  rw [eqPoly_eval_eq_prod_getD _ _ (by simp [hsz]), eqPoly_eval_eq_prod_getD q r hsz,
      show (#[q0] ++ q).size = q.size + 1 by simp; omega, Finset.prod_range_succ', mul_comm]
  have h0 : ∀ (x : F) (xs : Array F), (#[x] ++ xs).getD 0 0 = x := fun x xs => by
    rw [array_getD_lt _ 0 (by simp), Array.getElem_append_left (by simp)]; rfl
  rw [h0, h0]; congr 1
  refine Finset.prod_congr rfl fun k hk => ?_; rw [Finset.mem_range] at hk
  rw [array_getD_lt _ 0 (by simp; omega), array_getD_lt _ 0 (by simp; omega),
      array_getD_lt q 0 hk, array_getD_lt r 0 (hsz ▸ hk),
      Array.getElem_append_right (by simp), Array.getElem_append_right (by simp)]; simp

private theorem innerProd_eqPoly_evals (q r : Array F) (hsz : q.size = r.size) :
    MLE.innerProd (EqPoly.evals q) (EqPoly.evals r) = EqPoly.eval q r := by
  generalize hn : q.size = n
  induction n generalizing q r with
  | zero =>
    have hq : q = #[] := Array.eq_empty_of_size_eq_zero hn
    have hr : r = #[] := Array.eq_empty_of_size_eq_zero (hsz.symm.trans hn)
    subst hq; subst hr
    rw [show EqPoly.evals (#[] : Array F) = #[1] by rw [EqPoly.evals, EqPoly.evalsFrom]; simp,
        EqPoly.eval_eq_prod _ _ rfl, MLE.innerProd_eq_sum_of_size rfl rfl]; simp
  | succ m ih =>
    set q0 := q[0]'(by omega); set qRest := q.extract 1 q.size
    set r0 := r[0]'(by omega); set rRest := r.extract 1 r.size
    have hq_decomp : q = #[q0] ++ qRest := by simpa [array_extract_full] using array_extract_cons q (j := 0) (by omega)
    have hr_decomp : r = #[r0] ++ rRest := by simpa [array_extract_full] using array_extract_cons r (j := 0) (by omega)
    have hqr : qRest.size = rRest.size := by simp [qRest, rRest]; omega
    conv_lhs => rw [hq_decomp, hr_decomp, EqPoly.evals_cons, EqPoly.evals_cons]
    rw [MLE.innerProd_append (by simp [EqPoly.evals_size, hqr]), MLE.innerProd_map_left, MLE.innerProd_map_right,
        MLE.innerProd_map_left, MLE.innerProd_map_right, ih qRest rRest hqr (by simp [qRest]; omega)]
    conv_rhs => rw [hq_decomp, hr_decomp, eqPoly_eval_cons q0 r0 qRest rRest hqr]
    ring

/-- Evaluating the MLE of `EqPoly.evals q` at `r` (`q.size = r.size`) gives `EqPoly.eval q r`. -/
theorem MLE.eval_eqPoly_evals (q r : Array F) (hsz : q.size = r.size) :
    MLE.eval (EqPoly.evals q) r = EqPoly.eval q r := by
  rw [MLE.eval_eq_dot_evals _ _ (by rw [EqPoly.evals_size, hsz])]; exact innerProd_eqPoly_evals q r hsz

end ArrayAndEqPolyHelpers

/-! ## Section 4: Verifier Trace Specifications (`verifyDeg2_eq_ok_iff`, `verifyDeg3_eq_ok_iff`) -/

namespace Sumcheck

section VerifySpec

variable {F : Type} [PrimeField F] [tf : TranscriptField F]

def verifyStepAux {P : Type} (encodePoly : P → Array F) (evalPoly : P → F → F → F)
    (label : String) (j : Nat) (p : P) (claim : F) (tr : ByteTranscript) : F × F × ByteTranscript :=
  let rLabel := roundLabel label j
  let (rj, tr2) := TranscriptField.squeeze (TranscriptField.absorbArray tr rLabel (encodePoly p)) rLabel
  (rj, evalPoly p claim rj, tr2)

def verifyPrefixAux {P : Type} (encodePoly : P → Array F) (evalPoly : P → F → F → F)
    (tr : ByteTranscript) (label : String) (polys : Array P) (initialClaim : F) :
    Nat → Array F × F × ByteTranscript
  | 0 => (#[], initialClaim, tr)
  | j + 1 =>
    let (rs, c, curTr) := verifyPrefixAux encodePoly evalPoly tr label polys initialClaim j
    if h : j < polys.size then
      let (rj, c', tr') := verifyStepAux encodePoly evalPoly label j polys[j] c curTr
      (rs.push rj, c', tr')
    else (rs, c, curTr)

theorem verifyPrefixAux_size {P : Type} (encodePoly : P → Array F) (evalPoly : P → F → F → F)
    (tr : ByteTranscript) (label : String) (polys : Array P) (initialClaim : F)
    {j : Nat} (hj : j ≤ polys.size) :
    (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim j).1.size = j := by
  induction j with
  | zero => simp [verifyPrefixAux]
  | succ k ih => simp only [verifyPrefixAux, show k < polys.size by omega, ↓reduceDIte, Array.size_push, ih (by omega)]

theorem verifyPrefixAux_getElem {P : Type} (encodePoly : P → Array F) (evalPoly : P → F → F → F)
    (tr : ByteTranscript) (label : String) (polys : Array P) (initialClaim : F)
    {k j : Nat} (hkj : k < j) (hj : j ≤ polys.size) :
    (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim j).1[k]'(by
      rw [verifyPrefixAux_size encodePoly evalPoly tr label polys initialClaim hj]; exact hkj) =
      (verifyStepAux encodePoly evalPoly label k (polys[k]'(by omega))
        (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim k).2.1
        (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim k).2.2).1 := by
  induction j with
  | zero => omega
  | succ m ih =>
    have hm : m < polys.size := by omega
    have hsz := verifyPrefixAux_size encodePoly evalPoly tr label polys initialClaim (Nat.le_of_lt hm)
    simp only [verifyPrefixAux, hm, ↓reduceDIte]
    by_cases hkm : k = m
    · subst hkm
      rw [show ((verifyPrefixAux encodePoly evalPoly tr label polys initialClaim k).1.push _)[k]'(by simp [hsz]) =
          ((verifyPrefixAux encodePoly evalPoly tr label polys initialClaim k).1.push
            _)[(verifyPrefixAux encodePoly evalPoly tr label polys initialClaim k).1.size]'(by simp) from by congr 1; exact hsz.symm,
          Array.getElem_push_eq]
    · rw [Array.getElem_push_lt (by omega)]; exact ih (by omega) (Nat.le_of_lt hm)

private theorem verifyRoundsAux_eq_verifyPrefixAux {P : Type} (encodePoly : P → Array F) (evalPoly : P → F → F → F)
    (tr : ByteTranscript) (label : String) (polys : Array P) (initialClaim : F) (j : Nat) (hj : j ≤ polys.size) :
    let st := verifyPrefixAux encodePoly evalPoly tr label polys initialClaim j
    verifyRoundsAux encodePoly evalPoly label polys j st.2.1 st.1 st.2.2 =
      verifyPrefixAux encodePoly evalPoly tr label polys initialClaim polys.size := by
  generalize hn : polys.size - j = n
  induction n generalizing j with
  | zero =>
    have heq : j = polys.size := by omega
    subst heq; dsimp only; rw [verifyRoundsAux]; simp only [Nat.lt_irrefl, ↓reduceDIte]
  | succ m ih =>
    have hj_lt : j < polys.size := by omega
    dsimp only; rw [verifyRoundsAux]; simp only [hj_lt, ↓reduceDIte]
    simpa only [verifyPrefixAux, hj_lt, ↓reduceDIte, verifyStepAux] using ih (j + 1) (by omega) (by omega)

private theorem verifyAux_eq_ok_iff {P : Type} (encodePoly : P → Array F) (evalPoly : P → F → F → F)
    (errMsg : String) (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (polys : Array P) (rs : Array F) (finalEval : F) (tr' : ByteTranscript) :
    (if (polys.size != numRounds) = true then Except.error errMsg
     else pure (verifyRoundsAux encodePoly evalPoly label polys 0 initialClaim
       (Array.emptyWithCapacity numRounds) tr)) = .ok (rs, finalEval, tr') ↔
      polys.size = numRounds ∧
        (rs, finalEval, tr') = verifyPrefixAux encodePoly evalPoly tr label polys initialClaim numRounds := by
  by_cases hsz : polys.size = numRounds
  · rw [show (polys.size != numRounds) = false by simp [hsz]]
    simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, hsz, true_and]
    rw [Array.eq_empty_of_size_eq_zero (xs := Array.emptyWithCapacity (α := F) numRounds) (by simp)]
    have hrep := verifyRoundsAux_eq_verifyPrefixAux encodePoly evalPoly tr label polys initialClaim 0 (Nat.zero_le _)
    simp only [verifyPrefixAux, hsz] at hrep; rw [hrep]; exact eq_comm
  · rw [show (polys.size != numRounds) = true by simp [hsz]]
    simp only [↓reduceIte, hsz, false_and, iff_false]; intro h; cases h

abbrev verifyStepDeg2 (label : String) (j : Nat) (p : UniPolyDeg2 F) (claim : F) (tr : ByteTranscript) : F × F × ByteTranscript :=
  verifyStepAux (fun q => #[q.c0, q.c2]) UniPolyDeg2.eval label j p claim tr

abbrev verifyPrefixDeg2 (tr : ByteTranscript) (label : String) (polys : Array (UniPolyDeg2 F)) (initialClaim : F) (j : Nat) : Array F × F × ByteTranscript :=
  verifyPrefixAux (fun q => #[q.c0, q.c2]) UniPolyDeg2.eval tr label polys initialClaim j

abbrev verifyStepDeg3 (label : String) (j : Nat) (p : UniPolyDeg3 F) (claim : F) (tr : ByteTranscript) : F × F × ByteTranscript :=
  verifyStepAux (fun q => #[q.c0, q.c2, q.c3]) UniPolyDeg3.eval label j p claim tr

abbrev verifyPrefixDeg3 (tr : ByteTranscript) (label : String) (polys : Array (UniPolyDeg3 F)) (initialClaim : F) (j : Nat) : Array F × F × ByteTranscript :=
  verifyPrefixAux (fun q => #[q.c0, q.c2, q.c3]) UniPolyDeg3.eval tr label polys initialClaim j

theorem verifyDeg2_eq_ok_iff (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (proof : SumcheckProofDeg2 F) (rs : Array F) (finalEval : F) (tr' : ByteTranscript) :
    Sumcheck.verifyDeg2 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr') ↔
      proof.polys.size = numRounds ∧ (rs, finalEval, tr') = verifyPrefixDeg2 tr label proof.polys initialClaim numRounds := by
  unfold Sumcheck.verifyDeg2; exact verifyAux_eq_ok_iff ..

theorem verifyDeg3_eq_ok_iff (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (proof : SumcheckProofDeg3 F) (rs : Array F) (finalEval : F) (tr' : ByteTranscript) :
    Sumcheck.verifyDeg3 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr') ↔
      proof.polys.size = numRounds ∧ (rs, finalEval, tr') = verifyPrefixDeg3 tr label proof.polys initialClaim numRounds := by
  unfold Sumcheck.verifyDeg3; exact verifyAux_eq_ok_iff ..

theorem verifyDeg2_rs_size (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (proof : SumcheckProofDeg2 F) (rs : Array F) (finalEval : F) (tr' : ByteTranscript)
    (hok : Sumcheck.verifyDeg2 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr')) : rs.size = numRounds := by
  obtain ⟨hsz, heq⟩ := (verifyDeg2_eq_ok_iff ..).mp hok
  rw [show rs = (verifyPrefixDeg2 tr label proof.polys initialClaim numRounds).1 from congrArg Prod.fst heq]
  exact verifyPrefixAux_size _ _ _ _ _ _ (by omega)

theorem verifyDeg3_rs_size (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (proof : SumcheckProofDeg3 F) (rs : Array F) (finalEval : F) (tr' : ByteTranscript)
    (hok : Sumcheck.verifyDeg3 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr')) : rs.size = numRounds := by
  obtain ⟨hsz, heq⟩ := (verifyDeg3_eq_ok_iff ..).mp hok
  rw [show rs = (verifyPrefixDeg3 tr label proof.polys initialClaim numRounds).1 from congrArg Prod.fst heq]
  exact verifyPrefixAux_size _ _ _ _ _ _ (by omega)

end VerifySpec
end Sumcheck

/-! ## Section 5: Round Polynomials, Folding Invariants & Prover Completeness -/

section RoundPolynomials

variable {F : Type} [FieldModel F]

noncomputable def linearPoly (v0 v1 : F) : Polynomial F := C v0 + C (v1 - v0) * X

theorem linearPoly_natDegree_le (v0 v1 : F) : (linearPoly v0 v1).natDegree ≤ 1 :=
  le_trans (natDegree_add_le _ _) (max_le (by simp) (le_trans (natDegree_C_mul_le _ _) (by simp)))

@[simp] theorem linearPoly_eval (v0 v1 x : F) : (linearPoly v0 v1).eval x = (1 - x) * v0 + x * v1 := by
  dsimp only [linearPoly]; simp only [eval_add, eval_mul, eval_C, eval_X]; ring

noncomputable def productRoundPoly (a b : Array F) (half : Nat) : Polynomial F :=
  ∑ k ∈ Finset.range half, linearPoly (a.getD k 0) (a.getD (k + half) 0) * linearPoly (b.getD k 0) (b.getD (k + half) 0)

noncomputable def batchRoundPoly (w e bW bE : Array F) (beta : F) (half : Nat) : Polynomial F :=
  ∑ k ∈ Finset.range half,
    (linearPoly (w.getD k 0) (w.getD (k + half) 0) * linearPoly (bW.getD k 0) (bW.getD (k + half) 0) +
     C beta * (linearPoly (e.getD k 0) (e.getD (k + half) 0) * linearPoly (bE.getD k 0) (bE.getD (k + half) 0)))

noncomputable def outerRoundPoly (eqTau az bz cz e : Array F) (u : F) (half : Nat) : Polynomial F :=
  ∑ k ∈ Finset.range half,
    linearPoly (eqTau.getD k 0) (eqTau.getD (k + half) 0) *
      (linearPoly (az.getD k 0) (az.getD (k + half) 0) * linearPoly (bz.getD k 0) (bz.getD (k + half) 0) -
       C u * linearPoly (cz.getD k 0) (cz.getD (k + half) 0) - linearPoly (e.getD k 0) (e.getD (k + half) 0))

theorem productRoundPoly_natDegree_le (a b : Array F) (half : Nat) : (productRoundPoly a b half).natDegree ≤ 2 :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    le_trans natDegree_mul_le (Nat.add_le_add (linearPoly_natDegree_le ..) (linearPoly_natDegree_le ..))

theorem batchRoundPoly_natDegree_le (w e bW bE : Array F) (beta : F) (half : Nat) :
    (batchRoundPoly w e bW bE beta half).natDegree ≤ 2 :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    le_trans (natDegree_add_le _ _) (max_le
      (le_trans natDegree_mul_le (Nat.add_le_add (linearPoly_natDegree_le ..) (linearPoly_natDegree_le ..)))
      (le_trans (natDegree_C_mul_le _ _) (le_trans natDegree_mul_le (Nat.add_le_add (linearPoly_natDegree_le ..) (linearPoly_natDegree_le ..)))))

theorem outerRoundPoly_natDegree_le (eqTau az bz cz e : Array F) (u : F) (half : Nat) :
    (outerRoundPoly eqTau az bz cz e u half).natDegree ≤ 3 :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    le_trans natDegree_mul_le (Nat.add_le_add (linearPoly_natDegree_le ..)
      (le_trans (natDegree_sub_le _ _) (max_le
        (le_trans (natDegree_sub_le _ _) (max_le
          (le_trans natDegree_mul_le (Nat.add_le_add (linearPoly_natDegree_le ..) (linearPoly_natDegree_le ..)))
          (le_trans (natDegree_C_mul_le _ _) (le_trans (linearPoly_natDegree_le ..) (by omega)))))
        (le_trans (linearPoly_natDegree_le ..) (by omega)))))

def batchSumOf (w e bW bE : Array F) (beta : F) (n : Nat) : F :=
  ∑ k ∈ Finset.range n, (w.getD k 0 * bW.getD k 0 + beta * (e.getD k 0 * bE.getD k 0))

def outerSumOf (eqTau az bz cz e : Array F) (u : F) (n : Nat) : F :=
  ∑ k ∈ Finset.range n, eqTau.getD k 0 * (az.getD k 0 * bz.getD k 0 - u * cz.getD k 0 - e.getD k 0)

theorem batchSumOf_eq_innerProd (w e bW bE : Array F) (beta : F) (n : Nat)
    (hw : w.size = n) (he : e.size = n) (hbW : bW.size = n) (hbE : bE.size = n) :
    batchSumOf w e bW bE beta n = MLE.innerProd w bW + beta * MLE.innerProd e bE := by
  unfold batchSumOf
  rw [MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range, hw, hbW, he, hbE, min_self,
      Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem bindFirst_getD_eq {v : Array F} {half : Nat} (hv : v.size = 2 * half) (r : F) {k : Nat} (hk : k < half) :
    (MLE.bindFirst v r).getD k 0 = (1 - r) * v.getD k 0 + r * v.getD (k + half) 0 := by
  have hbf_sz : (MLE.bindFirst v r).size = half := by simp [hv]
  rw [array_getD_lt _ 0 (by omega), array_getD_lt v 0 (by omega), array_getD_lt v 0 (by omega)]
  simpa [show v.size / 2 = half by omega] using MLE.bindFirst_getElem v r (j := k) (by omega)

private theorem sum_range_double {f : Nat → F} (half : Nat) :
    (∑ k ∈ Finset.range half, f k) + (∑ k ∈ Finset.range half, f (k + half)) = ∑ k ∈ Finset.range (2 * half), f k := by
  rw [two_mul, Finset.sum_range_add]; exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm k half])

theorem productRoundPoly_eval_zero_add_one (a b : Array F) (half : Nat) (ha : a.size = 2 * half) (hb : b.size = 2 * half) :
    (productRoundPoly a b half).eval 0 + (productRoundPoly a b half).eval 1 = MLE.innerProd a b := by
  unfold productRoundPoly; rw [eval_finsetSum, eval_finsetSum]
  simp only [eval_mul, linearPoly_eval, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
  rw [sum_range_double, MLE.innerProd_eq_sum_range, ha, hb, min_self]

theorem productRoundPoly_eval (a b : Array F) (half : Nat) (ha : a.size = 2 * half) (hb : b.size = 2 * half) (r : F) :
    (productRoundPoly a b half).eval r = MLE.innerProd (MLE.bindFirst a r) (MLE.bindFirst b r) := by
  unfold productRoundPoly
  rw [eval_finsetSum, MLE.innerProd_eq_sum_range, show min (MLE.bindFirst a r).size (MLE.bindFirst b r).size = half by simp [ha, hb]]
  refine Finset.sum_congr rfl fun k hk => ?_; rw [Finset.mem_range] at hk
  simp only [eval_mul, linearPoly_eval, bindFirst_getD_eq ha r hk, bindFirst_getD_eq hb r hk]

theorem batchRoundPoly_eval_zero_add_one (w e bW bE : Array F) (beta : F) (half : Nat) :
    (batchRoundPoly w e bW bE beta half).eval 0 + (batchRoundPoly w e bW bE beta half).eval 1 =
      batchSumOf w e bW bE beta (2 * half) := by
  unfold batchRoundPoly batchSumOf; rw [eval_finsetSum, eval_finsetSum]
  simp only [eval_add, eval_mul, eval_C, linearPoly_eval, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
  exact sum_range_double half

theorem batchRoundPoly_eval (w e bW bE : Array F) (beta : F) (half : Nat)
    (hw : w.size = 2 * half) (he : e.size = 2 * half) (hbW : bW.size = 2 * half) (hbE : bE.size = 2 * half) (r : F) :
    (batchRoundPoly w e bW bE beta half).eval r =
      batchSumOf (MLE.bindFirst w r) (MLE.bindFirst e r) (MLE.bindFirst bW r) (MLE.bindFirst bE r) beta half := by
  unfold batchRoundPoly batchSumOf; rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk => ?_; rw [Finset.mem_range] at hk
  simp only [eval_add, eval_mul, eval_C, linearPoly_eval, bindFirst_getD_eq hw r hk,
    bindFirst_getD_eq hbW r hk, bindFirst_getD_eq he r hk, bindFirst_getD_eq hbE r hk]

theorem outerRoundPoly_eval_zero_add_one (eqTau az bz cz e : Array F) (u : F) (half : Nat) :
    (outerRoundPoly eqTau az bz cz e u half).eval 0 + (outerRoundPoly eqTau az bz cz e u half).eval 1 =
      outerSumOf eqTau az bz cz e u (2 * half) := by
  unfold outerRoundPoly outerSumOf; rw [eval_finsetSum, eval_finsetSum]
  simp only [eval_mul, eval_sub, eval_C, linearPoly_eval, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
  exact sum_range_double half

theorem outerRoundPoly_eval (eqTau az bz cz e : Array F) (u : F) (half : Nat)
    (hq : eqTau.size = 2 * half) (ha : az.size = 2 * half) (hb : bz.size = 2 * half)
    (hc : cz.size = 2 * half) (he : e.size = 2 * half) (r : F) :
    (outerRoundPoly eqTau az bz cz e u half).eval r =
      outerSumOf (MLE.bindFirst eqTau r) (MLE.bindFirst az r) (MLE.bindFirst bz r)
        (MLE.bindFirst cz r) (MLE.bindFirst e r) u half := by
  unfold outerRoundPoly outerSumOf; rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk => ?_; rw [Finset.mem_range] at hk
  simp only [eval_mul, eval_sub, eval_C, linearPoly_eval, bindFirst_getD_eq hq r hk,
    bindFirst_getD_eq ha r hk, bindFirst_getD_eq hb r hk, bindFirst_getD_eq hc r hk, bindFirst_getD_eq he r hk]

end RoundPolynomials

section RoundEvalsEquiv

variable {F : Type} [FieldModel F]

private theorem productRoundEvals_eq (a b : Array F) (half : Nat)
    (ha : 2 * half ≤ a.size) (hb : 2 * half ≤ b.size) (i : Nat) (y0 y1 y2 : F) :
    Sumcheck.productRoundEvals a b half i y0 y1 y2 =
      (y0 + ∑ k ∈ Finset.Ico i half, a.getD k 0 * b.getD k 0,
       y1 + ∑ k ∈ Finset.Ico i half, a.getD (k + half) 0 * b.getD (k + half) 0,
       y2 + ∑ k ∈ Finset.Ico i half, (2 * a.getD (k + half) 0 - a.getD k 0) * (2 * b.getD (k + half) 0 - b.getD k 0)) := by
  generalize hn : half - i = n
  induction n generalizing i y0 y1 y2 with
  | zero => rw [Sumcheck.productRoundEvals]; simp [show ¬ i < half by omega, Finset.Ico_eq_empty_of_le (show half ≤ i by omega)]
  | succ m ih =>
    have hi : i < half := by omega
    rw [Sumcheck.productRoundEvals]
    simp only [hi, show i + half < a.size by omega, show i + half < b.size by omega, ↓reduceDIte, and_self]
    rw [ih (i + 1) _ _ _ (by omega), ico_succ hi, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), array_getD_lt a 0 (by omega), array_getD_lt a 0 (by omega),
        array_getD_lt b 0 (by omega), array_getD_lt b 0 (by omega)]
    ext <;> dsimp only <;> ring

private theorem productRoundEvals_eq_poly (a b : Array F) (half : Nat) (ha : 2 * half ≤ a.size) (hb : 2 * half ≤ b.size) :
    let p := Sumcheck.productRoundEvals a b half 0 0 0 0; let g := productRoundPoly a b half
    p.1 = g.eval 0 ∧ p.2.1 = g.eval 1 ∧ p.2.2 = g.eval 2 := by
  rw [productRoundEvals_eq a b half ha hb 0 0 0 0]; dsimp only [productRoundPoly]
  rw [Nat.Ico_zero_eq_range, eval_finsetSum, eval_finsetSum, eval_finsetSum]; simp only [zero_add, eval_mul, linearPoly_eval]
  exact ⟨Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_congr rfl fun _ _ => by ring⟩

private theorem batchRoundEvals_eq (w e bW bE : Array F) (beta : F) (half : Nat)
    (hw : 2 * half ≤ w.size) (he : 2 * half ≤ e.size) (hbW : 2 * half ≤ bW.size) (hbE : 2 * half ≤ bE.size)
    (i : Nat) (y0 y1 y2 : F) :
    Sumcheck.batchRoundEvals w e bW bE beta half i y0 y1 y2 =
      (y0 + ∑ k ∈ Finset.Ico i half, (w.getD k 0 * bW.getD k 0 + beta * (e.getD k 0 * bE.getD k 0)),
       y1 + ∑ k ∈ Finset.Ico i half, (w.getD (k + half) 0 * bW.getD (k + half) 0 + beta * (e.getD (k + half) 0 * bE.getD (k + half) 0)),
       y2 + ∑ k ∈ Finset.Ico i half,
         ((2 * w.getD (k + half) 0 - w.getD k 0) * (2 * bW.getD (k + half) 0 - bW.getD k 0) +
          beta * ((2 * e.getD (k + half) 0 - e.getD k 0) * (2 * bE.getD (k + half) 0 - bE.getD k 0)))) := by
  generalize hn : half - i = n
  induction n generalizing i y0 y1 y2 with
  | zero => rw [Sumcheck.batchRoundEvals]; simp [show ¬ i < half by omega, Finset.Ico_eq_empty_of_le (show half ≤ i by omega)]
  | succ m ih =>
    have hi : i < half := by omega
    rw [Sumcheck.batchRoundEvals]
    simp only [hi, show i + half < w.size by omega, show i + half < e.size by omega,
      show i + half < bW.size by omega, show i + half < bE.size by omega, ↓reduceDIte, and_self]
    rw [ih (i + 1) _ _ _ (by omega), ico_succ hi, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), array_getD_lt w 0 (by omega), array_getD_lt w 0 (by omega),
        array_getD_lt e 0 (by omega), array_getD_lt e 0 (by omega), array_getD_lt bW 0 (by omega),
        array_getD_lt bW 0 (by omega), array_getD_lt bE 0 (by omega), array_getD_lt bE 0 (by omega)]
    ext <;> dsimp only <;> ring

private theorem batchRoundEvals_eq_poly (w e bW bE : Array F) (beta : F) (half : Nat)
    (hw : 2 * half ≤ w.size) (he : 2 * half ≤ e.size) (hbW : 2 * half ≤ bW.size) (hbE : 2 * half ≤ bE.size) :
    let p := Sumcheck.batchRoundEvals w e bW bE beta half 0 0 0 0; let g := batchRoundPoly w e bW bE beta half
    p.1 = g.eval 0 ∧ p.2.1 = g.eval 1 ∧ p.2.2 = g.eval 2 := by
  rw [batchRoundEvals_eq w e bW bE beta half hw he hbW hbE 0 0 0 0]; dsimp only [batchRoundPoly]
  rw [Nat.Ico_zero_eq_range, eval_finsetSum, eval_finsetSum, eval_finsetSum]; simp only [zero_add, eval_add, eval_mul, eval_C, linearPoly_eval]
  exact ⟨Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_congr rfl fun _ _ => by ring⟩

private theorem outerRoundEvals_eq (eqTau az bz cz e : Array F) (u : F) (half : Nat)
    (hq : 2 * half ≤ eqTau.size) (ha : 2 * half ≤ az.size) (hb : 2 * half ≤ bz.size)
    (hc : 2 * half ≤ cz.size) (he : 2 * half ≤ e.size) (i : Nat) (y0 y1 y2 y3 : F) :
    Sumcheck.outerRoundEvals eqTau az bz cz e u half i y0 y1 y2 y3 =
      (y0 + ∑ k ∈ Finset.Ico i half, eqTau.getD k 0 * (az.getD k 0 * bz.getD k 0 - u * cz.getD k 0 - e.getD k 0),
       y1 + ∑ k ∈ Finset.Ico i half, eqTau.getD (k + half) 0 * (az.getD (k + half) 0 * bz.getD (k + half) 0 - u * cz.getD (k + half) 0 - e.getD (k + half) 0),
       y2 + ∑ k ∈ Finset.Ico i half, (2 * eqTau.getD (k + half) 0 - eqTau.getD k 0) *
         ((2 * az.getD (k + half) 0 - az.getD k 0) * (2 * bz.getD (k + half) 0 - bz.getD k 0) -
          u * (2 * cz.getD (k + half) 0 - cz.getD k 0) - (2 * e.getD (k + half) 0 - e.getD k 0)),
       y3 + ∑ k ∈ Finset.Ico i half, (3 * eqTau.getD (k + half) 0 - 2 * eqTau.getD k 0) *
         ((3 * az.getD (k + half) 0 - 2 * az.getD k 0) * (3 * bz.getD (k + half) 0 - 2 * bz.getD k 0) -
          u * (3 * cz.getD (k + half) 0 - 2 * cz.getD k 0) - (3 * e.getD (k + half) 0 - 2 * e.getD k 0))) := by
  generalize hn : half - i = n
  induction n generalizing i y0 y1 y2 y3 with
  | zero => rw [Sumcheck.outerRoundEvals]; simp [show ¬ i < half by omega, Finset.Ico_eq_empty_of_le (show half ≤ i by omega)]
  | succ m ih =>
    have hi : i < half := by omega
    rw [Sumcheck.outerRoundEvals]
    simp only [hi, show i + half < eqTau.size by omega, show i + half < az.size by omega,
      show i + half < bz.size by omega, show i + half < cz.size by omega, show i + half < e.size by omega, ↓reduceDIte, and_self]
    rw [ih (i + 1) _ _ _ _ (by omega), ico_succ hi, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        array_getD_lt eqTau 0 (by omega), array_getD_lt eqTau 0 (by omega), array_getD_lt az 0 (by omega),
        array_getD_lt az 0 (by omega), array_getD_lt bz 0 (by omega), array_getD_lt bz 0 (by omega),
        array_getD_lt cz 0 (by omega), array_getD_lt cz 0 (by omega), array_getD_lt e 0 (by omega), array_getD_lt e 0 (by omega)]
    ext <;> dsimp only <;> ring

private theorem outerRoundEvals_eq_poly (eqTau az bz cz e : Array F) (u : F) (half : Nat)
    (hq : 2 * half ≤ eqTau.size) (ha : 2 * half ≤ az.size) (hb : 2 * half ≤ bz.size)
    (hc : 2 * half ≤ cz.size) (he : 2 * half ≤ e.size) :
    let p := Sumcheck.outerRoundEvals eqTau az bz cz e u half 0 0 0 0 0; let g := outerRoundPoly eqTau az bz cz e u half
    p.1 = g.eval 0 ∧ p.2.1 = g.eval 1 ∧ p.2.2.1 = g.eval 2 ∧ p.2.2.2 = g.eval 3 := by
  rw [outerRoundEvals_eq eqTau az bz cz e u half hq ha hb hc he 0 0 0 0 0]; dsimp only [outerRoundPoly]
  rw [Nat.Ico_zero_eq_range, eval_finsetSum, eval_finsetSum, eval_finsetSum, eval_finsetSum]
  simp only [zero_add, eval_mul, eval_sub, eval_C, linearPoly_eval]
  exact ⟨Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_congr rfl fun _ _ => by ring,
         Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_congr rfl fun _ _ => by ring⟩

end RoundEvalsEquiv

namespace Sumcheck

section GenericProveVerify

variable {F : Type} [FieldModel F] [tf : TranscriptField F]

/-- Shared completeness and verifier-replay invariant for `Sumcheck.proveRoundsAux`. -/
private theorem proveRoundsAux_complete_aux {P S : Type}
    (fnName : String) (checkSize : S → Nat → Bool) (roundPoly : S → Nat → P)
    (encodePoly : P → Array F) (evalPoly : P → F → F → F) (bindState : S → F → S)
    (validState : S → Nat → Prop) (stateClaim : S → F) (stateEvalAt : S → Array F → F)
    (invPred : S → S → Array F → Prop)
    (hCheck : ∀ st k, validState st (k + 1) → checkSize st (2 * 2 ^ k) = true)
    (hBind : ∀ st k rj, validState st (k + 1) → validState (bindState st rj) k)
    (hStep : ∀ st k rj, validState st (k + 1) → evalPoly (roundPoly st (2 ^ k)) (stateClaim st) rj = stateClaim (bindState st rj))
    (hEvalBase : ∀ st, validState st 0 → stateEvalAt st #[] = stateClaim st)
    (hEvalStep : ∀ st k rj rTail, validState st (k + 1) → rTail.size = k → stateEvalAt (bindState st rj) rTail = stateEvalAt st (#[rj] ++ rTail))
    (hInvBase : ∀ st, validState st 0 → invPred st st #[])
    (hInvStep : ∀ st stEnd k rj rTail, validState st (k + 1) → rTail.size = k → invPred (bindState st rj) stEnd rTail → invPred st stEnd (#[rj] ++ rTail))
    (label : String) (numRounds j : Nat) (hj : j ≤ numRounds)
    (tr : ByteTranscript) (state : S) (polysAcc : Array P) (rsAcc : Array F)
    (hValid : validState state (numRounds - j)) (hpSz : polysAcc.size = j) (hrSz : rsAcc.size = j) :
    ∃ polysOut rsOut stateFinal trOut,
      proveRoundsAux fnName checkSize roundPoly encodePoly bindState label numRounds j tr state polysAcc rsAcc =
        .ok (polysOut, rsOut, stateFinal, trOut) ∧
      polysOut.size = numRounds ∧ rsOut.size = numRounds ∧ validState stateFinal 0 ∧
      invPred state stateFinal (rsOut.extract j rsOut.size) ∧
      (∀ k, (hk : k < j) → ∀ (h1 : k < polysOut.size) (h2 : k < rsOut.size),
        polysOut[k]'h1 = polysAcc[k]'(by rw [hpSz]; exact hk) ∧ rsOut[k]'h2 = rsAcc[k]'(by rw [hrSz]; exact hk)) ∧
      verifyRoundsAux encodePoly evalPoly label polysOut j (stateClaim state) rsAcc tr =
        (rsOut, stateEvalAt state (rsOut.extract j rsOut.size), trOut) := by
  generalize hn : numRounds - j = n
  induction n generalizing j tr state polysAcc rsAcc with
  | zero =>
    have heq : j = numRounds := by omega
    subst heq; rw [proveRoundsAux]; simp only [Nat.lt_irrefl, ↓reduceDIte, pure, Except.pure]
    have hext : rsAcc.extract j rsAcc.size = #[] := Array.eq_empty_of_size_eq_zero (by simp [hrSz])
    have hv0 : validState state 0 := by simpa using hValid
    refine ⟨polysAcc, rsAcc, state, tr, rfl, hpSz, hrSz, hv0, hext ▸ hInvBase state hv0, fun _ _ _ _ => ⟨rfl, rfl⟩, ?_⟩
    rw [verifyRoundsAux]; simp only [hpSz, Nat.lt_irrefl, ↓reduceDIte]; rw [hext, hEvalBase state hv0]
  | succ m ih =>
    have hj_lt : j < numRounds := by omega
    have hkm : numRounds - 1 - j = m := by omega
    have hvalid_succ : validState state (m + 1) := by rwa [← hn]
    rw [proveRoundsAux]
    simp only [hj_lt, ↓reduceDIte, show (!(checkSize state (2 * 2 ^ (numRounds - 1 - j)))) = false by
      rw [hkm, hCheck state m hvalid_succ]; rfl, Bool.false_eq_true, ↓reduceIte]
    set poly := roundPoly state (2 ^ (numRounds - 1 - j))
    set sq := TranscriptField.squeeze (F := F) (TranscriptField.absorbArray tr (roundLabel label j) (encodePoly poly)) (roundLabel label j)
    set rj := sq.1; set tr2 := sq.2; set state' := bindState state rj
    obtain ⟨polysOut, rsOut, stateFinal, trOut, hok, hpOut, hrOut, hvf, hinv', hpref, hver⟩ :=
      ih (j + 1) (by omega) tr2 state' (polysAcc.push poly) (rsAcc.push rj)
        (by rw [show numRounds - (j + 1) = m by omega]; exact hBind state m rj hvalid_succ)
        (by simp [hpSz]) (by simp [hrSz]) (by omega)
    have hpj : polysOut[j]'(by omega) = poly := by rw [(hpref j (by omega) (by omega) (by omega)).1]; simp only [hpSz.symm, Array.getElem_push_eq]
    have hrj : rsOut[j]'(by omega) = rj := by rw [(hpref j (by omega) (by omega) (by omega)).2]; simp only [hrSz.symm, Array.getElem_push_eq]
    have hext_eq : rsOut.extract j rsOut.size = #[rj] ++ rsOut.extract (j + 1) rsOut.size := by simpa [hrj] using array_extract_cons rsOut (j := j) (by omega)
    have htail_sz : (rsOut.extract (j + 1) rsOut.size).size = m := by simp [hrOut]; omega
    refine ⟨polysOut, rsOut, stateFinal, trOut, hok, hpOut, hrOut, hvf,
      hext_eq ▸ hInvStep state stateFinal m rj _ hvalid_succ htail_sz hinv',
      fun k hk h1 h2 => by
        have hpk := hpref k (by omega) h1 h2
        rwa [Array.getElem_push_lt (by rw [hpSz]; exact hk), Array.getElem_push_lt (by rw [hrSz]; exact hk)] at hpk, ?_⟩
    rw [verifyRoundsAux]; simp only [show j < polysOut.size by omega, ↓reduceDIte, hpj]
    change verifyRoundsAux encodePoly evalPoly label polysOut (j + 1) (evalPoly poly (stateClaim state) rj) (rsAcc.push rj) tr2 = _
    rw [show evalPoly poly (stateClaim state) rj = stateClaim state' by dsimp only [poly, state']; rw [hkm]; exact hStep state m rj hvalid_succ,
        hver, hext_eq, ← hEvalStep state m rj _ hvalid_succ htail_sz]

end GenericProveVerify

section ProverCompleteness

variable {F : Type} [FieldModel F] [tf : TranscriptField F] [hLaw : LawfulTranscriptField F]

omit [FieldModel F] tf hLaw in
private theorem checkArrayLen_ok (fn name : String) (a : Array F) (n : Nat) (h : a.size = n) :
    Sumcheck.checkArrayLen fn name a n = .ok () := by unfold Sumcheck.checkArrayLen; simp [h, pure, Except.pure]

omit tf hLaw in
private theorem eval_bindFirst_pow2 {v rTail : Array F} {k : Nat} (hv : v.size = 2 ^ (k + 1)) (r : F) (ht : rTail.size = k) :
    MLE.eval (MLE.bindFirst v r) rTail = MLE.eval v (#[r] ++ rTail) :=
  MLE.eval_bindFirst v r rTail (by rw [hv, ht, Nat.add_comm 1 k])

private theorem deg2_fromEvals_step {y0 y1 y2 claim rj : F} {g : Polynomial F}
    (hdeg : g.natDegree ≤ 2) (hsum : g.eval 0 + g.eval 1 = claim) (hev : y0 = g.eval 0 ∧ y1 = g.eval 1 ∧ y2 = g.eval 2) :
    (UniPolyDeg2.fromEvals y0 y1 y2).eval claim rj = g.eval rj := by
  have hfrom := UniPolyDeg2.toPolynomial_fromEvals_eq g hdeg
  rw [hsum, ← hev.1, ← hev.2.1, ← hev.2.2] at hfrom; rw [← UniPolyDeg2.toPolynomial_eval, hfrom]

private theorem deg3_fromEvals_step {y0 y1 y2 y3 claim rj : F} {g : Polynomial F}
    (hdeg : g.natDegree ≤ 3) (hsum : g.eval 0 + g.eval 1 = claim)
    (hev : y0 = g.eval 0 ∧ y1 = g.eval 1 ∧ y2 = g.eval 2 ∧ y3 = g.eval 3) :
    (UniPolyDeg3.fromEvals y0 y1 y2 y3).eval claim rj = g.eval rj := by
  have hfrom := UniPolyDeg3.toPolynomial_fromEvals_eq g hdeg
  rw [hsum, ← hev.1, ← hev.2.1, ← hev.2.2.1, ← hev.2.2.2] at hfrom; rw [← UniPolyDeg3.toPolynomial_eval, hfrom]

omit hLaw in
private theorem verifyDeg2_of_rounds {tr tr' : ByteTranscript} {label : String} {numRounds : Nat}
    {claim evalOut : F} {polys : Array (UniPolyDeg2 F)} {rs : Array F} (hp : polys.size = numRounds)
    (hver : verifyRoundsAux (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval label polys 0 claim (Array.emptyWithCapacity numRounds) tr = (rs, evalOut, tr')) :
    Sumcheck.verifyDeg2 tr label numRounds claim { polys } = .ok (rs, evalOut, tr') := by
  unfold Sumcheck.verifyDeg2; simp only [show (polys.size != numRounds) = false by simp [hp], Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq]; exact hver

omit hLaw in
private theorem verifyDeg3_of_rounds {tr tr' : ByteTranscript} {label : String} {numRounds : Nat}
    {claim evalOut : F} {polys : Array (UniPolyDeg3 F)} {rs : Array F} (hp : polys.size = numRounds)
    (hver : verifyRoundsAux (fun p => #[p.c0, p.c2, p.c3]) UniPolyDeg3.eval label polys 0 claim (Array.emptyWithCapacity numRounds) tr = (rs, evalOut, tr')) :
    Sumcheck.verifyDeg3 tr label numRounds claim { polys } = .ok (rs, evalOut, tr') := by
  unfold Sumcheck.verifyDeg3; simp only [show (polys.size != numRounds) = false by simp [hp], Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq]; exact hver

/-- **Completeness of `Sumcheck.proveProductDeg2`**. -/
theorem proveProductDeg2_complete (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (a b : Array F) (ha : a.size = 2 ^ numRounds) (hb : b.size = 2 ^ numRounds) :
    ∃ proof r aFinal bFinal tr',
      Sumcheck.proveProductDeg2 tr label numRounds a b = .ok (proof, r, aFinal, bFinal, tr') ∧
      proof.polys.size = numRounds ∧ r.size = numRounds ∧ aFinal = MLE.eval a r ∧ bFinal = MLE.eval b r ∧
      Sumcheck.verifyDeg2 tr label numRounds (MLE.innerProd a b) proof = .ok (r, aFinal * bFinal, tr') := by
  obtain ⟨polysOut, rsOut, ⟨aFinal, bFinal⟩, trOut, hok, hpOut, hrOut, _, hinv, _, hver⟩ :=
    proveRoundsAux_complete_aux (F := F) (fnName := "Sumcheck.proveProductDeg2")
      (checkSize := fun (ca, cb) exp => ca.size == exp && cb.size == exp)
      (roundPoly := fun (ca, cb) half => let (y0, y1, y2) := Sumcheck.productRoundEvals ca cb half 0 0 0 0; UniPolyDeg2.fromEvals y0 y1 y2)
      (encodePoly := fun p => #[p.c0, p.c2]) (evalPoly := UniPolyDeg2.eval)
      (bindState := fun (ca, cb) rj => (MLE.bindFirst ca rj, MLE.bindFirst cb rj))
      (fun (ca, cb) k => ca.size = 2 ^ k ∧ cb.size = 2 ^ k)
      (fun (ca, cb) => MLE.innerProd ca cb) (fun (ca, cb) rs => MLE.eval ca rs * MLE.eval cb rs)
      (fun (ca, cb) (ea, eb) rTail => ∃ h1 : 0 < ea.size, ∃ h2 : 0 < eb.size, ea[0]'h1 = MLE.eval ca rTail ∧ eb[0]'h2 = MLE.eval cb rTail)
      (fun (_, _) _ ⟨hca, hcb⟩ => by simp [hca, hcb, Nat.pow_succ'])
      (fun (_, _) _ _ ⟨hca, hcb⟩ => by simp [hca, hcb, Nat.pow_succ'])
      (fun (ca, cb) k rj ⟨hca, hcb⟩ => by
        have h2a : ca.size = 2 * 2 ^ k := by rw [hca, Nat.pow_succ']
        have h2b : cb.size = 2 * 2 ^ k := by rw [hcb, Nat.pow_succ']
        rw [deg2_fromEvals_step (productRoundPoly_natDegree_le ca cb (2 ^ k)) (productRoundPoly_eval_zero_add_one ca cb (2 ^ k) h2a h2b)
              (productRoundEvals_eq_poly ca cb (2 ^ k) (by omega) (by omega)), productRoundPoly_eval ca cb (2 ^ k) h2a h2b rj])
      (fun (ca, cb) ⟨hca, hcb⟩ => by dsimp only; rw [mle_eval_of_size_one ca hca, mle_eval_of_size_one cb hcb, MLE.innerProd_eq_sum_of_size hca hcb]; simp)
      (fun (_, _) _ rj _ ⟨hca, hcb⟩ ht => by dsimp only; rw [eval_bindFirst_pow2 hca rj ht, eval_bindFirst_pow2 hcb rj ht])
      (fun (ca, cb) ⟨hca, hcb⟩ => ⟨by omega, by omega, (mle_eval_of_size_one ca hca).symm, (mle_eval_of_size_one cb hcb).symm⟩)
      (fun (_, _) (_, _) _ rj _ ⟨hca, hcb⟩ ht ⟨h1, h2, hfa, hfb⟩ =>
        ⟨h1, h2, hfa.trans (eval_bindFirst_pow2 hca rj ht), hfb.trans (eval_bindFirst_pow2 hcb rj ht)⟩)
      label numRounds 0 (Nat.zero_le _) tr (a, b) (Array.emptyWithCapacity numRounds) (Array.emptyWithCapacity numRounds) ⟨ha, hb⟩ (by simp) (by simp)
  rw [array_extract_full] at hinv hver; obtain ⟨haf_pos, hbf_pos, ha_eq, hb_eq⟩ := hinv
  refine ⟨{ polys := polysOut }, rsOut, aFinal[0]'haf_pos, bFinal[0]'hbf_pos, trOut, ?_, hpOut, hrOut, ha_eq, hb_eq,
    verifyDeg2_of_rounds hpOut (by simpa [ha_eq, hb_eq] using hver)⟩
  unfold Sumcheck.proveProductDeg2
  simp only [checkArrayLen_ok _ _ a _ ha, checkArrayLen_ok _ _ b _ hb, bind, Except.bind, pure, Except.pure]
  change Except.bind (proveRoundsAux "Sumcheck.proveProductDeg2" _ _ _ _ label numRounds 0 tr (a, b) _ _) _ = _
  rw [hok]; simp only [Except.bind, haf_pos, hbf_pos, ↓reduceDIte]

/-- **Completeness of `Sumcheck.proveBatchDeg2`**. -/
theorem proveBatchDeg2_complete (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (w e bW bE : Array F) (beta : F) (hw : w.size = 2 ^ numRounds) (he : e.size = 2 ^ numRounds)
    (hbW : bW.size = 2 ^ numRounds) (hbE : bE.size = 2 ^ numRounds) :
    ∃ proof r wFinal eFinal tr',
      Sumcheck.proveBatchDeg2 tr label numRounds w e bW bE beta = .ok (proof, r, wFinal, eFinal, tr') ∧
      proof.polys.size = numRounds ∧ r.size = numRounds ∧ wFinal = MLE.eval w r ∧ eFinal = MLE.eval e r ∧
      Sumcheck.verifyDeg2 tr label numRounds (MLE.innerProd w bW + beta * MLE.innerProd e bE) proof =
        .ok (r, wFinal * MLE.eval bW r + beta * eFinal * MLE.eval bE r, tr') := by
  obtain ⟨polysOut, rsOut, ⟨wFinal, eFinal, bWFinal, bEFinal⟩, trOut, hok, hpOut, hrOut, _, hinv, _, hver⟩ :=
    proveRoundsAux_complete_aux (F := F) (fnName := "Sumcheck.proveBatchDeg2")
      (checkSize := fun (cw, ce, cbW, cbE) exp => cw.size == exp && ce.size == exp && cbW.size == exp && cbE.size == exp)
      (roundPoly := fun (cw, ce, cbW, cbE) half =>
        let (y0, y1, y2) := Sumcheck.batchRoundEvals cw ce cbW cbE beta half 0 0 0 0; UniPolyDeg2.fromEvals y0 y1 y2)
      (encodePoly := fun p => #[p.c0, p.c2]) (evalPoly := UniPolyDeg2.eval)
      (bindState := fun (cw, ce, cbW, cbE) rj => (MLE.bindFirst cw rj, MLE.bindFirst ce rj, MLE.bindFirst cbW rj, MLE.bindFirst cbE rj))
      (fun (cw, ce, cbW, cbE) k => cw.size = 2 ^ k ∧ ce.size = 2 ^ k ∧ cbW.size = 2 ^ k ∧ cbE.size = 2 ^ k)
      (fun (cw, ce, cbW, cbE) => batchSumOf cw ce cbW cbE beta cw.size)
      (fun (cw, ce, cbW, cbE) rs => MLE.eval cw rs * MLE.eval cbW rs + beta * MLE.eval ce rs * MLE.eval cbE rs)
      (fun (cw, ce, _, _) (ew, ee, _, _) rTail => ∃ h1 : 0 < ew.size, ∃ h2 : 0 < ee.size, ew[0]'h1 = MLE.eval cw rTail ∧ ee[0]'h2 = MLE.eval ce rTail)
      (fun (_, _, _, _) _ ⟨hcw, hce, hcbW, hcbE⟩ => by simp [hcw, hce, hcbW, hcbE, Nat.pow_succ'])
      (fun (_, _, _, _) _ _ ⟨hcw, hce, hcbW, hcbE⟩ => by simp [hcw, hce, hcbW, hcbE, Nat.pow_succ'])
      (fun (cw, ce, cbW, cbE) k rj ⟨hcw, hce, hcbW, hcbE⟩ => by
        dsimp only
        have h2w : cw.size = 2 * 2 ^ k := by rw [hcw, Nat.pow_succ']
        have h2e : ce.size = 2 * 2 ^ k := by rw [hce, Nat.pow_succ']
        have h2bW : cbW.size = 2 * 2 ^ k := by rw [hcbW, Nat.pow_succ']
        have h2bE : cbE.size = 2 * 2 ^ k := by rw [hcbE, Nat.pow_succ']
        rw [deg2_fromEvals_step (batchRoundPoly_natDegree_le cw ce cbW cbE beta (2 ^ k)) (by rw [batchRoundPoly_eval_zero_add_one, h2w])
              (batchRoundEvals_eq_poly cw ce cbW cbE beta (2 ^ k) (by omega) (by omega) (by omega) (by omega)),
            batchRoundPoly_eval cw ce cbW cbE beta (2 ^ k) h2w h2e h2bW h2bE rj, show (MLE.bindFirst cw rj).size = 2 ^ k by simp [h2w]])
      (fun (cw, ce, cbW, cbE) ⟨hcw, hce, hcbW, hcbE⟩ => by
        dsimp only [batchSumOf]; have hcw1 : cw.size = 1 := by simpa using hcw
        rw [mle_eval_of_size_one cw hcw1, mle_eval_of_size_one cbW (by simpa using hcbW),
            mle_eval_of_size_one ce (by simpa using hce), mle_eval_of_size_one cbE (by simpa using hcbE)]
        conv_rhs => rw [hcw1]
        rw [Finset.range_one, Finset.sum_singleton, array_getD_lt cw 0 (by omega), array_getD_lt cbW 0 (by omega),
            array_getD_lt ce 0 (by omega), array_getD_lt cbE 0 (by omega)]; ring)
      (fun (_, _, _, _) _ rj _ ⟨hcw, hce, hcbW, hcbE⟩ ht => by
        dsimp only; rw [eval_bindFirst_pow2 hcw rj ht, eval_bindFirst_pow2 hcbW rj ht, eval_bindFirst_pow2 hce rj ht, eval_bindFirst_pow2 hcbE rj ht])
      (fun (cw, ce, _, _) ⟨hcw, hce, _, _⟩ => ⟨by omega, by omega, (mle_eval_of_size_one cw hcw).symm, (mle_eval_of_size_one ce hce).symm⟩)
      (fun (_, _, _, _) (_, _, _, _) _ rj _ ⟨hcw, hce, _, _⟩ ht ⟨h1, h2, hfw, hfe⟩ =>
        ⟨h1, h2, hfw.trans (eval_bindFirst_pow2 hcw rj ht), hfe.trans (eval_bindFirst_pow2 hce rj ht)⟩)
      label numRounds 0 (Nat.zero_le _) tr (w, e, bW, bE) (Array.emptyWithCapacity numRounds) (Array.emptyWithCapacity numRounds) ⟨hw, he, hbW, hbE⟩ (by simp) (by simp)
  rw [array_extract_full] at hinv hver; obtain ⟨hwf_pos, hef_pos, hw_eq, he_eq⟩ := hinv
  have hclaim_eq := batchSumOf_eq_innerProd w e bW bE beta w.size rfl (he.trans hw.symm) (hbW.trans hw.symm) (hbE.trans hw.symm)
  refine ⟨{ polys := polysOut }, rsOut, wFinal[0]'hwf_pos, eFinal[0]'hef_pos, trOut, ?_, hpOut, hrOut, hw_eq, he_eq,
    verifyDeg2_of_rounds hpOut (by simpa [hclaim_eq, hw_eq, he_eq] using hver)⟩
  unfold Sumcheck.proveBatchDeg2
  simp only [checkArrayLen_ok _ _ w _ hw, checkArrayLen_ok _ _ e _ he, checkArrayLen_ok _ _ bW _ hbW, checkArrayLen_ok _ _ bE _ hbE, bind, Except.bind, pure, Except.pure]
  change Except.bind (proveRoundsAux "Sumcheck.proveBatchDeg2" _ _ _ _ label numRounds 0 tr (w, e, bW, bE) _ _) _ = _
  rw [hok]; simp only [Except.bind, hwf_pos, hef_pos, ↓reduceDIte]

/-- **Completeness of `Sumcheck.proveOuterDeg3`**. -/
theorem proveOuterDeg3_complete (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (eqTau az bz cz e : Array F) (u : F) (hq : eqTau.size = 2 ^ numRounds) (ha : az.size = 2 ^ numRounds)
    (hb : bz.size = 2 ^ numRounds) (hc : cz.size = 2 ^ numRounds) (he : e.size = 2 ^ numRounds) :
    ∃ proof r vA vB vC vE tr',
      Sumcheck.proveOuterDeg3 tr label numRounds eqTau az bz cz e u = .ok (proof, r, vA, vB, vC, vE, tr') ∧
      proof.polys.size = numRounds ∧ r.size = numRounds ∧
      vA = MLE.eval az r ∧ vB = MLE.eval bz r ∧ vC = MLE.eval cz r ∧ vE = MLE.eval e r ∧
      let initialClaim := ∑ i : Fin (2 ^ numRounds),
        eqTau[i.val]'(by omega) * (az[i.val]'(by omega) * bz[i.val]'(by omega) - u * cz[i.val]'(by omega) - e[i.val]'(by omega))
      Sumcheck.verifyDeg3 tr label numRounds initialClaim proof = .ok (r, MLE.eval eqTau r * (vA * vB - u * vC - vE), tr') := by
  obtain ⟨polysOut, rsOut, ⟨qFinal, aFinal, bFinal, cFinal, eFinal⟩, trOut, hok, hpOut, hrOut, _, hinv, _, hver⟩ :=
    proveRoundsAux_complete_aux (F := F) (fnName := "Sumcheck.proveOuterDeg3")
      (checkSize := fun (cq, ca, cb, cc, ce) exp => cq.size == exp && ca.size == exp && cb.size == exp && cc.size == exp && ce.size == exp)
      (roundPoly := fun (cq, ca, cb, cc, ce) half =>
        let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce u half 0 0 0 0 0; UniPolyDeg3.fromEvals y0 y1 y2 y3)
      (encodePoly := fun p => #[p.c0, p.c2, p.c3]) (evalPoly := UniPolyDeg3.eval)
      (bindState := fun (cq, ca, cb, cc, ce) rj => (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj, MLE.bindFirst cc rj, MLE.bindFirst ce rj))
      (fun (cq, ca, cb, cc, ce) k => cq.size = 2 ^ k ∧ ca.size = 2 ^ k ∧ cb.size = 2 ^ k ∧ cc.size = 2 ^ k ∧ ce.size = 2 ^ k)
      (fun (cq, ca, cb, cc, ce) => outerSumOf cq ca cb cc ce u cq.size)
      (fun (cq, ca, cb, cc, ce) rs => MLE.eval cq rs * (MLE.eval ca rs * MLE.eval cb rs - u * MLE.eval cc rs - MLE.eval ce rs))
      (fun (_, ca, cb, cc, ce) (_, ea, eb, ec, ee) rTail =>
        ∃ ha0 : 0 < ea.size, ∃ hb0 : 0 < eb.size, ∃ hc0 : 0 < ec.size, ∃ he0 : 0 < ee.size,
          ea[0]'ha0 = MLE.eval ca rTail ∧ eb[0]'hb0 = MLE.eval cb rTail ∧ ec[0]'hc0 = MLE.eval cc rTail ∧ ee[0]'he0 = MLE.eval ce rTail)
      (fun (_, _, _, _, _) _ ⟨hcq, hca, hcb, hcc, hce⟩ => by simp [hcq, hca, hcb, hcc, hce, Nat.pow_succ'])
      (fun (_, _, _, _, _) _ _ ⟨hcq, hca, hcb, hcc, hce⟩ => by simp [hcq, hca, hcb, hcc, hce, Nat.pow_succ'])
      (fun (cq, ca, cb, cc, ce) k rj ⟨hcq, hca, hcb, hcc, hce⟩ => by
        dsimp only
        have h2q : cq.size = 2 * 2 ^ k := by rw [hcq, Nat.pow_succ']
        have h2a : ca.size = 2 * 2 ^ k := by rw [hca, Nat.pow_succ']
        have h2b : cb.size = 2 * 2 ^ k := by rw [hcb, Nat.pow_succ']
        have h2c : cc.size = 2 * 2 ^ k := by rw [hcc, Nat.pow_succ']
        have h2e : ce.size = 2 * 2 ^ k := by rw [hce, Nat.pow_succ']
        rw [deg3_fromEvals_step (outerRoundPoly_natDegree_le cq ca cb cc ce u (2 ^ k)) (by rw [outerRoundPoly_eval_zero_add_one, h2q])
              (outerRoundEvals_eq_poly cq ca cb cc ce u (2 ^ k) (by omega) (by omega) (by omega) (by omega) (by omega)),
            outerRoundPoly_eval cq ca cb cc ce u (2 ^ k) h2q h2a h2b h2c h2e rj, show (MLE.bindFirst cq rj).size = 2 ^ k by simp [h2q]])
      (fun (cq, ca, cb, cc, ce) ⟨hcq, hca, hcb, hcc, hce⟩ => by
        dsimp only [outerSumOf]; have hcq1 : cq.size = 1 := by simpa using hcq
        rw [mle_eval_of_size_one cq hcq1, mle_eval_of_size_one ca (by simpa using hca), mle_eval_of_size_one cb (by simpa using hcb),
            mle_eval_of_size_one cc (by simpa using hcc), mle_eval_of_size_one ce (by simpa using hce)]
        conv_rhs => rw [hcq1]
        rw [Finset.range_one, Finset.sum_singleton, array_getD_lt cq 0 (by omega), array_getD_lt ca 0 (by omega),
            array_getD_lt cb 0 (by omega), array_getD_lt cc 0 (by omega), array_getD_lt ce 0 (by omega)])
      (fun (_, _, _, _, _) _ rj _ ⟨hcq, hca, hcb, hcc, hce⟩ ht => by
        dsimp only; rw [eval_bindFirst_pow2 hcq rj ht, eval_bindFirst_pow2 hca rj ht, eval_bindFirst_pow2 hcb rj ht,
          eval_bindFirst_pow2 hcc rj ht, eval_bindFirst_pow2 hce rj ht])
      (fun (_, ca, cb, cc, ce) ⟨_, hca, hcb, hcc, hce⟩ =>
        ⟨by omega, by omega, by omega, by omega, (mle_eval_of_size_one ca hca).symm, (mle_eval_of_size_one cb hcb).symm,
         (mle_eval_of_size_one cc hcc).symm, (mle_eval_of_size_one ce hce).symm⟩)
      (fun (_, _, _, _, _) (_, _, _, _, _) _ rj _ ⟨_, hca, hcb, hcc, hce⟩ ht ⟨ha0, hb0, hc0, he0, hfa, hfb, hfc, hfe⟩ =>
        ⟨ha0, hb0, hc0, he0, hfa.trans (eval_bindFirst_pow2 hca rj ht), hfb.trans (eval_bindFirst_pow2 hcb rj ht),
         hfc.trans (eval_bindFirst_pow2 hcc rj ht), hfe.trans (eval_bindFirst_pow2 hce rj ht)⟩)
      label numRounds 0 (Nat.zero_le _) tr (eqTau, az, bz, cz, e) (Array.emptyWithCapacity numRounds) (Array.emptyWithCapacity numRounds) ⟨hq, ha, hb, hc, he⟩ (by simp) (by simp)
  rw [array_extract_full] at hinv hver; obtain ⟨ha0, hb0, hc0, he0, ha_eq, hb_eq, hc_eq, he_eq⟩ := hinv
  have hclaim_eq : outerSumOf eqTau az bz cz e u eqTau.size =
      ∑ i : Fin (2 ^ numRounds), eqTau[i.val]'(by omega) * (az[i.val]'(by omega) * bz[i.val]'(by omega) - u * cz[i.val]'(by omega) - e[i.val]'(by omega)) := by
    unfold outerSumOf; conv_lhs => rw [hq]; rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by
      rw [array_getD_lt eqTau 0 (by omega), array_getD_lt az 0 (by omega), array_getD_lt bz 0 (by omega), array_getD_lt cz 0 (by omega), array_getD_lt e 0 (by omega)]
  refine ⟨{ polys := polysOut }, rsOut, aFinal[0]'ha0, bFinal[0]'hb0, cFinal[0]'hc0, eFinal[0]'he0, trOut, ?_, hpOut, hrOut,
    ha_eq, hb_eq, hc_eq, he_eq, verifyDeg3_of_rounds hpOut (by simpa [hclaim_eq, ha_eq, hb_eq, hc_eq, he_eq] using hver)⟩
  unfold Sumcheck.proveOuterDeg3
  simp only [checkArrayLen_ok _ _ eqTau _ hq, checkArrayLen_ok _ _ az _ ha, checkArrayLen_ok _ _ bz _ hb,
    checkArrayLen_ok _ _ cz _ hc, checkArrayLen_ok _ _ e _ he, bind, Except.bind, pure, Except.pure]
  change Except.bind (proveRoundsAux "Sumcheck.proveOuterDeg3" _ _ _ _ label numRounds 0 tr (eqTau, az, bz, cz, e) _ _) _ = _
  rw [hok]; simp only [Except.bind, ha0, hb0, hc0, he0, ↓reduceDIte]

end ProverCompleteness

/-! ## Section 6: Soundness Step Disjuncts (Deg-2 & Deg-3, Abstract & Concrete) -/

section Soundness

variable {F : Type} [FieldModel F] [tf : TranscriptField F]

def foldBindFirst (v rs : Array F) : Nat → Array F
  | 0 => v
  | j + 1 => if h : j < rs.size then MLE.bindFirst (foldBindFirst v rs j) rs[j] else foldBindFirst v rs j

omit tf in
theorem foldBindFirst_size (v rs : Array F) {numRounds j : Nat}
    (hv : v.size = 2 ^ numRounds) (hj : j ≤ numRounds) (hrs : j ≤ rs.size) :
    (foldBindFirst v rs j).size = 2 ^ (numRounds - j) := by
  induction j with
  | zero => simpa [foldBindFirst] using hv
  | succ k ih =>
    simp only [foldBindFirst, show k < rs.size by omega, ↓reduceDIte, MLE.bindFirst_size, ih (by omega) (by omega)]
    rw [show numRounds - k = (numRounds - (k + 1)) + 1 by omega, Nat.pow_succ']; omega

omit tf in
private theorem foldBindFirst_size_double {v rs : Array F} {numRounds j : Nat}
    (hv : v.size = 2 ^ numRounds) (hj : j < numRounds) (hrs : rs.size = numRounds) :
    (foldBindFirst v rs j).size = 2 * 2 ^ (numRounds - 1 - j) := by
  rw [foldBindFirst_size v rs hv (by omega) (by omega), show numRounds - j = (numRounds - 1 - j) + 1 by omega, Nat.pow_succ']

omit tf in
theorem foldBindFirst_eval_extract (v rs : Array F) {numRounds j : Nat}
    (hv : v.size = 2 ^ numRounds) (hj : j ≤ numRounds) (hrs : rs.size = numRounds) :
    MLE.eval (foldBindFirst v rs j) (rs.extract j rs.size) = MLE.eval v rs := by
  induction j with
  | zero => simp [foldBindFirst]
  | succ k ih =>
    simp only [foldBindFirst, show k < rs.size by omega, ↓reduceDIte]
    have hsz : (foldBindFirst v rs k).size = 2 ^ (1 + (rs.extract (k + 1) rs.size).size) := by
      rw [foldBindFirst_size v rs hv (by omega) (by omega)]; simp [hrs]; omega
    rw [MLE.eval_bindFirst _ _ _ hsz, ← array_extract_cons rs (by omega)]; exact ih (by omega)

omit tf in
theorem foldBindFirst_end_eval (v rs : Array F) {numRounds : Nat} (hv : v.size = 2 ^ numRounds) (hrs : rs.size = numRounds) :
    (foldBindFirst v rs numRounds).getD 0 0 = MLE.eval v rs := by
  have hsz := foldBindFirst_size v rs hv (le_refl _) (by omega); simp only [Nat.sub_self, pow_zero] at hsz
  rw [array_getD_lt _ 0 (by omega), ← mle_eval_of_size_one _ hsz,
      ← show rs.extract numRounds rs.size = #[] from Array.eq_empty_of_size_eq_zero (by simp [hrs])]
  exact foldBindFirst_eval_extract v rs hv (le_refl _) hrs

omit tf in
private theorem exists_mismatch_step (f g : Nat → F) (n : Nat) (h0 : f 0 ≠ g 0) (hn : f n = g n) :
    ∃ j : Nat, j < n ∧ f j ≠ g j ∧ f (j + 1) = g (j + 1) := by
  induction n with
  | zero => exact absurd hn h0
  | succ m ih =>
    by_cases hm : f m = g m
    · obtain ⟨j, hj, h1, h2⟩ := ih hm; exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    · exact ⟨m, Nat.lt_succ_self m, hm, hn⟩

private theorem soundness_step_disjunct_aux {P : Type}
    (encodePoly : P → Array F) (evalPoly : P → F → F → F) (toPoly : P → F → Polynomial F)
    (hSum : ∀ p c, (toPoly p c).eval 0 + (toPoly p c).eval 1 = c)
    (hEval : ∀ p c x, (toPoly p c).eval x = evalPoly p c x)
    (tr : ByteTranscript) (label : String) (numRounds : Nat) (initialClaim : F) (polys : Array P)
    (hpSz : polys.size = numRounds) (rs : Array F) (finalEval : F) (tr' : ByteTranscript)
    (hrep : (rs, finalEval, tr') = verifyPrefixAux encodePoly evalPoly tr label polys initialClaim numRounds)
    (trueSum trueEvalAtR : F) (trueClaim : Nat → F) (truePoly : Nat → Polynomial F)
    (ht0 : trueClaim 0 = trueSum)
    (htSum : ∀ j, (hj : j < numRounds) → (truePoly j).eval 0 + (truePoly j).eval 1 = trueClaim j)
    (htNext : ∀ j, (hj : j < numRounds) →
      (truePoly j).eval (rs[j]'(by
        rw [show rs = (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim numRounds).1 from congrArg Prod.fst hrep,
            verifyPrefixAux_size encodePoly evalPoly tr label polys initialClaim (by omega)]; exact hj)) = trueClaim (j + 1))
    (htEnd : trueClaim numRounds = trueEvalAtR) (hne0 : initialClaim ≠ trueSum) (heqEnd : finalEval = trueEvalAtR) :
    ∃ j : Nat, ∃ hj : j < numRounds,
      let claim_j := (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim j).2.1
      let proverPoly := toPoly (polys[j]'(by omega)) claim_j
      proverPoly ≠ truePoly j ∧
      proverPoly.eval (rs[j]'(by
        rw [show rs = (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim numRounds).1 from congrArg Prod.fst hrep,
            verifyPrefixAux_size encodePoly evalPoly tr label polys initialClaim (by omega)]; exact hj)) =
      (truePoly j).eval (rs[j]'(by
        rw [show rs = (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim numRounds).1 from congrArg Prod.fst hrep,
            verifyPrefixAux_size encodePoly evalPoly tr label polys initialClaim (by omega)]; exact hj)) := by
  let claimFn : Nat → F := fun j => (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim j).2.1
  have hfEnd : claimFn numRounds = trueClaim numRounds := by
    have h2 : finalEval = claimFn numRounds := congrArg (fun x => x.2.1) hrep
    rw [← h2, heqEnd, ← htEnd]
  obtain ⟨j, hj, hne_j, heq_j1⟩ := exists_mismatch_step claimFn trueClaim numRounds (by simpa [claimFn, verifyPrefixAux, ht0] using hne0) hfEnd
  refine ⟨j, hj, fun hpoly => hne_j (by have hs := congrArg (fun p : Polynomial F => p.eval 0 + p.eval 1) hpoly; rwa [hSum, htSum j hj] at hs), ?_⟩
  have hrs_eq : rs = (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim numRounds).1 := congrArg Prod.fst hrep
  have hstep_r : rs[j]'(by rw [hrs_eq, verifyPrefixAux_size encodePoly evalPoly tr label polys initialClaim (by omega)]; exact hj) =
      (verifyStepAux encodePoly evalPoly label j (polys[j]'(by omega))
        (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim j).2.1
        (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim j).2.2).1 := by
    simpa only [hrs_eq] using verifyPrefixAux_getElem encodePoly evalPoly tr label polys initialClaim hj (by rw [hpSz])
  have hnext : claimFn (j + 1) = evalPoly (polys[j]'(by omega)) (claimFn j)
      (rs[j]'(by rw [hrs_eq, verifyPrefixAux_size encodePoly evalPoly tr label polys initialClaim (by omega)]; exact hj)) := by
    dsimp only [claimFn]; simp only [verifyPrefixAux, show j < polys.size by omega, ↓reduceDIte]; rw [hstep_r]; rfl
  rw [hEval, ← hnext, heq_j1, ← htNext j hj]

/-- **Generic degree-2 Sumcheck soundness step disjunct**. -/
theorem soundness_step_disjunct_deg2 [_hLaw : LawfulTranscriptField F]
    (tr : ByteTranscript) (label : String) (numRounds : Nat) (initialClaim : F) (proof : SumcheckProofDeg2 F)
    (rs : Array F) (finalEval : F) (tr' : ByteTranscript)
    (hok : Sumcheck.verifyDeg2 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr'))
    (trueSum trueEvalAtR : F) (trueClaim : Nat → F) (truePoly : Nat → Polynomial F) (ht0 : trueClaim 0 = trueSum)
    (htSum : ∀ j, (hj : j < numRounds) → (truePoly j).eval 0 + (truePoly j).eval 1 = trueClaim j)
    (htNext : ∀ j, (hj : j < numRounds) →
      (truePoly j).eval (rs[j]'(by rw [verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]; exact hj)) = trueClaim (j + 1))
    (htEnd : trueClaim numRounds = trueEvalAtR) (hne0 : initialClaim ≠ trueSum) (heqEnd : finalEval = trueEvalAtR) :
    ∃ j : Nat, ∃ hj : j < numRounds,
      let hpSz := ((verifyDeg2_eq_ok_iff tr label numRounds initialClaim proof rs finalEval tr').mp hok).1
      let claim_j := (verifyPrefixDeg2 tr label proof.polys initialClaim j).2.1
      let proverPoly := (proof.polys[j]'(by omega)).toPolynomial claim_j
      proverPoly ≠ truePoly j ∧
      proverPoly.eval (rs[j]'(by rw [verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]; exact hj)) =
      (truePoly j).eval (rs[j]'(by rw [verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]; exact hj)) ∧
      proverPoly.natDegree ≤ 2 := by
  obtain ⟨hpSz, hrep⟩ := (verifyDeg2_eq_ok_iff ..).mp hok
  obtain ⟨j, hj, hne, hev⟩ := soundness_step_disjunct_aux (fun q : UniPolyDeg2 F => #[q.c0, q.c2])
    UniPolyDeg2.eval UniPolyDeg2.toPolynomial UniPolyDeg2.toPolynomial_eval_zero_add_one UniPolyDeg2.toPolynomial_eval
    tr label numRounds initialClaim proof.polys hpSz rs finalEval tr' hrep trueSum trueEvalAtR trueClaim truePoly ht0 htSum htNext htEnd hne0 heqEnd
  exact ⟨j, hj, hne, hev, UniPolyDeg2.toPolynomial_natDegree_le _ _⟩

/-- **Generic degree-3 Sumcheck soundness step disjunct**. -/
theorem soundness_step_disjunct_deg3 [_hLaw : LawfulTranscriptField F]
    (tr : ByteTranscript) (label : String) (numRounds : Nat) (initialClaim : F) (proof : SumcheckProofDeg3 F)
    (rs : Array F) (finalEval : F) (tr' : ByteTranscript)
    (hok : Sumcheck.verifyDeg3 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr'))
    (trueSum trueEvalAtR : F) (trueClaim : Nat → F) (truePoly : Nat → Polynomial F) (ht0 : trueClaim 0 = trueSum)
    (htSum : ∀ j, (hj : j < numRounds) → (truePoly j).eval 0 + (truePoly j).eval 1 = trueClaim j)
    (htNext : ∀ j, (hj : j < numRounds) →
      (truePoly j).eval (rs[j]'(by rw [verifyDeg3_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]; exact hj)) = trueClaim (j + 1))
    (htEnd : trueClaim numRounds = trueEvalAtR) (hne0 : initialClaim ≠ trueSum) (heqEnd : finalEval = trueEvalAtR) :
    ∃ j : Nat, ∃ hj : j < numRounds,
      let hpSz := ((verifyDeg3_eq_ok_iff tr label numRounds initialClaim proof rs finalEval tr').mp hok).1
      let claim_j := (verifyPrefixDeg3 tr label proof.polys initialClaim j).2.1
      let proverPoly := (proof.polys[j]'(by omega)).toPolynomial claim_j
      proverPoly ≠ truePoly j ∧
      proverPoly.eval (rs[j]'(by rw [verifyDeg3_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]; exact hj)) =
      (truePoly j).eval (rs[j]'(by rw [verifyDeg3_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]; exact hj)) ∧
      proverPoly.natDegree ≤ 3 := by
  obtain ⟨hpSz, hrep⟩ := (verifyDeg3_eq_ok_iff ..).mp hok
  obtain ⟨j, hj, hne, hev⟩ := soundness_step_disjunct_aux (fun q : UniPolyDeg3 F => #[q.c0, q.c2, q.c3])
    UniPolyDeg3.eval UniPolyDeg3.toPolynomial UniPolyDeg3.toPolynomial_eval_zero_add_one UniPolyDeg3.toPolynomial_eval
    tr label numRounds initialClaim proof.polys hpSz rs finalEval tr' hrep trueSum trueEvalAtR trueClaim truePoly ht0 htSum htNext htEnd hne0 heqEnd
  exact ⟨j, hj, hne, hev, UniPolyDeg3.toPolynomial_natDegree_le _ _⟩

/-- **Concrete degree-2 product Sumcheck soundness disjunct** (Stage 2). -/
theorem soundness_step_disjunct [hLaw : LawfulTranscriptField F]
    (tr : ByteTranscript) (label : String) (numRounds : Nat) (initialClaim : F) (proof : SumcheckProofDeg2 F)
    (a b : Array F) (ha : a.size = 2 ^ numRounds) (hb : b.size = 2 ^ numRounds)
    (rs : Array F) (finalEval : F) (tr' : ByteTranscript)
    (hok : Sumcheck.verifyDeg2 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr'))
    (hne0 : initialClaim ≠ MLE.innerProd a b) (heqEnd : finalEval = MLE.eval a rs * MLE.eval b rs) :
    ∃ j : Nat, ∃ hj : j < numRounds,
      let hpSz := ((verifyDeg2_eq_ok_iff tr label numRounds initialClaim proof rs finalEval tr').mp hok).1
      let claim_j := (verifyPrefixDeg2 tr label proof.polys initialClaim j).2.1
      let proverPoly := (proof.polys[j]'(by omega)).toPolynomial claim_j
      let truePoly := productRoundPoly (foldBindFirst a rs j) (foldBindFirst b rs j) (2 ^ (numRounds - 1 - j))
      proverPoly ≠ truePoly ∧
      proverPoly.eval (rs[j]'(by rw [verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]; exact hj)) =
      truePoly.eval (rs[j]'(by rw [verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]; exact hj)) ∧
      proverPoly.natDegree ≤ 2 ∧ truePoly.natDegree ≤ 2 := by
  have hrs := verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok
  obtain ⟨j, hj, hne, hev, hdeg⟩ := soundness_step_disjunct_deg2 tr label numRounds initialClaim proof rs finalEval tr' hok
    (MLE.innerProd a b) (MLE.eval a rs * MLE.eval b rs)
    (fun j => MLE.innerProd (foldBindFirst a rs j) (foldBindFirst b rs j))
    (fun j => productRoundPoly (foldBindFirst a rs j) (foldBindFirst b rs j) (2 ^ (numRounds - 1 - j))) rfl
    (fun j hj => productRoundPoly_eval_zero_add_one _ _ _ (foldBindFirst_size_double ha hj hrs) (foldBindFirst_size_double hb hj hrs))
    (fun j hj => by rw [productRoundPoly_eval _ _ _ (foldBindFirst_size_double ha hj hrs) (foldBindFirst_size_double hb hj hrs)]; simp only [foldBindFirst, show j < rs.size by omega, ↓reduceDIte])
    (by rw [MLE.innerProd_eq_sum_range, foldBindFirst_size a rs ha (le_refl _) (by omega), foldBindFirst_size b rs hb (le_refl _) (by omega),
            Nat.sub_self, pow_zero, min_self, Finset.range_one, Finset.sum_singleton, foldBindFirst_end_eval a rs ha hrs, foldBindFirst_end_eval b rs hb hrs])
    hne0 heqEnd
  exact ⟨j, hj, hne, hev, hdeg, productRoundPoly_natDegree_le _ _ _⟩

/-- **Concrete degree-2 batch Sumcheck soundness disjunct** (Stage 3). -/
theorem batchDeg2_soundness_step_disjunct [hLaw : LawfulTranscriptField F]
    (tr : ByteTranscript) (label : String) (numRounds : Nat) (initialClaim : F) (proof : SumcheckProofDeg2 F)
    (w e bW bE : Array F) (beta : F) (hw : w.size = 2 ^ numRounds) (he : e.size = 2 ^ numRounds)
    (hbW : bW.size = 2 ^ numRounds) (hbE : bE.size = 2 ^ numRounds)
    (rs : Array F) (finalEval : F) (tr' : ByteTranscript)
    (hok : Sumcheck.verifyDeg2 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr'))
    (hne0 : initialClaim ≠ MLE.innerProd w bW + beta * MLE.innerProd e bE)
    (heqEnd : finalEval = MLE.eval w rs * MLE.eval bW rs + beta * MLE.eval e rs * MLE.eval bE rs) :
    ∃ j : Nat, ∃ hj : j < numRounds,
      let hpSz := ((verifyDeg2_eq_ok_iff tr label numRounds initialClaim proof rs finalEval tr').mp hok).1
      let claim_j := (verifyPrefixDeg2 tr label proof.polys initialClaim j).2.1
      let proverPoly := (proof.polys[j]'(by omega)).toPolynomial claim_j
      let truePoly := batchRoundPoly (foldBindFirst w rs j) (foldBindFirst e rs j) (foldBindFirst bW rs j) (foldBindFirst bE rs j) beta (2 ^ (numRounds - 1 - j))
      proverPoly ≠ truePoly ∧
      proverPoly.eval (rs[j]'(by rw [verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]; exact hj)) =
      truePoly.eval (rs[j]'(by rw [verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]; exact hj)) ∧
      proverPoly.natDegree ≤ 2 ∧ truePoly.natDegree ≤ 2 := by
  have hrs := verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok
  obtain ⟨j, hj, hne, hev, hdeg⟩ := soundness_step_disjunct_deg2 tr label numRounds initialClaim proof rs finalEval tr' hok
    (MLE.innerProd w bW + beta * MLE.innerProd e bE) (MLE.eval w rs * MLE.eval bW rs + beta * MLE.eval e rs * MLE.eval bE rs)
    (fun j => batchSumOf (foldBindFirst w rs j) (foldBindFirst e rs j) (foldBindFirst bW rs j) (foldBindFirst bE rs j) beta (2 ^ (numRounds - j)))
    (fun j => batchRoundPoly (foldBindFirst w rs j) (foldBindFirst e rs j) (foldBindFirst bW rs j) (foldBindFirst bE rs j) beta (2 ^ (numRounds - 1 - j)))
    (by dsimp only [foldBindFirst]; rw [Nat.sub_zero]; exact batchSumOf_eq_innerProd w e bW bE beta _ hw he hbW hbE)
    (fun j hj => by rw [batchRoundPoly_eval_zero_add_one, show 2 * 2 ^ (numRounds - 1 - j) = 2 ^ (numRounds - j) by rw [show numRounds - j = (numRounds - 1 - j) + 1 by omega, Nat.pow_succ']])
    (fun j hj => by
      rw [batchRoundPoly_eval _ _ _ _ _ _ (foldBindFirst_size_double hw hj hrs) (foldBindFirst_size_double he hj hrs)
            (foldBindFirst_size_double hbW hj hrs) (foldBindFirst_size_double hbE hj hrs)]
      simp only [foldBindFirst, show j < rs.size by omega, ↓reduceDIte, show numRounds - 1 - j = numRounds - (j + 1) by omega])
    (by dsimp only [batchSumOf]; rw [Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton,
          foldBindFirst_end_eval w rs hw hrs, foldBindFirst_end_eval bW rs hbW hrs, foldBindFirst_end_eval e rs he hrs, foldBindFirst_end_eval bE rs hbE hrs]; ring)
    hne0 heqEnd
  exact ⟨j, hj, hne, hev, hdeg, batchRoundPoly_natDegree_le _ _ _ _ _ _⟩

/-- **Concrete degree-3 outer Spartan Sumcheck soundness disjunct** (Stage 1). -/
theorem outerDeg3_soundness_step_disjunct [hLaw : LawfulTranscriptField F]
    (tr : ByteTranscript) (label : String) (numRounds : Nat) (initialClaim : F) (proof : SumcheckProofDeg3 F)
    (eqTau az bz cz e : Array F) (u : F) (hq : eqTau.size = 2 ^ numRounds) (ha : az.size = 2 ^ numRounds)
    (hb : bz.size = 2 ^ numRounds) (hc : cz.size = 2 ^ numRounds) (he : e.size = 2 ^ numRounds)
    (rs : Array F) (finalEval : F) (tr' : ByteTranscript)
    (hok : Sumcheck.verifyDeg3 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr'))
    (hne0 : initialClaim ≠ outerSumOf eqTau az bz cz e u (2 ^ numRounds))
    (heqEnd : finalEval = MLE.eval eqTau rs * (MLE.eval az rs * MLE.eval bz rs - u * MLE.eval cz rs - MLE.eval e rs)) :
    ∃ j : Nat, ∃ hj : j < numRounds,
      let hpSz := ((verifyDeg3_eq_ok_iff tr label numRounds initialClaim proof rs finalEval tr').mp hok).1
      let claim_j := (verifyPrefixDeg3 tr label proof.polys initialClaim j).2.1
      let proverPoly := (proof.polys[j]'(by omega)).toPolynomial claim_j
      let truePoly := outerRoundPoly (foldBindFirst eqTau rs j) (foldBindFirst az rs j) (foldBindFirst bz rs j) (foldBindFirst cz rs j) (foldBindFirst e rs j) u (2 ^ (numRounds - 1 - j))
      proverPoly ≠ truePoly ∧
      proverPoly.eval (rs[j]'(by rw [verifyDeg3_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]; exact hj)) =
      truePoly.eval (rs[j]'(by rw [verifyDeg3_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]; exact hj)) ∧
      proverPoly.natDegree ≤ 3 ∧ truePoly.natDegree ≤ 3 := by
  have hrs := verifyDeg3_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok
  obtain ⟨j, hj, hne, hev, hdeg⟩ := soundness_step_disjunct_deg3 tr label numRounds initialClaim proof rs finalEval tr' hok
    (outerSumOf eqTau az bz cz e u (2 ^ numRounds))
    (MLE.eval eqTau rs * (MLE.eval az rs * MLE.eval bz rs - u * MLE.eval cz rs - MLE.eval e rs))
    (fun j => outerSumOf (foldBindFirst eqTau rs j) (foldBindFirst az rs j) (foldBindFirst bz rs j) (foldBindFirst cz rs j) (foldBindFirst e rs j) u (2 ^ (numRounds - j)))
    (fun j => outerRoundPoly (foldBindFirst eqTau rs j) (foldBindFirst az rs j) (foldBindFirst bz rs j) (foldBindFirst cz rs j) (foldBindFirst e rs j) u (2 ^ (numRounds - 1 - j)))
    (by simp [foldBindFirst])
    (fun j hj => by rw [outerRoundPoly_eval_zero_add_one, show 2 * 2 ^ (numRounds - 1 - j) = 2 ^ (numRounds - j) by rw [show numRounds - j = (numRounds - 1 - j) + 1 by omega, Nat.pow_succ']])
    (fun j hj => by
      rw [outerRoundPoly_eval _ _ _ _ _ _ _ (foldBindFirst_size_double hq hj hrs) (foldBindFirst_size_double ha hj hrs)
            (foldBindFirst_size_double hb hj hrs) (foldBindFirst_size_double hc hj hrs) (foldBindFirst_size_double he hj hrs)]
      simp only [foldBindFirst, show j < rs.size by omega, ↓reduceDIte, show numRounds - 1 - j = numRounds - (j + 1) by omega])
    (by dsimp only [outerSumOf]; rw [Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton,
          foldBindFirst_end_eval eqTau rs hq hrs, foldBindFirst_end_eval az rs ha hrs, foldBindFirst_end_eval bz rs hb hrs,
          foldBindFirst_end_eval cz rs hc hrs, foldBindFirst_end_eval e rs he hrs])
    hne0 heqEnd
  exact ⟨j, hj, hne, hev, hdeg, outerRoundPoly_natDegree_le _ _ _ _ _ _ _⟩

end Soundness
end Sumcheck
end Lurk.Nova
