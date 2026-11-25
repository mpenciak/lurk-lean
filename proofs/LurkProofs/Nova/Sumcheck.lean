module

public import Lurk.Nova.Sumcheck
public import LurkProofs.Nova.MLE
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Formal Verification of Compressed Univariate Sumcheck (`Lurk/Nova/Sumcheck.lean`)

Verifies the compressed degree-2 and degree-3 Sumcheck provers, verifiers, and univariate
round-polynomial interpolators (`UniPolyDeg2`, `UniPolyDeg3`) over any
`[LawfulTranscriptField F]`, with concrete instances for `VestaFp` and `PallasFp`:

1. **`LawfulTranscriptField`**: aligns `TranscriptField.toPrimeField` with `FieldModel` and
   certifies `(2 : F) * inv2 = 1` and `(6 : F) * inv6 = 1`.
2. **Compressed univariate interpolation**: `UniPolyDeg2.fromEvals_spec`,
   `UniPolyDeg3.fromEvals_spec`, `toPolynomial` bridges, and unique degree-`d` interpolation.
3. **Stage 3 MLE–EqPoly bridge**: `MLE.eval_eqPoly_evals` (`MLE.eval (EqPoly.evals q) r = EqPoly.eval q r`).
4. **Verifier trace characterization**: `Sumcheck.verifyDeg2_eq_ok_iff` and
   `Sumcheck.verifyDeg3_eq_ok_iff`.
5. **Prover completeness**: `Sumcheck.proveProductDeg2_complete`,
   `Sumcheck.proveBatchDeg2_complete`, and `Sumcheck.proveOuterDeg3_complete`.
6. **Sumcheck soundness**: `Sumcheck.soundness_step_disjunct_deg2`,
   `Sumcheck.soundness_step_disjunct_deg3`, `Sumcheck.soundness_step_disjunct` (and batch/outer
   specializations), plus `Polynomial.card_roots'` collision bounds.
-/

@[expose] public section

namespace Lurk.Nova

open Polynomial

/-! ## Section 1: `LawfulTranscriptField` and Pasta Instances -/

section LawfulTF

set_option linter.overlappingInstances false

/-- Bridges a runtime `[TranscriptField F]` instance with `[FieldModel F]`, certifying that
`PrimeField` operations agree and that `inv2`, `inv6` are exact multiplicative inverses of `2` and
`6` in `F`. -/
class LawfulTranscriptField (F : Type) [FieldModel F] [tf : TranscriptField F] : Prop where
  primeField_eq : tf.toPrimeField = Fp.fieldModelToPrimeField F
  two_mul_inv2 : (2 : F) * tf.inv2 = 1
  six_mul_inv6 : (6 : F) * tf.inv6 = 1

namespace LawfulTranscriptField

theorem two_ne_zero {F : Type} [FieldModel F] [TranscriptField F]
    [h : LawfulTranscriptField F] : (2 : F) ≠ 0 := by
  intro hz
  have h1 := h.two_mul_inv2
  rw [hz, zero_mul] at h1
  exact zero_ne_one h1

theorem three_ne_zero {F : Type} [FieldModel F] [TranscriptField F]
    [h : LawfulTranscriptField F] : (3 : F) ≠ 0 := by
  intro hz
  have h1 := h.six_mul_inv6
  have h6 : (6 : F) = (3 : F) * (2 : F) := by ring
  rw [h6, hz, zero_mul, zero_mul] at h1
  exact zero_ne_one h1

end LawfulTranscriptField

instance : LawfulTranscriptField VestaFp where
  primeField_eq := VestaFp.primeField_from_fieldModel_eq_runtime.symm
  two_mul_inv2 := by
    rw [show (2 : VestaFp) = ((2 : Nat) : VestaFp) from by simp]
    change ((2 : Nat) : VestaFp) * vestaInv2 = 1
    exact vesta_two_mul_inv2
  six_mul_inv6 := by
    rw [show (6 : VestaFp) = ((6 : Nat) : VestaFp) from by simp]
    change ((6 : Nat) : VestaFp) * vestaInv6 = 1
    exact vesta_six_mul_inv6

instance : LawfulTranscriptField PallasFp where
  primeField_eq := PallasFp.primeField_from_fieldModel_eq_runtime.symm
  two_mul_inv2 := by
    rw [show (2 : PallasFp) = ((2 : Nat) : PallasFp) from by simp]
    change ((2 : Nat) : PallasFp) * pallasInv2 = 1
    exact pallas_two_mul_inv2
  six_mul_inv6 := by
    rw [show (6 : PallasFp) = ((6 : Nat) : PallasFp) from by simp]
    change ((6 : Nat) : PallasFp) * pallasInv6 = 1
    exact pallas_six_mul_inv6

end LawfulTF

/-! ## Section 2: `UniPolyDeg2` & `UniPolyDeg3` Interpolation & Polynomial Bridges -/

section UniPolyProofs

set_option linter.overlappingInstances false

variable {F : Type} [FieldModel F] [tf : TranscriptField F] [hLaw : LawfulTranscriptField F]

/-- `UniPolyDeg2.fromEvals y0 y1 y2` interpolates `(0 ↦ y0, 1 ↦ y1, 2 ↦ y2)` under claim
`y0 + y1`. -/
theorem UniPolyDeg2.fromEvals_spec (y0 y1 y2 : F) :
    let p := UniPolyDeg2.fromEvals y0 y1 y2
    let claim := y0 + y1
    p.eval claim 0 = y0 ∧ p.eval claim 1 = y1 ∧ p.eval claim 2 = y2 := by
  revert hLaw
  cases tf with | @mk pf abs absArr sq sqNz inv2 inv6 =>
  intro hLaw
  rcases hLaw with ⟨hpf, h2, h6⟩
  dsimp only at hpf h2 h6
  subst hpf
  dsimp only [UniPolyDeg2.fromEvals, UniPolyDeg2.eval, UniPolyDeg2.c1]
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · have h2mul : (2 : F) * inv2 = 1 := h2
    calc y0 + 2 * (y0 + y1 - y0 - y0 - inv2 * (y2 - y1 - y1 + y0) + 2 * (inv2 * (y2 - y1 - y1 + y0)))
        = 2 * y1 - y0 + ((2 : F) * inv2) * (y2 - y1 - y1 + y0) := by ring
      _ = 2 * y1 - y0 + 1 * (y2 - y1 - y1 + y0) := by rw [h2mul]
      _ = y2 := by ring

/-- `UniPolyDeg3.fromEvals y0 y1 y2 y3` interpolates `(0 ↦ y0, 1 ↦ y1, 2 ↦ y2, 3 ↦ y3)` under
claim `y0 + y1`. -/
theorem UniPolyDeg3.fromEvals_spec (y0 y1 y2 y3 : F) :
    let p := UniPolyDeg3.fromEvals y0 y1 y2 y3
    let claim := y0 + y1
    p.eval claim 0 = y0 ∧ p.eval claim 1 = y1 ∧ p.eval claim 2 = y2 ∧ p.eval claim 3 = y3 := by
  revert hLaw
  cases tf with | @mk pf abs absArr sq sqNz inv2 inv6 =>
  intro hLaw
  rcases hLaw with ⟨hpf, h2, h6⟩
  dsimp only at hpf h2 h6
  subst hpf
  dsimp only [UniPolyDeg3.fromEvals, UniPolyDeg3.eval, UniPolyDeg3.c1]
  have h2mul : (2 : F) * inv2 = 1 := h2
  have h6mul : (6 : F) * inv6 = 1 := h6
  refine ⟨?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · set c3 := inv6 * (y3 - (y2 + y2 + y2) + (y1 + y1 + y1) - y0)
    set c2 := inv2 * (y2 - y1 - y1 + y0) - (c3 + c3 + c3)
    have h2c2 : 2 * c2 = y2 - 2 * y1 + y0 - 6 * c3 := by
      dsimp only [c2]
      calc 2 * (inv2 * (y2 - y1 - y1 + y0) - (c3 + c3 + c3))
          = ((2 : F) * inv2) * (y2 - y1 - y1 + y0) - 6 * c3 := by ring
        _ = 1 * (y2 - y1 - y1 + y0) - 6 * c3 := by rw [h2mul]
        _ = y2 - 2 * y1 + y0 - 6 * c3 := by ring
    calc y0 + 2 * (y0 + y1 - y0 - y0 - c2 - c3 + 2 * (c2 + 2 * c3))
        = 2 * y1 - y0 + 2 * c2 + 6 * c3 := by ring
      _ = 2 * y1 - y0 + (y2 - 2 * y1 + y0 - 6 * c3) + 6 * c3 := by rw [h2c2]
      _ = y2 := by ring
  · set c3 := inv6 * (y3 - (y2 + y2 + y2) + (y1 + y1 + y1) - y0)
    set c2 := inv2 * (y2 - y1 - y1 + y0) - (c3 + c3 + c3)
    have h6c3 : 6 * c3 = y3 - 3 * y2 + 3 * y1 - y0 := by
      dsimp only [c3]
      calc 6 * (inv6 * (y3 - (y2 + y2 + y2) + (y1 + y1 + y1) - y0))
          = ((6 : F) * inv6) * (y3 - (y2 + y2 + y2) + (y1 + y1 + y1) - y0) := by ring
        _ = 1 * (y3 - (y2 + y2 + y2) + (y1 + y1 + y1) - y0) := by rw [h6mul]
        _ = y3 - 3 * y2 + 3 * y1 - y0 := by ring
    have h6c2 : 6 * c2 = 3 * (y2 - 2 * y1 + y0) - 18 * c3 := by
      dsimp only [c2]
      calc 6 * (inv2 * (y2 - y1 - y1 + y0) - (c3 + c3 + c3))
          = 3 * (((2 : F) * inv2) * (y2 - y1 - y1 + y0)) - 18 * c3 := by ring
        _ = 3 * (1 * (y2 - y1 - y1 + y0)) - 18 * c3 := by rw [h2mul]
        _ = 3 * (y2 - 2 * y1 + y0) - 18 * c3 := by ring
    calc y0 + 3 * (y0 + y1 - y0 - y0 - c2 - c3 + 3 * (c2 + 3 * c3))
        = 3 * y1 - 2 * y0 + 6 * c2 + 24 * c3 := by ring
      _ = 3 * y1 - 2 * y0 + (3 * (y2 - 2 * y1 + y0) - 18 * c3) + 24 * c3 := by rw [h6c2]
      _ = -3 * y1 + y0 + 3 * y2 + 6 * c3 := by ring
      _ = -3 * y1 + y0 + 3 * y2 + (y3 - 3 * y2 + 3 * y1 - y0) := by rw [h6c3]
      _ = y3 := by ring

end UniPolyProofs

section PolynomialBridges

set_option linter.overlappingInstances false

variable {F : Type} [FieldModel F]

/-- Reconstruct a Mathlib univariate polynomial `c0 + c1*X + c2*X^2` from a compressed `UniPolyDeg2`
and round sum claim `claim`. -/
noncomputable def UniPolyDeg2.toPolynomial (p : UniPolyDeg2 F) (claim : F) : Polynomial F :=
  C p.c0 + C (p.c1 claim) * X + C p.c2 * X ^ 2

/-- Reconstruct a Mathlib univariate polynomial `c0 + c1*X + c2*X^2 + c3*X^3` from a compressed
`UniPolyDeg3` and round sum claim `claim`. -/
noncomputable def UniPolyDeg3.toPolynomial (p : UniPolyDeg3 F) (claim : F) : Polynomial F :=
  C p.c0 + C (p.c1 claim) * X + C p.c2 * X ^ 2 + C p.c3 * X ^ 3

theorem UniPolyDeg2.toPolynomial_eval (p : UniPolyDeg2 F) (claim x : F) :
    (p.toPolynomial claim).eval x = p.eval claim x := by
  dsimp only [UniPolyDeg2.toPolynomial, UniPolyDeg2.eval, UniPolyDeg2.c1]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

theorem UniPolyDeg3.toPolynomial_eval (p : UniPolyDeg3 F) (claim x : F) :
    (p.toPolynomial claim).eval x = p.eval claim x := by
  dsimp only [UniPolyDeg3.toPolynomial, UniPolyDeg3.eval, UniPolyDeg3.c1]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

theorem UniPolyDeg2.toPolynomial_eval_zero_add_one (p : UniPolyDeg2 F) (claim : F) :
    (p.toPolynomial claim).eval 0 + (p.toPolynomial claim).eval 1 = claim := by
  rw [UniPolyDeg2.toPolynomial_eval, UniPolyDeg2.toPolynomial_eval]
  dsimp only [UniPolyDeg2.eval, UniPolyDeg2.c1]
  ring

theorem UniPolyDeg3.toPolynomial_eval_zero_add_one (p : UniPolyDeg3 F) (claim : F) :
    (p.toPolynomial claim).eval 0 + (p.toPolynomial claim).eval 1 = claim := by
  rw [UniPolyDeg3.toPolynomial_eval, UniPolyDeg3.toPolynomial_eval]
  dsimp only [UniPolyDeg3.eval, UniPolyDeg3.c1]
  ring

theorem UniPolyDeg2.toPolynomial_natDegree_le (p : UniPolyDeg2 F) (claim : F) :
    (p.toPolynomial claim).natDegree ≤ 2 := by
  unfold UniPolyDeg2.toPolynomial
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · simp
    · exact le_trans (natDegree_C_mul_le _ _) (by simp)
  · refine le_trans (natDegree_C_mul_le _ _) ?_
    simp

theorem UniPolyDeg3.toPolynomial_natDegree_le (p : UniPolyDeg3 F) (claim : F) :
    (p.toPolynomial claim).natDegree ≤ 3 := by
  unfold UniPolyDeg3.toPolynomial
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · simp
      · exact le_trans (natDegree_C_mul_le _ _) (by simp)
    · refine le_trans (natDegree_C_mul_le _ _) ?_
      simp
  · refine le_trans (natDegree_C_mul_le _ _) ?_
    simp

private theorem card_roots_ge_of_finset {p : Polynomial F} (S : Finset F)
    (hp : p ≠ 0) (hzero : ∀ z ∈ S, p.eval z = 0) :
    S.card ≤ p.natDegree := by
  have hsub : S ⊆ p.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hp]
    exact hzero z hz
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (Multiset.toFinset_card_le p.roots) (Polynomial.card_roots' p))

theorem UniPolyDeg2.toPolynomial_fromEvals_eq [tf : TranscriptField F] [hLaw : LawfulTranscriptField F]
    (g : Polynomial F) (hdeg : g.natDegree ≤ 2) :
    (UniPolyDeg2.fromEvals (g.eval 0) (g.eval 1) (g.eval 2)).toPolynomial (g.eval 0 + g.eval 1) = g := by
  revert hLaw
  cases tf with | @mk pf abs absArr sq sqNz inv2 inv6 =>
  intro hLaw
  have h2mul := hLaw.two_mul_inv2
  have h6mul := hLaw.six_mul_inv6
  have hpf := hLaw.primeField_eq; dsimp only at hpf h2mul h6mul; subst hpf
  let _instTF : TranscriptField F := ⟨abs, absArr, sq, sqNz, inv2, inv6⟩
  let _instLaw : LawfulTranscriptField F := ⟨rfl, h2mul, h6mul⟩
  have hspec := UniPolyDeg2.fromEvals_spec (g.eval 0) (g.eval 1) (g.eval 2)
  rcases hspec with ⟨he0, he1, he2⟩
  set p := UniPolyDeg2.fromEvals (g.eval 0) (g.eval 1) (g.eval 2)
  set lhs := p.toPolynomial (g.eval 0 + g.eval 1)
  have h0 : (lhs - g).eval 0 = 0 := by
    rw [eval_sub, UniPolyDeg2.toPolynomial_eval, he0, sub_self]
  have h1 : (lhs - g).eval 1 = 0 := by
    rw [eval_sub, UniPolyDeg2.toPolynomial_eval, he1, sub_self]
  have h2 : (lhs - g).eval 2 = 0 := by
    rw [eval_sub, UniPolyDeg2.toPolynomial_eval, he2, sub_self]
  have hdeg_diff : (lhs - g).natDegree ≤ 2 :=
    le_trans (natDegree_sub_le lhs g) (max_le (UniPolyDeg2.toPolynomial_natDegree_le p _) hdeg)
  by_contra hne
  have hdiff : lhs - g ≠ 0 := sub_ne_zero.mpr hne
  have h2ne : (2 : F) ≠ 0 := LawfulTranscriptField.two_ne_zero
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have h02 : (0 : F) ≠ 2 := h2ne.symm
  have h12 : (1 : F) ≠ 2 := fun h => one_ne_zero (by linear_combination -h : (1 : F) = 0)
  let S : Finset F := {0, 1, 2}
  have hcard : S.card = 3 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hle := card_roots_ge_of_finset S hdiff fun z hz => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  omega

theorem UniPolyDeg3.toPolynomial_fromEvals_eq [tf : TranscriptField F] [hLaw : LawfulTranscriptField F]
    (g : Polynomial F) (hdeg : g.natDegree ≤ 3) :
    (UniPolyDeg3.fromEvals (g.eval 0) (g.eval 1) (g.eval 2) (g.eval 3)).toPolynomial
      (g.eval 0 + g.eval 1) = g := by
  revert hLaw
  cases tf with | @mk pf abs absArr sq sqNz inv2 inv6 =>
  intro hLaw
  have h2mul := hLaw.two_mul_inv2
  have h6mul := hLaw.six_mul_inv6
  have hpf := hLaw.primeField_eq; dsimp only at hpf h2mul h6mul; subst hpf
  let _instTF : TranscriptField F := ⟨abs, absArr, sq, sqNz, inv2, inv6⟩
  let _instLaw : LawfulTranscriptField F := ⟨rfl, h2mul, h6mul⟩
  have hspec := UniPolyDeg3.fromEvals_spec (g.eval 0) (g.eval 1) (g.eval 2) (g.eval 3)
  rcases hspec with ⟨he0, he1, he2, he3⟩
  set p := UniPolyDeg3.fromEvals (g.eval 0) (g.eval 1) (g.eval 2) (g.eval 3)
  set lhs := p.toPolynomial (g.eval 0 + g.eval 1)
  have h0 : (lhs - g).eval 0 = 0 := by
    rw [eval_sub, UniPolyDeg3.toPolynomial_eval, he0, sub_self]
  have h1 : (lhs - g).eval 1 = 0 := by
    rw [eval_sub, UniPolyDeg3.toPolynomial_eval, he1, sub_self]
  have h2 : (lhs - g).eval 2 = 0 := by
    rw [eval_sub, UniPolyDeg3.toPolynomial_eval, he2, sub_self]
  have h3 : (lhs - g).eval 3 = 0 := by
    rw [eval_sub, UniPolyDeg3.toPolynomial_eval, he3, sub_self]
  have hdeg_diff : (lhs - g).natDegree ≤ 3 :=
    le_trans (natDegree_sub_le lhs g) (max_le (UniPolyDeg3.toPolynomial_natDegree_le p _) hdeg)
  by_contra hne
  have hdiff : lhs - g ≠ 0 := sub_ne_zero.mpr hne
  have h2ne : (2 : F) ≠ 0 := LawfulTranscriptField.two_ne_zero
  have h3ne : (3 : F) ≠ 0 := LawfulTranscriptField.three_ne_zero
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have h02 : (0 : F) ≠ 2 := h2ne.symm
  have h03 : (0 : F) ≠ 3 := h3ne.symm
  have h12 : (1 : F) ≠ 2 := fun h => one_ne_zero (by linear_combination -h : (1 : F) = 0)
  have h13 : (1 : F) ≠ 3 := fun h => h2ne (by linear_combination -h : (2 : F) = 0)
  have h23 : (2 : F) ≠ 3 := fun h => one_ne_zero (by linear_combination -h : (1 : F) = 0)
  let S : Finset F := {0, 1, 2, 3}
  have hcard : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hle := card_roots_ge_of_finset S hdiff fun z hz => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  omega

/-- Any distinct polynomials `p ≠ q` agree on at most `max p.natDegree q.natDegree` challenges. -/
theorem Sumcheck.deg_le_root_mem {p q : Polynomial F} (hne : p ≠ q) {r : F} (hr : p.eval r = q.eval r) :
    r ∈ (p - q).roots ∧ (p - q).roots.card ≤ max p.natDegree q.natDegree := by
  have hdiff : p - q ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨?_, ?_⟩
  · rw [mem_roots hdiff]
    dsimp only [Polynomial.IsRoot]
    rw [eval_sub, hr, sub_self]
  · exact le_trans (Polynomial.card_roots' (p - q)) (natDegree_sub_le p q)

end PolynomialBridges

/-! ## Section 3: Stage 3 & Array Helpers -/

section ArrayAndEqPolyHelpers

variable {F : Type} [FieldModel F]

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

private theorem mle_eval_of_size_one (v : Array F) (hv : v.size = 1) :
    MLE.eval v (#[] : Array F) = v[0]'(by omega) := by
  rw [MLE.eval_eq_dot_evals v #[] (by simp [hv])]
  have hev : EqPoly.evals (#[] : Array F) = #[1] := by
    rw [EqPoly.evals, EqPoly.evalsFrom]; simp
  rw [hev, MLE.innerProd_eq_sum_of_size hv rfl]
  simp

private theorem eqPoly_eval_eq_prod_getD (q r : Array F) (hsz : q.size = r.size) :
    EqPoly.eval q r = ∏ k ∈ Finset.range q.size,
      (q.getD k 0 * r.getD k 0 + (1 - q.getD k 0) * (1 - r.getD k 0)) := by
  rw [EqPoly.eval_eq_prod q r hsz, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [array_getD_lt q 0 k.isLt, array_getD_lt r 0 (hsz ▸ k.isLt)]

private theorem eqPoly_eval_cons (q0 r0 : F) (q r : Array F) (hsz : q.size = r.size) :
    EqPoly.eval (#[q0] ++ q) (#[r0] ++ r) =
      (q0 * r0 + (1 - q0) * (1 - r0)) * EqPoly.eval q r := by
  rw [eqPoly_eval_eq_prod_getD _ _ (by simp [hsz]), eqPoly_eval_eq_prod_getD q r hsz]
  have hlen : (#[q0] ++ q).size = q.size + 1 := by simp; omega
  rw [hlen, Finset.prod_range_succ', mul_comm]
  have h0q : (#[q0] ++ q).getD 0 0 = q0 := by
    rw [array_getD_lt _ 0 (by simp), Array.getElem_append_left (by simp)]
    rfl
  have h0r : (#[r0] ++ r).getD 0 0 = r0 := by
    rw [array_getD_lt _ 0 (by simp), Array.getElem_append_left (by simp)]
    rfl
  rw [h0q, h0r]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  rw [array_getD_lt _ 0 (by simp; omega), array_getD_lt _ 0 (by simp; omega),
    array_getD_lt q 0 hk, array_getD_lt r 0 (hsz ▸ hk),
    Array.getElem_append_right (by simp), Array.getElem_append_right (by simp)]
  simp only [List.size_toArray, List.length_singleton, Nat.add_sub_cancel]

private theorem innerProd_eqPoly_evals (q r : Array F) (hsz : q.size = r.size) :
    MLE.innerProd (EqPoly.evals q) (EqPoly.evals r) = EqPoly.eval q r := by
  generalize hn : q.size = n
  induction n generalizing q r with
  | zero =>
      have hq : q = #[] := Array.eq_empty_of_size_eq_zero hn
      have hr : r = #[] := Array.eq_empty_of_size_eq_zero (hsz.symm.trans hn)
      subst hq; subst hr
      have hev : EqPoly.evals (#[] : Array F) = #[1] := by
        rw [EqPoly.evals, EqPoly.evalsFrom]; simp
      have heval0 : EqPoly.eval (#[] : Array F) #[] = 1 := by
        rw [EqPoly.eval_eq_prod _ _ rfl]; simp
      rw [hev, heval0, MLE.innerProd_eq_sum_of_size rfl rfl]
      simp
  | succ m ih =>
      have hq_pos : 0 < q.size := by omega
      have hr_pos : 0 < r.size := by omega
      set q0 := q[0]
      set qRest := q.extract 1 q.size
      set r0 := r[0]
      set rRest := r.extract 1 r.size
      have hq_decomp : q = #[q0] ++ qRest := by
        rw [Array.ext_iff]
        refine ⟨by simp [qRest]; omega, ?_⟩
        intro i hi1 hi2
        cases i with
        | zero => simp [q0]
        | succ k =>
            rw [Array.getElem_append_right (by simp)]
            simp only [List.size_toArray, List.length_singleton, qRest, Array.getElem_extract]
            congr 1; omega
      have hr_decomp : r = #[r0] ++ rRest := by
        rw [Array.ext_iff]
        refine ⟨by simp [rRest]; omega, ?_⟩
        intro i hi1 hi2
        cases i with
        | zero => simp [r0]
        | succ k =>
            rw [Array.getElem_append_right (by simp)]
            simp only [List.size_toArray, List.length_singleton, rRest, Array.getElem_extract]
            congr 1; omega
      have hqm : qRest.size = m := by simp [qRest]; omega
      have hqr : qRest.size = rRest.size := by simp [qRest, rRest]; omega
      have heq_sz : ((EqPoly.evals qRest).map ((1 - q0) * ·)).size =
          ((EqPoly.evals rRest).map ((1 - r0) * ·)).size := by
        simp [EqPoly.evals_size, hqr]
      conv_lhs => rw [hq_decomp, hr_decomp, EqPoly.evals_cons, EqPoly.evals_cons]
      rw [MLE.innerProd_append heq_sz, MLE.innerProd_map_left, MLE.innerProd_map_right,
        MLE.innerProd_map_left, MLE.innerProd_map_right, ih qRest rRest hqr hqm]
      conv_rhs => rw [hq_decomp, hr_decomp, eqPoly_eval_cons q0 r0 qRest rRest hqr]
      ring

/-- Evaluating the MLE of `EqPoly.evals q` at `r` (`q.size = r.size`) gives `EqPoly.eval q r`. -/
theorem MLE.eval_eqPoly_evals (q r : Array F) (hsz : q.size = r.size) :
    MLE.eval (EqPoly.evals q) r = EqPoly.eval q r := by
  rw [MLE.eval_eq_dot_evals _ _ (by rw [EqPoly.evals_size, hsz])]
  exact innerProd_eqPoly_evals q r hsz

end ArrayAndEqPolyHelpers

/-! ## Section 4: Verifier Trace Specifications (`verifyDeg2_eq_ok_iff`, `verifyDeg3_eq_ok_iff`) -/

namespace Sumcheck

section VerifySpec

variable {F : Type} [tf : TranscriptField F]

/-- Single Fiat-Shamir verification round for a generic compressed polynomial type `P`. -/
def verifyStepAux {P : Type} (encodePoly : P → Array F) (evalPoly : P → F → F → F)
    (label : String) (j : Nat) (p : P) (claim : F) (tr : ByteTranscript) :
    F × F × ByteTranscript :=
  let rLabel := roundLabel label j
  let tr1 := TranscriptField.absorbArray tr rLabel (encodePoly p)
  let (rj, tr2) := TranscriptField.squeeze tr1 rLabel
  (rj, evalPoly p claim rj, tr2)

/-- Replay rounds `0 .. j - 1` of `Sumcheck.verifyRoundsAux`. -/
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
  | succ k ih =>
      have hk : k < polys.size := by omega
      simp only [verifyPrefixAux, hk, ↓reduceDIte, Array.size_push]
      rw [ih (by omega)]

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
      by_cases hkm : k = m
      · subst hkm
        simp only [verifyPrefixAux, hm, ↓reduceDIte]
        have hsz := verifyPrefixAux_size encodePoly evalPoly tr label polys initialClaim (Nat.le_of_lt hm)
        rw [show ((verifyPrefixAux encodePoly evalPoly tr label polys initialClaim k).1.push
            (verifyStepAux encodePoly evalPoly label k (polys[k]'hm)
              (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim k).2.1
              (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim k).2.2).1)[k]'(by
            simp [hsz]) =
            ((verifyPrefixAux encodePoly evalPoly tr label polys initialClaim k).1.push
            _)[(verifyPrefixAux encodePoly evalPoly tr label polys initialClaim k).1.size]'(by simp) from by
            congr 1; exact hsz.symm, Array.getElem_push_eq]
      · have hk_lt_m : k < m := by omega
        simp only [verifyPrefixAux, hm, ↓reduceDIte]
        rw [Array.getElem_push_lt (by
          rw [verifyPrefixAux_size encodePoly evalPoly tr label polys initialClaim (Nat.le_of_lt hm)]
          exact hk_lt_m)]
        exact ih hk_lt_m (Nat.le_of_lt hm)

private theorem verifyRoundsAux_eq_verifyPrefixAux {P : Type}
    (encodePoly : P → Array F) (evalPoly : P → F → F → F)
    (tr : ByteTranscript) (label : String) (polys : Array P) (initialClaim : F)
    (j : Nat) (hj : j ≤ polys.size) :
    let st := verifyPrefixAux encodePoly evalPoly tr label polys initialClaim j
    verifyRoundsAux encodePoly evalPoly label polys j st.2.1 st.1 st.2.2 =
      verifyPrefixAux encodePoly evalPoly tr label polys initialClaim polys.size := by
  generalize hn : polys.size - j = n
  induction n generalizing j with
  | zero =>
      have heq : j = polys.size := by omega
      subst heq
      dsimp only
      rw [verifyRoundsAux]
      simp only [Nat.lt_irrefl, ↓reduceDIte]
  | succ m ih =>
      have hj_lt : j < polys.size := by omega
      dsimp only
      rw [verifyRoundsAux]
      simp only [hj_lt, ↓reduceDIte]
      have hnext : verifyPrefixAux encodePoly evalPoly tr label polys initialClaim (j + 1) =
          let st := verifyPrefixAux encodePoly evalPoly tr label polys initialClaim j
          let step := verifyStepAux encodePoly evalPoly label j (polys[j]'hj_lt) st.2.1 st.2.2
          (st.1.push step.1, step.2.1, step.2.2) := by
        simp only [verifyPrefixAux, hj_lt, ↓reduceDIte, verifyStepAux]
      have ih_app := ih (j + 1) (by omega) (by omega)
      dsimp only at ih_app
      rw [hnext] at ih_app
      exact ih_app

/-- Single round step of `Sumcheck.verifyDeg2`. -/
abbrev verifyStepDeg2 (label : String) (j : Nat) (p : UniPolyDeg2 F) (claim : F)
    (tr : ByteTranscript) : F × F × ByteTranscript :=
  verifyStepAux (fun q => #[q.c0, q.c2]) UniPolyDeg2.eval label j p claim tr

/-- Replay the first `j` rounds of `Sumcheck.verifyDeg2`. -/
abbrev verifyPrefixDeg2 (tr : ByteTranscript) (label : String) (polys : Array (UniPolyDeg2 F))
    (initialClaim : F) (j : Nat) : Array F × F × ByteTranscript :=
  verifyPrefixAux (fun q => #[q.c0, q.c2]) UniPolyDeg2.eval tr label polys initialClaim j

/-- Single round step of `Sumcheck.verifyDeg3`. -/
abbrev verifyStepDeg3 (label : String) (j : Nat) (p : UniPolyDeg3 F) (claim : F)
    (tr : ByteTranscript) : F × F × ByteTranscript :=
  verifyStepAux (fun q => #[q.c0, q.c2, q.c3]) UniPolyDeg3.eval label j p claim tr

/-- Replay the first `j` rounds of `Sumcheck.verifyDeg3`. -/
abbrev verifyPrefixDeg3 (tr : ByteTranscript) (label : String) (polys : Array (UniPolyDeg3 F))
    (initialClaim : F) (j : Nat) : Array F × F × ByteTranscript :=
  verifyPrefixAux (fun q => #[q.c0, q.c2, q.c3]) UniPolyDeg3.eval tr label polys initialClaim j

/-- Exact acceptance characterization for `Sumcheck.verifyDeg2`. -/
theorem verifyDeg2_eq_ok_iff (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (proof : SumcheckProofDeg2 F)
    (rs : Array F) (finalEval : F) (tr' : ByteTranscript) :
    Sumcheck.verifyDeg2 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr') ↔
      proof.polys.size = numRounds ∧
        (rs, finalEval, tr') = verifyPrefixDeg2 tr label proof.polys initialClaim numRounds := by
  unfold Sumcheck.verifyDeg2
  by_cases hsz : proof.polys.size = numRounds
  · have hne : (proof.polys.size != numRounds) = false := by simp [hsz]
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, hsz, true_and]
    have hemp : Array.emptyWithCapacity (α := F) numRounds = #[] :=
      Array.eq_empty_of_size_eq_zero (by simp)
    rw [hemp]
    have hrep := verifyRoundsAux_eq_verifyPrefixAux
      (fun q : UniPolyDeg2 F => #[q.c0, q.c2]) UniPolyDeg2.eval
      tr label proof.polys initialClaim 0 (Nat.zero_le _)
    simp only [verifyPrefixAux, hsz] at hrep
    rw [hrep]
    exact eq_comm
  · have hne : (proof.polys.size != numRounds) = true := by simp [hsz]
    rw [hne]
    simp only [↓reduceIte, hsz, false_and, iff_false]
    intro h; cases h

/-- Exact acceptance characterization for `Sumcheck.verifyDeg3`. -/
theorem verifyDeg3_eq_ok_iff (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (proof : SumcheckProofDeg3 F)
    (rs : Array F) (finalEval : F) (tr' : ByteTranscript) :
    Sumcheck.verifyDeg3 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr') ↔
      proof.polys.size = numRounds ∧
        (rs, finalEval, tr') = verifyPrefixDeg3 tr label proof.polys initialClaim numRounds := by
  unfold Sumcheck.verifyDeg3
  by_cases hsz : proof.polys.size = numRounds
  · have hne : (proof.polys.size != numRounds) = false := by simp [hsz]
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, hsz, true_and]
    have hemp : Array.emptyWithCapacity (α := F) numRounds = #[] :=
      Array.eq_empty_of_size_eq_zero (by simp)
    rw [hemp]
    have hrep := verifyRoundsAux_eq_verifyPrefixAux
      (fun q : UniPolyDeg3 F => #[q.c0, q.c2, q.c3]) UniPolyDeg3.eval
      tr label proof.polys initialClaim 0 (Nat.zero_le _)
    simp only [verifyPrefixAux, hsz] at hrep
    rw [hrep]
    exact eq_comm
  · have hne : (proof.polys.size != numRounds) = true := by simp [hsz]
    rw [hne]
    simp only [↓reduceIte, hsz, false_and, iff_false]
    intro h; cases h

theorem verifyDeg2_rs_size (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (proof : SumcheckProofDeg2 F)
    (rs : Array F) (finalEval : F) (tr' : ByteTranscript)
    (hok : Sumcheck.verifyDeg2 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr')) :
    rs.size = numRounds := by
  rcases (verifyDeg2_eq_ok_iff tr label numRounds initialClaim proof rs finalEval tr').mp hok with
    ⟨hsz, heq⟩
  have h1 := congrArg Prod.fst heq
  dsimp only at h1
  rw [h1]
  exact verifyPrefixAux_size _ _ _ _ _ _ (by omega)

theorem verifyDeg3_rs_size (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (proof : SumcheckProofDeg3 F)
    (rs : Array F) (finalEval : F) (tr' : ByteTranscript)
    (hok : Sumcheck.verifyDeg3 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr')) :
    rs.size = numRounds := by
  rcases (verifyDeg3_eq_ok_iff tr label numRounds initialClaim proof rs finalEval tr').mp hok with
    ⟨hsz, heq⟩
  have h1 := congrArg Prod.fst heq
  dsimp only at h1
  rw [h1]
  exact verifyPrefixAux_size _ _ _ _ _ _ (by omega)

end VerifySpec

end Sumcheck

/-! ## Section 5: Round Polynomials, Folding Invariants & Prover Completeness -/

section RoundPolynomials

variable {F : Type} [FieldModel F]

/-- Linear univariate polynomial `v0 + (v1 - v0) * X` interpolating `0 ↦ v0`, `1 ↦ v1`. -/
noncomputable def linearPoly (v0 v1 : F) : Polynomial F :=
  C v0 + C (v1 - v0) * X

theorem linearPoly_natDegree_le (v0 v1 : F) : (linearPoly v0 v1).natDegree ≤ 1 := by
  unfold linearPoly
  refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
  exact le_trans (natDegree_C_mul_le _ _) (by simp)

@[simp] theorem linearPoly_eval (v0 v1 x : F) :
    (linearPoly v0 v1).eval x = (1 - x) * v0 + x * v1 := by
  dsimp only [linearPoly]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

/-- True partial-sum degree-2 univariate polynomial for `proveProductDeg2` round `half`. -/
noncomputable def productRoundPoly (a b : Array F) (half : Nat) : Polynomial F :=
  ∑ k ∈ Finset.range half,
    linearPoly (a.getD k 0) (a.getD (k + half) 0) *
    linearPoly (b.getD k 0) (b.getD (k + half) 0)

/-- True partial-sum degree-2 univariate polynomial for `proveBatchDeg2` round `half`. -/
noncomputable def batchRoundPoly (w e bW bE : Array F) (beta : F) (half : Nat) : Polynomial F :=
  ∑ k ∈ Finset.range half,
    (linearPoly (w.getD k 0) (w.getD (k + half) 0) *
      linearPoly (bW.getD k 0) (bW.getD (k + half) 0) +
     C beta * (linearPoly (e.getD k 0) (e.getD (k + half) 0) *
      linearPoly (bE.getD k 0) (bE.getD (k + half) 0)))

/-- True partial-sum degree-3 univariate polynomial for `proveOuterDeg3` round `half`. -/
noncomputable def outerRoundPoly (eqTau az bz cz e : Array F) (u : F) (half : Nat) : Polynomial F :=
  ∑ k ∈ Finset.range half,
    linearPoly (eqTau.getD k 0) (eqTau.getD (k + half) 0) *
      (linearPoly (az.getD k 0) (az.getD (k + half) 0) *
        linearPoly (bz.getD k 0) (bz.getD (k + half) 0) -
       C u * linearPoly (cz.getD k 0) (cz.getD (k + half) 0) -
       linearPoly (e.getD k 0) (e.getD (k + half) 0))

theorem productRoundPoly_natDegree_le (a b : Array F) (half : Nat) :
    (productRoundPoly a b half).natDegree ≤ 2 := by
  unfold productRoundPoly
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine le_trans (natDegree_mul_le) ?_
  have h1 := linearPoly_natDegree_le (a.getD k 0) (a.getD (k + half) 0)
  have h2 := linearPoly_natDegree_le (b.getD k 0) (b.getD (k + half) 0)
  omega

theorem batchRoundPoly_natDegree_le (w e bW bE : Array F) (beta : F) (half : Nat) :
    (batchRoundPoly w e bW bE beta half).natDegree ≤ 2 := by
  unfold batchRoundPoly
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans natDegree_mul_le ?_
    have h1 := linearPoly_natDegree_le (w.getD k 0) (w.getD (k + half) 0)
    have h2 := linearPoly_natDegree_le (bW.getD k 0) (bW.getD (k + half) 0)
    omega
  · refine le_trans (natDegree_C_mul_le _ _) (le_trans natDegree_mul_le ?_)
    have h1 := linearPoly_natDegree_le (e.getD k 0) (e.getD (k + half) 0)
    have h2 := linearPoly_natDegree_le (bE.getD k 0) (bE.getD (k + half) 0)
    omega

theorem outerRoundPoly_natDegree_le (eqTau az bz cz e : Array F) (u : F) (half : Nat) :
    (outerRoundPoly eqTau az bz cz e u half).natDegree ≤ 3 := by
  unfold outerRoundPoly
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine le_trans natDegree_mul_le ?_
  have hq := linearPoly_natDegree_le (eqTau.getD k 0) (eqTau.getD (k + half) 0)
  have ha := linearPoly_natDegree_le (az.getD k 0) (az.getD (k + half) 0)
  have hb := linearPoly_natDegree_le (bz.getD k 0) (bz.getD (k + half) 0)
  have hc := linearPoly_natDegree_le (cz.getD k 0) (cz.getD (k + half) 0)
  have he := linearPoly_natDegree_le (e.getD k 0) (e.getD (k + half) 0)
  have hinner : (linearPoly (az.getD k 0) (az.getD (k + half) 0) *
        linearPoly (bz.getD k 0) (bz.getD (k + half) 0) -
       C u * linearPoly (cz.getD k 0) (cz.getD (k + half) 0) -
       linearPoly (e.getD k 0) (e.getD (k + half) 0)).natDegree ≤ 2 := by
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ (le_trans he (by omega)))
    refine le_trans (natDegree_sub_le _ _) (max_le (le_trans natDegree_mul_le (by omega)) ?_)
    exact le_trans (natDegree_C_mul_le _ _) (by omega)
  omega

/-- Algebraic table-sum functional matching `batchRoundPoly`. -/
def batchSumOf (w e bW bE : Array F) (beta : F) (n : Nat) : F :=
  ∑ k ∈ Finset.range n, (w.getD k 0 * bW.getD k 0 + beta * (e.getD k 0 * bE.getD k 0))

/-- Algebraic table-sum functional matching `outerRoundPoly`. -/
def outerSumOf (eqTau az bz cz e : Array F) (u : F) (n : Nat) : F :=
  ∑ k ∈ Finset.range n, eqTau.getD k 0 * (az.getD k 0 * bz.getD k 0 - u * cz.getD k 0 - e.getD k 0)

theorem batchSumOf_eq_innerProd (w e bW bE : Array F) (beta : F) (n : Nat)
    (hw : w.size = n) (he : e.size = n) (hbW : bW.size = n) (hbE : bE.size = n) :
    batchSumOf w e bW bE beta n = MLE.innerProd w bW + beta * MLE.innerProd e bE := by
  unfold batchSumOf
  rw [MLE.innerProd_eq_sum_range, MLE.innerProd_eq_sum_range, hw, hbW, he, hbE, min_self]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem bindFirst_getD_eq {v : Array F} {half : Nat} (hv : v.size = 2 * half)
    (r : F) {k : Nat} (hk : k < half) :
    (MLE.bindFirst v r).getD k 0 = (1 - r) * v.getD k 0 + r * v.getD (k + half) 0 := by
  have hbf_sz : (MLE.bindFirst v r).size = half := by simp [hv]
  have h1 : k < half := hk
  have h2 : k < v.size := by omega
  have h3 : k + half < v.size := by omega
  rw [array_getD_lt _ 0 (by omega), array_getD_lt v 0 h2, array_getD_lt v 0 h3]
  have hget := MLE.bindFirst_getElem v r (j := k) (by omega)
  have hhalf : v.size / 2 = half := by omega
  simp only [hhalf] at hget
  exact hget

private theorem sum_range_double {f : Nat → F} (half : Nat) :
    (∑ k ∈ Finset.range half, f k) + (∑ k ∈ Finset.range half, f (k + half)) =
      ∑ k ∈ Finset.range (2 * half), f k := by
  rw [two_mul, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.add_comm k half]

theorem productRoundPoly_eval_zero_add_one (a b : Array F) (half : Nat)
    (ha : a.size = 2 * half) (hb : b.size = 2 * half) :
    (productRoundPoly a b half).eval 0 + (productRoundPoly a b half).eval 1 = MLE.innerProd a b := by
  unfold productRoundPoly
  rw [eval_finsetSum, eval_finsetSum]
  simp only [eval_mul, linearPoly_eval]
  have h0 : ∑ k ∈ Finset.range half,
      ((1 - (0 : F)) * a.getD k 0 + 0 * a.getD (k + half) 0) *
      ((1 - (0 : F)) * b.getD k 0 + 0 * b.getD (k + half) 0) =
      ∑ k ∈ Finset.range half, a.getD k 0 * b.getD k 0 := by
    refine Finset.sum_congr rfl fun k _ => by ring
  have h1 : ∑ k ∈ Finset.range half,
      ((1 - (1 : F)) * a.getD k 0 + 1 * a.getD (k + half) 0) *
      ((1 - (1 : F)) * b.getD k 0 + 1 * b.getD (k + half) 0) =
      ∑ k ∈ Finset.range half, a.getD (k + half) 0 * b.getD (k + half) 0 := by
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h0, h1, sum_range_double, MLE.innerProd_eq_sum_range, ha, hb, min_self]

theorem productRoundPoly_eval (a b : Array F) (half : Nat)
    (ha : a.size = 2 * half) (hb : b.size = 2 * half) (r : F) :
    (productRoundPoly a b half).eval r = MLE.innerProd (MLE.bindFirst a r) (MLE.bindFirst b r) := by
  unfold productRoundPoly
  rw [eval_finsetSum]
  simp only [eval_mul, linearPoly_eval]
  rw [MLE.innerProd_eq_sum_range]
  have hmin : min (MLE.bindFirst a r).size (MLE.bindFirst b r).size = half := by simp [ha, hb]
  rw [hmin]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  rw [bindFirst_getD_eq ha r hk, bindFirst_getD_eq hb r hk]

theorem batchRoundPoly_eval_zero_add_one (w e bW bE : Array F) (beta : F) (half : Nat) :
    (batchRoundPoly w e bW bE beta half).eval 0 + (batchRoundPoly w e bW bE beta half).eval 1 =
      batchSumOf w e bW bE beta (2 * half) := by
  unfold batchRoundPoly batchSumOf
  rw [eval_finsetSum, eval_finsetSum]
  simp only [eval_add, eval_mul, eval_C, linearPoly_eval]
  have h0 : ∑ k ∈ Finset.range half,
      (((1 - (0 : F)) * w.getD k 0 + 0 * w.getD (k + half) 0) *
        ((1 - (0 : F)) * bW.getD k 0 + 0 * bW.getD (k + half) 0) +
       beta * (((1 - (0 : F)) * e.getD k 0 + 0 * e.getD (k + half) 0) *
        ((1 - (0 : F)) * bE.getD k 0 + 0 * bE.getD (k + half) 0))) =
      ∑ k ∈ Finset.range half, (w.getD k 0 * bW.getD k 0 + beta * (e.getD k 0 * bE.getD k 0)) := by
    refine Finset.sum_congr rfl fun k _ => by ring
  have h1 : ∑ k ∈ Finset.range half,
      (((1 - (1 : F)) * w.getD k 0 + 1 * w.getD (k + half) 0) *
        ((1 - (1 : F)) * bW.getD k 0 + 1 * bW.getD (k + half) 0) +
       beta * (((1 - (1 : F)) * e.getD k 0 + 1 * e.getD (k + half) 0) *
        ((1 - (1 : F)) * bE.getD k 0 + 1 * bE.getD (k + half) 0))) =
      ∑ k ∈ Finset.range half,
        (w.getD (k + half) 0 * bW.getD (k + half) 0 + beta * (e.getD (k + half) 0 * bE.getD (k + half) 0)) := by
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h0, h1, sum_range_double]

theorem batchRoundPoly_eval (w e bW bE : Array F) (beta : F) (half : Nat)
    (hw : w.size = 2 * half) (he : e.size = 2 * half)
    (hbW : bW.size = 2 * half) (hbE : bE.size = 2 * half) (r : F) :
    (batchRoundPoly w e bW bE beta half).eval r =
      batchSumOf (MLE.bindFirst w r) (MLE.bindFirst e r)
        (MLE.bindFirst bW r) (MLE.bindFirst bE r) beta half := by
  unfold batchRoundPoly batchSumOf
  rw [eval_finsetSum]
  simp only [eval_add, eval_mul, eval_C, linearPoly_eval]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  rw [bindFirst_getD_eq hw r hk, bindFirst_getD_eq hbW r hk,
    bindFirst_getD_eq he r hk, bindFirst_getD_eq hbE r hk]

theorem outerRoundPoly_eval_zero_add_one (eqTau az bz cz e : Array F) (u : F) (half : Nat) :
    (outerRoundPoly eqTau az bz cz e u half).eval 0 +
      (outerRoundPoly eqTau az bz cz e u half).eval 1 =
      outerSumOf eqTau az bz cz e u (2 * half) := by
  unfold outerRoundPoly outerSumOf
  rw [eval_finsetSum, eval_finsetSum]
  simp only [eval_mul, eval_sub, eval_C, linearPoly_eval]
  have h0 : ∑ k ∈ Finset.range half,
      ((1 - (0 : F)) * eqTau.getD k 0 + 0 * eqTau.getD (k + half) 0) *
      (((1 - (0 : F)) * az.getD k 0 + 0 * az.getD (k + half) 0) *
        ((1 - (0 : F)) * bz.getD k 0 + 0 * bz.getD (k + half) 0) -
       u * ((1 - (0 : F)) * cz.getD k 0 + 0 * cz.getD (k + half) 0) -
       ((1 - (0 : F)) * e.getD k 0 + 0 * e.getD (k + half) 0)) =
      ∑ k ∈ Finset.range half,
        eqTau.getD k 0 * (az.getD k 0 * bz.getD k 0 - u * cz.getD k 0 - e.getD k 0) := by
    refine Finset.sum_congr rfl fun k _ => by ring
  have h1 : ∑ k ∈ Finset.range half,
      ((1 - (1 : F)) * eqTau.getD k 0 + 1 * eqTau.getD (k + half) 0) *
      (((1 - (1 : F)) * az.getD k 0 + 1 * az.getD (k + half) 0) *
        ((1 - (1 : F)) * bz.getD k 0 + 1 * bz.getD (k + half) 0) -
       u * ((1 - (1 : F)) * cz.getD k 0 + 1 * cz.getD (k + half) 0) -
       ((1 - (1 : F)) * e.getD k 0 + 1 * e.getD (k + half) 0)) =
      ∑ k ∈ Finset.range half,
        eqTau.getD (k + half) 0 *
          (az.getD (k + half) 0 * bz.getD (k + half) 0 -
           u * cz.getD (k + half) 0 - e.getD (k + half) 0) := by
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h0, h1, sum_range_double]

theorem outerRoundPoly_eval (eqTau az bz cz e : Array F) (u : F) (half : Nat)
    (hq : eqTau.size = 2 * half) (ha : az.size = 2 * half) (hb : bz.size = 2 * half)
    (hc : cz.size = 2 * half) (he : e.size = 2 * half) (r : F) :
    (outerRoundPoly eqTau az bz cz e u half).eval r =
      outerSumOf (MLE.bindFirst eqTau r) (MLE.bindFirst az r) (MLE.bindFirst bz r)
        (MLE.bindFirst cz r) (MLE.bindFirst e r) u half := by
  unfold outerRoundPoly outerSumOf
  rw [eval_finsetSum]
  simp only [eval_mul, eval_sub, eval_C, linearPoly_eval]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  rw [bindFirst_getD_eq hq r hk, bindFirst_getD_eq ha r hk, bindFirst_getD_eq hb r hk,
    bindFirst_getD_eq hc r hk, bindFirst_getD_eq he r hk]

end RoundPolynomials

section RoundEvalsEquiv

variable {F : Type} [FieldModel F]

private theorem productRoundEvals_eq (a b : Array F) (half : Nat)
    (ha : 2 * half ≤ a.size) (hb : 2 * half ≤ b.size) (i : Nat) (y0 y1 y2 : F) :
    Sumcheck.productRoundEvals a b half i y0 y1 y2 =
      (y0 + ∑ k ∈ Finset.Ico i half, a.getD k 0 * b.getD k 0,
       y1 + ∑ k ∈ Finset.Ico i half, a.getD (k + half) 0 * b.getD (k + half) 0,
       y2 + ∑ k ∈ Finset.Ico i half,
         (2 * a.getD (k + half) 0 - a.getD k 0) *
         (2 * b.getD (k + half) 0 - b.getD k 0)) := by
  generalize hn : half - i = n
  induction n generalizing i y0 y1 y2 with
  | zero =>
      have hi : ¬ i < half := by omega
      rw [Sumcheck.productRoundEvals]
      simp only [hi, ↓reduceDIte, Finset.Ico_eq_empty_of_le (Nat.le_of_not_lt hi),
        Finset.sum_empty, add_zero]
  | succ m ih =>
      have hi : i < half := by omega
      have hbd : i + half < a.size ∧ i + half < b.size := ⟨by omega, by omega⟩
      rw [Sumcheck.productRoundEvals]
      simp only [hi, hbd, ↓reduceDIte, and_self]
      rw [ih (i + 1) _ _ _ (by omega)]
      have hico : Finset.Ico i half = insert i (Finset.Ico (i + 1) half) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      rw [array_getD_lt a 0 (by omega), array_getD_lt a 0 (by omega),
        array_getD_lt b 0 (by omega), array_getD_lt b 0 (by omega)]
      ext <;> dsimp only <;> ring

private theorem productRoundEvals_eq_poly (a b : Array F) (half : Nat)
    (ha : 2 * half ≤ a.size) (hb : 2 * half ≤ b.size) :
    let p := Sumcheck.productRoundEvals a b half 0 0 0 0
    let g := productRoundPoly a b half
    p.1 = g.eval 0 ∧ p.2.1 = g.eval 1 ∧ p.2.2 = g.eval 2 := by
  rw [productRoundEvals_eq a b half ha hb 0 0 0 0]
  dsimp only [productRoundPoly]
  rw [Nat.Ico_zero_eq_range, eval_finsetSum, eval_finsetSum, eval_finsetSum]
  simp only [zero_add, eval_mul, linearPoly_eval]
  refine ⟨Finset.sum_congr rfl fun k _ => by ring,
    Finset.sum_congr rfl fun k _ => by ring,
    Finset.sum_congr rfl fun k _ => by ring⟩

private theorem batchRoundEvals_eq (w e bW bE : Array F) (beta : F) (half : Nat)
    (hw : 2 * half ≤ w.size) (he : 2 * half ≤ e.size)
    (hbW : 2 * half ≤ bW.size) (hbE : 2 * half ≤ bE.size)
    (i : Nat) (y0 y1 y2 : F) :
    Sumcheck.batchRoundEvals w e bW bE beta half i y0 y1 y2 =
      (y0 + ∑ k ∈ Finset.Ico i half, (w.getD k 0 * bW.getD k 0 + beta * (e.getD k 0 * bE.getD k 0)),
       y1 + ∑ k ∈ Finset.Ico i half,
         (w.getD (k + half) 0 * bW.getD (k + half) 0 +
          beta * (e.getD (k + half) 0 * bE.getD (k + half) 0)),
       y2 + ∑ k ∈ Finset.Ico i half,
         ((2 * w.getD (k + half) 0 - w.getD k 0) * (2 * bW.getD (k + half) 0 - bW.getD k 0) +
          beta * ((2 * e.getD (k + half) 0 - e.getD k 0) *
            (2 * bE.getD (k + half) 0 - bE.getD k 0)))) := by
  generalize hn : half - i = n
  induction n generalizing i y0 y1 y2 with
  | zero =>
      have hi : ¬ i < half := by omega
      rw [Sumcheck.batchRoundEvals]
      simp only [hi, ↓reduceDIte, Finset.Ico_eq_empty_of_le (Nat.le_of_not_lt hi),
        Finset.sum_empty, add_zero]
  | succ m ih =>
      have hi : i < half := by omega
      have hbd : i + half < w.size ∧ i + half < e.size ∧
          i + half < bW.size ∧ i + half < bE.size :=
        ⟨by omega, by omega, by omega, by omega⟩
      rw [Sumcheck.batchRoundEvals]
      simp only [hi, hbd, ↓reduceDIte, and_self]
      rw [ih (i + 1) _ _ _ (by omega)]
      have hico : Finset.Ico i half = insert i (Finset.Ico (i + 1) half) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      rw [array_getD_lt w 0 (by omega), array_getD_lt w 0 (by omega),
        array_getD_lt e 0 (by omega), array_getD_lt e 0 (by omega),
        array_getD_lt bW 0 (by omega), array_getD_lt bW 0 (by omega),
        array_getD_lt bE 0 (by omega), array_getD_lt bE 0 (by omega)]
      ext <;> dsimp only <;> ring

private theorem batchRoundEvals_eq_poly (w e bW bE : Array F) (beta : F) (half : Nat)
    (hw : 2 * half ≤ w.size) (he : 2 * half ≤ e.size)
    (hbW : 2 * half ≤ bW.size) (hbE : 2 * half ≤ bE.size) :
    let p := Sumcheck.batchRoundEvals w e bW bE beta half 0 0 0 0
    let g := batchRoundPoly w e bW bE beta half
    p.1 = g.eval 0 ∧ p.2.1 = g.eval 1 ∧ p.2.2 = g.eval 2 := by
  rw [batchRoundEvals_eq w e bW bE beta half hw he hbW hbE 0 0 0 0]
  dsimp only [batchRoundPoly]
  rw [Nat.Ico_zero_eq_range, eval_finsetSum, eval_finsetSum, eval_finsetSum]
  simp only [zero_add, eval_add, eval_mul, eval_C, linearPoly_eval]
  refine ⟨Finset.sum_congr rfl fun k _ => by ring,
    Finset.sum_congr rfl fun k _ => by ring,
    Finset.sum_congr rfl fun k _ => by ring⟩

private theorem outerRoundEvals_eq (eqTau az bz cz e : Array F) (u : F) (half : Nat)
    (hq : 2 * half ≤ eqTau.size) (ha : 2 * half ≤ az.size) (hb : 2 * half ≤ bz.size)
    (hc : 2 * half ≤ cz.size) (he : 2 * half ≤ e.size)
    (i : Nat) (y0 y1 y2 y3 : F) :
    Sumcheck.outerRoundEvals eqTau az bz cz e u half i y0 y1 y2 y3 =
      (y0 + ∑ k ∈ Finset.Ico i half,
         eqTau.getD k 0 * (az.getD k 0 * bz.getD k 0 - u * cz.getD k 0 - e.getD k 0),
       y1 + ∑ k ∈ Finset.Ico i half,
         eqTau.getD (k + half) 0 *
           (az.getD (k + half) 0 * bz.getD (k + half) 0 -
            u * cz.getD (k + half) 0 - e.getD (k + half) 0),
       y2 + ∑ k ∈ Finset.Ico i half,
         (2 * eqTau.getD (k + half) 0 - eqTau.getD k 0) *
           ((2 * az.getD (k + half) 0 - az.getD k 0) *
            (2 * bz.getD (k + half) 0 - bz.getD k 0) -
            u * (2 * cz.getD (k + half) 0 - cz.getD k 0) -
            (2 * e.getD (k + half) 0 - e.getD k 0)),
       y3 + ∑ k ∈ Finset.Ico i half,
         (3 * eqTau.getD (k + half) 0 - 2 * eqTau.getD k 0) *
           ((3 * az.getD (k + half) 0 - 2 * az.getD k 0) *
            (3 * bz.getD (k + half) 0 - 2 * bz.getD k 0) -
            u * (3 * cz.getD (k + half) 0 - 2 * cz.getD k 0) -
            (3 * e.getD (k + half) 0 - 2 * e.getD k 0))) := by
  generalize hn : half - i = n
  induction n generalizing i y0 y1 y2 y3 with
  | zero =>
      have hi : ¬ i < half := by omega
      rw [Sumcheck.outerRoundEvals]
      simp only [hi, ↓reduceDIte, Finset.Ico_eq_empty_of_le (Nat.le_of_not_lt hi),
        Finset.sum_empty, add_zero]
  | succ m ih =>
      have hi : i < half := by omega
      have hbd : i + half < eqTau.size ∧ i + half < az.size ∧
          i + half < bz.size ∧ i + half < cz.size ∧ i + half < e.size :=
        ⟨by omega, by omega, by omega, by omega, by omega⟩
      rw [Sumcheck.outerRoundEvals]
      simp only [hi, hbd, ↓reduceDIte, and_self]
      rw [ih (i + 1) _ _ _ _ (by omega)]
      have hico : Finset.Ico i half = insert i (Finset.Ico (i + 1) half) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      rw [array_getD_lt eqTau 0 (by omega), array_getD_lt eqTau 0 (by omega),
        array_getD_lt az 0 (by omega), array_getD_lt az 0 (by omega),
        array_getD_lt bz 0 (by omega), array_getD_lt bz 0 (by omega),
        array_getD_lt cz 0 (by omega), array_getD_lt cz 0 (by omega),
        array_getD_lt e 0 (by omega), array_getD_lt e 0 (by omega)]
      ext <;> dsimp only <;> ring

private theorem outerRoundEvals_eq_poly (eqTau az bz cz e : Array F) (u : F) (half : Nat)
    (hq : 2 * half ≤ eqTau.size) (ha : 2 * half ≤ az.size) (hb : 2 * half ≤ bz.size)
    (hc : 2 * half ≤ cz.size) (he : 2 * half ≤ e.size) :
    let p := Sumcheck.outerRoundEvals eqTau az bz cz e u half 0 0 0 0 0
    let g := outerRoundPoly eqTau az bz cz e u half
    p.1 = g.eval 0 ∧ p.2.1 = g.eval 1 ∧ p.2.2.1 = g.eval 2 ∧ p.2.2.2 = g.eval 3 := by
  rw [outerRoundEvals_eq eqTau az bz cz e u half hq ha hb hc he 0 0 0 0 0]
  dsimp only [outerRoundPoly]
  rw [Nat.Ico_zero_eq_range, eval_finsetSum, eval_finsetSum, eval_finsetSum, eval_finsetSum]
  simp only [zero_add, eval_mul, eval_sub, eval_C, linearPoly_eval]
  refine ⟨Finset.sum_congr rfl fun k _ => by ring,
    Finset.sum_congr rfl fun k _ => by ring,
    Finset.sum_congr rfl fun k _ => by ring,
    Finset.sum_congr rfl fun k _ => by ring⟩

end RoundEvalsEquiv

namespace Sumcheck

section GenericProveVerify

set_option linter.overlappingInstances false

variable {F : Type} [FieldModel F] [tf : TranscriptField F]

omit [FieldModel F] in
/-- Shared completeness and verifier-replay invariant for `Sumcheck.proveRoundsAux`. -/
private theorem proveRoundsAux_complete_aux {P S : Type}
    (fnName : String)
    (checkSize : S → Nat → Bool)
    (roundPoly : S → Nat → P)
    (encodePoly : P → Array F)
    (evalPoly : P → F → F → F)
    (bindState : S → F → S)
    (validState : S → Nat → Prop)
    (stateClaim : S → F)
    (stateEvalAt : S → Array F → F)
    (invPred : S → S → Array F → Prop)
    (hCheck : ∀ st k, validState st (k + 1) → checkSize st (2 * 2 ^ k) = true)
    (hBind : ∀ st k rj, validState st (k + 1) → validState (bindState st rj) k)
    (hStep : ∀ st k rj, validState st (k + 1) →
      evalPoly (roundPoly st (2 ^ k)) (stateClaim st) rj = stateClaim (bindState st rj))
    (hEvalBase : ∀ st, validState st 0 → stateEvalAt st #[] = stateClaim st)
    (hEvalStep : ∀ st k rj rTail, validState st (k + 1) → rTail.size = k →
      stateEvalAt (bindState st rj) rTail = stateEvalAt st (#[rj] ++ rTail))
    (hInvBase : ∀ st, validState st 0 → invPred st st #[])
    (hInvStep : ∀ st stEnd k rj rTail, validState st (k + 1) → rTail.size = k →
      invPred (bindState st rj) stEnd rTail → invPred st stEnd (#[rj] ++ rTail))
    (label : String) (numRounds j : Nat) (hj : j ≤ numRounds)
    (tr : ByteTranscript) (state : S) (polysAcc : Array P) (rsAcc : Array F)
    (hValid : validState state (numRounds - j))
    (hpSz : polysAcc.size = j) (hrSz : rsAcc.size = j) :
    ∃ polysOut rsOut stateFinal trOut,
      proveRoundsAux fnName checkSize roundPoly encodePoly bindState
          label numRounds j tr state polysAcc rsAcc =
        .ok (polysOut, rsOut, stateFinal, trOut) ∧
      polysOut.size = numRounds ∧
      rsOut.size = numRounds ∧
      validState stateFinal 0 ∧
      invPred state stateFinal (rsOut.extract j rsOut.size) ∧
      (∀ k, (hk : k < j) → ∀ (h1 : k < polysOut.size) (h2 : k < rsOut.size),
        polysOut[k]'h1 = polysAcc[k]'(by rw [hpSz]; exact hk) ∧
        rsOut[k]'h2 = rsAcc[k]'(by rw [hrSz]; exact hk)) ∧
      verifyRoundsAux encodePoly evalPoly label polysOut j (stateClaim state) rsAcc tr =
        (rsOut, stateEvalAt state (rsOut.extract j rsOut.size), trOut) := by
  generalize hn : numRounds - j = n
  induction n generalizing j tr state polysAcc rsAcc with
  | zero =>
      have heq : j = numRounds := by omega
      subst heq
      rw [proveRoundsAux]
      simp only [Nat.lt_irrefl, ↓reduceDIte, pure, Except.pure]
      have hext : rsAcc.extract j rsAcc.size = #[] :=
        Array.eq_empty_of_size_eq_zero (by simp [hrSz])
      have hv0 : validState state 0 := by simpa using hValid
      refine ⟨polysAcc, rsAcc, state, tr, rfl, hpSz, hrSz, hv0, ?_, ?_, ?_⟩
      · rw [hext]; exact hInvBase state hv0
      · intro k hk h1 h2; exact ⟨rfl, rfl⟩
      · rw [verifyRoundsAux]
        simp only [hpSz, Nat.lt_irrefl, ↓reduceDIte]
        rw [hext, hEvalBase state hv0]
  | succ m ih =>
      have hj_lt : j < numRounds := by omega
      have hrem : numRounds - j = m + 1 := hn
      have hkm : numRounds - 1 - j = m := by omega
      have hvalid_succ : validState state (m + 1) := by rwa [← hrem]
      have hchk := hCheck state m hvalid_succ
      rw [proveRoundsAux]
      simp only [hj_lt, ↓reduceDIte]
      have hnot_chk : (!(checkSize state (2 * 2 ^ (numRounds - 1 - j)))) = false := by
        rw [hkm, hchk]; rfl
      simp only [hnot_chk, Bool.false_eq_true, ↓reduceIte]
      set half := 2 ^ (numRounds - 1 - j)
      set poly := roundPoly state half
      set rLabel := roundLabel label j
      set tr1 := TranscriptField.absorbArray tr rLabel (encodePoly poly)
      set sq := TranscriptField.squeeze (F := F) tr1 rLabel
      set rj := sq.1
      set tr2 := sq.2
      set state' := bindState state rj
      have hvalid' : validState state' (numRounds - (j + 1)) := by
        rw [show numRounds - (j + 1) = m from by omega]
        exact hBind state m rj hvalid_succ
      obtain ⟨polysOut, rsOut, stateFinal, trOut, hok, hpOut, hrOut, hvf, hinv', hpref, hver⟩ :=
        ih (j + 1) (by omega) tr2 state' (polysAcc.push poly) (rsAcc.push rj)
          hvalid' (by simp [hpSz]) (by simp [hrSz]) (by omega)
      have hpj : polysOut[j]'(by omega) = poly := by
        have h := (hpref j (by omega) (by omega) (by omega)).1
        rw [h]
        have hidx : j = polysAcc.size := hpSz.symm
        simp only [hidx, Array.getElem_push_eq]
      have hrj : rsOut[j]'(by omega) = rj := by
        have h := (hpref j (by omega) (by omega) (by omega)).2
        rw [h]
        have hidx : j = rsAcc.size := hrSz.symm
        simp only [hidx, Array.getElem_push_eq]
      have hext_eq : rsOut.extract j rsOut.size = #[rj] ++ rsOut.extract (j + 1) rsOut.size := by
        rw [Array.ext_iff]
        refine ⟨by simp [hrOut]; omega, ?_⟩
        intro i hi1 hi2
        cases i with
        | zero => simp [hrj]
        | succ k =>
            rw [Array.getElem_append_right (by simp)]
            simp only [List.size_toArray, List.length_singleton, Array.getElem_extract]
            congr 1; omega
      have htail_sz : (rsOut.extract (j + 1) rsOut.size).size = m := by
        simp [hrOut]; omega
      refine ⟨polysOut, rsOut, stateFinal, trOut, hok, hpOut, hrOut, hvf, ?_, ?_, ?_⟩
      · rw [hext_eq]
        exact hInvStep state stateFinal m rj (rsOut.extract (j + 1) rsOut.size)
          hvalid_succ htail_sz hinv'
      · intro k hk h1 h2
        have hk1 : k < j + 1 := by omega
        have hpk := hpref k hk1 h1 h2
        rw [Array.getElem_push_lt (by rw [hpSz]; exact hk),
          Array.getElem_push_lt (by rw [hrSz]; exact hk)] at hpk
        exact hpk
      · rw [verifyRoundsAux]
        have hj_out : j < polysOut.size := by omega
        simp only [hj_out, ↓reduceDIte, hpj]
        change verifyRoundsAux encodePoly evalPoly label polysOut (j + 1)
            (evalPoly poly (stateClaim state) rj) (rsAcc.push rj) tr2 = _
        have hstep : evalPoly poly (stateClaim state) rj = stateClaim state' := by
          dsimp only [poly, half, state']
          rw [hkm]
          exact hStep state m rj hvalid_succ
        rw [hstep, hver, hext_eq,
          ← hEvalStep state m rj (rsOut.extract (j + 1) rsOut.size) hvalid_succ htail_sz]

end GenericProveVerify

section ProverCompleteness

set_option linter.overlappingInstances false

variable {F : Type} [FieldModel F] [tf : TranscriptField F] [hLaw : LawfulTranscriptField F]

/-- **Completeness of `Sumcheck.proveProductDeg2`**: for `a.size = b.size = 2 ^ numRounds`,
proving succeeds and produces `(proof, r, aFinal, bFinal, tr')` with `aFinal = MLE.eval a r`,
`bFinal = MLE.eval b r`, and `verifyDeg2` accepting initial claim `MLE.innerProd a b` and
returning `(r, aFinal * bFinal, tr')`. -/
theorem proveProductDeg2_complete (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (a b : Array F) (ha : a.size = 2 ^ numRounds) (hb : b.size = 2 ^ numRounds) :
    ∃ proof r aFinal bFinal tr',
      Sumcheck.proveProductDeg2 tr label numRounds a b =
        .ok (proof, r, aFinal, bFinal, tr') ∧
      proof.polys.size = numRounds ∧
      r.size = numRounds ∧
      aFinal = MLE.eval a r ∧
      bFinal = MLE.eval b r ∧
      Sumcheck.verifyDeg2 tr label numRounds (MLE.innerProd a b) proof =
        .ok (r, aFinal * bFinal, tr') := by
  revert hLaw
  cases tf with | @mk pf abs absArr sq sqNz inv2 inv6 =>
  intro hLaw
  have h2mul := hLaw.two_mul_inv2
  have h6mul := hLaw.six_mul_inv6
  have hpf := hLaw.primeField_eq
  dsimp only at hpf h2mul h6mul
  subst hpf
  let _instTF : TranscriptField F := ⟨abs, absArr, sq, sqNz, inv2, inv6⟩
  let _instLaw : LawfulTranscriptField F := ⟨rfl, h2mul, h6mul⟩
  let validState : Array F × Array F → Nat → Prop :=
    fun (ca, cb) k => ca.size = 2 ^ k ∧ cb.size = 2 ^ k
  let stateClaim : Array F × Array F → F :=
    fun (ca, cb) => MLE.innerProd ca cb
  let stateEvalAt : Array F × Array F → Array F → F :=
    fun (ca, cb) rs => MLE.eval ca rs * MLE.eval cb rs
  let invPred : Array F × Array F → Array F × Array F → Array F → Prop :=
    fun (ca, cb) (ea, eb) rTail =>
      ∃ h1 : 0 < ea.size, ∃ h2 : 0 < eb.size,
        ea[0]'h1 = MLE.eval ca rTail ∧ eb[0]'h2 = MLE.eval cb rTail
  obtain ⟨polysOut, rsOut, ⟨aFinal, bFinal⟩, trOut, hok, hpOut, hrOut, hvf, hinv, _, hver⟩ :=
    proveRoundsAux_complete_aux
      (F := F)
      (fnName := "Sumcheck.proveProductDeg2")
      (checkSize := fun (ca, cb) exp => ca.size == exp && cb.size == exp)
      (roundPoly := fun (ca, cb) half =>
        let (y0, y1, y2) := Sumcheck.productRoundEvals ca cb half 0 0 0 0
        UniPolyDeg2.fromEvals y0 y1 y2)
      (encodePoly := fun p => #[p.c0, p.c2])
      (evalPoly := UniPolyDeg2.eval)
      (bindState := fun (ca, cb) rj => (MLE.bindFirst ca rj, MLE.bindFirst cb rj))
      validState stateClaim stateEvalAt invPred
      (hCheck := fun (ca, cb) k ⟨hca, hcb⟩ => by simp [hca, hcb, Nat.pow_succ'])
      (hBind := fun (ca, cb) k rj ⟨hca, hcb⟩ => by
        simp only [validState, MLE.bindFirst_size, hca, hcb, Nat.pow_succ']
        exact ⟨by omega, by omega⟩)
      (hStep := fun (ca, cb) k rj ⟨hca, hcb⟩ => by
        dsimp only [stateClaim]
        have h2a : ca.size = 2 * 2 ^ k := by rw [hca, Nat.pow_succ']
        have h2b : cb.size = 2 * 2 ^ k := by rw [hcb, Nat.pow_succ']
        have hev := productRoundEvals_eq_poly ca cb (2 ^ k) (by omega) (by omega)
        set g := productRoundPoly ca cb (2 ^ k)
        have hdeg : g.natDegree ≤ 2 := productRoundPoly_natDegree_le ca cb (2 ^ k)
        have hsum : g.eval 0 + g.eval 1 = MLE.innerProd ca cb :=
          productRoundPoly_eval_zero_add_one ca cb (2 ^ k) h2a h2b
        have hfrom := UniPolyDeg2.toPolynomial_fromEvals_eq g hdeg
        rw [hsum] at hfrom
        rw [← hev.1, ← hev.2.1, ← hev.2.2] at hfrom
        rw [← UniPolyDeg2.toPolynomial_eval, hfrom, productRoundPoly_eval ca cb (2 ^ k) h2a h2b rj])
      (hEvalBase := fun (ca, cb) ⟨hca, hcb⟩ => by
        dsimp only [stateEvalAt, stateClaim]
        rw [mle_eval_of_size_one ca hca, mle_eval_of_size_one cb hcb,
          MLE.innerProd_eq_sum_of_size hca hcb]
        simp)
      (hEvalStep := fun (ca, cb) k rj rTail ⟨hca, hcb⟩ htail => by
        dsimp only [stateEvalAt]
        rw [MLE.eval_bindFirst ca rj rTail (by rw [hca, htail, Nat.add_comm 1 k]),
          MLE.eval_bindFirst cb rj rTail (by rw [hcb, htail, Nat.add_comm 1 k])])
      (hInvBase := fun (ca, cb) ⟨hca, hcb⟩ => by
        refine ⟨by omega, by omega, ?_, ?_⟩
        · exact (mle_eval_of_size_one ca hca).symm
        · exact (mle_eval_of_size_one cb hcb).symm)
      (hInvStep := fun (ca, cb) (ea, eb) k rj rTail ⟨hca, hcb⟩ htail ⟨h1, h2, hfa, hfb⟩ => by
        refine ⟨h1, h2, ?_, ?_⟩
        · rw [hfa, MLE.eval_bindFirst ca rj rTail (by rw [hca, htail, Nat.add_comm 1 k])]
        · rw [hfb, MLE.eval_bindFirst cb rj rTail (by rw [hcb, htail, Nat.add_comm 1 k])])
      label numRounds 0 (Nat.zero_le _) tr (a, b)
      (Array.emptyWithCapacity numRounds) (Array.emptyWithCapacity numRounds)
      ⟨ha, hb⟩ (by simp) (by simp)
  have hext_full : rsOut.extract 0 rsOut.size = rsOut := by
    rw [Array.ext_iff]
    refine ⟨by simp, fun i hi1 hi2 => by simp⟩
  rw [hext_full] at hinv hver
  rcases hinv with ⟨haf_pos, hbf_pos, ha_eq, hb_eq⟩
  have hprove : Sumcheck.proveProductDeg2 tr label numRounds a b =
      .ok ({ polys := polysOut }, rsOut, aFinal[0]'haf_pos, bFinal[0]'hbf_pos, trOut) := by
    unfold Sumcheck.proveProductDeg2 Sumcheck.checkArrayLen
    have ha_chk : (a.size != 2 ^ numRounds) = false := by simp [ha]
    have hb_chk : (b.size != 2 ^ numRounds) = false := by simp [hb]
    simp only [ha_chk, hb_chk, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]
    change Except.bind (proveRoundsAux "Sumcheck.proveProductDeg2" _ _ _ _ label numRounds 0 tr (a, b)
        (Array.emptyWithCapacity numRounds) (Array.emptyWithCapacity numRounds)) _ = _
    rw [hok]
    simp only [Except.bind, haf_pos, hbf_pos, ↓reduceDIte]
  have hver' : Sumcheck.verifyDeg2 tr label numRounds (MLE.innerProd a b) { polys := polysOut } =
      .ok (rsOut, aFinal[0]'haf_pos * bFinal[0]'hbf_pos, trOut) := by
    unfold Sumcheck.verifyDeg2
    have hne : (polysOut.size != numRounds) = false := by simp [hpOut]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
    have hemp : Array.emptyWithCapacity (α := F) numRounds = #[] :=
      Array.eq_empty_of_size_eq_zero (by simp)
    rw [hemp]
    change verifyRoundsAux (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval label polysOut 0
        (stateClaim (a, b)) (Array.emptyWithCapacity numRounds) tr = _
    rw [hver]
    dsimp only [stateEvalAt]
    rw [← ha_eq, ← hb_eq]
  exact ⟨{ polys := polysOut }, rsOut, aFinal[0]'haf_pos, bFinal[0]'hbf_pos, trOut,
    hprove, hpOut, hrOut, ha_eq, hb_eq, hver'⟩

/-- **Completeness of `Sumcheck.proveBatchDeg2`**: for `w, e, bW, bE` of size `2 ^ numRounds`,
proving succeeds and `verifyDeg2` accepts initial claim
`MLE.innerProd w bW + beta * MLE.innerProd e bE` returning `(r, wFinal * MLE.eval bW r + beta * eFinal * MLE.eval bE r, tr')`. -/
theorem proveBatchDeg2_complete (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (w e bW bE : Array F) (beta : F)
    (hw : w.size = 2 ^ numRounds) (he : e.size = 2 ^ numRounds)
    (hbW : bW.size = 2 ^ numRounds) (hbE : bE.size = 2 ^ numRounds) :
    ∃ proof r wFinal eFinal tr',
      Sumcheck.proveBatchDeg2 tr label numRounds w e bW bE beta =
        .ok (proof, r, wFinal, eFinal, tr') ∧
      proof.polys.size = numRounds ∧
      r.size = numRounds ∧
      wFinal = MLE.eval w r ∧
      eFinal = MLE.eval e r ∧
      Sumcheck.verifyDeg2 tr label numRounds
          (MLE.innerProd w bW + beta * MLE.innerProd e bE) proof =
        .ok (r, wFinal * MLE.eval bW r + beta * eFinal * MLE.eval bE r, tr') := by
  revert hLaw
  cases tf with | @mk pf abs absArr sq sqNz inv2 inv6 =>
  intro hLaw
  have h2mul := hLaw.two_mul_inv2
  have h6mul := hLaw.six_mul_inv6
  have hpf := hLaw.primeField_eq
  dsimp only at hpf h2mul h6mul
  subst hpf
  let _instTF : TranscriptField F := ⟨abs, absArr, sq, sqNz, inv2, inv6⟩
  let _instLaw : LawfulTranscriptField F := ⟨rfl, h2mul, h6mul⟩
  let S := Array F × Array F × Array F × Array F
  let validState : S → Nat → Prop :=
    fun (cw, ce, cbW, cbE) k =>
      cw.size = 2 ^ k ∧ ce.size = 2 ^ k ∧ cbW.size = 2 ^ k ∧ cbE.size = 2 ^ k
  let stateClaim : S → F :=
    fun (cw, ce, cbW, cbE) => batchSumOf cw ce cbW cbE beta cw.size
  let stateEvalAt : S → Array F → F :=
    fun (cw, ce, cbW, cbE) rs =>
      MLE.eval cw rs * MLE.eval cbW rs + beta * MLE.eval ce rs * MLE.eval cbE rs
  let invPred : S → S → Array F → Prop :=
    fun (cw, ce, _, _) (ew, ee, _, _) rTail =>
      ∃ h1 : 0 < ew.size, ∃ h2 : 0 < ee.size,
        ew[0]'h1 = MLE.eval cw rTail ∧ ee[0]'h2 = MLE.eval ce rTail
  obtain ⟨polysOut, rsOut, ⟨wFinal, eFinal, bWFinal, bEFinal⟩, trOut,
      hok, hpOut, hrOut, hvf, hinv, _, hver⟩ :=
    proveRoundsAux_complete_aux
      (F := F)
      (fnName := "Sumcheck.proveBatchDeg2")
      (checkSize := fun (cw, ce, cbW, cbE) exp =>
        cw.size == exp && ce.size == exp && cbW.size == exp && cbE.size == exp)
      (roundPoly := fun (cw, ce, cbW, cbE) half =>
        let (y0, y1, y2) := Sumcheck.batchRoundEvals cw ce cbW cbE beta half 0 0 0 0
        UniPolyDeg2.fromEvals y0 y1 y2)
      (encodePoly := fun p => #[p.c0, p.c2])
      (evalPoly := UniPolyDeg2.eval)
      (bindState := fun (cw, ce, cbW, cbE) rj =>
        (MLE.bindFirst cw rj, MLE.bindFirst ce rj, MLE.bindFirst cbW rj, MLE.bindFirst cbE rj))
      validState stateClaim stateEvalAt invPred
      (hCheck := fun (cw, ce, cbW, cbE) k ⟨hcw, hce, hcbW, hcbE⟩ => by
        simp [hcw, hce, hcbW, hcbE, Nat.pow_succ'])
      (hBind := fun (cw, ce, cbW, cbE) k rj ⟨hcw, hce, hcbW, hcbE⟩ => by
        simp only [validState, MLE.bindFirst_size, hcw, hce, hcbW, hcbE, Nat.pow_succ']
        exact ⟨by omega, by omega, by omega, by omega⟩)
      (hStep := fun (cw, ce, cbW, cbE) k rj ⟨hcw, hce, hcbW, hcbE⟩ => by
        dsimp only [stateClaim]
        have h2w : cw.size = 2 * 2 ^ k := by rw [hcw, Nat.pow_succ']
        have h2e : ce.size = 2 * 2 ^ k := by rw [hce, Nat.pow_succ']
        have h2bW : cbW.size = 2 * 2 ^ k := by rw [hcbW, Nat.pow_succ']
        have h2bE : cbE.size = 2 * 2 ^ k := by rw [hcbE, Nat.pow_succ']
        have hev := batchRoundEvals_eq_poly cw ce cbW cbE beta (2 ^ k)
          (by omega) (by omega) (by omega) (by omega)
        set g := batchRoundPoly cw ce cbW cbE beta (2 ^ k)
        have hdeg : g.natDegree ≤ 2 := batchRoundPoly_natDegree_le cw ce cbW cbE beta (2 ^ k)
        have hsum : g.eval 0 + g.eval 1 = batchSumOf cw ce cbW cbE beta cw.size := by
          rw [batchRoundPoly_eval_zero_add_one, h2w]
        have hfrom := UniPolyDeg2.toPolynomial_fromEvals_eq g hdeg
        rw [hsum] at hfrom
        rw [← hev.1, ← hev.2.1, ← hev.2.2] at hfrom
        rw [← UniPolyDeg2.toPolynomial_eval, hfrom,
          batchRoundPoly_eval cw ce cbW cbE beta (2 ^ k) h2w h2e h2bW h2bE rj,
          show (MLE.bindFirst cw rj).size = 2 ^ k from by simp [h2w]])
      (hEvalBase := fun (cw, ce, cbW, cbE) ⟨hcw, hce, hcbW, hcbE⟩ => by
        dsimp only [stateEvalAt, stateClaim, batchSumOf]
        have hcw1 : cw.size = 1 := by simpa using hcw
        rw [mle_eval_of_size_one cw hcw1, mle_eval_of_size_one cbW (by simpa using hcbW),
          mle_eval_of_size_one ce (by simpa using hce), mle_eval_of_size_one cbE (by simpa using hcbE)]
        conv_rhs => rw [hcw1]
        rw [Finset.range_one, Finset.sum_singleton,
          array_getD_lt cw 0 (by omega), array_getD_lt cbW 0 (by omega),
          array_getD_lt ce 0 (by omega), array_getD_lt cbE 0 (by omega)]
        ring)
      (hEvalStep := fun (cw, ce, cbW, cbE) k rj rTail ⟨hcw, hce, hcbW, hcbE⟩ htail => by
        dsimp only [stateEvalAt]
        rw [MLE.eval_bindFirst cw rj rTail (by rw [hcw, htail, Nat.add_comm 1 k]),
          MLE.eval_bindFirst cbW rj rTail (by rw [hcbW, htail, Nat.add_comm 1 k]),
          MLE.eval_bindFirst ce rj rTail (by rw [hce, htail, Nat.add_comm 1 k]),
          MLE.eval_bindFirst cbE rj rTail (by rw [hcbE, htail, Nat.add_comm 1 k])])
      (hInvBase := fun (cw, ce, _, _) ⟨hcw, hce, _, _⟩ => by
        refine ⟨by omega, by omega, ?_, ?_⟩
        · exact (mle_eval_of_size_one cw hcw).symm
        · exact (mle_eval_of_size_one ce hce).symm)
      (hInvStep := fun (cw, ce, _, _) (ew, ee, _, _) k rj rTail ⟨hcw, hce, _, _⟩ htail ⟨h1, h2, hfw, hfe⟩ => by
        refine ⟨h1, h2, ?_, ?_⟩
        · rw [hfw, MLE.eval_bindFirst cw rj rTail (by rw [hcw, htail, Nat.add_comm 1 k])]
        · rw [hfe, MLE.eval_bindFirst ce rj rTail (by rw [hce, htail, Nat.add_comm 1 k])])
      label numRounds 0 (Nat.zero_le _) tr (w, e, bW, bE)
      (Array.emptyWithCapacity numRounds) (Array.emptyWithCapacity numRounds)
      ⟨hw, he, hbW, hbE⟩ (by simp) (by simp)
  have hext_full : rsOut.extract 0 rsOut.size = rsOut := by
    rw [Array.ext_iff]
    refine ⟨by simp, fun i hi1 hi2 => by simp⟩
  rw [hext_full] at hinv hver
  rcases hinv with ⟨hwf_pos, hef_pos, hw_eq, he_eq⟩
  have hprove : Sumcheck.proveBatchDeg2 tr label numRounds w e bW bE beta =
      .ok ({ polys := polysOut }, rsOut, wFinal[0]'hwf_pos, eFinal[0]'hef_pos, trOut) := by
    unfold Sumcheck.proveBatchDeg2 Sumcheck.checkArrayLen
    have hw_chk : (w.size != 2 ^ numRounds) = false := by simp [hw]
    have he_chk : (e.size != 2 ^ numRounds) = false := by simp [he]
    have hbW_chk : (bW.size != 2 ^ numRounds) = false := by simp [hbW]
    have hbE_chk : (bE.size != 2 ^ numRounds) = false := by simp [hbE]
    simp only [hw_chk, he_chk, hbW_chk, hbE_chk, Bool.false_eq_true, ↓reduceIte,
      pure, Except.pure, bind, Except.bind]
    change Except.bind (proveRoundsAux "Sumcheck.proveBatchDeg2" _ _ _ _ label numRounds 0 tr (w, e, bW, bE)
        (Array.emptyWithCapacity numRounds) (Array.emptyWithCapacity numRounds)) _ = _
    rw [hok]
    simp only [Except.bind, hwf_pos, hef_pos, ↓reduceDIte]
  have hclaim_eq : stateClaim (w, e, bW, bE) = MLE.innerProd w bW + beta * MLE.innerProd e bE := by
    dsimp only [stateClaim]
    exact batchSumOf_eq_innerProd w e bW bE beta w.size rfl (he.trans hw.symm)
      (hbW.trans hw.symm) (hbE.trans hw.symm)
  have hver' : Sumcheck.verifyDeg2 tr label numRounds
      (MLE.innerProd w bW + beta * MLE.innerProd e bE) { polys := polysOut } =
      .ok (rsOut, wFinal[0]'hwf_pos * MLE.eval bW rsOut + beta * eFinal[0]'hef_pos * MLE.eval bE rsOut, trOut) := by
    unfold Sumcheck.verifyDeg2
    have hne : (polysOut.size != numRounds) = false := by simp [hpOut]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
    have hemp : Array.emptyWithCapacity (α := F) numRounds = #[] :=
      Array.eq_empty_of_size_eq_zero (by simp)
    rw [hemp, ← hclaim_eq]
    change verifyRoundsAux (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval label polysOut 0
        (stateClaim (w, e, bW, bE)) (Array.emptyWithCapacity numRounds) tr = _
    rw [hver]
    dsimp only [stateEvalAt]
    rw [← hw_eq, ← he_eq]
  exact ⟨{ polys := polysOut }, rsOut, wFinal[0]'hwf_pos, eFinal[0]'hef_pos, trOut,
    hprove, hpOut, hrOut, hw_eq, he_eq, hver'⟩

/-- **Completeness of `Sumcheck.proveOuterDeg3`**: for `eqTau, az, bz, cz, e` of size `2 ^ numRounds`,
proving succeeds and `verifyDeg3` accepts the hypercube sum
`∑ i : Fin (2 ^ numRounds), eqTau[i] * (az[i] * bz[i] - u * cz[i] - e[i])` returning
`(r, MLE.eval eqTau r * (vA * vB - u * vC - vE), tr')`. -/
theorem proveOuterDeg3_complete (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (eqTau az bz cz e : Array F) (u : F)
    (hq : eqTau.size = 2 ^ numRounds) (ha : az.size = 2 ^ numRounds)
    (hb : bz.size = 2 ^ numRounds) (hc : cz.size = 2 ^ numRounds) (he : e.size = 2 ^ numRounds) :
    ∃ proof r vA vB vC vE tr',
      Sumcheck.proveOuterDeg3 tr label numRounds eqTau az bz cz e u =
        .ok (proof, r, vA, vB, vC, vE, tr') ∧
      proof.polys.size = numRounds ∧
      r.size = numRounds ∧
      vA = MLE.eval az r ∧
      vB = MLE.eval bz r ∧
      vC = MLE.eval cz r ∧
      vE = MLE.eval e r ∧
      let initialClaim := ∑ i : Fin (2 ^ numRounds),
        eqTau[i.val]'(by omega) *
          (az[i.val]'(by omega) * bz[i.val]'(by omega) -
           u * cz[i.val]'(by omega) - e[i.val]'(by omega))
      Sumcheck.verifyDeg3 tr label numRounds initialClaim proof =
        .ok (r, MLE.eval eqTau r * (vA * vB - u * vC - vE), tr') := by
  revert hLaw
  cases tf with | @mk pf abs absArr sq sqNz inv2 inv6 =>
  intro hLaw
  have h2mul := hLaw.two_mul_inv2
  have h6mul := hLaw.six_mul_inv6
  have hpf := hLaw.primeField_eq
  dsimp only at hpf h2mul h6mul
  subst hpf
  let _instTF : TranscriptField F := ⟨abs, absArr, sq, sqNz, inv2, inv6⟩
  let _instLaw : LawfulTranscriptField F := ⟨rfl, h2mul, h6mul⟩
  let S := Array F × Array F × Array F × Array F × Array F
  let validState : S → Nat → Prop :=
    fun (cq, ca, cb, cc, ce) k =>
      cq.size = 2 ^ k ∧ ca.size = 2 ^ k ∧ cb.size = 2 ^ k ∧ cc.size = 2 ^ k ∧ ce.size = 2 ^ k
  let stateClaim : S → F :=
    fun (cq, ca, cb, cc, ce) => outerSumOf cq ca cb cc ce u cq.size
  let stateEvalAt : S → Array F → F :=
    fun (cq, ca, cb, cc, ce) rs =>
      MLE.eval cq rs * (MLE.eval ca rs * MLE.eval cb rs - u * MLE.eval cc rs - MLE.eval ce rs)
  let invPred : S → S → Array F → Prop :=
    fun (_, ca, cb, cc, ce) (_, ea, eb, ec, ee) rTail =>
      ∃ ha0 : 0 < ea.size, ∃ hb0 : 0 < eb.size, ∃ hc0 : 0 < ec.size, ∃ he0 : 0 < ee.size,
        ea[0]'ha0 = MLE.eval ca rTail ∧ eb[0]'hb0 = MLE.eval cb rTail ∧
        ec[0]'hc0 = MLE.eval cc rTail ∧ ee[0]'he0 = MLE.eval ce rTail
  obtain ⟨polysOut, rsOut, ⟨qFinal, aFinal, bFinal, cFinal, eFinal⟩, trOut,
      hok, hpOut, hrOut, hvf, hinv, _, hver⟩ :=
    proveRoundsAux_complete_aux
      (F := F)
      (fnName := "Sumcheck.proveOuterDeg3")
      (checkSize := fun (cq, ca, cb, cc, ce) exp =>
        cq.size == exp && ca.size == exp && cb.size == exp && cc.size == exp && ce.size == exp)
      (roundPoly := fun (cq, ca, cb, cc, ce) half =>
        let (y0, y1, y2, y3) := Sumcheck.outerRoundEvals cq ca cb cc ce u half 0 0 0 0 0
        UniPolyDeg3.fromEvals y0 y1 y2 y3)
      (encodePoly := fun p => #[p.c0, p.c2, p.c3])
      (evalPoly := UniPolyDeg3.eval)
      (bindState := fun (cq, ca, cb, cc, ce) rj =>
        (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
         MLE.bindFirst cc rj, MLE.bindFirst ce rj))
      validState stateClaim stateEvalAt invPred
      (hCheck := fun (cq, ca, cb, cc, ce) k ⟨hcq, hca, hcb, hcc, hce⟩ => by
        simp [hcq, hca, hcb, hcc, hce, Nat.pow_succ'])
      (hBind := fun (cq, ca, cb, cc, ce) k rj ⟨hcq, hca, hcb, hcc, hce⟩ => by
        simp only [validState, MLE.bindFirst_size, hcq, hca, hcb, hcc, hce, Nat.pow_succ']
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
      (hStep := fun (cq, ca, cb, cc, ce) k rj ⟨hcq, hca, hcb, hcc, hce⟩ => by
        dsimp only [stateClaim]
        have h2q : cq.size = 2 * 2 ^ k := by rw [hcq, Nat.pow_succ']
        have h2a : ca.size = 2 * 2 ^ k := by rw [hca, Nat.pow_succ']
        have h2b : cb.size = 2 * 2 ^ k := by rw [hcb, Nat.pow_succ']
        have h2c : cc.size = 2 * 2 ^ k := by rw [hcc, Nat.pow_succ']
        have h2e : ce.size = 2 * 2 ^ k := by rw [hce, Nat.pow_succ']
        have hev := outerRoundEvals_eq_poly cq ca cb cc ce u (2 ^ k)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        set g := outerRoundPoly cq ca cb cc ce u (2 ^ k)
        have hdeg : g.natDegree ≤ 3 := outerRoundPoly_natDegree_le cq ca cb cc ce u (2 ^ k)
        have hsum : g.eval 0 + g.eval 1 = outerSumOf cq ca cb cc ce u cq.size := by
          rw [outerRoundPoly_eval_zero_add_one, h2q]
        have hfrom := UniPolyDeg3.toPolynomial_fromEvals_eq g hdeg
        rw [hsum] at hfrom
        rw [← hev.1, ← hev.2.1, ← hev.2.2.1, ← hev.2.2.2] at hfrom
        rw [← UniPolyDeg3.toPolynomial_eval, hfrom,
          outerRoundPoly_eval cq ca cb cc ce u (2 ^ k) h2q h2a h2b h2c h2e rj,
          show (MLE.bindFirst cq rj).size = 2 ^ k from by simp [h2q]])
      (hEvalBase := fun (cq, ca, cb, cc, ce) ⟨hcq, hca, hcb, hcc, hce⟩ => by
        dsimp only [stateEvalAt, stateClaim, outerSumOf]
        have hcq1 : cq.size = 1 := by simpa using hcq
        rw [mle_eval_of_size_one cq hcq1, mle_eval_of_size_one ca (by simpa using hca),
          mle_eval_of_size_one cb (by simpa using hcb), mle_eval_of_size_one cc (by simpa using hcc),
          mle_eval_of_size_one ce (by simpa using hce)]
        conv_rhs => rw [hcq1]
        rw [Finset.range_one, Finset.sum_singleton,
          array_getD_lt cq 0 (by omega), array_getD_lt ca 0 (by omega),
          array_getD_lt cb 0 (by omega), array_getD_lt cc 0 (by omega),
          array_getD_lt ce 0 (by omega)])
      (hEvalStep := fun (cq, ca, cb, cc, ce) k rj rTail ⟨hcq, hca, hcb, hcc, hce⟩ htail => by
        dsimp only [stateEvalAt]
        rw [MLE.eval_bindFirst cq rj rTail (by rw [hcq, htail, Nat.add_comm 1 k]),
          MLE.eval_bindFirst ca rj rTail (by rw [hca, htail, Nat.add_comm 1 k]),
          MLE.eval_bindFirst cb rj rTail (by rw [hcb, htail, Nat.add_comm 1 k]),
          MLE.eval_bindFirst cc rj rTail (by rw [hcc, htail, Nat.add_comm 1 k]),
          MLE.eval_bindFirst ce rj rTail (by rw [hce, htail, Nat.add_comm 1 k])])
      (hInvBase := fun (_, ca, cb, cc, ce) ⟨_, hca, hcb, hcc, hce⟩ => by
        refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
        · exact (mle_eval_of_size_one ca hca).symm
        · exact (mle_eval_of_size_one cb hcb).symm
        · exact (mle_eval_of_size_one cc hcc).symm
        · exact (mle_eval_of_size_one ce hce).symm)
      (hInvStep := fun (_, ca, cb, cc, ce) (_, ea, eb, ec, ee) k rj rTail
          ⟨_, hca, hcb, hcc, hce⟩ htail ⟨ha0, hb0, hc0, he0, hfa, hfb, hfc, hfe⟩ => by
        refine ⟨ha0, hb0, hc0, he0, ?_, ?_, ?_, ?_⟩
        · rw [hfa, MLE.eval_bindFirst ca rj rTail (by rw [hca, htail, Nat.add_comm 1 k])]
        · rw [hfb, MLE.eval_bindFirst cb rj rTail (by rw [hcb, htail, Nat.add_comm 1 k])]
        · rw [hfc, MLE.eval_bindFirst cc rj rTail (by rw [hcc, htail, Nat.add_comm 1 k])]
        · rw [hfe, MLE.eval_bindFirst ce rj rTail (by rw [hce, htail, Nat.add_comm 1 k])])
      label numRounds 0 (Nat.zero_le _) tr (eqTau, az, bz, cz, e)
      (Array.emptyWithCapacity numRounds) (Array.emptyWithCapacity numRounds)
      ⟨hq, ha, hb, hc, he⟩ (by simp) (by simp)
  have hext_full : rsOut.extract 0 rsOut.size = rsOut := by
    rw [Array.ext_iff]
    refine ⟨by simp, fun i hi1 hi2 => by simp⟩
  rw [hext_full] at hinv hver
  rcases hinv with ⟨ha0, hb0, hc0, he0, ha_eq, hb_eq, hc_eq, he_eq⟩
  have hprove : Sumcheck.proveOuterDeg3 tr label numRounds eqTau az bz cz e u =
      .ok ({ polys := polysOut }, rsOut, aFinal[0]'ha0, bFinal[0]'hb0, cFinal[0]'hc0, eFinal[0]'he0, trOut) := by
    unfold Sumcheck.proveOuterDeg3 Sumcheck.checkArrayLen
    have hq_chk : (eqTau.size != 2 ^ numRounds) = false := by simp [hq]
    have ha_chk : (az.size != 2 ^ numRounds) = false := by simp [ha]
    have hb_chk : (bz.size != 2 ^ numRounds) = false := by simp [hb]
    have hc_chk : (cz.size != 2 ^ numRounds) = false := by simp [hc]
    have he_chk : (e.size != 2 ^ numRounds) = false := by simp [he]
    simp only [hq_chk, ha_chk, hb_chk, hc_chk, he_chk, Bool.false_eq_true, ↓reduceIte,
      pure, Except.pure, bind, Except.bind]
    change Except.bind (proveRoundsAux "Sumcheck.proveOuterDeg3" _ _ _ _ label numRounds 0 tr (eqTau, az, bz, cz, e)
        (Array.emptyWithCapacity numRounds) (Array.emptyWithCapacity numRounds)) _ = _
    rw [hok]
    simp only [Except.bind, ha0, hb0, hc0, he0, ↓reduceDIte]
  have hclaim_eq : stateClaim (eqTau, az, bz, cz, e) =
      ∑ i : Fin (2 ^ numRounds),
        eqTau[i.val]'(by omega) *
          (az[i.val]'(by omega) * bz[i.val]'(by omega) -
           u * cz[i.val]'(by omega) - e[i.val]'(by omega)) := by
    dsimp only [stateClaim, outerSumOf]
    conv_lhs => rw [hq]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [array_getD_lt eqTau 0 (by omega), array_getD_lt az 0 (by omega),
      array_getD_lt bz 0 (by omega), array_getD_lt cz 0 (by omega),
      array_getD_lt e 0 (by omega)]
  have hver' : Sumcheck.verifyDeg3 tr label numRounds
      (∑ i : Fin (2 ^ numRounds),
        eqTau[i.val]'(by omega) *
          (az[i.val]'(by omega) * bz[i.val]'(by omega) -
           u * cz[i.val]'(by omega) - e[i.val]'(by omega))) { polys := polysOut } =
      .ok (rsOut, MLE.eval eqTau rsOut *
        (aFinal[0]'ha0 * bFinal[0]'hb0 - u * cFinal[0]'hc0 - eFinal[0]'he0), trOut) := by
    unfold Sumcheck.verifyDeg3
    have hne : (polysOut.size != numRounds) = false := by simp [hpOut]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
    have hemp : Array.emptyWithCapacity (α := F) numRounds = #[] :=
      Array.eq_empty_of_size_eq_zero (by simp)
    rw [hemp, ← hclaim_eq]
    change verifyRoundsAux (fun p => #[p.c0, p.c2, p.c3]) UniPolyDeg3.eval label polysOut 0
        (stateClaim (eqTau, az, bz, cz, e)) (Array.emptyWithCapacity numRounds) tr = _
    rw [hver]
    dsimp only [stateEvalAt]
    rw [← ha_eq, ← hb_eq, ← hc_eq, ← he_eq]
  exact ⟨{ polys := polysOut }, rsOut, aFinal[0]'ha0, bFinal[0]'hb0, cFinal[0]'hc0, eFinal[0]'he0, trOut,
    hprove, hpOut, hrOut, ha_eq, hb_eq, hc_eq, he_eq, hver'⟩

end ProverCompleteness

/-! ## Section 6: Soundness Step Disjuncts (Deg-2 & Deg-3, Abstract & Concrete) -/

section Soundness

set_option linter.overlappingInstances false

variable {F : Type} [FieldModel F] [tf : TranscriptField F]

/-- Fold a table `v` through the first `j` challenges of `rs` using `MLE.bindFirst`. -/
def foldBindFirst (v rs : Array F) : Nat → Array F
  | 0 => v
  | j + 1 =>
      if h : j < rs.size then MLE.bindFirst (foldBindFirst v rs j) rs[j]
      else foldBindFirst v rs j

omit tf in
theorem foldBindFirst_size (v rs : Array F) {numRounds j : Nat}
    (hv : v.size = 2 ^ numRounds) (hj : j ≤ numRounds) (hrs : j ≤ rs.size) :
    (foldBindFirst v rs j).size = 2 ^ (numRounds - j) := by
  induction j with
  | zero => simpa [foldBindFirst] using hv
  | succ k ih =>
      have hk : k < rs.size := by omega
      simp only [foldBindFirst, hk, ↓reduceDIte, MLE.bindFirst_size]
      rw [ih (by omega) (by omega)]
      have hpow : 2 ^ (numRounds - k) = 2 * 2 ^ (numRounds - (k + 1)) := by
        rw [show numRounds - k = (numRounds - (k + 1)) + 1 from by omega, Nat.pow_succ']
      omega

omit tf in
theorem foldBindFirst_eval_extract (v rs : Array F) {numRounds j : Nat}
    (hv : v.size = 2 ^ numRounds) (hj : j ≤ numRounds) (hrs : rs.size = numRounds) :
    MLE.eval (foldBindFirst v rs j) (rs.extract j rs.size) = MLE.eval v rs := by
  induction j with
  | zero =>
      simp only [foldBindFirst]
      have hext : rs.extract 0 rs.size = rs := by
        rw [Array.ext_iff]
        refine ⟨by simp, fun i hi1 hi2 => by simp⟩
      rw [hext]
  | succ k ih =>
      have hk : k < rs.size := by omega
      simp only [foldBindFirst, hk, ↓reduceDIte]
      have hext : rs.extract k rs.size = #[rs[k]] ++ rs.extract (k + 1) rs.size := by
        rw [Array.ext_iff]
        refine ⟨by simp; omega, ?_⟩
        intro i hi1 hi2
        cases i with
        | zero => simp
        | succ m =>
            rw [Array.getElem_append_right (by simp)]
            simp only [List.size_toArray, List.length_singleton, Array.getElem_extract]
            congr 1; omega
      have hsz : (foldBindFirst v rs k).size = 2 ^ (1 + (rs.extract (k + 1) rs.size).size) := by
        rw [foldBindFirst_size v rs hv (by omega) (by omega)]
        simp only [Array.size_extract, min_self, hrs]
        congr 1; omega
      rw [MLE.eval_bindFirst _ _ _ hsz, ← hext]
      exact ih (by omega)

omit tf in
theorem foldBindFirst_end_eval (v rs : Array F) {numRounds : Nat}
    (hv : v.size = 2 ^ numRounds) (hrs : rs.size = numRounds) :
    (foldBindFirst v rs numRounds).getD 0 0 = MLE.eval v rs := by
  have hsz := foldBindFirst_size v rs hv (le_refl _) (by omega)
  simp only [Nat.sub_self, pow_zero] at hsz
  rw [array_getD_lt _ 0 (by omega), ← mle_eval_of_size_one _ hsz]
  have hext : rs.extract numRounds rs.size = #[] :=
    Array.eq_empty_of_size_eq_zero (by simp [hrs])
  rw [← hext]
  exact foldBindFirst_eval_extract v rs hv (le_refl _) hrs

omit tf in
/-- Discrete telescoping step: if `f 0 ≠ g 0` and `f n = g n`, some round `j < n` switches from
`f j ≠ g j` to `f (j + 1) = g (j + 1)`. -/
private theorem exists_mismatch_step (f g : Nat → F) (n : Nat)
    (h0 : f 0 ≠ g 0) (hn : f n = g n) :
    ∃ j : Nat, j < n ∧ f j ≠ g j ∧ f (j + 1) = g (j + 1) := by
  induction n with
  | zero => exact absurd hn h0
  | succ m ih =>
      by_cases hm : f m = g m
      · obtain ⟨j, hj, hfj, hfj1⟩ := ih hm
        exact ⟨j, Nat.lt_succ_of_lt hj, hfj, hfj1⟩
      · exact ⟨m, Nat.lt_succ_self m, hm, hn⟩

private theorem soundness_step_disjunct_aux {P : Type}
    (encodePoly : P → Array F) (evalPoly : P → F → F → F) (toPoly : P → F → Polynomial F)
    (hSum : ∀ p c, (toPoly p c).eval 0 + (toPoly p c).eval 1 = c)
    (hEval : ∀ p c x, (toPoly p c).eval x = evalPoly p c x)
    (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (polys : Array P) (hpSz : polys.size = numRounds)
    (rs : Array F) (finalEval : F) (tr' : ByteTranscript)
    (hrep : (rs, finalEval, tr') = verifyPrefixAux encodePoly evalPoly tr label polys initialClaim numRounds)
    (trueSum trueEvalAtR : F) (trueClaim : Nat → F) (truePoly : Nat → Polynomial F)
    (ht0 : trueClaim 0 = trueSum)
    (htSum : ∀ j, (hj : j < numRounds) → (truePoly j).eval 0 + (truePoly j).eval 1 = trueClaim j)
    (htNext : ∀ j, (hj : j < numRounds) →
      (truePoly j).eval (rs[j]'(by
        have hrs := congrArg Prod.fst hrep
        dsimp only at hrs
        rw [hrs, verifyPrefixAux_size encodePoly evalPoly tr label polys initialClaim (by omega)]
        exact hj)) = trueClaim (j + 1))
    (htEnd : trueClaim numRounds = trueEvalAtR)
    (hne0 : initialClaim ≠ trueSum) (heqEnd : finalEval = trueEvalAtR) :
    ∃ j : Nat, ∃ hj : j < numRounds,
      let claim_j := (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim j).2.1
      let proverPoly := toPoly (polys[j]'(by omega)) claim_j
      proverPoly ≠ truePoly j ∧
      proverPoly.eval (rs[j]'(by
        have hrs := congrArg Prod.fst hrep
        dsimp only at hrs
        rw [hrs, verifyPrefixAux_size encodePoly evalPoly tr label polys initialClaim (by omega)]
        exact hj)) =
      (truePoly j).eval (rs[j]'(by
        have hrs := congrArg Prod.fst hrep
        dsimp only at hrs
        rw [hrs, verifyPrefixAux_size encodePoly evalPoly tr label polys initialClaim (by omega)]
        exact hj)) := by
  let claimFn : Nat → F := fun j =>
    (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim j).2.1
  have hf0 : claimFn 0 ≠ trueClaim 0 := by
    dsimp [claimFn, verifyPrefixAux]
    rw [ht0]
    exact hne0
  have hfEnd : claimFn numRounds = trueClaim numRounds := by
    dsimp [claimFn]
    have h2 := congrArg (fun x => x.2.1) hrep
    dsimp only at h2
    rw [← h2, heqEnd, ← htEnd]
  obtain ⟨j, hj, hne_j, heq_j1⟩ := exists_mismatch_step claimFn trueClaim numRounds hf0 hfEnd
  refine ⟨j, hj, ?_, ?_⟩
  · intro hpoly
    have hsum_eq := congrArg (fun p : Polynomial F => p.eval 0 + p.eval 1) hpoly
    rw [hSum, htSum j hj] at hsum_eq
    exact hne_j hsum_eq
  · have hrs_eq : rs = (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim numRounds).1 :=
      congrArg Prod.fst hrep
    have hstep_r : rs[j]'(by
        rw [hrs_eq, verifyPrefixAux_size encodePoly evalPoly tr label polys initialClaim (by omega)]
        exact hj) =
        (verifyStepAux encodePoly evalPoly label j (polys[j]'(by omega))
          (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim j).2.1
          (verifyPrefixAux encodePoly evalPoly tr label polys initialClaim j).2.2).1 := by
      have hg := verifyPrefixAux_getElem encodePoly evalPoly tr label polys initialClaim hj
        (by rw [hpSz])
      simp only [hrs_eq]
      exact hg
    have hnext_claim : claimFn (j + 1) =
        evalPoly (polys[j]'(by omega)) (claimFn j)
          (rs[j]'(by
            rw [hrs_eq, verifyPrefixAux_size encodePoly evalPoly tr label polys initialClaim (by omega)]
            exact hj)) := by
      dsimp only [claimFn]
      have hj_p : j < polys.size := by omega
      simp only [verifyPrefixAux, hj_p, ↓reduceDIte]
      rw [hstep_r]
      rfl
    rw [hEval, ← hnext_claim, heq_j1, ← htNext j hj]

/-- **Generic degree-2 Sumcheck soundness step disjunct**: if `initialClaim ≠ trueSum` and
`verifyDeg2` outputs `finalEval = trueEvalAtR`, there exists a round `j < numRounds` where the
prover's compressed polynomial (`natDegree ≤ 2`) differs from `truePoly j` yet agrees at `rs[j]`. -/
theorem soundness_step_disjunct_deg2 [hLaw : LawfulTranscriptField F]
    (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (proof : SumcheckProofDeg2 F)
    (rs : Array F) (finalEval : F) (tr' : ByteTranscript)
    (hok : Sumcheck.verifyDeg2 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr'))
    (trueSum trueEvalAtR : F) (trueClaim : Nat → F) (truePoly : Nat → Polynomial F)
    (ht0 : trueClaim 0 = trueSum)
    (htSum : ∀ j, (hj : j < numRounds) → (truePoly j).eval 0 + (truePoly j).eval 1 = trueClaim j)
    (htNext : ∀ j, (hj : j < numRounds) →
      (truePoly j).eval (rs[j]'(by
        rw [verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]
        exact hj)) = trueClaim (j + 1))
    (htEnd : trueClaim numRounds = trueEvalAtR)
    (hne0 : initialClaim ≠ trueSum) (heqEnd : finalEval = trueEvalAtR) :
    ∃ j : Nat, ∃ hj : j < numRounds,
      let hpSz := ((verifyDeg2_eq_ok_iff tr label numRounds initialClaim proof rs finalEval tr').mp hok).1
      let claim_j := (verifyPrefixDeg2 tr label proof.polys initialClaim j).2.1
      let proverPoly := (proof.polys[j]'(by omega)).toPolynomial claim_j
      proverPoly ≠ truePoly j ∧
      proverPoly.eval (rs[j]'(by
        rw [verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]
        exact hj)) =
      (truePoly j).eval (rs[j]'(by
        rw [verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]
        exact hj)) ∧
      proverPoly.natDegree ≤ 2 := by
  revert hLaw
  cases tf with | @mk pf abs absArr sq sqNz inv2 inv6 =>
  intro hLaw
  have hpf := hLaw.primeField_eq; dsimp only at hpf; subst hpf
  let _instTF : TranscriptField F := ⟨abs, absArr, sq, sqNz, inv2, inv6⟩
  rcases (verifyDeg2_eq_ok_iff tr label numRounds initialClaim proof rs finalEval tr').mp hok with
    ⟨hpSz, hrep⟩
  obtain ⟨j, hj, hne, hev⟩ := soundness_step_disjunct_aux
    (fun q : UniPolyDeg2 F => #[q.c0, q.c2]) UniPolyDeg2.eval UniPolyDeg2.toPolynomial
    UniPolyDeg2.toPolynomial_eval_zero_add_one UniPolyDeg2.toPolynomial_eval
    tr label numRounds initialClaim proof.polys hpSz rs finalEval tr' hrep
    trueSum trueEvalAtR trueClaim truePoly ht0 htSum (fun j hj => htNext j hj) htEnd hne0 heqEnd
  exact ⟨j, hj, hne, hev, UniPolyDeg2.toPolynomial_natDegree_le _ _⟩

/-- **Generic degree-3 Sumcheck soundness step disjunct**: if `initialClaim ≠ trueSum` and
`verifyDeg3` outputs `finalEval = trueEvalAtR`, there exists a round `j < numRounds` where the
prover's compressed polynomial (`natDegree ≤ 3`) differs from `truePoly j` yet agrees at `rs[j]`. -/
theorem soundness_step_disjunct_deg3 [hLaw : LawfulTranscriptField F]
    (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (proof : SumcheckProofDeg3 F)
    (rs : Array F) (finalEval : F) (tr' : ByteTranscript)
    (hok : Sumcheck.verifyDeg3 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr'))
    (trueSum trueEvalAtR : F) (trueClaim : Nat → F) (truePoly : Nat → Polynomial F)
    (ht0 : trueClaim 0 = trueSum)
    (htSum : ∀ j, (hj : j < numRounds) → (truePoly j).eval 0 + (truePoly j).eval 1 = trueClaim j)
    (htNext : ∀ j, (hj : j < numRounds) →
      (truePoly j).eval (rs[j]'(by
        rw [verifyDeg3_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]
        exact hj)) = trueClaim (j + 1))
    (htEnd : trueClaim numRounds = trueEvalAtR)
    (hne0 : initialClaim ≠ trueSum) (heqEnd : finalEval = trueEvalAtR) :
    ∃ j : Nat, ∃ hj : j < numRounds,
      let hpSz := ((verifyDeg3_eq_ok_iff tr label numRounds initialClaim proof rs finalEval tr').mp hok).1
      let claim_j := (verifyPrefixDeg3 tr label proof.polys initialClaim j).2.1
      let proverPoly := (proof.polys[j]'(by omega)).toPolynomial claim_j
      proverPoly ≠ truePoly j ∧
      proverPoly.eval (rs[j]'(by
        rw [verifyDeg3_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]
        exact hj)) =
      (truePoly j).eval (rs[j]'(by
        rw [verifyDeg3_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]
        exact hj)) ∧
      proverPoly.natDegree ≤ 3 := by
  revert hLaw
  cases tf with | @mk pf abs absArr sq sqNz inv2 inv6 =>
  intro hLaw
  have hpf := hLaw.primeField_eq; dsimp only at hpf; subst hpf
  let _instTF : TranscriptField F := ⟨abs, absArr, sq, sqNz, inv2, inv6⟩
  rcases (verifyDeg3_eq_ok_iff tr label numRounds initialClaim proof rs finalEval tr').mp hok with
    ⟨hpSz, hrep⟩
  obtain ⟨j, hj, hne, hev⟩ := soundness_step_disjunct_aux
    (fun q : UniPolyDeg3 F => #[q.c0, q.c2, q.c3]) UniPolyDeg3.eval UniPolyDeg3.toPolynomial
    UniPolyDeg3.toPolynomial_eval_zero_add_one UniPolyDeg3.toPolynomial_eval
    tr label numRounds initialClaim proof.polys hpSz rs finalEval tr' hrep
    trueSum trueEvalAtR trueClaim truePoly ht0 htSum (fun j hj => htNext j hj) htEnd hne0 heqEnd
  exact ⟨j, hj, hne, hev, UniPolyDeg3.toPolynomial_natDegree_le _ _⟩

/-- **Concrete degree-2 product Sumcheck soundness disjunct** (Stage 2): if
`initialClaim ≠ MLE.innerProd a b` and `verifyDeg2` outputs `finalEval = MLE.eval a rs * MLE.eval b rs`,
then some round `j < numRounds` produces a prover polynomial (`natDegree ≤ 2`) differing from
`productRoundPoly (foldBindFirst a rs j) (foldBindFirst b rs j) (2 ^ (numRounds - 1 - j))` that
agrees at `rs[j]`. -/
theorem soundness_step_disjunct [hLaw : LawfulTranscriptField F]
    (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (proof : SumcheckProofDeg2 F)
    (a b : Array F) (ha : a.size = 2 ^ numRounds) (hb : b.size = 2 ^ numRounds)
    (rs : Array F) (finalEval : F) (tr' : ByteTranscript)
    (hok : Sumcheck.verifyDeg2 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr'))
    (hne0 : initialClaim ≠ MLE.innerProd a b)
    (heqEnd : finalEval = MLE.eval a rs * MLE.eval b rs) :
    ∃ j : Nat, ∃ hj : j < numRounds,
      let hpSz := ((verifyDeg2_eq_ok_iff tr label numRounds initialClaim proof rs finalEval tr').mp hok).1
      let claim_j := (verifyPrefixDeg2 tr label proof.polys initialClaim j).2.1
      let proverPoly := (proof.polys[j]'(by omega)).toPolynomial claim_j
      let truePoly := productRoundPoly (foldBindFirst a rs j) (foldBindFirst b rs j) (2 ^ (numRounds - 1 - j))
      proverPoly ≠ truePoly ∧
      proverPoly.eval (rs[j]'(by
        rw [verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]
        exact hj)) =
      truePoly.eval (rs[j]'(by
        rw [verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]
        exact hj)) ∧
      proverPoly.natDegree ≤ 2 ∧
      truePoly.natDegree ≤ 2 := by
  have hrs := verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok
  let trueClaim : Nat → F := fun j => MLE.innerProd (foldBindFirst a rs j) (foldBindFirst b rs j)
  let truePoly : Nat → Polynomial F := fun j =>
    productRoundPoly (foldBindFirst a rs j) (foldBindFirst b rs j) (2 ^ (numRounds - 1 - j))
  have htSum : ∀ j, (hj : j < numRounds) → (truePoly j).eval 0 + (truePoly j).eval 1 = trueClaim j := by
    intro j hj
    have ha_j : (foldBindFirst a rs j).size = 2 * 2 ^ (numRounds - 1 - j) := by
      rw [foldBindFirst_size a rs ha (by omega) (by omega),
        show numRounds - j = (numRounds - 1 - j) + 1 from by omega, Nat.pow_succ']
    have hb_j : (foldBindFirst b rs j).size = 2 * 2 ^ (numRounds - 1 - j) := by
      rw [foldBindFirst_size b rs hb (by omega) (by omega),
        show numRounds - j = (numRounds - 1 - j) + 1 from by omega, Nat.pow_succ']
    exact productRoundPoly_eval_zero_add_one _ _ _ ha_j hb_j
  have htNext : ∀ j, (hj : j < numRounds) →
      (truePoly j).eval (rs[j]'(by rw [hrs]; exact hj)) = trueClaim (j + 1) := by
    intro j hj
    have ha_j : (foldBindFirst a rs j).size = 2 * 2 ^ (numRounds - 1 - j) := by
      rw [foldBindFirst_size a rs ha (by omega) (by omega),
        show numRounds - j = (numRounds - 1 - j) + 1 from by omega, Nat.pow_succ']
    have hb_j : (foldBindFirst b rs j).size = 2 * 2 ^ (numRounds - 1 - j) := by
      rw [foldBindFirst_size b rs hb (by omega) (by omega),
        show numRounds - j = (numRounds - 1 - j) + 1 from by omega, Nat.pow_succ']
    dsimp only [truePoly, trueClaim]
    rw [productRoundPoly_eval _ _ _ ha_j hb_j]
    have hjk : j < rs.size := by omega
    simp only [foldBindFirst, hjk, ↓reduceDIte]
  have htEnd : trueClaim numRounds = MLE.eval a rs * MLE.eval b rs := by
    dsimp only [trueClaim]
    rw [MLE.innerProd_eq_sum_range,
      foldBindFirst_size a rs ha (le_refl _) (by omega),
      foldBindFirst_size b rs hb (le_refl _) (by omega),
      Nat.sub_self, pow_zero, min_self, Finset.range_one, Finset.sum_singleton,
      foldBindFirst_end_eval a rs ha hrs, foldBindFirst_end_eval b rs hb hrs]
  obtain ⟨j, hj, hne, hev, hdeg⟩ := soundness_step_disjunct_deg2 tr label numRounds
    initialClaim proof rs finalEval tr' hok
    (MLE.innerProd a b) (MLE.eval a rs * MLE.eval b rs) trueClaim truePoly
    rfl htSum htNext htEnd hne0 heqEnd
  exact ⟨j, hj, hne, hev, hdeg, productRoundPoly_natDegree_le _ _ _⟩

/-- **Concrete degree-2 batch Sumcheck soundness disjunct** (Stage 3): if
`initialClaim ≠ MLE.innerProd w bW + beta * MLE.innerProd e bE` and `verifyDeg2` outputs
`finalEval = MLE.eval w rs * MLE.eval bW rs + beta * MLE.eval e rs * MLE.eval bE rs`, then some round
`j < numRounds` yields a degree-`≤ 2` mismatch polynomial agreeing at `rs[j]`. -/
theorem batchDeg2_soundness_step_disjunct [hLaw : LawfulTranscriptField F]
    (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (proof : SumcheckProofDeg2 F)
    (w e bW bE : Array F) (beta : F)
    (hw : w.size = 2 ^ numRounds) (he : e.size = 2 ^ numRounds)
    (hbW : bW.size = 2 ^ numRounds) (hbE : bE.size = 2 ^ numRounds)
    (rs : Array F) (finalEval : F) (tr' : ByteTranscript)
    (hok : Sumcheck.verifyDeg2 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr'))
    (hne0 : initialClaim ≠ MLE.innerProd w bW + beta * MLE.innerProd e bE)
    (heqEnd : finalEval = MLE.eval w rs * MLE.eval bW rs + beta * MLE.eval e rs * MLE.eval bE rs) :
    ∃ j : Nat, ∃ hj : j < numRounds,
      let hpSz := ((verifyDeg2_eq_ok_iff tr label numRounds initialClaim proof rs finalEval tr').mp hok).1
      let claim_j := (verifyPrefixDeg2 tr label proof.polys initialClaim j).2.1
      let proverPoly := (proof.polys[j]'(by omega)).toPolynomial claim_j
      let truePoly := batchRoundPoly (foldBindFirst w rs j) (foldBindFirst e rs j)
        (foldBindFirst bW rs j) (foldBindFirst bE rs j) beta (2 ^ (numRounds - 1 - j))
      proverPoly ≠ truePoly ∧
      proverPoly.eval (rs[j]'(by
        rw [verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]
        exact hj)) =
      truePoly.eval (rs[j]'(by
        rw [verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]
        exact hj)) ∧
      proverPoly.natDegree ≤ 2 ∧
      truePoly.natDegree ≤ 2 := by
  have hrs := verifyDeg2_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok
  let trueClaim : Nat → F := fun j =>
    batchSumOf (foldBindFirst w rs j) (foldBindFirst e rs j)
      (foldBindFirst bW rs j) (foldBindFirst bE rs j) beta (2 ^ (numRounds - j))
  let truePoly : Nat → Polynomial F := fun j =>
    batchRoundPoly (foldBindFirst w rs j) (foldBindFirst e rs j)
      (foldBindFirst bW rs j) (foldBindFirst bE rs j) beta (2 ^ (numRounds - 1 - j))
  have ht0 : trueClaim 0 = MLE.innerProd w bW + beta * MLE.innerProd e bE := by
    dsimp only [trueClaim, foldBindFirst]
    rw [Nat.sub_zero]
    exact batchSumOf_eq_innerProd w e bW bE beta (2 ^ numRounds) hw he hbW hbE
  have htSum : ∀ j, (hj : j < numRounds) → (truePoly j).eval 0 + (truePoly j).eval 1 = trueClaim j := by
    intro j hj
    dsimp only [truePoly, trueClaim]
    rw [batchRoundPoly_eval_zero_add_one,
      show 2 * 2 ^ (numRounds - 1 - j) = 2 ^ (numRounds - j) from by
        rw [show numRounds - j = (numRounds - 1 - j) + 1 from by omega, Nat.pow_succ']]
  have htNext : ∀ j, (hj : j < numRounds) →
      (truePoly j).eval (rs[j]'(by rw [hrs]; exact hj)) = trueClaim (j + 1) := by
    intro j hj
    have hw_j : (foldBindFirst w rs j).size = 2 * 2 ^ (numRounds - 1 - j) := by
      rw [foldBindFirst_size w rs hw (by omega) (by omega),
        show numRounds - j = (numRounds - 1 - j) + 1 from by omega, Nat.pow_succ']
    have he_j : (foldBindFirst e rs j).size = 2 * 2 ^ (numRounds - 1 - j) := by
      rw [foldBindFirst_size e rs he (by omega) (by omega),
        show numRounds - j = (numRounds - 1 - j) + 1 from by omega, Nat.pow_succ']
    have hbW_j : (foldBindFirst bW rs j).size = 2 * 2 ^ (numRounds - 1 - j) := by
      rw [foldBindFirst_size bW rs hbW (by omega) (by omega),
        show numRounds - j = (numRounds - 1 - j) + 1 from by omega, Nat.pow_succ']
    have hbE_j : (foldBindFirst bE rs j).size = 2 * 2 ^ (numRounds - 1 - j) := by
      rw [foldBindFirst_size bE rs hbE (by omega) (by omega),
        show numRounds - j = (numRounds - 1 - j) + 1 from by omega, Nat.pow_succ']
    dsimp only [truePoly, trueClaim]
    rw [batchRoundPoly_eval _ _ _ _ _ _ hw_j he_j hbW_j hbE_j]
    have hjk : j < rs.size := by omega
    simp only [foldBindFirst, hjk, ↓reduceDIte]
    rw [show numRounds - 1 - j = numRounds - (j + 1) from by omega]
  have htEnd : trueClaim numRounds =
      MLE.eval w rs * MLE.eval bW rs + beta * MLE.eval e rs * MLE.eval bE rs := by
    dsimp only [trueClaim, batchSumOf]
    rw [Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton,
      foldBindFirst_end_eval w rs hw hrs, foldBindFirst_end_eval bW rs hbW hrs,
      foldBindFirst_end_eval e rs he hrs, foldBindFirst_end_eval bE rs hbE hrs]
    ring
  obtain ⟨j, hj, hne, hev, hdeg⟩ := soundness_step_disjunct_deg2 tr label numRounds
    initialClaim proof rs finalEval tr' hok
    (MLE.innerProd w bW + beta * MLE.innerProd e bE)
    (MLE.eval w rs * MLE.eval bW rs + beta * MLE.eval e rs * MLE.eval bE rs)
    trueClaim truePoly ht0 htSum htNext htEnd hne0 heqEnd
  exact ⟨j, hj, hne, hev, hdeg, batchRoundPoly_natDegree_le _ _ _ _ _ _⟩

/-- **Concrete degree-3 outer Spartan Sumcheck soundness disjunct** (Stage 1): if
`initialClaim ≠ outerSumOf eqTau az bz cz e u (2 ^ numRounds)` and `verifyDeg3` outputs
`finalEval = MLE.eval eqTau rs * (MLE.eval az rs * MLE.eval bz rs - u * MLE.eval cz rs - MLE.eval e rs)`,
then some round `j < numRounds` yields a degree-`≤ 3` mismatch polynomial agreeing at `rs[j]`. -/
theorem outerDeg3_soundness_step_disjunct [hLaw : LawfulTranscriptField F]
    (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (proof : SumcheckProofDeg3 F)
    (eqTau az bz cz e : Array F) (u : F)
    (hq : eqTau.size = 2 ^ numRounds) (ha : az.size = 2 ^ numRounds)
    (hb : bz.size = 2 ^ numRounds) (hc : cz.size = 2 ^ numRounds) (he : e.size = 2 ^ numRounds)
    (rs : Array F) (finalEval : F) (tr' : ByteTranscript)
    (hok : Sumcheck.verifyDeg3 tr label numRounds initialClaim proof = .ok (rs, finalEval, tr'))
    (hne0 : initialClaim ≠ outerSumOf eqTau az bz cz e u (2 ^ numRounds))
    (heqEnd : finalEval = MLE.eval eqTau rs *
      (MLE.eval az rs * MLE.eval bz rs - u * MLE.eval cz rs - MLE.eval e rs)) :
    ∃ j : Nat, ∃ hj : j < numRounds,
      let hpSz := ((verifyDeg3_eq_ok_iff tr label numRounds initialClaim proof rs finalEval tr').mp hok).1
      let claim_j := (verifyPrefixDeg3 tr label proof.polys initialClaim j).2.1
      let proverPoly := (proof.polys[j]'(by omega)).toPolynomial claim_j
      let truePoly := outerRoundPoly (foldBindFirst eqTau rs j) (foldBindFirst az rs j)
        (foldBindFirst bz rs j) (foldBindFirst cz rs j) (foldBindFirst e rs j) u
        (2 ^ (numRounds - 1 - j))
      proverPoly ≠ truePoly ∧
      proverPoly.eval (rs[j]'(by
        rw [verifyDeg3_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]
        exact hj)) =
      truePoly.eval (rs[j]'(by
        rw [verifyDeg3_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok]
        exact hj)) ∧
      proverPoly.natDegree ≤ 3 ∧
      truePoly.natDegree ≤ 3 := by
  have hrs := verifyDeg3_rs_size tr label numRounds initialClaim proof rs finalEval tr' hok
  let trueClaim : Nat → F := fun j =>
    outerSumOf (foldBindFirst eqTau rs j) (foldBindFirst az rs j)
      (foldBindFirst bz rs j) (foldBindFirst cz rs j) (foldBindFirst e rs j) u (2 ^ (numRounds - j))
  let truePoly : Nat → Polynomial F := fun j =>
    outerRoundPoly (foldBindFirst eqTau rs j) (foldBindFirst az rs j)
      (foldBindFirst bz rs j) (foldBindFirst cz rs j) (foldBindFirst e rs j) u
      (2 ^ (numRounds - 1 - j))
  have ht0 : trueClaim 0 = outerSumOf eqTau az bz cz e u (2 ^ numRounds) := by
    simp [trueClaim, foldBindFirst]
  have htSum : ∀ j, (hj : j < numRounds) → (truePoly j).eval 0 + (truePoly j).eval 1 = trueClaim j := by
    intro j hj
    dsimp only [truePoly, trueClaim]
    rw [outerRoundPoly_eval_zero_add_one,
      show 2 * 2 ^ (numRounds - 1 - j) = 2 ^ (numRounds - j) from by
        rw [show numRounds - j = (numRounds - 1 - j) + 1 from by omega, Nat.pow_succ']]
  have htNext : ∀ j, (hj : j < numRounds) →
      (truePoly j).eval (rs[j]'(by rw [hrs]; exact hj)) = trueClaim (j + 1) := by
    intro j hj
    have hq_j : (foldBindFirst eqTau rs j).size = 2 * 2 ^ (numRounds - 1 - j) := by
      rw [foldBindFirst_size eqTau rs hq (by omega) (by omega),
        show numRounds - j = (numRounds - 1 - j) + 1 from by omega, Nat.pow_succ']
    have ha_j : (foldBindFirst az rs j).size = 2 * 2 ^ (numRounds - 1 - j) := by
      rw [foldBindFirst_size az rs ha (by omega) (by omega),
        show numRounds - j = (numRounds - 1 - j) + 1 from by omega, Nat.pow_succ']
    have hb_j : (foldBindFirst bz rs j).size = 2 * 2 ^ (numRounds - 1 - j) := by
      rw [foldBindFirst_size bz rs hb (by omega) (by omega),
        show numRounds - j = (numRounds - 1 - j) + 1 from by omega, Nat.pow_succ']
    have hc_j : (foldBindFirst cz rs j).size = 2 * 2 ^ (numRounds - 1 - j) := by
      rw [foldBindFirst_size cz rs hc (by omega) (by omega),
        show numRounds - j = (numRounds - 1 - j) + 1 from by omega, Nat.pow_succ']
    have he_j : (foldBindFirst e rs j).size = 2 * 2 ^ (numRounds - 1 - j) := by
      rw [foldBindFirst_size e rs he (by omega) (by omega),
        show numRounds - j = (numRounds - 1 - j) + 1 from by omega, Nat.pow_succ']
    dsimp only [truePoly, trueClaim]
    rw [outerRoundPoly_eval _ _ _ _ _ _ _ hq_j ha_j hb_j hc_j he_j]
    have hjk : j < rs.size := by omega
    simp only [foldBindFirst, hjk, ↓reduceDIte]
    rw [show numRounds - 1 - j = numRounds - (j + 1) from by omega]
  have htEnd : trueClaim numRounds = MLE.eval eqTau rs *
      (MLE.eval az rs * MLE.eval bz rs - u * MLE.eval cz rs - MLE.eval e rs) := by
    dsimp only [trueClaim, outerSumOf]
    rw [Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton,
      foldBindFirst_end_eval eqTau rs hq hrs, foldBindFirst_end_eval az rs ha hrs,
      foldBindFirst_end_eval bz rs hb hrs, foldBindFirst_end_eval cz rs hc hrs,
      foldBindFirst_end_eval e rs he hrs]
  obtain ⟨j, hj, hne, hev, hdeg⟩ := soundness_step_disjunct_deg3 tr label numRounds
    initialClaim proof rs finalEval tr' hok
    (outerSumOf eqTau az bz cz e u (2 ^ numRounds))
    (MLE.eval eqTau rs * (MLE.eval az rs * MLE.eval bz rs - u * MLE.eval cz rs - MLE.eval e rs))
    trueClaim truePoly ht0 htSum htNext htEnd hne0 heqEnd
  exact ⟨j, hj, hne, hev, hdeg, outerRoundPoly_natDegree_le _ _ _ _ _ _ _⟩

end Soundness

end Sumcheck

end Lurk.Nova
