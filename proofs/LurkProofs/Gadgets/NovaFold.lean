import LurkProofs.Field
import LurkProofs.Tactics
import LurkProofs.Gadgets.Curve
import Lurk.Gadgets.NovaFold

/-!
# Verification of the Nova Relaxed R1CS folding verifier gadget

Proves:
1. Algebraic invariants: `onCurve_novaFold` (curve membership preservation for `commW'` and
   `commE'`) and `novaFold_relaxed_r1cs_row` (the Relaxed R1CS folding equation).
2. `bitsRecompose` evaluation and `assertBitsBool` soundness/completeness.
3. D12-compositional `Sound`, `Complete`, and `Implements` for `novaFoldWith` and
   `novaFoldStrictWith` (plus their default instantiations `novaFoldGadget` and
   `novaFoldStrictGadget`), using only `scalarMulBitsSpec` and `pointAddSpec` without unfolding
   curve gadget internals.
-/

namespace Lurk

@[ext] theorem RelaxedR1CSInstance.ext {α : Type} {a b : RelaxedR1CSInstance α}
    (hW : a.commW = b.commW) (hE : a.commE = b.commE) (hu : a.u = b.u) (hx : a.x = b.x) :
    a = b := by
  cases a; cases b; simp_all

section NativeLaws

variable {F : Type} [FieldModel F]

/-- Folding preserves curve membership of both commitment points `commW` and `commE`. -/
theorem onCurve_novaFold {b : F} {k : Nat} {inp : NovaFoldInput k F}
    (h : novaFoldOnCurve b inp) :
    onCurve b (novaFold inp).commW ∧ onCurve b (novaFold inp).commE := by
  obtain ⟨hW1, hE1, hW2, hT⟩ := h
  exact ⟨onCurve_pointAdd hW1 (onCurve_scalarMulBits hW2),
         onCurve_pointAdd hE1 (onCurve_scalarMulBits hT)⟩

/-- Core Nova Relaxed R1CS row-folding invariant: folding a relaxed row
`az₁ * bz₁ = u₁ * cz₁ + e₁` with a fresh R1CS row `az₂ * bz₂ = cz₂` via cross-term
`t = az₁ * bz₂ + az₂ * bz₁ - u₁ * cz₂ - cz₁` and challenge `r` yields a satisfied relaxed row
with `u' = u₁ + r` and `e' = e₁ + r * t`. -/
theorem novaFold_relaxed_r1cs_row {az1 bz1 cz1 e1 u1 az2 bz2 cz2 t r : F}
    (h1 : az1 * bz1 = u1 * cz1 + e1)
    (h2 : az2 * bz2 = cz2)
    (ht : t = az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1) :
    (az1 + r * az2) * (bz1 + r * bz2) = (u1 + r) * (cz1 + r * cz2) + (e1 + r * t) := by
  linear_combination h1 + r ^ 2 * h2 - r * ht

end NativeLaws

section Helpers

variable {F H : Type} [FieldModel F]

theorem eval_bitsRecomposeAux {k : Nat} (env : Env F) (bits : Vector (Lin F) k) :
    ∀ (m : Nat) (hm : m ≤ k),
      (bitsRecomposeAux bits m hm).eval env = bitsValueAux (bits.map (Lin.eval env)) m hm
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [bitsRecomposeAux, bitsValueAux, Lin.eval_add, Lin.eval_scale, Vector.getElem_map]
    rw [eval_bitsRecomposeAux env bits m (Nat.le_of_succ_le hm)]

theorem eval_bitsRecompose {k : Nat} (env : Env F) (bits : Vector (Lin F) k) :
    (bitsRecompose bits).eval env = bitsValue (bits.map (Lin.eval env)) :=
  eval_bitsRecomposeAux env bits k (Nat.le_refl k)

theorem assertBitsBoolAux_size {k : Nat} (bits : Vector (Lin F) k) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat),
      (assertBitsBoolAux (H := H) bits m hm).size n = 0
  | 0, _, _ => rfl
  | m + 1, hm, n => by
    circuit_simp [assertBitsBoolAux, assertBool]
    exact assertBitsBoolAux_size bits m (Nat.le_of_succ_le hm) n

theorem assertBitsBool_size {k : Nat} (bits : Vector (Lin F) k) (n : Nat) :
    (assertBitsBool (H := H) bits).size n = 0 := by
  circuit_simp [assertBitsBool]
  exact assertBitsBoolAux_size bits k (Nat.le_refl k) n

theorem assertBitsBoolAux_sound {k : Nat} (env : Env F) (bits : Vector (Lin F) k) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat),
      ConstraintsHold env ((assertBitsBoolAux (H := H) bits m hm).ops n) →
      ∀ i (hi : i < m), bits[i].eval env = 0 ∨ bits[i].eval env = 1
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, n, hc, i, hi => by
    circuit_simp [assertBitsBoolAux, assertBool] at hc
    obtain ⟨hcPrev, hBitM⟩ := hc
    by_cases him : i < m
    · exact assertBitsBoolAux_sound env bits m (Nat.le_of_succ_le hm) n hcPrev i him
    · have hieq : i = m := by omega
      subst hieq
      exact bool_constraint_iff.mp hBitM

theorem assertBitsBool_sound {k : Nat} (n : Nat) (env : Env F) (bits : Vector (Lin F) k)
    (hc : ConstraintsHold env ((assertBitsBool (H := H) bits).ops n)) :
    ∀ i (hi : i < k), bits[i].eval env = 0 ∨ bits[i].eval env = 1 := by
  circuit_simp [assertBitsBool] at hc
  exact assertBitsBoolAux_sound env bits k (Nat.le_refl k) n hc

theorem assertBitsBoolAux_complete {k : Nat} (h : H) (env : Env F) (bits : Vector (Lin F) k) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat),
      (∀ i (hi : i < m), bits[i].eval env = 0 ∨ bits[i].eval env = 1) →
      Honest h env n ((assertBitsBoolAux (H := H) bits m hm).ops n) →
      ConstraintsHold env ((assertBitsBoolAux (H := H) bits m hm).ops n)
  | 0, _, _, _, _ => trivial
  | m + 1, hm, n, hbits, hh => by
    circuit_simp [assertBitsBoolAux, assertBool] at hh ⊢
    refine ⟨assertBitsBoolAux_complete h env bits m (Nat.le_of_succ_le hm) n
              (fun i hi => hbits i (Nat.lt_succ_of_lt hi)) hh, ?_⟩
    exact bool_constraint_iff.mpr (hbits m (Nat.lt_succ_self m))

theorem assertBitsBool_complete {k : Nat} (n : Nat) (h : H) (env : Env F) (bits : Vector (Lin F) k)
    (hbits : ∀ i (hi : i < k), bits[i].eval env = 0 ∨ bits[i].eval env = 1)
    (hh : Honest h env n ((assertBitsBool (H := H) bits).ops n)) :
    ConstraintsHold env ((assertBitsBool (H := H) bits).ops n) := by
  circuit_simp [assertBitsBool] at hh ⊢
  exact assertBitsBoolAux_complete h env bits k (Nat.le_refl k) n hbits hh

end Helpers

section GadgetProofs

variable {F H : Type} [FieldModel F]

/-- Booleanity precondition on the four commitment curve points in a `NovaFoldInput`. -/
def novaFoldPointsValid {k : Nat} (inp : NovaFoldInput k F) : Prop :=
  (inp.running.commW.isInf = 0 ∨ inp.running.commW.isInf = 1) ∧
  (inp.running.commE.isInf = 0 ∨ inp.running.commE.isInf = 1) ∧
  (inp.fresh.commW.isInf = 0 ∨ inp.fresh.commW.isInf = 1) ∧
  (inp.commT.isInf = 0 ∨ inp.commT.isInf = 1)

/-- Challenge validity: `rBits` are boolean and recompose to `r`. -/
def novaFoldChallengeValid {k : Nat} (inp : NovaFoldInput k F) : Prop :=
  (∀ i (hi : i < k), inp.rBits[i] = 0 ∨ inp.rBits[i] = 1) ∧
  inp.r = bitsValue inp.rBits

/-! ## `novaFoldWith` -/

/-- Specification of `novaFoldWith`: assumes valid curve `isInf` flags and valid `(r, rBits)`,
and guarantees the output equals native `novaFold inp`. -/
def novaFoldSpec {k : Nat} : Spec F H (NovaFoldInput k) RelaxedR1CSInstance where
  pre inp := novaFoldPointsValid inp ∧ novaFoldChallengeValid inp
  post inp out := out = novaFold inp

theorem novaFoldWith_sound {k : Nat}
    {scalarMul' : ScalarMulInput k (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hsm : Sound scalarMul' scalarMulBitsSpec)
    (hadd : Sound add' pointAddSpec) :
    Sound (novaFoldWith (k := k) scalarMul' add') novaFoldSpec := by
  intro n env inp hpre hc
  obtain ⟨⟨hW1, hE1, hW2, hT⟩, hBits, _⟩ := hpre
  simp only [evalShape_novaFoldInput, evalShape_relaxedR1CS, evalShape_r1cs,
    evalShape_curvePoint] at hW1 hE1 hW2 hT hBits
  circuit_simp [novaFoldWith, mul] at hc
  obtain ⟨hcSmW, hcAddW, hcSmE, hcAddE, hRx2⟩ := hc
  set rW2 := (scalarMul' ⟨inp.fresh.commW, inp.rBits⟩).output n
  set n1 := n + (scalarMul' ⟨inp.fresh.commW, inp.rBits⟩).size n
  set commW' := (add' (inp.running.commW, rW2)).output n1
  set n2 := n1 + (add' (inp.running.commW, rW2)).size n1
  set rT := (scalarMul' ⟨inp.commT, inp.rBits⟩).output n2
  set n3 := n2 + (scalarMul' ⟨inp.commT, inp.rBits⟩).size n2
  set commE' := (add' (inp.running.commE, rT)).output n3
  set n4 := n3 + (add' (inp.running.commE, rT)).size n3
  have hSmW := hsm n env ⟨inp.fresh.commW, inp.rBits⟩ ⟨hW2, hBits⟩ hcSmW
  simp only [scalarMulBitsSpec, evalShape_scalarMulInput, evalShape_curvePoint] at hSmW
  have hRW2Inf : rW2.isInf.eval env = 0 ∨ rW2.isInf.eval env = 1 := by
    have hEq := congrArg CurvePoint.isInf hSmW
    simp only at hEq
    rw [hEq]
    exact isInf_bool_scalarMulBits hW2
  have hAddW := hadd n1 env (inp.running.commW, rW2) ⟨hW1, hRW2Inf⟩ hcAddW
  simp only [pointAddSpec, evalShape_both, evalShape_curvePoint] at hAddW
  have hSmE := hsm n2 env ⟨inp.commT, inp.rBits⟩ ⟨hT, hBits⟩ hcSmE
  simp only [scalarMulBitsSpec, evalShape_scalarMulInput, evalShape_curvePoint] at hSmE
  have hRTInf : rT.isInf.eval env = 0 ∨ rT.isInf.eval env = 1 := by
    have hEq := congrArg CurvePoint.isInf hSmE
    simp only at hEq
    rw [hEq]
    exact isInf_bool_scalarMulBits hT
  have hAddE := hadd n3 env (inp.running.commE, rT) ⟨hE1, hRTInf⟩ hcAddE
  simp only [pointAddSpec, evalShape_both, evalShape_curvePoint] at hAddE
  circuit_simp [novaFoldSpec, novaFold, novaFoldWith, mul,
    evalShape_relaxedR1CS, evalShape_novaFoldInput, evalShape_r1cs, evalShape_curvePoint]
  apply RelaxedR1CSInstance.ext <;> dsimp only
  · exact hAddW.trans (by rw [hSmW])
  · exact hAddE.trans (by rw [hSmE])
  · exact congrArg (inp.running.x.eval env + ·) hRx2.symm

theorem novaFoldWith_complete {k : Nat}
    {scalarMul' : ScalarMulInput k (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hsm : Implements scalarMul' scalarMulBitsSpec)
    (hadd : Implements add' pointAddSpec) :
    Complete (novaFoldWith (k := k) scalarMul' add') novaFoldSpec := by
  intro n h env inp hpre _ hh
  obtain ⟨⟨hW1, hE1, hW2, hT⟩, hBits, _⟩ := hpre
  simp only [evalShape_novaFoldInput, evalShape_relaxedR1CS, evalShape_r1cs,
    evalShape_curvePoint] at hW1 hE1 hW2 hT hBits
  circuit_simp [novaFoldWith, mul, Circuit.size] at hh ⊢
  obtain ⟨hhSmW, hhAddW, hhSmE, hhAddE, hhRx2⟩ := hh
  set rW2 := (scalarMul' ⟨inp.fresh.commW, inp.rBits⟩).output n
  set n1 := n + allocCount ((scalarMul' ⟨inp.fresh.commW, inp.rBits⟩).ops n)
  set n2 := n1 + allocCount ((add' (inp.running.commW, rW2)).ops n1)
  set rT := (scalarMul' ⟨inp.commT, inp.rBits⟩).output n2
  set n3 := n2 + allocCount ((scalarMul' ⟨inp.commT, inp.rBits⟩).ops n2)
  have hcSmW : ConstraintsHold env ((scalarMul' ⟨inp.fresh.commW, inp.rBits⟩).ops n) :=
    hsm.complete n h env ⟨inp.fresh.commW, inp.rBits⟩ ⟨hW2, hBits⟩ trivial hhSmW
  have hSmW := hsm.sound n env ⟨inp.fresh.commW, inp.rBits⟩ ⟨hW2, hBits⟩ hcSmW
  simp only [scalarMulBitsSpec, evalShape_scalarMulInput, evalShape_curvePoint] at hSmW
  have hRW2Inf : rW2.isInf.eval env = 0 ∨ rW2.isInf.eval env = 1 := by
    have hEq := congrArg CurvePoint.isInf hSmW
    simp only at hEq
    rw [hEq]
    exact isInf_bool_scalarMulBits hW2
  have hcAddW : ConstraintsHold env ((add' (inp.running.commW, rW2)).ops n1) :=
    hadd.complete n1 h env (inp.running.commW, rW2) ⟨hW1, hRW2Inf⟩ trivial hhAddW
  have hcSmE : ConstraintsHold env ((scalarMul' ⟨inp.commT, inp.rBits⟩).ops n2) :=
    hsm.complete n2 h env ⟨inp.commT, inp.rBits⟩ ⟨hT, hBits⟩ trivial hhSmE
  have hSmE := hsm.sound n2 env ⟨inp.commT, inp.rBits⟩ ⟨hT, hBits⟩ hcSmE
  simp only [scalarMulBitsSpec, evalShape_scalarMulInput, evalShape_curvePoint] at hSmE
  have hRTInf : rT.isInf.eval env = 0 ∨ rT.isInf.eval env = 1 := by
    have hEq := congrArg CurvePoint.isInf hSmE
    simp only at hEq
    rw [hEq]
    exact isInf_bool_scalarMulBits hT
  have hcAddE : ConstraintsHold env ((add' (inp.running.commE, rT)).ops n3) :=
    hadd.complete n3 h env (inp.running.commE, rT) ⟨hE1, hRTInf⟩ trivial hhAddE
  exact ⟨hcSmW, hcAddW, hcSmE, hcAddE, hhRx2.symm⟩

theorem novaFoldWith_implements {k : Nat}
    {scalarMul' : ScalarMulInput k (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hsm : Implements scalarMul' scalarMulBitsSpec)
    (hadd : Implements add' pointAddSpec) :
    Implements (novaFoldWith (k := k) scalarMul' add') novaFoldSpec :=
  ⟨novaFoldWith_sound hsm.sound hadd.sound, novaFoldWith_complete hsm hadd⟩

theorem novaFoldGadget_implements {k : Nat} :
    Implements (novaFoldGadget (F := F) (H := H) (k := k)) novaFoldSpec :=
  novaFoldWith_implements scalarMulBitsGadget_implements pointAddGadget_implements

/-! ## `novaFoldStrictWith` (unconditional challenge-bit soundness) -/

/-- Specification of `novaFoldStrictWith`:
- `pre`: only requires the four input curve points to have boolean `isInf` flags.
- `advice` (completeness-only, NOT assumed by `Sound`!): `rBits` are boolean and recompose to `r`.
- `post`: guarantees `rBits` are boolean, `r = bitsValue rBits`, and `out = novaFold inp`. -/
def novaFoldStrictSpec {k : Nat} : Spec F H (NovaFoldInput k) RelaxedR1CSInstance where
  pre inp := novaFoldPointsValid inp
  advice _ inp := novaFoldChallengeValid inp
  post inp out := novaFoldChallengeValid inp ∧ out = novaFold inp

theorem novaFoldStrictWith_sound {k : Nat}
    {scalarMul' : ScalarMulInput k (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hsm : Sound scalarMul' scalarMulBitsSpec)
    (hadd : Sound add' pointAddSpec) :
    Sound (novaFoldStrictWith (k := k) scalarMul' add') novaFoldStrictSpec := by
  intro n env inp hpre hc
  circuit_simp [novaFoldStrictWith, assertEq, assertBitsBool_size] at hc
  obtain ⟨hcBits, hRecomp, hcFold⟩ := hc
  have hBits := assertBitsBool_sound n env inp.rBits hcBits
  have hReq : inp.r.eval env = bitsValue (inp.rBits.map (Lin.eval env)) := by
    have hEq := eq_constraint_iff.mp hRecomp
    rw [eval_bitsRecompose] at hEq
    exact hEq.symm
  have hChall : novaFoldChallengeValid (evalShape (In := NovaFoldInput k) env inp) := by
    refine ⟨?_, ?_⟩
    · intro i hi
      simpa [evalShape_novaFoldInput] using hBits i hi
    · simpa [evalShape_novaFoldInput] using hReq
  have hFoldOut := novaFoldWith_sound hsm hadd n env inp ⟨hpre, hChall⟩ hcFold
  simp only [novaFoldSpec] at hFoldOut
  circuit_simp [novaFoldStrictSpec, novaFoldStrictWith, assertEq, assertBitsBool_size]
  exact ⟨hChall, hFoldOut⟩

theorem novaFoldStrictWith_complete {k : Nat}
    {scalarMul' : ScalarMulInput k (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hsm : Implements scalarMul' scalarMulBitsSpec)
    (hadd : Implements add' pointAddSpec) :
    Complete (novaFoldStrictWith (k := k) scalarMul' add') novaFoldStrictSpec := by
  intro n h env inp hpre hadv hh
  have hChall : novaFoldChallengeValid (evalShape (In := NovaFoldInput k) env inp) := hadv
  obtain ⟨hBits, hReq⟩ := hChall
  simp only [evalShape_novaFoldInput, Vector.getElem_map] at hBits hReq
  circuit_simp [novaFoldStrictWith, assertEq] at hh ⊢
  have hSz : allocCount ((assertBitsBool (H := H) inp.rBits).ops n) = 0 :=
    assertBitsBool_size inp.rBits n
  have hSz' : (assertBitsBool (H := H) inp.rBits).size n = 0 :=
    assertBitsBool_size inp.rBits n
  simp only [hSz, hSz', Nat.add_zero] at hh ⊢
  obtain ⟨hhBits, hhFold⟩ := hh
  have hcBits := assertBitsBool_complete n h env inp.rBits hBits hhBits
  have hcRecomp : ((bitsRecompose inp.rBits).eval env - inp.r.eval env) * 1 = 0 := by
    rw [eval_bitsRecompose, hReq, sub_self, zero_mul]
  have hcFold := novaFoldWith_complete hsm hadd n h env inp ⟨hpre, hadv⟩ trivial hhFold
  exact ⟨hcBits, hcRecomp, hcFold⟩

theorem novaFoldStrictWith_implements {k : Nat}
    {scalarMul' : ScalarMulInput k (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hsm : Implements scalarMul' scalarMulBitsSpec)
    (hadd : Implements add' pointAddSpec) :
    Implements (novaFoldStrictWith (k := k) scalarMul' add') novaFoldStrictSpec :=
  ⟨novaFoldStrictWith_sound hsm.sound hadd.sound, novaFoldStrictWith_complete hsm hadd⟩

theorem novaFoldStrictGadget_implements {k : Nat} :
    Implements (novaFoldStrictGadget (F := F) (H := H) (k := k)) novaFoldStrictSpec :=
  novaFoldStrictWith_implements scalarMulBitsGadget_implements pointAddGadget_implements

end GadgetProofs

end Lurk
