module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Bits
public import LurkProofs.Gadgets.Curve
public import LurkProofs.Gadgets.Poseidon
public import LurkProofs.Gadgets.Transcript
public import Lurk.Gadgets.NovaFold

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
4. `assertBitsBoolSpec` (`AssertSpec`) and its `Implements` proof (AUD-12).
5. The single-field end-to-end NIFS verifier: `novaNIFSChallengeGadgetWith` (SAFE transcript
   bound to `ppDigest`), `novaNIFSVerifyGadgetWith` (unchecked; `pre` = boolean `isInf` flags), and
   the checked `novaNIFSVerifyCheckedWith` / `novaNIFSVerifyCheckedCompact` whose `Sound` assumes
   `onCurve b` only for the running commitments and nothing about `fresh.commW` / `commT`
   (AUD-6).
-/

@[expose] public section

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
  | 0, _, _ => by simp [assertBitsBoolAux]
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
  | 0, _, _, _, _ => by simp [assertBitsBoolAux]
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

/-- Specification of `assertBitsBool`: every entry of `bits` is boolean (`0` or `1`). `Sound`
concludes this from the constraints alone (no `pre`); `Complete` assumes it (AUD-12). -/
def assertBitsBoolSpec (k : Nat) : AssertSpec F H (Vec k) where
  prop bits := ∀ i (hi : i < k), bits[i] = 0 ∨ bits[i] = 1

theorem assertBitsBool_implements (k : Nat) :
    (assertBitsBoolSpec (F := F) (H := H) k).Implements (assertBitsBool (H := H) (k := k)) where
  sound := by
    intro n env bits _ hc
    simp only [assertBitsBoolSpec, evalShape_vec, Vector.getElem_map]
    exact assertBitsBool_sound n env bits hc
  complete := by
    intro n h env bits _ hprop _ hh
    simp only [assertBitsBoolSpec, evalShape_vec, Vector.getElem_map] at hprop
    exact assertBitsBool_complete n h env bits hprop hh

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

/-! ## End-to-End Nova NIFS Verifier Proofs (`Transcript` + `toBitsStrict` + `novaFold`) -/

/-- Curve membership preservation for end-to-end `novaNIFSVerifyWith`. -/
theorem onCurve_novaNIFSVerifyWith {b : F} {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (challBits : Nat) {inp : NovaNIFSInput F} (h : novaNIFSOnCurve b inp) :
    onCurve b (novaNIFSVerifyWith hr perm challBits inp).commW ∧
    onCurve b (novaNIFSVerifyWith hr perm challBits inp).commE := by
  exact onCurve_novaFold (b := b) (k := challBits) ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

private theorem eval_fromBitsPrefix_eq_bitsValueAux {k : Nat} (env : Env F)
    (bits : Vector (Lin F) k) :
    ∀ (m : Nat) (hm : m ≤ k),
      (fromBitsPrefix bits m).eval env = bitsValueAux (bits.map (Lin.eval env)) m hm
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [fromBitsPrefix, bitsValueAux, pow2, Lin.eval_add, Lin.eval_scale, Vector.getElem_map]
    rw [eval_fromBitsPrefix_eq_bitsValueAux env bits m (Nat.le_of_succ_le hm)]
    have hm' : m < k := Nat.lt_of_succ_le hm
    have hget : bits.getD m 0 = bits[m] := by simp [Vector.getD, hm']
    rw [hget]

theorem eval_fromBitsLin_eq_bitsValue {k : Nat} (env : Env F) (bits : Vector (Lin F) k) :
    (fromBitsLin bits).eval env = bitsValue (bits.map (Lin.eval env)) :=
  eval_fromBitsPrefix_eq_bitsValueAux env bits k (Nat.le_refl k)

private def materializeSpec : Spec F H Single Single where
  pre _ := True
  post x y := y = x

private theorem materialize_implements (msg : String) :
    Implements (fun x : Lin F => materialize (F := F) (H := H) x msg) materializeSpec := by
  circuit_implements! [materializeSpec, materialize]

/-- Specification of `novaNIFSChallengeGadgetWith`: unconditionally computes the exact
Fiat-Shamir challenge scalar `novaNIFSChallengeWith`. -/
def novaNIFSChallengeSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H NovaNIFSInput Single where
  pre _ := True
  post inp out := out = novaNIFSChallengeWith hr nativePerm inp

theorem novaNIFSChallengeGadgetWith_sound {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : Sound (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm)) :
    Sound (novaNIFSChallengeGadgetWith hr perm')
      (novaNIFSChallengeSpec hr nativePerm) := by
  intro n env inp _ hc
  simp only [novaNIFSChallengeSpec, evalShape_single]
  dsimp only [novaNIFSChallengeGadgetWith] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  have hsPt := Transcript.absorbPointGadgetWith_sound hr hperm
  have hsFld := Transcript.absorbFieldGadgetWith_sound hr hperm
  have hsSq := Transcript.squeezeFieldGadgetWith_sound hr hperm
  set st0 := Transcript.initPatternLin (F := F) (rate := rate) DomainTag.novaNIFSIOPattern
    DomainTag.novaNIFSDomainSep
  let P : Lin F → Prop := fun o =>
    o.eval env = novaNIFSChallengeWith hr nativePerm (evalShape (In := NovaNIFSInput) env inp)
  refine bind_sound_step (P := P) (x := (st0, inp.ppDigest)) hsFld hc trivial fun st1 _ h1 hc => ?_
  refine bind_sound_step (P := P) (x := (st1, inp.running.commW)) hsPt hc trivial fun st2 _ h2 hc => ?_
  refine bind_sound_step (P := P) (x := (st2, inp.running.commE)) hsPt hc trivial fun st3 _ h3 hc => ?_
  refine bind_sound_step (P := P) (x := (st3, inp.running.u)) hsFld hc trivial fun st4 _ h4 hc => ?_
  refine bind_sound_step (P := P) (x := (st4, inp.running.x)) hsFld hc trivial fun st5 _ h5 hc => ?_
  refine bind_sound_step (P := P) (x := (st5, inp.fresh.commW)) hsPt hc trivial fun st6 _ h6 hc => ?_
  refine bind_sound_step (P := P) (x := (st6, inp.fresh.x)) hsFld hc trivial fun st7 _ h7 hc => ?_
  refine bind_sound_step (P := P) (x := (st7, inp.commT)) hsPt hc trivial fun st8 _ h8 hc => ?_
  refine bind_sound_step (P := P) (x := st8) hsSq hc trivial fun sqOut _ hSq _ => ?_
  simp only [Transcript.absorbPointSpec, Transcript.absorbFieldSpec, Transcript.squeezeFieldSpec,
    evalShape_both, evalShape_single] at h1 h2 h3 h4 h5 h6 h7 h8 hSq
  have h1Sq : sqOut.1.eval env = (Transcript.squeezeFieldWith hr nativePerm (evalShape env st8)).1 :=
    congrArg Prod.fst hSq
  simp only [P, novaNIFSChallengeWith, evalShape_novaNIFSInput, evalShape_relaxedR1CS,
    evalShape_r1cs, Circuit.output_pure]
  rw [h1Sq, h8, h7, h6, h5, h4, h3, h2, h1]
  simp only [st0, Transcript.eval_initPatternLin]

theorem novaNIFSChallengeGadgetWith_complete {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm)) :
    Complete (novaNIFSChallengeGadgetWith hr perm')
      (novaNIFSChallengeSpec hr nativePerm) := by
  intro n h env inp _ _ hh
  dsimp only [novaNIFSChallengeGadgetWith] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  have hiPt := Transcript.absorbPointGadgetWith_implements hr hperm
  have hiFld := Transcript.absorbFieldGadgetWith_implements hr hperm
  have hiSq := Transcript.squeezeFieldGadgetWith_implements hr hperm
  set st0 := Transcript.initPatternLin (F := F) (rate := rate) DomainTag.novaNIFSIOPattern
    DomainTag.novaNIFSDomainSep
  refine bind_complete_step (x := (st0, inp.ppDigest)) hiFld hh trivial trivial fun st1 _ _ hh => ?_
  refine bind_complete_step (x := (st1, inp.running.commW)) hiPt hh trivial trivial fun st2 _ _ hh => ?_
  refine bind_complete_step (x := (st2, inp.running.commE)) hiPt hh trivial trivial fun st3 _ _ hh => ?_
  refine bind_complete_step (x := (st3, inp.running.u)) hiFld hh trivial trivial fun st4 _ _ hh => ?_
  refine bind_complete_step (x := (st4, inp.running.x)) hiFld hh trivial trivial fun st5 _ _ hh => ?_
  refine bind_complete_step (x := (st5, inp.fresh.commW)) hiPt hh trivial trivial fun st6 _ _ hh => ?_
  refine bind_complete_step (x := (st6, inp.fresh.x)) hiFld hh trivial trivial fun st7 _ _ hh => ?_
  refine bind_complete_step (x := (st7, inp.commT)) hiPt hh trivial trivial fun st8 _ _ hh => ?_
  refine bind_complete_step (x := st8) hiSq hh trivial trivial fun _ _ _ _ => ?_
  circuit_simp

theorem novaNIFSChallengeGadgetWith_implements {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm)) :
    Implements (novaNIFSChallengeGadgetWith hr perm')
      (novaNIFSChallengeSpec hr nativePerm) :=
  ⟨novaNIFSChallengeGadgetWith_sound hr hperm.sound,
   novaNIFSChallengeGadgetWith_complete hr hperm⟩

/-- Booleanity precondition on the four commitment curve points in a `NovaNIFSInput`. -/
def novaNIFSPointsValid (inp : NovaNIFSInput F) : Prop :=
  (inp.running.commW.isInf = 0 ∨ inp.running.commW.isInf = 1) ∧
  (inp.running.commE.isInf = 0 ∨ inp.running.commE.isInf = 1) ∧
  (inp.fresh.commW.isInf = 0 ∨ inp.fresh.commW.isInf = 1) ∧
  (inp.commT.isInf = 0 ∨ inp.commT.isInf = 1)

/-- End-to-end specification of `novaNIFSVerifyGadgetWith`: under boolean `isInf` flags on the
four commitment curve points, outputs exact `novaNIFSVerifyWith`. -/
def novaNIFSVerifySpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1))
    (challBits : Nat) : Spec F H NovaNIFSInput RelaxedR1CSInstance where
  pre inp := novaNIFSPointsValid inp
  post inp out := out = novaNIFSVerifyWith hr nativePerm challBits inp

theorem novaNIFSVerifyGadgetWith_sound {rate : Nat} (hr : 0 < rate)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hperm : Sound (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Sound (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hsm : Sound scalarMul' scalarMulBitsSpec)
    (hadd : Sound add' pointAddSpec) :
    Sound (novaNIFSVerifyGadgetWith hr fullBits challBits hle
        perm' toBitsStrict' scalarMul' add')
      (novaNIFSVerifySpec hr nativePerm challBits) := by
  intro n env inp hpre hc
  simp only [novaNIFSVerifySpec]
  dsimp only [novaNIFSVerifyGadgetWith] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  have hsCh := novaNIFSChallengeGadgetWith_sound hr hperm
  have hsMat := (materialize_implements (F := F) (H := H) "challenge r_lo").sound
  let P : RelaxedR1CSInstance (Lin F) → Prop := fun o =>
    evalShape (In := RelaxedR1CSInstance) env o =
      novaNIFSVerifyWith hr nativePerm challBits (evalShape (In := NovaNIFSInput) env inp)
  refine bind_sound_step (P := P) hsCh hc trivial fun rFull _ hCh hc => ?_
  refine bind_sound_step (P := P) hbits hc trivial fun rAllBits _ hBits hc => ?_
  set rBits : Vector (Lin F) challBits :=
    Vector.ofFn fun i : Fin challBits => rAllBits[i.val]'(Nat.lt_of_lt_of_le i.isLt hle)
  refine bind_sound_step (P := P) hsMat hc trivial fun rLo n3 hMat hcFold => ?_
  simp only [novaNIFSChallengeSpec, toBitsStrictModulusSpec, materializeSpec,
    evalShape_single, evalShape_vec] at hCh hBits hMat
  obtain ⟨hAllBool, _, _, hAllTestBit⟩ := hBits
  have hrBitsBool : ∀ i (hi : i < challBits),
      (rBits.map (Lin.eval env))[i] = 0 ∨ (rBits.map (Lin.eval env))[i] = 1 := by
    intro i hi
    have hbi := hAllBool ⟨i, Nat.lt_of_lt_of_le hi hle⟩
    simpa [rBits, IsBool, Vector.getElem_map, Vector.getElem_ofFn] using hbi
  have hrBitsVec : rBits.map (Lin.eval env) =
      Vector.ofFn fun i : Fin challBits =>
        if (PrimeField.toNat (novaNIFSChallengeWith hr nativePerm
            (evalShape (In := NovaNIFSInput) env inp))).testBit i.val then 1 else 0 := by
    apply Vector.ext
    intro i hi
    have hti := hAllTestBit ⟨i, Nat.lt_of_lt_of_le hi hle⟩
    simp only [rBits, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin] at hti ⊢
    rw [hti, hCh, FieldModel.primeField_toNat]
  have hrLoEq : rLo.eval env = bitsValue (rBits.map (Lin.eval env)) := by
    rw [hMat, eval_fromBitsLin_eq_bitsValue]
  set foldInp : NovaFoldInput challBits (Lin F) :=
    ⟨inp.running, inp.fresh, inp.commT, rLo, rBits⟩
  have hFoldPre : (novaFoldSpec (H := H) (k := challBits)).pre
      (evalShape (In := NovaFoldInput challBits) env foldInp) := by
    refine ⟨hpre, hrBitsBool, ?_⟩
    simpa [foldInp, evalShape_novaFoldInput] using hrLoEq
  have hsFold := novaFoldWith_sound hsm hadd n3 env foldInp hFoldPre hcFold
  simp only [novaFoldSpec] at hsFold
  dsimp only [P]
  rw [hsFold]
  simp only [novaNIFSVerifyWith, foldInp, evalShape_novaFoldInput, evalShape_novaNIFSInput,
    hrLoEq, hrBitsVec]

theorem novaNIFSVerifyGadgetWith_complete {rate : Nat} (hr : 0 < rate)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Implements (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hsm : Implements scalarMul' scalarMulBitsSpec)
    (hadd : Implements add' pointAddSpec) :
    Complete (novaNIFSVerifyGadgetWith hr fullBits challBits hle
        perm' toBitsStrict' scalarMul' add')
      (novaNIFSVerifySpec hr nativePerm challBits) := by
  intro n h env inp hpre _ hh
  dsimp only [novaNIFSVerifyGadgetWith] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  have hiCh := novaNIFSChallengeGadgetWith_implements hr hperm
  have hiMat := materialize_implements (F := F) (H := H) "challenge r_lo"
  refine bind_complete_step hiCh hh trivial trivial fun rFull _ _ hh => ?_
  refine bind_complete_step hbits hh trivial trivial fun rAllBits _ hBits hh => ?_
  set rBits : Vector (Lin F) challBits :=
    Vector.ofFn fun i : Fin challBits => rAllBits[i.val]'(Nat.lt_of_lt_of_le i.isLt hle)
  refine bind_complete_step hiMat hh trivial trivial fun rLo n3 hMat hhFold => ?_
  simp only [toBitsStrictModulusSpec, materializeSpec, evalShape_single, evalShape_vec] at hBits hMat
  have hrBitsBool : ∀ i (hi : i < challBits),
      (rBits.map (Lin.eval env))[i] = 0 ∨ (rBits.map (Lin.eval env))[i] = 1 := by
    intro i hi
    have hbi := hBits.1 ⟨i, Nat.lt_of_lt_of_le hi hle⟩
    simpa [rBits, IsBool, Vector.getElem_map, Vector.getElem_ofFn] using hbi
  have hrLoEq : rLo.eval env = bitsValue (rBits.map (Lin.eval env)) := by
    rw [hMat, eval_fromBitsLin_eq_bitsValue]
  set foldInp : NovaFoldInput challBits (Lin F) :=
    ⟨inp.running, inp.fresh, inp.commT, rLo, rBits⟩
  have hFoldPre : (novaFoldSpec (H := H) (k := challBits)).pre
      (evalShape (In := NovaFoldInput challBits) env foldInp) := by
    refine ⟨hpre, hrBitsBool, ?_⟩
    simpa [foldInp, evalShape_novaFoldInput] using hrLoEq
  exact novaFoldWith_complete hsm hadd n3 h env foldInp hFoldPre trivial hhFold

theorem novaNIFSVerifyGadgetWith_implements {rate : Nat} (hr : 0 < rate)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Implements (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hsm : Implements scalarMul' scalarMulBitsSpec)
    (hadd : Implements add' pointAddSpec) :
    Implements (novaNIFSVerifyGadgetWith hr fullBits challBits hle
        perm' toBitsStrict' scalarMul' add')
      (novaNIFSVerifySpec hr nativePerm challBits) :=
  ⟨novaNIFSVerifyGadgetWith_sound hr fullBits challBits hle
      hperm.sound hbits.sound hsm.sound hadd.sound,
   novaNIFSVerifyGadgetWith_complete hr fullBits challBits hle
      hperm hbits hsm hadd⟩

/-- Concrete end-to-end verification theorem for `novaNIFSVerifyCompact` backed by zero-constraint
`Lin.compact` Poseidon, canonical `toBitsCanonical fullBits`, `scalarMulBitsGadget`, and
`pointAddGadget`. -/
theorem novaNIFSVerifyCompact_implements {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1))
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hmod : FieldModel.modulus F ≤ 2 ^ fullBits) :
    Implements
      (novaNIFSVerifyCompact (F := F) (H := H) hr params
        fullBits challBits hle)
      (novaNIFSVerifySpec hr (poseidonPerm params) challBits) :=
  novaNIFSVerifyGadgetWith_implements hr fullBits challBits hle
    (poseidonPermCompactGadget_implements params)
    (toBitsCanonical_implements fullBits hmod)
    scalarMulBitsGadget_implements
    pointAddGadget_implements

/-- Specification of the checked end-to-end verifier `novaNIFSVerifyCheckedWith`:
- `pre`: only the RUNNING commitments (`running.commW`, `running.commE`) are on the curve. This is
  the invariant the caller owes (carried from the previous verified fold or the base case).
- `advice` (completeness-only, NOT assumed by `Sound`!): the prover-supplied commitments
  `fresh.commW` and `commT` are on the curve (canonical infinity, boolean `isInf`).
- `post`: the gadget has itself enforced `onCurve b` for `fresh.commW` and `commT`, the output is the
  native `novaNIFSVerifyWith`, and both output commitments are on the curve. -/
def novaNIFSVerifyCheckedSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (b : F)
    (challBits : Nat) : Spec F H NovaNIFSInput RelaxedR1CSInstance where
  pre inp := onCurve b inp.running.commW ∧ onCurve b inp.running.commE
  advice _ inp := onCurve b inp.fresh.commW ∧ onCurve b inp.commT
  post inp out :=
    (onCurve b inp.fresh.commW ∧ onCurve b inp.commT) ∧
    out = novaNIFSVerifyWith hr nativePerm challBits inp ∧
    onCurve b out.commW ∧ onCurve b out.commE

theorem novaNIFSVerifyCheckedWith_sound {rate : Nat} (hr : 0 < rate) (b : F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {assertOnCurve' : CurvePoint (Lin F) → Circuit F H Unit}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hoc : (assertOnCurveSpec (F := F) (H := H) b).Sound assertOnCurve')
    (hperm : Sound (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Sound (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hsm : Sound scalarMul' scalarMulBitsSpec)
    (hadd : Sound add' pointAddSpec) :
    Sound (novaNIFSVerifyCheckedWith hr fullBits challBits hle assertOnCurve'
        perm' toBitsStrict' scalarMul' add')
      (novaNIFSVerifyCheckedSpec hr nativePerm b challBits) := by
  intro n env inp hpre hc
  simp only [novaNIFSVerifyCheckedSpec, evalShape_novaNIFSInput, evalShape_relaxedR1CS] at hpre ⊢
  dsimp only [novaNIFSVerifyCheckedWith] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  circuit_simp at hc
  obtain ⟨hc1, hc2, hc3⟩ := hc
  have h1 := hoc.apply (n := n) (env := env) (x := inp.fresh.commW) trivial hc1
  have h2 := hoc.apply (env := env) (x := inp.commT) trivial hc2
  simp only [assertOnCurveSpec] at h1 h2
  have hvpre : novaNIFSPointsValid (evalShape (In := NovaNIFSInput) env inp) :=
    ⟨hpre.1.1, hpre.2.1, h1.1, h2.1⟩
  have hv := novaNIFSVerifyGadgetWith_sound hr fullBits challBits hle hperm hbits hsm hadd
    _ env inp hvpre hc3
  simp only [novaNIFSVerifySpec] at hv
  simp only [Circuit.output_bind_eq]
  refine ⟨⟨h1, h2⟩, hv, ?_⟩
  have hoc' := onCurve_novaNIFSVerifyWith hr nativePerm challBits
    (inp := evalShape (In := NovaNIFSInput) env inp) ⟨hpre.1, hpre.2, h1, h2⟩
  rw [← hv] at hoc'
  exact hoc'

theorem novaNIFSVerifyCheckedWith_complete {rate : Nat} (hr : 0 < rate) (b : F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {assertOnCurve' : CurvePoint (Lin F) → Circuit F H Unit}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hoc : (assertOnCurveSpec (F := F) (H := H) b).Implements assertOnCurve')
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Implements (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hsm : Implements scalarMul' scalarMulBitsSpec)
    (hadd : Implements add' pointAddSpec) :
    Complete (novaNIFSVerifyCheckedWith hr fullBits challBits hle assertOnCurve'
        perm' toBitsStrict' scalarMul' add')
      (novaNIFSVerifyCheckedSpec hr nativePerm b challBits) := by
  intro n h env inp hpre hadv hh
  simp only [novaNIFSVerifyCheckedSpec, evalShape_novaNIFSInput, evalShape_relaxedR1CS] at hpre hadv
  dsimp only [novaNIFSVerifyCheckedWith] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  circuit_simp at hh ⊢
  obtain ⟨hh1, hh2, hh3⟩ := hh
  have hc1 := hoc.complete.apply (n := n) (h := h) (env := env) (x := inp.fresh.commW)
    trivial hadv.1 trivial hh1
  have h1 := hoc.sound.apply (n := n) (env := env) (x := inp.fresh.commW) trivial hc1
  have hc2 := hoc.complete.apply (env := env) (h := h) (x := inp.commT) trivial hadv.2 trivial hh2
  have h2 := hoc.sound.apply (env := env) (x := inp.commT) trivial hc2
  simp only [assertOnCurveSpec] at h1 h2
  have hvpre : novaNIFSPointsValid (evalShape (In := NovaNIFSInput) env inp) :=
    ⟨hpre.1.1, hpre.2.1, h1.1, h2.1⟩
  exact ⟨hc1, hc2, novaNIFSVerifyGadgetWith_complete hr fullBits challBits hle hperm hbits hsm hadd
    _ h env inp hvpre trivial hh3⟩

theorem novaNIFSVerifyCheckedWith_implements {rate : Nat} (hr : 0 < rate) (b : F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {assertOnCurve' : CurvePoint (Lin F) → Circuit F H Unit}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hoc : (assertOnCurveSpec (F := F) (H := H) b).Implements assertOnCurve')
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Implements (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hsm : Implements scalarMul' scalarMulBitsSpec)
    (hadd : Implements add' pointAddSpec) :
    Implements (novaNIFSVerifyCheckedWith hr fullBits challBits hle assertOnCurve'
        perm' toBitsStrict' scalarMul' add')
      (novaNIFSVerifyCheckedSpec hr nativePerm b challBits) :=
  ⟨novaNIFSVerifyCheckedWith_sound hr b fullBits challBits hle hoc.sound hperm.sound hbits.sound
      hsm.sound hadd.sound,
   novaNIFSVerifyCheckedWith_complete hr b fullBits challBits hle hoc hperm hbits hsm hadd⟩

/-- Concrete end-to-end verification theorem for `novaNIFSVerifyCheckedCompact`: backed by
`assertOnCurve b`, zero-constraint `Lin.compact` Poseidon, canonical `toBitsCanonical fullBits`,
`scalarMulBitsGadget`, and `pointAddGadget`. `Sound` assumes nothing about `fresh.commW` and
`commT`. -/
theorem novaNIFSVerifyCheckedCompact_implements {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (b : F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hmod : FieldModel.modulus F ≤ 2 ^ fullBits) :
    Implements
      (novaNIFSVerifyCheckedCompact (F := F) (H := H) hr params b fullBits challBits hle)
      (novaNIFSVerifyCheckedSpec hr (poseidonPerm params) b challBits) :=
  novaNIFSVerifyCheckedWith_implements hr b fullBits challBits hle
    (assertOnCurve_implements b)
    (poseidonPermCompactGadget_implements params)
    (toBitsCanonical_implements fullBits hmod)
    scalarMulBitsGadget_implements
    pointAddGadget_implements

end GadgetProofs

end Lurk
