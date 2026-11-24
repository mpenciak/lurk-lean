module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Bits
public import LurkProofs.Gadgets.Curve
import LurkProofs.Gadgets.CurveGroup
public import LurkProofs.Gadgets.NonNative
public import LurkProofs.Gadgets.Poseidon
public import LurkProofs.Gadgets.Transcript
public import Lurk.Gadgets.NovaFold

/-!
# Verification of the Nova Relaxed R1CS folding verifier gadget

Proves:
1. Algebraic invariants: `onCurve_novaFold` (curve membership preservation for `commW'` and
   `commE'`) and `novaFold_relaxed_r1cs_row` (the Relaxed R1CS folding equation).
2. D12-compositional `Sound`, `Complete`, and `Implements` for `novaFoldWith` and
   `novaFoldStrictWith` (plus their default instantiations `novaFoldGadget` and
   `novaFoldStrictGadget`), using only `scalarMulBitsSpec`, `pointAddSpec`, and
   `assertVecBoolSpec` without unfolding curve gadget internals.
3. `assertVecBoolSpec` (`AssertSpec` in `LurkProofs.Gadgets.Bits`) composed in `novaFoldStrictWith`
   (AUD-12, AUD-13).
4. The single-field end-to-end NIFS verifier: `novaNIFSChallengeGadgetWith` (SAFE transcript
   bound to `ppDigest`), `novaNIFSVerifyGadgetWith` (unchecked; `pre` = boolean `isInf` flags), and
   the checked `novaNIFSVerifyCheckedWith` / `novaNIFSVerifyCheckedCompact` whose `Sound` assumes
   `onCurve b` only for the running commitments and nothing about `fresh.commW` / `commT`
   (AUD-6).
6. The cycle-aware Nova folding verifier (D17, AUD-1): `cycleFoldXWith` (`arity` public inputs
   folded mod `m` via `limbsMulAddMod`), `cycleNovaFoldWith` (with explicit no-wrap condition
   `cycleNovaFoldNoWrap` for `u' = u₁ + r`), `cycleNovaNIFSChallengeGadgetWith`,
   `cycleNovaNIFSVerifyGadgetWith` / `cycleNovaNIFSVerifyCompact`, and the checked
   `cycleNovaNIFSVerifyCheckedWith` / `cycleNovaNIFSVerifyCheckedCompact` whose `Sound` assumes
   nothing about prover-supplied `fresh.commW`, `commT`, or `fresh.x`.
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

section GadgetProofs

variable {F H : Type} [FieldModel F]

/-- Booleanity precondition on the four commitment curve points in a `NovaFoldInput`. -/
def novaFoldPointsValid {k : Nat} (inp : NovaFoldInput k F) : Prop :=
  IsBool inp.running.commW.isInf ∧
  IsBool inp.running.commE.isInf ∧
  IsBool inp.fresh.commW.isInf ∧
  IsBool inp.commT.isInf

/-- Challenge validity: `rBits` are boolean and recompose to `r`. -/
def novaFoldChallengeValid {k : Nat} (inp : NovaFoldInput k F) : Prop :=
  (∀ i (hi : i < k), IsBool inp.rBits[i]) ∧
  inp.r = ((bitsToNat inp.rBits : Nat) : F)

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
  have hRW2Inf : IsBool (rW2.isInf.eval env) := by
    have hEq := congrArg CurvePoint.isInf hSmW
    simp only at hEq
    rw [hEq]
    exact isInf_bool_scalarMulBits hW2
  have hAddW := hadd n1 env (inp.running.commW, rW2) ⟨hW1, hRW2Inf⟩ hcAddW
  simp only [pointAddSpec, evalShape_both, evalShape_curvePoint] at hAddW
  have hSmE := hsm n2 env ⟨inp.commT, inp.rBits⟩ ⟨hT, hBits⟩ hcSmE
  simp only [scalarMulBitsSpec, evalShape_scalarMulInput, evalShape_curvePoint] at hSmE
  have hRTInf : IsBool (rT.isInf.eval env) := by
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
  have hRW2Inf : IsBool (rW2.isInf.eval env) := by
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
  have hRTInf : IsBool (rT.isInf.eval env) := by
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
- `post`: guarantees `rBits` are boolean, `r = ((bitsToNat rBits : Nat) : F)`, and `out = novaFold inp`. -/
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
  circuit_simp [novaFoldStrictWith, assertEq, size_assertVecBool] at hc
  obtain ⟨hcBits, hRecomp, hcFold⟩ := hc
  have hBits := assertVecBool_sound k n env inp.rBits trivial hcBits
  simp only [assertVecBoolSpec, evalShape_vec] at hBits
  have hBoolLin : ∀ i : Fin k, IsBool (inp.rBits[i].eval env) := fun i => by
    simpa [Vector.getElem_map] using hBits i
  have hReq : inp.r.eval env = ((bitsToNat (inp.rBits.map (Lin.eval env)) : Nat) : F) := by
    have hEq := eq_constraint_iff.mp hRecomp
    rw [fromBitsLin_eval env inp.rBits hBoolLin] at hEq
    exact hEq.symm
  have hChall : novaFoldChallengeValid (evalShape (In := NovaFoldInput k) env inp) := by
    refine ⟨?_, ?_⟩
    · intro i hi
      simpa [evalShape_novaFoldInput, IsBool] using hBits ⟨i, hi⟩
    · simpa [evalShape_novaFoldInput] using hReq
  have hFoldOut := novaFoldWith_sound hsm hadd n env inp ⟨hpre, hChall⟩ hcFold
  simp only [novaFoldSpec] at hFoldOut
  circuit_simp [novaFoldStrictSpec, novaFoldStrictWith, assertEq, size_assertVecBool]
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
  circuit_simp [novaFoldStrictWith, assertEq, Circuit.allocCount_ops, size_assertVecBool] at hh ⊢
  obtain ⟨hhBits, hhFold⟩ := hh
  have hBitsFin : ∀ i : Fin k, IsBool (inp.rBits[i].eval env) := fun i => hBits i.val i.isLt
  have hcBits := assertVecBool_complete k n h env inp.rBits trivial
    (by simpa [assertVecBoolSpec, evalShape_vec, Vector.getElem_map] using hBitsFin) trivial hhBits
  have hcRecomp : ((fromBitsLin inp.rBits).eval env - inp.r.eval env) * 1 = 0 := by
    rw [fromBitsLin_eval env inp.rBits hBitsFin, hReq, sub_self, zero_mul]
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
  have hr0 : st0.remaining = [.absorb 16, .squeeze 1] := rfl
  refine bind_complete_step (x := (st0, inp.ppDigest)) hiFld hh trivial
    (by simp [Transcript.absorbFieldSpec, hr0]; rfl) fun st1 _ h1 hh => ?_
  have hr1 : st1.remaining = [.absorb 15, .squeeze 1] := by
    have h1r := congrArg TranscriptState.remaining h1
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbFieldWith_remaining,
      hr0] at h1r
    exact h1r
  refine bind_complete_step (x := (st1, inp.running.commW)) hiPt hh trivial
    (by simp [Transcript.absorbPointSpec, hr1]; rfl) fun st2 _ h2 hh => ?_
  have hr2 : st2.remaining = [.absorb 12, .squeeze 1] := by
    have h2r := congrArg TranscriptState.remaining h2
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbPointWith_remaining,
      hr1] at h2r
    exact h2r
  refine bind_complete_step (x := (st2, inp.running.commE)) hiPt hh trivial
    (by simp [Transcript.absorbPointSpec, hr2]; rfl) fun st3 _ h3 hh => ?_
  have hr3 : st3.remaining = [.absorb 9, .squeeze 1] := by
    have h3r := congrArg TranscriptState.remaining h3
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbPointWith_remaining,
      hr2] at h3r
    exact h3r
  refine bind_complete_step (x := (st3, inp.running.u)) hiFld hh trivial
    (by simp [Transcript.absorbFieldSpec, hr3]; rfl) fun st4 _ h4 hh => ?_
  have hr4 : st4.remaining = [.absorb 8, .squeeze 1] := by
    have h4r := congrArg TranscriptState.remaining h4
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbFieldWith_remaining,
      hr3] at h4r
    exact h4r
  refine bind_complete_step (x := (st4, inp.running.x)) hiFld hh trivial
    (by simp [Transcript.absorbFieldSpec, hr4]; rfl) fun st5 _ h5 hh => ?_
  have hr5 : st5.remaining = [.absorb 7, .squeeze 1] := by
    have h5r := congrArg TranscriptState.remaining h5
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbFieldWith_remaining,
      hr4] at h5r
    exact h5r
  refine bind_complete_step (x := (st5, inp.fresh.commW)) hiPt hh trivial
    (by simp [Transcript.absorbPointSpec, hr5]; rfl) fun st6 _ h6 hh => ?_
  have hr6 : st6.remaining = [.absorb 4, .squeeze 1] := by
    have h6r := congrArg TranscriptState.remaining h6
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbPointWith_remaining,
      hr5] at h6r
    exact h6r
  refine bind_complete_step (x := (st6, inp.fresh.x)) hiFld hh trivial
    (by simp [Transcript.absorbFieldSpec, hr6]; rfl) fun st7 _ h7 hh => ?_
  have hr7 : st7.remaining = [.absorb 3, .squeeze 1] := by
    have h7r := congrArg TranscriptState.remaining h7
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbFieldWith_remaining,
      hr6] at h7r
    exact h7r
  refine bind_complete_step (x := (st7, inp.commT)) hiPt hh trivial
    (by simp [Transcript.absorbPointSpec, hr7]; rfl) fun st8 _ h8 hh => ?_
  have hr8 : st8.remaining = [.squeeze 1] := by
    have h8r := congrArg TranscriptState.remaining h8
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbPointWith_remaining,
      hr7] at h8r
    exact h8r
  refine bind_complete_step (x := st8) hiSq hh trivial
    (by simp [Transcript.squeezeFieldSpec, hr8]; rfl) fun _ _ _ _ => ?_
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
  IsBool inp.running.commW.isInf ∧
  IsBool inp.running.commE.isInf ∧
  IsBool inp.fresh.commW.isInf ∧
  IsBool inp.commT.isInf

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
      IsBool (rBits.map (Lin.eval env))[i] := by
    intro i hi
    have hbi := hAllBool ⟨i, Nat.lt_of_lt_of_le hi hle⟩
    simpa [rBits, Vector.getElem_map, Vector.getElem_ofFn] using hbi
  have hrBitsVec : rBits.map (Lin.eval env) =
      Vector.ofFn fun i : Fin challBits =>
        if (PrimeField.toNat (novaNIFSChallengeWith hr nativePerm
            (evalShape (In := NovaNIFSInput) env inp))).testBit i.val then 1 else 0 := by
    apply Vector.ext
    intro i hi
    have hti := hAllTestBit ⟨i, Nat.lt_of_lt_of_le hi hle⟩
    simp only [rBits, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin] at hti ⊢
    rw [hti, hCh, FieldModel.primeField_toNat]
  have hrLoEq : rLo.eval env = ((bitsToNat (rBits.map (Lin.eval env)) : Nat) : F) := by
    rw [hMat, fromBitsLin_eval env rBits (fun i => by simpa [rBits] using hAllBool ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩)]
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
      IsBool (rBits.map (Lin.eval env))[i] := by
    intro i hi
    have hbi := hBits.1 ⟨i, Nat.lt_of_lt_of_le hi hle⟩
    simpa [rBits, Vector.getElem_map, Vector.getElem_ofFn] using hbi
  have hrLoEq : rLo.eval env = ((bitsToNat (rBits.map (Lin.eval env)) : Nat) : F) := by
    rw [hMat, fromBitsLin_eval env rBits (fun i => by simpa [rBits] using hBits.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩)]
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

/-! ## Cycle-aware Nova folding verifier (D17, AUD-1) -/

@[ext] theorem CycleRelaxedR1CSInstance.ext {arity k : Nat} {α : Type}
    {a b : CycleRelaxedR1CSInstance arity k α}
    (hW : a.commW = b.commW) (hE : a.commE = b.commE) (hu : a.u = b.u) (hx : a.x = b.x) :
    a = b := by
  cases a; cases b; simp_all

/-- Folding preserves curve membership of both commitment points on the cycle. -/
theorem onCurve_cycleNovaFold {b : F} {arity k chBits : Nat} (w : Nat) (mLimbs : Limbs k F)
    {inp : CycleNovaFoldInput arity k chBits F} (h : cycleNovaFoldOnCurve b inp) :
    onCurve b (cycleNovaFold w mLimbs inp).commW ∧ onCurve b (cycleNovaFold w mLimbs inp).commE := by
  obtain ⟨hW1, hE1, hW2, hT⟩ := h
  exact ⟨onCurve_pointAdd hW1 (onCurve_scalarMulBits hW2),
         onCurve_pointAdd hE1 (onCurve_scalarMulBits hT)⟩

/-- For `k`-bit `bits` with `2 ^ k ≤ modulus F`, `toNat ((bitsToNat bits : Nat) : F) = bitsToNat bits`
(in particular `< 2 ^ k`). -/
theorem toNat_cast_bitsToNat {k : Nat} (bits : Vector F k)
    (hk : 2 ^ k ≤ FieldModel.modulus F) :
    FieldModel.toNat ((bitsToNat bits : Nat) : F) = bitsToNat bits :=
  FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le (bitsToNat_lt bits) hk)

/-- Booleanity precondition on the four commitment curve points in a `CycleNovaFoldInput`. -/
def cycleNovaFoldPointsValid {arity k chBits : Nat} (inp : CycleNovaFoldInput arity k chBits F) :
    Prop :=
  IsBool inp.running.commW.isInf ∧
  IsBool inp.running.commE.isInf ∧
  IsBool inp.fresh.commW.isInf ∧
  IsBool inp.commT.isInf

/-- Challenge validity: `rBits` are boolean and `r = ((bitsToNat rBits : Nat) : F)`. -/
def cycleNovaFoldChallengeValid {arity k chBits : Nat} (inp : CycleNovaFoldInput arity k chBits F) :
    Prop :=
  (∀ i (hi : i < chBits), IsBool inp.rBits[i]) ∧
  inp.r = ((bitsToNat inp.rBits : Nat) : F)

/-- Under challenge validity and `cycleNovaFoldNoWrap`, the native `u' = u₁ + r` is the integer sum
`u₁ + r` (no wrap modulo `modulus F`), `r < 2 ^ chBits`, and `u'` is still below the other modulus
`m = limbsToNat w mLimbs` (so it also equals the sum modulo `m`). -/
theorem cycleNovaFold_u_noWrap {arity k chBits : Nat} (w : Nat) (mLimbs : Limbs k F)
    {inp : CycleNovaFoldInput arity k chBits F} (hch : cycleNovaFoldChallengeValid inp)
    (hnw : cycleNovaFoldNoWrap w mLimbs inp) :
    FieldModel.toNat (cycleNovaFold w mLimbs inp).u =
        FieldModel.toNat inp.running.u + FieldModel.toNat inp.r ∧
      FieldModel.toNat inp.r < 2 ^ chBits ∧
      FieldModel.toNat (cycleNovaFold w mLimbs inp).u < limbsToNat w mLimbs := by
  simp only [cycleNovaFoldNoWrap, FieldModel.primeField_toNat, FieldModel.primeField_modulus] at hnw
  obtain ⟨hnw1, hnw2⟩ := hnw
  have hk : 2 ^ chBits ≤ FieldModel.modulus F := by omega
  have hr : FieldModel.toNat inp.r = bitsToNat inp.rBits := by
    rw [hch.2]; exact toNat_cast_bitsToNat inp.rBits hk
  have hrlt : FieldModel.toNat inp.r < 2 ^ chBits := hr ▸ bitsToNat_lt inp.rBits
  have hsum : FieldModel.toNat inp.running.u + FieldModel.toNat inp.r < FieldModel.modulus F := by
    omega
  have hcast : ((FieldModel.toNat inp.running.u + FieldModel.toNat inp.r : Nat) : F) =
      inp.running.u + inp.r := by
    simp only [Nat.cast_add, FieldModel.cast_toNat]
  have hu : FieldModel.toNat (cycleNovaFold w mLimbs inp).u =
      FieldModel.toNat inp.running.u + FieldModel.toNat inp.r := by
    change FieldModel.toNat (inp.running.u + inp.r) = _
    rw [← hcast, FieldModel.toNat_natCast_of_lt hsum]
  exact ⟨hu, hrlt, by omega⟩

/-! ### `cycleFoldXWith`: folding the non-native public inputs -/

/-- The completeness-only side condition of `limbsMulAddMod` for one public input
`(x₁ + r · x₂) mod m`: the quotient fits in `k` limbs and `x₁ + (r · x₂) mod m < 2 m`. It holds
whenever `r < m`, `x₁ < m` and `x₂` is `w`-bounded (`limbsMulAddMod_advice_of_lt`). -/
def cycleMulAddAdvice (w : Nat) {k : Nat} (mLimbs : Limbs k F) (x₁ r x₂ : Limbs k F) : Prop :=
  (limbsToNat w r * limbsToNat w x₂) / limbsToNat w mLimbs < (2 ^ w) ^ k ∧
  limbsToNat w x₁ + (limbsToNat w r * limbsToNat w x₂) % limbsToNat w mLimbs <
    2 * limbsToNat w mLimbs

/-- Specification of `cycleFoldXWith`: for `w`-bounded inputs, the output vector is the componentwise
`natToLimbs k w ((x₁[j] + r · x₂[j]) % m)` (`Nat` arithmetic on the limb values). -/
def cycleFoldXSpec {arity k : Nat} (w : Nat) (mLimbs : Limbs k F) :
    Spec F H (Triple (VecOf (Limbs k) arity) (Limbs k) (VecOf (Limbs k) arity))
      (VecOf (Limbs k) arity) where
  pre inp := (∀ j (hj : j < arity), limbsBounded w inp.1[j]) ∧ limbsBounded w inp.2.1 ∧
    (∀ j (hj : j < arity), limbsBounded w inp.2.2[j])
  advice _ inp := ∀ j (hj : j < arity), cycleMulAddAdvice w mLimbs inp.1[j] inp.2.1 inp.2.2[j]
  post inp out := out = Vector.ofFn fun j : Fin arity =>
    natToLimbs k w ((limbsToNat w inp.1[j] + limbsToNat w inp.2.1 * limbsToNat w inp.2.2[j]) %
      limbsToNat w mLimbs)

theorem cycleFoldXWith_sound {arity k w : Nat} {mLimbs : Limbs k F}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hmul : Sound mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Sound (cycleFoldXWith (arity := arity) mulAddMod') (cycleFoldXSpec w mLimbs) := by
  intro n env inp hpre hc
  simp only [cycleFoldXSpec, evalShape_both, evalShape_vecOf, Vector.getElem_map] at hpre ⊢
  obtain ⟨hb1, hbr, hb2⟩ := hpre
  simp only [cycleFoldXWith, constraintsHold_scope, output_scope] at hc ⊢
  set xs : Vector (Triple (Limbs k) (Limbs k) (Limbs k) (Lin F)) arity :=
    Vector.ofFn fun j : Fin arity => (inp.1[j], (inp.2.1, inp.2.2[j])) with hxs
  have hget := Circuit.output_mapVec_get env n xs mulAddMod'
    (fun x y => (limbsMulAddModSpec (H := H) w mLimbs).post (evalShape env x) (evalShape env y))
    hc (by
      intro i hi m hcm
      have hpreI : (limbsMulAddModSpec (H := H) w mLimbs).pre (evalShape env xs[i]) := by
        simp only [hxs, Vector.getElem_ofFn, limbsMulAddModSpec, evalShape_both]
        exact ⟨hb1 i hi, hbr, hb2 i hi⟩
      exact hmul m env xs[i] hpreI hcm)
  apply Vector.ext
  intro i hi
  have hi' := hget i hi
  simp only [limbsMulAddModSpec, hxs, Vector.getElem_ofFn, evalShape_both] at hi'
  obtain ⟨hbd, hval⟩ := hi'
  simp only [Vector.getElem_map, Vector.getElem_ofFn]
  rw [limbs_eq_natToLimbs hbd, hval]
  simp only [Fin.getElem_fin, Vector.getElem_map]

theorem cycleFoldXWith_complete {arity k w : Nat} {mLimbs : Limbs k F}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hmul : Implements mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Complete (cycleFoldXWith (arity := arity) mulAddMod') (cycleFoldXSpec w mLimbs) := by
  intro n h env inp hpre hadv hh
  simp only [cycleFoldXSpec, evalShape_both, evalShape_vecOf, Vector.getElem_map] at hpre hadv
  obtain ⟨hb1, hbr, hb2⟩ := hpre
  simp only [cycleFoldXWith, honest_scope, constraintsHold_scope] at hh ⊢
  exact Circuit.constraintsHold_mapVec_of_honest h env n _ mulAddMod' hh (by
    intro i hi m hhm
    simp only [Vector.getElem_ofFn] at hhm ⊢
    refine hmul.complete m h env _ ?_ ?_ hhm
    · simp only [limbsMulAddModSpec]
      exact ⟨hb1 i hi, hbr, hb2 i hi⟩
    · simp only [limbsMulAddModSpec]
      exact hadv i hi)

theorem cycleFoldXWith_implements {arity k w : Nat} {mLimbs : Limbs k F}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hmul : Implements mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Implements (cycleFoldXWith (arity := arity) mulAddMod') (cycleFoldXSpec w mLimbs) :=
  ⟨cycleFoldXWith_sound hmul.sound, cycleFoldXWith_complete hmul⟩

/-! ### `cycleNovaFoldWith` -/

/-- Specification of `cycleNovaFoldWith`:
- `pre`: valid `isInf` flags, a valid challenge (`rBits` boolean, `r = ((bitsToNat rBits : Nat) : F)`),
  `w`-bounded `rLimbs`, and `w`-bounded limbs for every public input of `running` and `fresh`;
- `advice` (completeness-only): the `limbsMulAddMod` side conditions for every public input
  (`cycleMulAddAdvice`), which hold e.g. when `rLimbs < m` and `running.x[j] < m`;
- `post`: the output is the native `cycleNovaFold`, and, under the explicit no-wrap condition
  `cycleNovaFoldNoWrap` (caller-owned), `toNat u' = toNat u₁ + toNat r` with `r < 2 ^ chBits` and
  `toNat u' < m`, so the native `u'` is also the sum modulo the other field's modulus. -/
def cycleNovaFoldSpec {arity k chBits : Nat} (w : Nat) (mLimbs : Limbs k F) :
    Spec F H (CycleNovaFoldInput arity k chBits) (CycleRelaxedR1CSInstance arity k) where
  pre inp := cycleNovaFoldPointsValid inp ∧ cycleNovaFoldChallengeValid inp ∧
    limbsBounded w inp.rLimbs ∧
    ∀ j (hj : j < arity), limbsBounded w inp.running.x[j] ∧ limbsBounded w inp.fresh.x[j]
  advice _ inp := ∀ j (hj : j < arity),
    cycleMulAddAdvice w mLimbs inp.running.x[j] inp.rLimbs inp.fresh.x[j]
  post inp out :=
    out = cycleNovaFold w mLimbs inp ∧
    (cycleNovaFoldNoWrap w mLimbs inp →
      FieldModel.toNat out.u = FieldModel.toNat inp.running.u + FieldModel.toNat inp.r ∧
      FieldModel.toNat inp.r < 2 ^ chBits ∧ FieldModel.toNat out.u < limbsToNat w mLimbs)

private def scalarMulSpecPred (P : CurvePoint F → Prop) {k : Nat} :
    Spec F H (ScalarMulInput k) CurvePoint where
  pre inp := P inp.point ∧ ∀ i (hi : i < k), IsBool inp.bits[i]
  post inp out := out = scalarMulBits inp.point inp.bits

private def cycleNovaFoldSpecPred (P : CurvePoint F → Prop) {arity k chBits : Nat}
    (w : Nat) (mLimbs : Limbs k F) :
    Spec F H (CycleNovaFoldInput arity k chBits) (CycleRelaxedR1CSInstance arity k) where
  pre inp := cycleNovaFoldPointsValid inp ∧ P inp.fresh.commW ∧ P inp.commT ∧
    cycleNovaFoldChallengeValid inp ∧
    limbsBounded w inp.rLimbs ∧
    ∀ j (hj : j < arity), limbsBounded w inp.running.x[j] ∧ limbsBounded w inp.fresh.x[j]
  advice _ inp := ∀ j (hj : j < arity),
    cycleMulAddAdvice w mLimbs inp.running.x[j] inp.rLimbs inp.fresh.x[j]
  post inp out :=
    out = cycleNovaFold w mLimbs inp ∧
    (cycleNovaFoldNoWrap w mLimbs inp →
      FieldModel.toNat out.u = FieldModel.toNat inp.running.u + FieldModel.toNat inp.r ∧
      FieldModel.toNat inp.r < 2 ^ chBits ∧ FieldModel.toNat out.u < limbsToNat w mLimbs)

private theorem cycleNovaFoldWith_sound_pred {P : CurvePoint F → Prop} {arity k chBits w : Nat}
    {mLimbs : Limbs k F}
    {scalarMul' : ScalarMulInput chBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hsm : Sound scalarMul' (scalarMulSpecPred P))
    (hadd : Sound add' pointAddSpec)
    (hmul : Sound mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Sound (cycleNovaFoldWith (arity := arity) scalarMul' add' mulAddMod')
      (cycleNovaFoldSpecPred P w mLimbs) := by
  intro n env inp hpre hc
  obtain ⟨⟨hW1, hE1, hW2, hT⟩, hW2P, hTP, hchal, hrL, hxb⟩ := hpre
  simp only [evalShape_cycleNovaFoldInput, evalShape_cycleRelaxedR1CS, evalShape_cycleR1CS,
    evalShape_curvePoint, Vector.getElem_map] at hW1 hE1 hW2 hT hW2P hTP hxb hrL
  dsimp only [cycleNovaFoldWith] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let Q : CycleRelaxedR1CSInstance arity k (Lin F) → Prop := fun o =>
    (cycleNovaFoldSpecPred (H := H) P w mLimbs).post
      (evalShape (In := CycleNovaFoldInput arity k chBits) env inp)
      (evalShape (In := CycleRelaxedR1CSInstance arity k) env o)
  refine bind_sound_step (P := Q) (x := ⟨inp.fresh.commW, inp.rBits⟩) hsm hc ⟨hW2P, hchal.1⟩
    fun rW2 n1 hSmW hc => ?_
  simp only [scalarMulSpecPred, evalShape_scalarMulInput, evalShape_curvePoint] at hSmW
  have hRW2Inf : IsBool (rW2.isInf.eval env) := by
    have hEq := congrArg CurvePoint.isInf hSmW
    simp only at hEq
    rw [hEq]
    exact isInf_bool_scalarMulBits hW2
  refine bind_sound_step (P := Q) (x := (inp.running.commW, rW2)) hadd hc ⟨hW1, hRW2Inf⟩
    fun commW' n2 hAddW hc => ?_
  simp only [pointAddSpec, evalShape_both, evalShape_curvePoint] at hAddW
  refine bind_sound_step (P := Q) (x := ⟨inp.commT, inp.rBits⟩) hsm hc ⟨hTP, hchal.1⟩
    fun rT n3 hSmE hc => ?_
  simp only [scalarMulSpecPred, evalShape_scalarMulInput, evalShape_curvePoint] at hSmE
  have hRTInf : IsBool (rT.isInf.eval env) := by
    have hEq := congrArg CurvePoint.isInf hSmE
    simp only at hEq
    rw [hEq]
    exact isInf_bool_scalarMulBits hT
  refine bind_sound_step (P := Q) (x := (inp.running.commE, rT)) hadd hc ⟨hE1, hRTInf⟩
    fun commE' n4 hAddE hc => ?_
  simp only [pointAddSpec, evalShape_both, evalShape_curvePoint] at hAddE
  have hXpre : (cycleFoldXSpec (H := H) w mLimbs).pre
      (evalShape (In := Triple (VecOf (Limbs k) arity) (Limbs k) (VecOf (Limbs k) arity)) env
        (inp.running.x, (inp.rLimbs, inp.fresh.x))) := by
    simp only [cycleFoldXSpec, evalShape_both, evalShape_vecOf, Vector.getElem_map]
    exact ⟨fun j hj => (hxb j hj).1, hrL, fun j hj => (hxb j hj).2⟩
  refine bind_sound_step (P := Q) (x := (inp.running.x, (inp.rLimbs, inp.fresh.x)))
    (cycleFoldXWith_sound hmul) hc hXpre fun xs' n5 hX hc => ?_
  simp only [cycleFoldXSpec, evalShape_both, evalShape_vecOf] at hX
  simp only [Q, cycleNovaFoldSpecPred, Circuit.output_pure]
  have hEq : evalShape (In := CycleRelaxedR1CSInstance arity k) env
      (⟨commW', commE', inp.running.u + inp.r, xs'⟩ : CycleRelaxedR1CSInstance arity k (Lin F)) =
      cycleNovaFold w mLimbs (evalShape (In := CycleNovaFoldInput arity k chBits) env inp) := by
    apply CycleRelaxedR1CSInstance.ext
    · exact hAddW.trans (by rw [hSmW]; rfl)
    · exact hAddE.trans (by rw [hSmE]; rfl)
    · simp [cycleNovaFold]
    · refine hX.trans ?_
      apply Vector.ext
      intro i hi
      simp [cycleNovaFold, Vector.getElem_map, Vector.getElem_ofFn]
  exact ⟨hEq, fun hnw => by
    rw [hEq]
    exact cycleNovaFold_u_noWrap w mLimbs hchal hnw⟩

theorem cycleNovaFoldWith_sound {arity k chBits w : Nat} {mLimbs : Limbs k F}
    {scalarMul' : ScalarMulInput chBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hsm : Sound scalarMul' scalarMulBitsSpec)
    (hadd : Sound add' pointAddSpec)
    (hmul : Sound mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Sound (cycleNovaFoldWith (arity := arity) scalarMul' add' mulAddMod')
      (cycleNovaFoldSpec w mLimbs) := by
  intro n env inp hpre hc
  exact cycleNovaFoldWith_sound_pred (P := fun p => IsBool p.isInf) hsm hadd hmul n env inp
    ⟨hpre.1, hpre.1.2.2.1, hpre.1.2.2.2, hpre.2⟩ hc

private theorem cycleNovaFoldWith_complete_pred {P : CurvePoint F → Prop} {arity k chBits w : Nat}
    {mLimbs : Limbs k F}
    {scalarMul' : ScalarMulInput chBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hsm : Implements scalarMul' (scalarMulSpecPred P))
    (hadd : Implements add' pointAddSpec)
    (hmul : Implements mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Complete (cycleNovaFoldWith (arity := arity) scalarMul' add' mulAddMod')
      (cycleNovaFoldSpecPred P w mLimbs) := by
  intro n h env inp hpre hadv hh
  obtain ⟨⟨hW1, hE1, hW2, hT⟩, hW2P, hTP, hchal, hrL, hxb⟩ := hpre
  simp only [evalShape_cycleNovaFoldInput, evalShape_cycleRelaxedR1CS, evalShape_cycleR1CS,
    evalShape_curvePoint, Vector.getElem_map] at hW1 hE1 hW2 hT hW2P hTP hxb hrL
  dsimp only [cycleNovaFoldWith] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  refine bind_complete_step hsm hh ⟨hW2P, hchal.1⟩ trivial fun rW2 n1 hSmW hh => ?_
  simp only [scalarMulSpecPred, evalShape_scalarMulInput, evalShape_curvePoint] at hSmW
  have hRW2Inf : IsBool (rW2.isInf.eval env) := by
    have hEq := congrArg CurvePoint.isInf hSmW
    simp only at hEq
    rw [hEq]
    exact isInf_bool_scalarMulBits hW2
  refine bind_complete_step hadd hh ⟨hW1, hRW2Inf⟩ trivial fun commW' n2 hAddW hh => ?_
  refine bind_complete_step hsm hh ⟨hTP, hchal.1⟩ trivial fun rT n3 hSmE hh => ?_
  simp only [scalarMulSpecPred, evalShape_scalarMulInput, evalShape_curvePoint] at hSmE
  have hRTInf : IsBool (rT.isInf.eval env) := by
    have hEq := congrArg CurvePoint.isInf hSmE
    simp only at hEq
    rw [hEq]
    exact isInf_bool_scalarMulBits hT
  refine bind_complete_step hadd hh ⟨hE1, hRTInf⟩ trivial fun commE' n4 hAddE hh => ?_
  have hXpre : (cycleFoldXSpec (H := H) w mLimbs).pre
      (evalShape (In := Triple (VecOf (Limbs k) arity) (Limbs k) (VecOf (Limbs k) arity)) env
        (inp.running.x, (inp.rLimbs, inp.fresh.x))) := by
    simp only [cycleFoldXSpec, evalShape_both, evalShape_vecOf, Vector.getElem_map]
    exact ⟨fun j hj => (hxb j hj).1, hrL, fun j hj => (hxb j hj).2⟩
  have hXadv : (cycleFoldXSpec (H := H) w mLimbs).advice h
      (evalShape (In := Triple (VecOf (Limbs k) arity) (Limbs k) (VecOf (Limbs k) arity)) env
        (inp.running.x, (inp.rLimbs, inp.fresh.x))) := by
    simp only [cycleFoldXSpec, evalShape_both, evalShape_vecOf, Vector.getElem_map]
    simp only [cycleNovaFoldSpecPred, evalShape_cycleNovaFoldInput, evalShape_cycleRelaxedR1CS,
      evalShape_cycleR1CS, Vector.getElem_map] at hadv
    exact hadv
  refine bind_complete_step (cycleFoldXWith_implements hmul) hh hXpre hXadv
    fun xs' n5 hX hh => ?_
  circuit_simp

theorem cycleNovaFoldWith_complete {arity k chBits w : Nat} {mLimbs : Limbs k F}
    {scalarMul' : ScalarMulInput chBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hsm : Implements scalarMul' scalarMulBitsSpec)
    (hadd : Implements add' pointAddSpec)
    (hmul : Implements mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Complete (cycleNovaFoldWith (arity := arity) scalarMul' add' mulAddMod')
      (cycleNovaFoldSpec w mLimbs) := by
  intro n h env inp hpre hadv hh
  exact cycleNovaFoldWith_complete_pred (P := fun p => IsBool p.isInf) hsm hadd hmul n h env inp
    ⟨hpre.1, hpre.1.2.2.1, hpre.1.2.2.2, hpre.2⟩ hadv hh

theorem cycleNovaFoldWith_implements {arity k chBits w : Nat} {mLimbs : Limbs k F}
    {scalarMul' : ScalarMulInput chBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hsm : Implements scalarMul' scalarMulBitsSpec)
    (hadd : Implements add' pointAddSpec)
    (hmul : Implements mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Implements (cycleNovaFoldWith (arity := arity) scalarMul' add' mulAddMod')
      (cycleNovaFoldSpec w mLimbs) :=
  ⟨cycleNovaFoldWith_sound hsm.sound hadd.sound hmul.sound,
   cycleNovaFoldWith_complete hsm hadd hmul⟩

/-! ### `cycleNovaNIFSChallengeGadgetWith` -/

theorem eval_limbsVecFlat {arity k : Nat} (env : Env F) (xs : Vector (Limbs k (Lin F)) arity) :
    (limbsVecFlat xs).map (Lin.eval env) =
      limbsVecFlat (xs.map (evalShape (In := Limbs k) env)) := by
  simp [limbsVecFlat, List.map_flatMap, List.flatMap_map, Vector.toList_map, evalShape_limbs]

theorem evalShape_listOfSingle (env : Env F) (l : ListOf Single (Lin F)) :
    evalShape (In := ListOf Single) env l = l.map (Lin.eval env) := rfl

/-- Specification of `cycleNovaNIFSChallengeGadgetWith`: unconditionally computes the exact
Fiat-Shamir challenge scalar `cycleNovaNIFSChallengeWith`. -/
def cycleNovaNIFSChallengeSpec {arity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (CycleNovaNIFSInput arity k) Single where
  pre _ := True
  post inp out := out = cycleNovaNIFSChallengeWith hr nativePerm inp

theorem cycleNovaNIFSChallengeGadgetWith_sound {arity k rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : Sound (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm)) :
    Sound (cycleNovaNIFSChallengeGadgetWith (arity := arity) (k := k) hr perm')
      (cycleNovaNIFSChallengeSpec hr nativePerm) := by
  intro n env inp _ hc
  simp only [cycleNovaNIFSChallengeSpec, evalShape_single]
  dsimp only [cycleNovaNIFSChallengeGadgetWith] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  have hsPt := Transcript.absorbPointGadgetWith_sound hr hperm
  have hsFld := Transcript.absorbFieldGadgetWith_sound hr hperm
  have hsFlds := Transcript.absorbFieldsGadgetWith_soundSpec hr hperm
  have hsSq := Transcript.squeezeFieldGadgetWith_sound hr hperm
  set st0 := Transcript.initPatternLin (F := F) (rate := rate)
    (DomainTag.novaCycleNIFSIOPattern (14 + 2 * arity * k)) DomainTag.novaCycleNIFSDomainSep
  let P : Lin F → Prop := fun o =>
    o.eval env = cycleNovaNIFSChallengeWith hr nativePerm
      (evalShape (In := CycleNovaNIFSInput arity k) env inp)
  refine bind_sound_step (P := P) (x := (st0, inp.ppDigest)) hsFld hc trivial
    fun st1 _ h1 hc => ?_
  refine bind_sound_step (P := P) (x := (st1, inp.running.commW)) hsPt hc trivial
    fun st2 _ h2 hc => ?_
  refine bind_sound_step (P := P) (x := (st2, inp.running.commE)) hsPt hc trivial
    fun st3 _ h3 hc => ?_
  refine bind_sound_step (P := P) (x := (st3, inp.running.u)) hsFld hc trivial
    fun st4 _ h4 hc => ?_
  refine bind_sound_step (P := P) (x := (st4, limbsVecFlat inp.running.x)) hsFlds hc trivial
    fun st5 _ h5 hc => ?_
  refine bind_sound_step (P := P) (x := (st5, inp.fresh.commW)) hsPt hc trivial
    fun st6 _ h6 hc => ?_
  refine bind_sound_step (P := P) (x := (st6, limbsVecFlat inp.fresh.x)) hsFlds hc trivial
    fun st7 _ h7 hc => ?_
  refine bind_sound_step (P := P) (x := (st7, inp.commT)) hsPt hc trivial
    fun st8 _ h8 hc => ?_
  refine bind_sound_step (P := P) (x := st8) hsSq hc trivial fun sqOut _ hSq _ => ?_
  simp only [Transcript.absorbPointSpec, Transcript.absorbFieldSpec, Transcript.absorbFieldsSpec,
    Transcript.squeezeFieldSpec, evalShape_both, evalShape_single, evalShape_listOfSingle,
    eval_limbsVecFlat] at h1 h2 h3 h4 h5 h6 h7 h8 hSq
  have h1Sq : sqOut.1.eval env =
      (Transcript.squeezeFieldWith hr nativePerm (evalShape env st8)).1 :=
    congrArg Prod.fst hSq
  simp only [P, cycleNovaNIFSChallengeWith, evalShape_cycleNovaNIFSInput,
    evalShape_cycleRelaxedR1CS, evalShape_cycleR1CS, Circuit.output_pure]
  rw [h1Sq, h8, h7, h6, h5, h4, h3, h2, h1]
  simp only [st0, Transcript.eval_initPatternLin]

theorem cycleNovaNIFSChallengeGadgetWith_complete {arity k rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm)) :
    Complete (cycleNovaNIFSChallengeGadgetWith (arity := arity) (k := k) hr perm')
      (cycleNovaNIFSChallengeSpec hr nativePerm) := by
  intro n h env inp _ _ hh
  dsimp only [cycleNovaNIFSChallengeGadgetWith] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  have hiPt := Transcript.absorbPointGadgetWith_implements hr hperm
  have hiFld := Transcript.absorbFieldGadgetWith_implements hr hperm
  have hiFlds := Transcript.absorbFieldsGadgetWith_implements hr hperm
  have hiSq := Transcript.squeezeFieldGadgetWith_implements hr hperm
  set st0 := Transcript.initPatternLin (F := F) (rate := rate)
    (DomainTag.novaCycleNIFSIOPattern (14 + 2 * arity * k)) DomainTag.novaCycleNIFSDomainSep
  have hlenR : (limbsVecFlat inp.running.x).length = arity * k := by
    simp [limbsVecFlat]
  have hlenF : (limbsVecFlat inp.fresh.x).length = arity * k := by
    simp [limbsVecFlat]
  have h2ak : 2 * arity * k = arity * k + arity * k := by ring
  have hr0 : st0.remaining =
      DomainTag.IOPattern.mkAbsorb (14 + 2 * arity * k) [.squeeze 1] := by
    change DomainTag.IOPattern.normalize [.absorb (14 + 2 * arity * k), .squeeze 1] =
      DomainTag.IOPattern.mkAbsorb (14 + 2 * arity * k) [.squeeze 1]
    rw [DomainTag.IOPattern.normalize_absorb_squeeze (by omega) (by omega)]
    simp [DomainTag.IOPattern.mkAbsorb]
  refine bind_complete_step (x := (st0, inp.ppDigest)) hiFld hh trivial
    (by simp [Transcript.absorbFieldSpec, hr0]; rw [DomainTag.IOPattern.stepAbsorb_mkAbsorb (by omega)]; rfl)
    fun st1 _ h1 hh => ?_
  have hr1 : st1.remaining =
      DomainTag.IOPattern.mkAbsorb (13 + 2 * arity * k) [.squeeze 1] := by
    have h1r := congrArg TranscriptState.remaining h1
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbFieldWith_remaining,
      hr0] at h1r
    rw [DomainTag.IOPattern.stepAbsorb_mkAbsorb (by omega), Option.getD_some] at h1r
    simpa [show 14 + 2 * arity * k - 1 = 13 + 2 * arity * k by omega] using h1r
  refine bind_complete_step (x := (st1, inp.running.commW)) hiPt hh trivial
    (by simp [Transcript.absorbPointSpec, hr1]; rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega)]; rfl)
    fun st2 _ h2 hh => ?_
  have hr2 : st2.remaining =
      DomainTag.IOPattern.mkAbsorb (10 + 2 * arity * k) [.squeeze 1] := by
    have h2r := congrArg TranscriptState.remaining h2
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbPointWith_remaining,
      hr1] at h2r
    rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega), Option.getD_some] at h2r
    simpa [show 13 + 2 * arity * k - 3 = 10 + 2 * arity * k by omega] using h2r
  refine bind_complete_step (x := (st2, inp.running.commE)) hiPt hh trivial
    (by simp [Transcript.absorbPointSpec, hr2]; rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega)]; rfl)
    fun st3 _ h3 hh => ?_
  have hr3 : st3.remaining =
      DomainTag.IOPattern.mkAbsorb (7 + 2 * arity * k) [.squeeze 1] := by
    have h3r := congrArg TranscriptState.remaining h3
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbPointWith_remaining,
      hr2] at h3r
    rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega), Option.getD_some] at h3r
    simpa [show 10 + 2 * arity * k - 3 = 7 + 2 * arity * k by omega] using h3r
  refine bind_complete_step (x := (st3, inp.running.u)) hiFld hh trivial
    (by simp [Transcript.absorbFieldSpec, hr3]; rw [DomainTag.IOPattern.stepAbsorb_mkAbsorb (by omega)]; rfl)
    fun st4 _ h4 hh => ?_
  have hr4 : st4.remaining =
      DomainTag.IOPattern.mkAbsorb (6 + 2 * arity * k) [.squeeze 1] := by
    have h4r := congrArg TranscriptState.remaining h4
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbFieldWith_remaining,
      hr3] at h4r
    rw [DomainTag.IOPattern.stepAbsorb_mkAbsorb (by omega), Option.getD_some] at h4r
    simpa [show 7 + 2 * arity * k - 1 = 6 + 2 * arity * k by omega] using h4r
  refine bind_complete_step (x := (st4, limbsVecFlat inp.running.x)) hiFlds hh trivial
    (by simp [Transcript.absorbFieldsSpec, hr4, hlenR]; rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega)]; rfl)
    fun st5 _ h5 hh => ?_
  have hr5 : st5.remaining =
      DomainTag.IOPattern.mkAbsorb (6 + arity * k) [.squeeze 1] := by
    have h5r := congrArg TranscriptState.remaining h5
    simp only [evalShape_both, evalShape_listOfSingle, evalShape_transcriptState,
      Transcript.absorbFieldsWith_remaining, hr4, List.length_map, hlenR] at h5r
    rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega), Option.getD_some] at h5r
    simpa [show 6 + 2 * arity * k - arity * k = 6 + arity * k by omega] using h5r
  refine bind_complete_step (x := (st5, inp.fresh.commW)) hiPt hh trivial
    (by simp [Transcript.absorbPointSpec, hr5]; rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega)]; rfl)
    fun st6 _ h6 hh => ?_
  have hr6 : st6.remaining =
      DomainTag.IOPattern.mkAbsorb (3 + arity * k) [.squeeze 1] := by
    have h6r := congrArg TranscriptState.remaining h6
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbPointWith_remaining,
      hr5] at h6r
    rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega), Option.getD_some] at h6r
    simpa [show 6 + arity * k - 3 = 3 + arity * k by omega] using h6r
  refine bind_complete_step (x := (st6, limbsVecFlat inp.fresh.x)) hiFlds hh trivial
    (by simp [Transcript.absorbFieldsSpec, hr6, hlenF]; rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega)]; rfl)
    fun st7 _ h7 hh => ?_
  have hr7 : st7.remaining =
      DomainTag.IOPattern.mkAbsorb 3 [.squeeze 1] := by
    have h7r := congrArg TranscriptState.remaining h7
    simp only [evalShape_both, evalShape_listOfSingle, evalShape_transcriptState,
      Transcript.absorbFieldsWith_remaining, hr6, List.length_map, hlenF] at h7r
    rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega), Option.getD_some] at h7r
    simpa [show 3 + arity * k - arity * k = 3 by omega] using h7r
  refine bind_complete_step (x := (st7, inp.commT)) hiPt hh trivial
    (by simp [Transcript.absorbPointSpec, hr7]; rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega)]; rfl)
    fun st8 _ h8 hh => ?_
  have hr8 : st8.remaining = [.squeeze 1] := by
    have h8r := congrArg TranscriptState.remaining h8
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbPointWith_remaining,
      hr7] at h8r
    rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega), Option.getD_some] at h8r
    simpa [DomainTag.IOPattern.mkAbsorb] using h8r
  refine bind_complete_step (x := st8) hiSq hh trivial
    (by simp [Transcript.squeezeFieldSpec, hr8]; rfl) fun _ _ _ _ => ?_
  circuit_simp

theorem cycleNovaNIFSChallengeGadgetWith_implements {arity k rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm)) :
    Implements (cycleNovaNIFSChallengeGadgetWith (arity := arity) (k := k) hr perm')
      (cycleNovaNIFSChallengeSpec hr nativePerm) :=
  ⟨cycleNovaNIFSChallengeGadgetWith_sound hr hperm.sound,
   cycleNovaNIFSChallengeGadgetWith_complete hr hperm⟩

/-! ### `cycleNovaNIFSVerifyGadgetWith` -/

/-- Curve membership preservation for the end-to-end native cycle verifier. -/
theorem onCurve_cycleNovaNIFSVerifyWith {b : F} {arity k rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) (w : Nat) (mLimbs : Limbs k F)
    (challBits : Nat) {inp : CycleNovaNIFSInput arity k F} (h : cycleNovaNIFSOnCurve b inp) :
    onCurve b (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).commW ∧
    onCurve b (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).commE :=
  onCurve_cycleNovaFold (b := b) w mLimbs (arity := arity) (chBits := challBits)
    (inp := ⟨inp.running, inp.fresh, inp.commT, _, _, _⟩) ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The no-wrap statement for the end-to-end native cycle verifier: under the explicit no-wrap
condition (`u₁ + 2 ^ challBits` below both `modulus F` and the other modulus `m`), the folded
`u'` is the integer sum `u₁ + (rFull mod 2 ^ challBits)`, itself below `m`. -/
theorem cycleNovaNIFSVerifyWith_u_noWrap {arity k rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) (w : Nat) (mLimbs : Limbs k F)
    (challBits : Nat) (inp : CycleNovaNIFSInput arity k F)
    (hnw : FieldModel.toNat inp.running.u + 2 ^ challBits < FieldModel.modulus F ∧
      FieldModel.toNat inp.running.u + 2 ^ challBits < limbsToNat w mLimbs) :
    FieldModel.toNat (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).u =
        FieldModel.toNat inp.running.u +
          FieldModel.toNat (cycleNovaNIFSChallengeWith hr perm inp) % 2 ^ challBits ∧
      FieldModel.toNat (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).u <
        limbsToNat w mLimbs := by
  set rNat := FieldModel.toNat (cycleNovaNIFSChallengeWith hr perm inp) with hrNat
  set rBits : Vector F challBits :=
    Vector.ofFn fun i : Fin challBits => if rNat.testBit i.val then 1 else 0 with hrBits
  have hbool : ∀ i (hi : i < challBits), IsBool rBits[i] := by
    intro i hi
    simp only [hrBits, IsBool, Vector.getElem_ofFn]
    split_ifs <;> simp
  have hbits : ∀ i (hi : i < challBits), rBits[i] = if rNat.testBit i then 1 else 0 := by
    intro i hi
    simp [hrBits]
  have hnat : bitsToNat rBits = rNat % 2 ^ challBits :=
    bitsPrefixNat_of_testBit rNat rBits hbits challBits (Nat.le_refl _)
  have hfold := cycleNovaFold_u_noWrap w mLimbs (arity := arity) (chBits := challBits)
    (inp := ⟨inp.running, inp.fresh, inp.commT, ((bitsToNat rBits : Nat) : F), rBits,
      natToLimbs k w (rNat % 2 ^ challBits)⟩) ⟨hbool, rfl⟩
    (by simpa [cycleNovaFoldNoWrap] using hnw)
  have hr' : FieldModel.toNat ((bitsToNat rBits : Nat) : F) = rNat % 2 ^ challBits := by
    have hk : 2 ^ challBits ≤ FieldModel.modulus F := by omega
    rw [toNat_cast_bitsToNat rBits hk, hnat]
  obtain ⟨h1, _, h3⟩ := hfold
  refine ⟨?_, h3⟩
  simpa [cycleNovaNIFSVerifyWith, hr'] using h1

/-- Booleanity precondition on the four commitment curve points in a `CycleNovaNIFSInput`. -/
def cycleNovaNIFSPointsValid {arity k : Nat} (inp : CycleNovaNIFSInput arity k F) : Prop :=
  IsBool inp.running.commW.isInf ∧
  IsBool inp.running.commE.isInf ∧
  IsBool inp.fresh.commW.isInf ∧
  IsBool inp.commT.isInf

/-- End-to-end specification of `cycleNovaNIFSVerifyGadgetWith` (unchecked):
- `pre`: boolean `isInf` flags, and `w`-bounded limbs for every public input of `running` and
  `fresh`;
- `advice` (completeness-only): every running public input is below the modulus (`x₁[j] < m`);
- `post`: the output is exactly the native `cycleNovaNIFSVerifyWith`. -/
def cycleNovaNIFSVerifySpec {arity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (w : Nat) (mLimbs : Limbs k F)
    (challBits : Nat) :
    Spec F H (CycleNovaNIFSInput arity k) (CycleRelaxedR1CSInstance arity k) where
  pre inp := cycleNovaNIFSPointsValid inp ∧
    ∀ j (hj : j < arity), limbsBounded w inp.running.x[j] ∧ limbsBounded w inp.fresh.x[j]
  advice _ inp := ∀ j (hj : j < arity), limbsToNat w inp.running.x[j] < limbsToNat w mLimbs
  post inp out :=
    out = cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits inp ∧
    (∀ j (hj : j < arity),
      limbsBounded w out.x[j] ∧ limbsToNat w out.x[j] < limbsToNat w mLimbs) ∧
    (FieldModel.toNat inp.running.u + 2 ^ challBits < FieldModel.modulus F ∧
      FieldModel.toNat inp.running.u + 2 ^ challBits < limbsToNat w mLimbs →
        FieldModel.toNat out.u =
          FieldModel.toNat inp.running.u +
            FieldModel.toNat (cycleNovaNIFSChallengeWith hr nativePerm inp) % 2 ^ challBits ∧
        FieldModel.toNat out.u < limbsToNat w mLimbs)

private theorem cycleNovaNIFSVerifyWith_x_canonical {arity k rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) (w : Nat) (mLimbs : Limbs k F)
    (challBits : Nat) (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (inp : CycleNovaNIFSInput arity k F) :
    ∀ j (hj : j < arity),
      limbsBounded w (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).x[j] ∧
      limbsToNat w (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).x[j] <
        limbsToNat w mLimbs := by
  intro j hj
  simp only [cycleNovaNIFSVerifyWith, cycleNovaFold, Vector.getElem_ofFn, Fin.getElem_fin, FieldModel.primeField_toNat]
  refine ⟨limbsBounded_natToLimbs hw _, ?_⟩
  have hlt : ((limbsToNat w inp.running.x[j] +
      limbsToNat w (natToLimbs (F := F) k w (FieldModel.toNat (cycleNovaNIFSChallengeWith hr perm inp) %
        2 ^ challBits)) * limbsToNat w inp.fresh.x[j]) % limbsToNat w mLimbs) <
      (2 ^ w) ^ k :=
    Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd)
  rw [limbsToNat_natToLimbs hw hlt]
  exact Nat.mod_lt _ hmPos

private def cycleNovaNIFSVerifySpecPred (P : CurvePoint F → Prop) {arity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1))
    (w : Nat) (mLimbs : Limbs k F) (challBits : Nat) :
    Spec F H (CycleNovaNIFSInput arity k) (CycleRelaxedR1CSInstance arity k) where
  pre inp := cycleNovaNIFSPointsValid inp ∧ P inp.fresh.commW ∧ P inp.commT ∧
    ∀ j (hj : j < arity), limbsBounded w inp.running.x[j] ∧ limbsBounded w inp.fresh.x[j]
  advice _ inp := ∀ j (hj : j < arity), limbsToNat w inp.running.x[j] < limbsToNat w mLimbs
  post inp out :=
    out = cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits inp ∧
    (∀ j (hj : j < arity), limbsBounded w out.x[j] ∧ limbsToNat w out.x[j] < limbsToNat w mLimbs) ∧
    ((FieldModel.toNat inp.running.u + 2 ^ challBits < FieldModel.modulus F ∧
      FieldModel.toNat inp.running.u + 2 ^ challBits < limbsToNat w mLimbs) →
      FieldModel.toNat out.u =
        FieldModel.toNat inp.running.u +
          FieldModel.toNat (cycleNovaNIFSChallengeWith hr nativePerm inp) % 2 ^ challBits ∧
      FieldModel.toNat out.u < limbsToNat w mLimbs)

private theorem cycleNovaNIFSVerifyGadgetWith_sound_pred {P : CurvePoint F → Prop}
    {arity k rate : Nat} (hr : 0 < rate)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hperm : Sound (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Sound (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hlimbs : Sound (In := Vec (k * w)) (Out := Limbs k) limbsOfBits' (limbsOfBitsSpec k w))
    (hsm : Sound scalarMul' (scalarMulSpecPred P))
    (hadd : Sound add' pointAddSpec)
    (hmul : Sound mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Sound (cycleNovaNIFSVerifyGadgetWith (arity := arity) hr w mLimbs fullBits challBits hle
        perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod')
      (cycleNovaNIFSVerifySpecPred P hr nativePerm w mLimbs challBits) := by
  intro n env inp hpre hc
  simp only [cycleNovaNIFSVerifySpecPred]
  by_cases hg : (challBits ≤ k * w && 2 ^ challBits ≤ limbsToNat w mLimbs &&
      2 ^ w ≤ PrimeField.modulus F && limbsBoundedBool w mLimbs) = true
  · have hg' := hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, FieldModel.primeField_modulus] at hg'
    obtain ⟨⟨⟨hch, hchm⟩, hw⟩, hmBdB⟩ := hg'
    have hmBd : limbsBounded w mLimbs := limbsBoundedBool_eq_true.mp hmBdB
    have hmPos : 0 < limbsToNat w mLimbs := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hchm
    dsimp only [cycleNovaNIFSVerifyGadgetWith] at hc ⊢
    simp only [constraintsHold_scope, output_scope, hg, guard_true, pure_bind] at hc ⊢
    have hsCh := cycleNovaNIFSChallengeGadgetWith_sound (arity := arity) (k := k) hr hperm
    have hsMat := (materialize_implements (F := F) (H := H) "challenge r_lo").sound
    let Q : CycleRelaxedR1CSInstance arity k (Lin F) → Prop := fun o =>
      (cycleNovaNIFSVerifySpecPred (H := H) P hr nativePerm w mLimbs challBits).post
        (evalShape (In := CycleNovaNIFSInput arity k) env inp)
        (evalShape (In := CycleRelaxedR1CSInstance arity k) env o)
    refine bind_sound_step (P := Q) hsCh hc trivial fun rFull _ hCh hc => ?_
    refine bind_sound_step (P := Q) hbits hc trivial fun rAllBits _ hBits hc => ?_
    set rBits : Vector (Lin F) challBits :=
      Vector.ofFn fun i : Fin challBits => rAllBits[i.val]'(Nat.lt_of_lt_of_le i.isLt hle)
      with hrBitsDef
    refine bind_sound_step (P := Q) hsMat hc trivial fun rLo n3 hMat hc => ?_
    set padded : Vector (Lin F) (k * w) :=
      Vector.ofFn fun i : Fin (k * w) => if h : i.val < challBits then rBits[i.val] else 0
      with hpaddedDef
    simp only [cycleNovaNIFSChallengeSpec, toBitsStrictModulusSpec, materializeSpec,
      evalShape_single, evalShape_vec] at hCh hBits hMat
    obtain ⟨hAllBool, _, _, hAllTestBit⟩ := hBits
    have hrBitsBool : ∀ i (hi : i < challBits),
        IsBool (rBits.map (Lin.eval env))[i] := by
      intro i hi
      have hbi := hAllBool ⟨i, Nat.lt_of_lt_of_le hi hle⟩
      simpa [rBits, Vector.getElem_map, Vector.getElem_ofFn] using hbi
    have hrBitsTest : ∀ i (hi : i < challBits), (rBits.map (Lin.eval env))[i] =
        if (PrimeField.toNat (cycleNovaNIFSChallengeWith hr nativePerm
          (evalShape (In := CycleNovaNIFSInput arity k) env inp))).testBit i then 1 else 0 := by
      intro i hi
      have hti := hAllTestBit ⟨i, Nat.lt_of_lt_of_le hi hle⟩
      simp only [rBits, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin] at hti ⊢
      rw [hti, hCh, FieldModel.primeField_toNat]
    have hrBitsVec : rBits.map (Lin.eval env) =
        Vector.ofFn fun i : Fin challBits =>
          if (PrimeField.toNat (cycleNovaNIFSChallengeWith hr nativePerm
            (evalShape (In := CycleNovaNIFSInput arity k) env inp))).testBit i.val then 1
          else 0 := by
      apply Vector.ext
      intro i hi
      rw [hrBitsTest i hi]
      simp
    have hrLoEq : rLo.eval env = ((bitsToNat (rBits.map (Lin.eval env)) : Nat) : F) := by
      rw [hMat, fromBitsLin_eval env rBits (fun i => by simpa [rBits] using hAllBool ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩)]
    have hpadBool : ∀ i : Fin (k * w), IsBool ((evalShape (In := Vec (k * w)) env padded)[i]) := by
      intro i
      simp only [evalShape_vec, hpaddedDef, Vector.getElem_map, Fin.getElem_fin,
        Vector.getElem_ofFn]
      by_cases hi : i.val < challBits
      · simp only [hi, ↓reduceDIte]
        simpa [IsBool, Vector.getElem_map] using hrBitsBool i.val hi
      · simp only [hi, ↓reduceDIte]
        exact Or.inl (Lin.eval_zero env)
    refine bind_sound_step (P := Q) hlimbs hc hpadBool fun rLimbs n4 hLimbs hcFold => ?_
    simp only [limbsOfBitsSpec] at hLimbs
    obtain ⟨hLimbBd, _, hLimbEq⟩ := hLimbs
    set foldInp : CycleNovaFoldInput arity k challBits (Lin F) :=
      ⟨inp.running, inp.fresh, inp.commT, rLo, rBits, rLimbs⟩ with hfoldInp
    have hFoldPre : (cycleNovaFoldSpecPred (H := H) P w mLimbs).pre
        (evalShape (In := CycleNovaFoldInput arity k challBits) env foldInp) := by
      refine ⟨hpre.1, hpre.2.1, hpre.2.2.1, ⟨hrBitsBool, ?_⟩, hLimbBd, ?_⟩
      · simpa [foldInp, evalShape_cycleNovaFoldInput] using hrLoEq
      · intro j hj
        simpa [foldInp, evalShape_cycleNovaFoldInput, evalShape_cycleRelaxedR1CS,
          evalShape_cycleR1CS, Vector.getElem_map] using hpre.2.2.2 j hj
    have hsFold := cycleNovaFoldWith_sound_pred hsm hadd hmul n4 env foldInp hFoldPre hcFold
    have hFoldEq := hsFold.1
    have hpadMap : padded.map (Lin.eval env) =
        Vector.ofFn fun i : Fin (k * w) =>
          if h : i.val < challBits then (rBits.map (Lin.eval env))[i.val] else 0 := by
      apply Vector.ext
      intro i hi
      by_cases hlt : i < challBits
      · simp [hpaddedDef, hlt]
      · simp [hpaddedDef, hlt]
    have hnatPad : bitsToNat (padded.map (Lin.eval env)) =
        PrimeField.toNat (cycleNovaNIFSChallengeWith hr nativePerm
          (evalShape (In := CycleNovaNIFSInput arity k) env inp)) % 2 ^ challBits := by
      rw [hpadMap, bitsToNat_zeroPad hch (rBits.map (Lin.eval env))]
      exact bitsPrefixNat_of_testBit _ (rBits.map (Lin.eval env)) hrBitsTest challBits
        (Nat.le_refl _)
    have hOutEq : evalShape (In := CycleRelaxedR1CSInstance arity k) env
        ((cycleNovaFoldWith scalarMul' add' mulAddMod' foldInp).output n4) =
        cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits
          (evalShape (In := CycleNovaNIFSInput arity k) env inp) := by
      rw [hFoldEq]
      simp only [cycleNovaNIFSVerifyWith, foldInp, evalShape_cycleNovaFoldInput,
        evalShape_cycleNovaNIFSInput, hrLoEq, hrBitsVec, hLimbEq, evalShape_vec, hnatPad]
    refine ⟨hOutEq, ?_, ?_⟩
    · rw [hOutEq]
      exact cycleNovaNIFSVerifyWith_x_canonical hr nativePerm w mLimbs challBits hw hmBd hmPos _
    · intro hnw
      rw [hOutEq]
      exact cycleNovaNIFSVerifyWith_u_noWrap hr nativePerm w mLimbs challBits _ hnw
  · have hgF : (challBits ≤ k * w && 2 ^ challBits ≤ limbsToNat w mLimbs &&
        2 ^ w ≤ PrimeField.modulus F && limbsBoundedBool w mLimbs) = false :=
      Bool.eq_false_iff.mpr hg
    dsimp only [cycleNovaNIFSVerifyGadgetWith] at hc
    simp only [constraintsHold_scope, hgF, guard_false] at hc
    circuit_simp at hc

theorem cycleNovaNIFSVerifyGadgetWith_sound {arity k rate : Nat} (hr : 0 < rate)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hperm : Sound (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Sound (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hlimbs : Sound (In := Vec (k * w)) (Out := Limbs k) limbsOfBits' (limbsOfBitsSpec k w))
    (hsm : Sound scalarMul' scalarMulBitsSpec)
    (hadd : Sound add' pointAddSpec)
    (hmul : Sound mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Sound (cycleNovaNIFSVerifyGadgetWith (arity := arity) hr w mLimbs fullBits challBits hle
        perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod')
      (cycleNovaNIFSVerifySpec hr nativePerm w mLimbs challBits) := by
  intro n env inp hpre hc
  exact cycleNovaNIFSVerifyGadgetWith_sound_pred (P := fun p => IsBool p.isInf)
    hr w mLimbs fullBits challBits hle hperm hbits hlimbs hsm hadd hmul n env inp
    ⟨hpre.1, hpre.1.2.2.1, hpre.1.2.2.2, hpre.2⟩ hc

private theorem cycleNovaNIFSVerifyGadgetWith_complete_pred {P : CurvePoint F → Prop}
    {arity k rate : Nat} (hr : 0 < rate)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Implements (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hlimbs : Implements (In := Vec (k * w)) (Out := Limbs k) limbsOfBits' (limbsOfBitsSpec k w))
    (hsm : Implements scalarMul' (scalarMulSpecPred P))
    (hadd : Implements add' pointAddSpec)
    (hmul : Implements mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Complete (cycleNovaNIFSVerifyGadgetWith (arity := arity) hr w mLimbs fullBits challBits hle
        perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod')
      (cycleNovaNIFSVerifySpecPred P hr nativePerm w mLimbs challBits) := by
  intro n h env inp hpre hadv hh
  have hmPos : 0 < limbsToNat w mLimbs := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hchm
  have hg : (challBits ≤ k * w && 2 ^ challBits ≤ limbsToNat w mLimbs &&
      2 ^ w ≤ PrimeField.modulus F && limbsBoundedBool w mLimbs) = true := by
    simp [hch, hchm, hw, limbsBoundedBool_eq_true.mpr hmBd]
  simp only [cycleNovaNIFSVerifySpecPred, evalShape_cycleNovaNIFSInput, evalShape_cycleRelaxedR1CS,
    evalShape_cycleR1CS, Vector.getElem_map] at hadv
  dsimp only [cycleNovaNIFSVerifyGadgetWith] at hh ⊢
  simp only [honest_scope, constraintsHold_scope, hg, guard_true, pure_bind] at hh ⊢
  have hiCh := cycleNovaNIFSChallengeGadgetWith_implements (arity := arity) (k := k) hr hperm
  have hiMat := materialize_implements (F := F) (H := H) "challenge r_lo"
  refine bind_complete_step hiCh hh trivial trivial fun rFull _ hCh hh => ?_
  refine bind_complete_step hbits hh trivial trivial fun rAllBits _ hBits hh => ?_
  set rBits : Vector (Lin F) challBits :=
    Vector.ofFn fun i : Fin challBits => rAllBits[i.val]'(Nat.lt_of_lt_of_le i.isLt hle)
    with hrBitsDef
  refine bind_complete_step hiMat hh trivial trivial fun rLo n3 hMat hh => ?_
  set padded : Vector (Lin F) (k * w) :=
    Vector.ofFn fun i : Fin (k * w) => if h : i.val < challBits then rBits[i.val] else 0
    with hpaddedDef
  simp only [cycleNovaNIFSChallengeSpec, toBitsStrictModulusSpec, materializeSpec,
    evalShape_single, evalShape_vec] at hCh hBits hMat
  obtain ⟨hAllBool, _, _, hAllTestBit⟩ := hBits
  have hrBitsBool : ∀ i (hi : i < challBits),
      IsBool (rBits.map (Lin.eval env))[i] := by
    intro i hi
    have hbi := hAllBool ⟨i, Nat.lt_of_lt_of_le hi hle⟩
    simpa [rBits, Vector.getElem_map, Vector.getElem_ofFn] using hbi
  have hrBitsTest : ∀ i (hi : i < challBits), (rBits.map (Lin.eval env))[i] =
      if (PrimeField.toNat (cycleNovaNIFSChallengeWith hr nativePerm
        (evalShape (In := CycleNovaNIFSInput arity k) env inp))).testBit i then 1 else 0 := by
    intro i hi
    have hti := hAllTestBit ⟨i, Nat.lt_of_lt_of_le hi hle⟩
    simp only [rBits, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin] at hti ⊢
    rw [hti, hCh, FieldModel.primeField_toNat]
  have hrLoEq : rLo.eval env = ((bitsToNat (rBits.map (Lin.eval env)) : Nat) : F) := by
    rw [hMat, fromBitsLin_eval env rBits (fun i => by simpa [rBits] using hAllBool ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩)]
  have hpadBool : ∀ i : Fin (k * w), IsBool ((evalShape (In := Vec (k * w)) env padded)[i]) := by
    intro i
    simp only [evalShape_vec, hpaddedDef, Vector.getElem_map, Fin.getElem_fin,
      Vector.getElem_ofFn]
    by_cases hi : i.val < challBits
    · simp only [hi, ↓reduceDIte]
      simpa [IsBool, Vector.getElem_map] using hrBitsBool i.val hi
    · simp only [hi, ↓reduceDIte]
      exact Or.inl (Lin.eval_zero env)
  refine bind_complete_step hlimbs hh hpadBool trivial fun rLimbs n4 hLimbs hhFold => ?_
  simp only [limbsOfBitsSpec] at hLimbs
  obtain ⟨hLimbBd, hLimbVal, hLimbEq⟩ := hLimbs
  set foldInp : CycleNovaFoldInput arity k challBits (Lin F) :=
    ⟨inp.running, inp.fresh, inp.commT, rLo, rBits, rLimbs⟩ with hfoldInp
  have hFoldPre : (cycleNovaFoldSpecPred (H := H) P w mLimbs).pre
      (evalShape (In := CycleNovaFoldInput arity k challBits) env foldInp) := by
    refine ⟨hpre.1, hpre.2.1, hpre.2.2.1, ⟨hrBitsBool, ?_⟩, hLimbBd, ?_⟩
    · simpa [foldInp, evalShape_cycleNovaFoldInput] using hrLoEq
    · intro j hj
      simpa [foldInp, evalShape_cycleNovaFoldInput, evalShape_cycleRelaxedR1CS,
        evalShape_cycleR1CS, Vector.getElem_map] using hpre.2.2.2 j hj
  have hpadMap : padded.map (Lin.eval env) =
      Vector.ofFn fun i : Fin (k * w) =>
        if h : i.val < challBits then (rBits.map (Lin.eval env))[i.val] else 0 := by
    apply Vector.ext
    intro i hi
    by_cases hlt : i < challBits
    · simp [hpaddedDef, hlt]
    · simp [hpaddedDef, hlt]
  have hnatPad : bitsToNat (padded.map (Lin.eval env)) =
      PrimeField.toNat (cycleNovaNIFSChallengeWith hr nativePerm
        (evalShape (In := CycleNovaNIFSInput arity k) env inp)) % 2 ^ challBits := by
    rw [hpadMap, bitsToNat_zeroPad hch (rBits.map (Lin.eval env))]
    exact bitsPrefixNat_of_testBit _ (rBits.map (Lin.eval env)) hrBitsTest challBits
      (Nat.le_refl _)
  have hrlt : limbsToNat w (evalShape (In := Limbs k) env rLimbs) < limbsToNat w mLimbs := by
    simp only [evalShape_vec] at hLimbVal
    rw [hLimbVal, hnatPad]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hchm
  have hFoldAdv : (cycleNovaFoldSpecPred (H := H) P w mLimbs).advice h
      (evalShape (In := CycleNovaFoldInput arity k challBits) env foldInp) := by
    intro j hj
    have hx2 : limbsBounded w (evalShape (In := Limbs k) env inp.fresh.x[j]) := by
      simpa [Vector.getElem_map] using (hpre.2.2.2 j hj).2
    simp only [foldInp, evalShape_cycleNovaFoldInput, evalShape_cycleRelaxedR1CS,
      evalShape_cycleR1CS, Vector.getElem_map]
    exact limbsMulAddMod_advice_of_lt (H := H) h hmPos (hadv j hj) hrlt hx2
  exact cycleNovaFoldWith_complete_pred hsm hadd hmul n4 h env foldInp hFoldPre hFoldAdv hhFold

theorem cycleNovaNIFSVerifyGadgetWith_complete {arity k rate : Nat} (hr : 0 < rate)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Implements (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hlimbs : Implements (In := Vec (k * w)) (Out := Limbs k) limbsOfBits' (limbsOfBitsSpec k w))
    (hsm : Implements scalarMul' scalarMulBitsSpec)
    (hadd : Implements add' pointAddSpec)
    (hmul : Implements mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Complete (cycleNovaNIFSVerifyGadgetWith (arity := arity) hr w mLimbs fullBits challBits hle
        perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod')
      (cycleNovaNIFSVerifySpec hr nativePerm w mLimbs challBits) := by
  intro n h env inp hpre hadv hh
  exact cycleNovaNIFSVerifyGadgetWith_complete_pred (P := fun p => IsBool p.isInf)
    hr w mLimbs fullBits challBits hle hw hmBd hch hchm hperm hbits hlimbs hsm hadd hmul
    n h env inp ⟨hpre.1, hpre.1.2.2.1, hpre.1.2.2.2, hpre.2⟩ hadv hh

theorem cycleNovaNIFSVerifyGadgetWith_implements {arity k rate : Nat} (hr : 0 < rate)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Implements (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hlimbs : Implements (In := Vec (k * w)) (Out := Limbs k) limbsOfBits' (limbsOfBitsSpec k w))
    (hsm : Implements scalarMul' scalarMulBitsSpec)
    (hadd : Implements add' pointAddSpec)
    (hmul : Implements mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Implements (cycleNovaNIFSVerifyGadgetWith (arity := arity) hr w mLimbs fullBits challBits hle
        perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod')
      (cycleNovaNIFSVerifySpec hr nativePerm w mLimbs challBits) :=
  ⟨cycleNovaNIFSVerifyGadgetWith_sound hr w mLimbs fullBits challBits hle
      hperm.sound hbits.sound hlimbs.sound hsm.sound hadd.sound hmul.sound,
   cycleNovaNIFSVerifyGadgetWith_complete hr w mLimbs fullBits challBits hle hw hmBd hch hchm
      hperm hbits hlimbs hsm hadd hmul⟩

/-- Concrete end-to-end verification theorem for `cycleNovaNIFSVerifyCompact`: backed by
zero-constraint `Lin.compact` Poseidon, canonical `toBitsCanonical fullBits`, `limbsOfBits k w`,
`scalarMulBitsGadget`, `pointAddGadget` and `limbsMulAddMod w cw mLimbs`. -/
theorem cycleNovaNIFSVerifyCompact_implements {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (w cw : Nat) (mLimbs : Limbs k F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F)
    (hFull : FieldModel.modulus F ≤ 2 ^ fullBits) (hch : challBits ≤ k * w)
    (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs) :
    Implements
      (cycleNovaNIFSVerifyCompact (arity := arity) (F := F) (H := H) hr params w cw mLimbs
        fullBits challBits hle)
      (cycleNovaNIFSVerifySpec hr (poseidonPerm params) w mLimbs challBits) := by
  have hw : 2 ^ w ≤ FieldModel.modulus F := by
    have : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ w)
    omega
  exact cycleNovaNIFSVerifyGadgetWith_implements hr w mLimbs fullBits challBits hle hw hmBd
    hch hchm
    (poseidonPermCompactGadget_implements params)
    (toBitsCanonicalFast_implements fullBits hFull)
    (limbsOfBits_implements k w hw)
    scalarMulBitsGadget_implements
    pointAddGadget_implements
    (limbsMulAddModFast_implements hw1 hcw hmod hmBd hmPos hAddMod)

/-! ### `cycleNovaNIFSVerifyCheckedWith` (prover-supplied inputs checked in-circuit) -/

/-- Specification of the checked cycle verifier `cycleNovaNIFSVerifyCheckedWith`:
- `pre`: only the RUNNING instance is trusted: its commitments are on the curve and its public
  inputs are `w`-bounded (the invariant carried from the previous verified fold);
- `advice` (completeness-only, NOT assumed by `Sound`!): the prover-supplied `fresh.commW` and
  `commT` are on the curve, every `fresh.x[j]` is a canonical `w`-bounded residue `< m`, and
  every `running.x[j] < m`;
- `post`: the gadget itself has enforced the prover-supplied facts (on-curve points, canonical
  `fresh.x[j] < m`), the output is the native `cycleNovaNIFSVerifyWith`, both output commitments are
  on the curve, every output `x'[j]` is `w`-bounded and `< m` (maintaining the running invariant),
  and under the explicit no-wrap condition `toNat u' = toNat u₁ + (toNat rFull % 2^challBits) < m`. -/
def cycleNovaNIFSVerifyCheckedSpec {arity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (b : F) (w : Nat)
    (mLimbs : Limbs k F) (challBits : Nat) :
    Spec F H (CycleNovaNIFSInput arity k) (CycleRelaxedR1CSInstance arity k) where
  pre inp := onCurve b inp.running.commW ∧ onCurve b inp.running.commE ∧
    ∀ j (hj : j < arity), limbsBounded w inp.running.x[j]
  advice _ inp := (onCurve b inp.fresh.commW ∧ onCurve b inp.commT) ∧
    (∀ j (hj : j < arity),
      limbsBounded w inp.fresh.x[j] ∧ limbsToNat w inp.fresh.x[j] < limbsToNat w mLimbs) ∧
    (∀ j (hj : j < arity), limbsToNat w inp.running.x[j] < limbsToNat w mLimbs)
  post inp out := (onCurve b inp.fresh.commW ∧ onCurve b inp.commT) ∧
    (∀ j (hj : j < arity),
      limbsBounded w inp.fresh.x[j] ∧ limbsToNat w inp.fresh.x[j] < limbsToNat w mLimbs) ∧
    out = cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits inp ∧
    onCurve b out.commW ∧ onCurve b out.commE ∧
    (∀ j (hj : j < arity),
      limbsBounded w out.x[j] ∧ limbsToNat w out.x[j] < limbsToNat w mLimbs) ∧
    (FieldModel.toNat inp.running.u + 2 ^ challBits < FieldModel.modulus F ∧
      FieldModel.toNat inp.running.u + 2 ^ challBits < limbsToNat w mLimbs →
        FieldModel.toNat out.u =
          FieldModel.toNat inp.running.u +
            FieldModel.toNat (cycleNovaNIFSChallengeWith hr nativePerm inp) % 2 ^ challBits ∧
        FieldModel.toNat out.u < limbsToNat w mLimbs)

theorem cycleNovaNIFSVerifyCheckedWith_sound {arity k rate : Nat} (hr : 0 < rate) (b : F)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {assertOnCurve' : CurvePoint (Lin F) → Circuit F H Unit}
    {assertCanon' : Limbs k (Lin F) → Circuit F H Unit}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hoc : (assertOnCurveSpec (F := F) (H := H) b).Sound assertOnCurve')
    (hcanon : (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).Sound assertCanon')
    (hperm : Sound (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Sound (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hlimbs : Sound (In := Vec (k * w)) (Out := Limbs k) limbsOfBits' (limbsOfBitsSpec k w))
    (hsm : Sound scalarMul' scalarMulBitsSpec)
    (hadd : Sound add' pointAddSpec)
    (hmul : Sound mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Sound (cycleNovaNIFSVerifyCheckedWith (arity := arity) hr w mLimbs fullBits challBits hle
        assertOnCurve' assertCanon' perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod')
      (cycleNovaNIFSVerifyCheckedSpec hr nativePerm b w mLimbs challBits) := by
  intro n env inp hpre hc
  simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
    evalShape_cycleRelaxedR1CS, Vector.getElem_map] at hpre
  obtain ⟨hr1, hr2, hxr⟩ := hpre
  simp only [cycleNovaNIFSVerifyCheckedSpec]
  dsimp only [cycleNovaNIFSVerifyCheckedWith] at hc ⊢
  simp only [constraintsHold_scope, output_scope, Circuit.constraintsHold_bind_eq,
    Circuit.output_bind_eq] at hc ⊢
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hc
  have h1 := hoc.apply (n := n) (env := env) (x := inp.fresh.commW) trivial hc1
  have h2 := hoc.apply (env := env) (x := inp.commT) trivial hc2
  simp only [assertOnCurveSpec] at h1 h2
  have hxs : ∀ j (hj : j < arity),
      limbsBounded w (evalShape (In := Limbs k) env inp.fresh.x[j]) ∧
      limbsToNat w (evalShape (In := Limbs k) env inp.fresh.x[j]) < limbsToNat w mLimbs := by
    intro j hj
    obtain ⟨m', hm'⟩ := Circuit.constraintsHold_forVec_get env _ inp.fresh.x assertCanon' hc3 j hj
    exact hcanon.apply (n := m') (env := env) (x := inp.fresh.x[j]) trivial hm'
  have hvpre : (cycleNovaNIFSVerifySpec (H := H) hr nativePerm w mLimbs challBits).pre
      (evalShape (In := CycleNovaNIFSInput arity k) env inp) := by
    refine ⟨⟨hr1.1, hr2.1, h1.1, h2.1⟩, ?_⟩
    intro j hj
    simp only [evalShape_cycleNovaNIFSInput, evalShape_cycleRelaxedR1CS, evalShape_cycleR1CS,
      Vector.getElem_map]
    exact ⟨hxr j hj, (hxs j hj).1⟩
  have hv := cycleNovaNIFSVerifyGadgetWith_sound hr w mLimbs fullBits challBits hle
    hperm hbits hlimbs hsm hadd hmul _ env inp hvpre hc4
  simp only [cycleNovaNIFSVerifySpec] at hv
  obtain ⟨hOutEq, hOutX, hOutU⟩ := hv
  have hoc' := onCurve_cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits
    (inp := evalShape (In := CycleNovaNIFSInput arity k) env inp) ⟨hr1, hr2, h1, h2⟩
  rw [← hOutEq] at hoc'
  refine ⟨⟨h1, h2⟩, ?_, hOutEq, hoc'.1, hoc'.2, hOutX, hOutU⟩
  intro j hj
  simpa only [evalShape_cycleNovaNIFSInput, evalShape_cycleR1CS, Vector.getElem_map] using
    hxs j hj

theorem cycleNovaNIFSVerifyCheckedWith_complete {arity k rate : Nat} (hr : 0 < rate) (b : F)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {assertOnCurve' : CurvePoint (Lin F) → Circuit F H Unit}
    {assertCanon' : Limbs k (Lin F) → Circuit F H Unit}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hoc : (assertOnCurveSpec (F := F) (H := H) b).Implements assertOnCurve')
    (hcanon : (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).Implements assertCanon')
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Implements (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hlimbs : Implements (In := Vec (k * w)) (Out := Limbs k) limbsOfBits' (limbsOfBitsSpec k w))
    (hsm : Implements scalarMul' scalarMulBitsSpec)
    (hadd : Implements add' pointAddSpec)
    (hmul : Implements mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Complete (cycleNovaNIFSVerifyCheckedWith (arity := arity) hr w mLimbs fullBits challBits hle
        assertOnCurve' assertCanon' perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod')
      (cycleNovaNIFSVerifyCheckedSpec hr nativePerm b w mLimbs challBits) := by
  intro n h env inp hpre hadv hh
  simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
    evalShape_cycleRelaxedR1CS, evalShape_cycleR1CS, Vector.getElem_map] at hpre hadv
  obtain ⟨hr1, hr2, hxr⟩ := hpre
  obtain ⟨⟨hf1, hf2⟩, hxf, hxrun⟩ := hadv
  dsimp only [cycleNovaNIFSVerifyCheckedWith] at hh ⊢
  simp only [honest_scope, constraintsHold_scope, Circuit.honest_bind_eq,
    Circuit.constraintsHold_bind_eq] at hh ⊢
  obtain ⟨hh1, hh2, hh3, hh4⟩ := hh
  have hc1 := hoc.complete.apply (n := n) (h := h) (env := env) (x := inp.fresh.commW)
    trivial hf1 trivial hh1
  have h1 := hoc.sound.apply (n := n) (env := env) (x := inp.fresh.commW) trivial hc1
  have hc2 := hoc.complete.apply (h := h) (env := env) (x := inp.commT) trivial hf2 trivial hh2
  have h2 := hoc.sound.apply (env := env) (x := inp.commT) trivial hc2
  simp only [assertOnCurveSpec] at h1 h2
  have hc3 := Circuit.constraintsHold_forVec_of_honest h env _ inp.fresh.x assertCanon' hh3
    (by
      intro i hi m hhm
      exact hcanon.complete.apply (n := m) (h := h) (env := env) (x := inp.fresh.x[i]) trivial
        (hxf i hi) trivial hhm)
  have hvpre : (cycleNovaNIFSVerifySpec (H := H) hr nativePerm w mLimbs challBits).pre
      (evalShape (In := CycleNovaNIFSInput arity k) env inp) := by
    refine ⟨⟨hr1.1, hr2.1, h1.1, h2.1⟩, ?_⟩
    intro j hj
    simp only [evalShape_cycleNovaNIFSInput, evalShape_cycleRelaxedR1CS, evalShape_cycleR1CS,
      Vector.getElem_map]
    exact ⟨hxr j hj, (hxf j hj).1⟩
  have hvadv : (cycleNovaNIFSVerifySpec (H := H) hr nativePerm w mLimbs challBits).advice h
      (evalShape (In := CycleNovaNIFSInput arity k) env inp) := by
    intro j hj
    simp only [evalShape_cycleNovaNIFSInput, evalShape_cycleRelaxedR1CS, Vector.getElem_map]
    exact hxrun j hj
  exact ⟨hc1, hc2, hc3, cycleNovaNIFSVerifyGadgetWith_complete hr w mLimbs fullBits challBits hle
    hw hmBd hch hchm hperm hbits hlimbs hsm hadd hmul _ h env inp hvpre hvadv hh4⟩

theorem cycleNovaNIFSVerifyCheckedWith_implements {arity k rate : Nat} (hr : 0 < rate) (b : F)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {assertOnCurve' : CurvePoint (Lin F) → Circuit F H Unit}
    {assertCanon' : Limbs k (Lin F) → Circuit F H Unit}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hoc : (assertOnCurveSpec (F := F) (H := H) b).Implements assertOnCurve')
    (hcanon : (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).Implements assertCanon')
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Implements (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hlimbs : Implements (In := Vec (k * w)) (Out := Limbs k) limbsOfBits' (limbsOfBitsSpec k w))
    (hsm : Implements scalarMul' scalarMulBitsSpec)
    (hadd : Implements add' pointAddSpec)
    (hmul : Implements mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Implements (cycleNovaNIFSVerifyCheckedWith (arity := arity) hr w mLimbs fullBits challBits hle
        assertOnCurve' assertCanon' perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod')
      (cycleNovaNIFSVerifyCheckedSpec hr nativePerm b w mLimbs challBits) :=
  ⟨cycleNovaNIFSVerifyCheckedWith_sound hr b w mLimbs fullBits challBits hle hoc.sound hcanon.sound
      hperm.sound hbits.sound hlimbs.sound hsm.sound hadd.sound hmul.sound,
   cycleNovaNIFSVerifyCheckedWith_complete hr b w mLimbs fullBits challBits hle hw hmBd hch hchm
      hoc hcanon hperm hbits hlimbs hsm hadd hmul⟩

private theorem cycleNovaNIFSVerifyCheckedWith_onCurve_implements {arity k rate : Nat} (hr : 0 < rate)
    (b : F) (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {assertOnCurve' : CurvePoint (Lin F) → Circuit F H Unit}
    {assertCanon' : Limbs k (Lin F) → Circuit F H Unit}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hoc : (assertOnCurveSpec (F := F) (H := H) b).Implements assertOnCurve')
    (hcanon : (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).Implements assertCanon')
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Implements (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hlimbs : Implements (In := Vec (k * w)) (Out := Limbs k) limbsOfBits' (limbsOfBitsSpec k w))
    (hsm : Implements scalarMul' (scalarMulBitsOnCurveSpec b))
    (hadd : Implements add' pointAddSpec)
    (hmul : Implements mulAddMod' (limbsMulAddModSpec w mLimbs)) :
    Implements (cycleNovaNIFSVerifyCheckedWith (arity := arity) hr w mLimbs fullBits challBits hle
        assertOnCurve' assertCanon' perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod')
      (cycleNovaNIFSVerifyCheckedSpec hr nativePerm b w mLimbs challBits) := by
  have hsm' : Implements scalarMul' (scalarMulSpecPred (onCurve b)) :=
    ⟨fun n env inp hpre hc => hsm.sound n env inp ⟨hpre.1, fun j => hpre.2 j.val j.isLt⟩ hc,
     fun n h env inp hpre hadv hh => hsm.complete n h env inp ⟨hpre.1, fun j => hpre.2 j.val j.isLt⟩ hadv hh⟩
  constructor
  · intro n env inp hpre hc
    simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
      evalShape_cycleRelaxedR1CS, Vector.getElem_map] at hpre
    obtain ⟨hr1, hr2, hxr⟩ := hpre
    simp only [cycleNovaNIFSVerifyCheckedSpec]
    dsimp only [cycleNovaNIFSVerifyCheckedWith] at hc ⊢
    simp only [constraintsHold_scope, output_scope, Circuit.constraintsHold_bind_eq,
      Circuit.output_bind_eq] at hc ⊢
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hc
    have h1 := hoc.sound.apply (n := n) (env := env) (x := inp.fresh.commW) trivial hc1
    have h2 := hoc.sound.apply (env := env) (x := inp.commT) trivial hc2
    simp only [assertOnCurveSpec] at h1 h2
    have hxs : ∀ j (hj : j < arity),
        limbsBounded w (evalShape (In := Limbs k) env inp.fresh.x[j]) ∧
        limbsToNat w (evalShape (In := Limbs k) env inp.fresh.x[j]) < limbsToNat w mLimbs := by
      intro j hj
      obtain ⟨m', hm'⟩ := Circuit.constraintsHold_forVec_get env _ inp.fresh.x assertCanon' hc3 j hj
      exact hcanon.sound.apply (n := m') (env := env) (x := inp.fresh.x[j]) trivial hm'
    have hvpre : (cycleNovaNIFSVerifySpecPred (H := H) (onCurve b) hr nativePerm w mLimbs challBits).pre
        (evalShape (In := CycleNovaNIFSInput arity k) env inp) := by
      refine ⟨⟨hr1.1, hr2.1, h1.1, h2.1⟩, h1, h2, ?_⟩
      intro j hj
      simp only [evalShape_cycleNovaNIFSInput, evalShape_cycleRelaxedR1CS, evalShape_cycleR1CS,
        Vector.getElem_map]
      exact ⟨hxr j hj, (hxs j hj).1⟩
    have hv := cycleNovaNIFSVerifyGadgetWith_sound_pred (P := onCurve b) hr w mLimbs fullBits
      challBits hle hperm.sound hbits.sound hlimbs.sound hsm'.sound hadd.sound hmul.sound _ env inp
      hvpre hc4
    simp only [cycleNovaNIFSVerifySpecPred] at hv
    obtain ⟨hOutEq, hOutX, hOutU⟩ := hv
    have hoc' := onCurve_cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits
      (inp := evalShape (In := CycleNovaNIFSInput arity k) env inp) ⟨hr1, hr2, h1, h2⟩
    rw [← hOutEq] at hoc'
    refine ⟨⟨h1, h2⟩, ?_, hOutEq, hoc'.1, hoc'.2, hOutX, hOutU⟩
    intro j hj
    simpa only [evalShape_cycleNovaNIFSInput, evalShape_cycleR1CS, Vector.getElem_map] using
      hxs j hj
  · intro n h env inp hpre hadv hh
    simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
      evalShape_cycleRelaxedR1CS, evalShape_cycleR1CS, Vector.getElem_map] at hpre hadv
    obtain ⟨hr1, hr2, hxr⟩ := hpre
    obtain ⟨⟨hf1, hf2⟩, hxf, hxrun⟩ := hadv
    dsimp only [cycleNovaNIFSVerifyCheckedWith] at hh ⊢
    simp only [honest_scope, constraintsHold_scope, Circuit.honest_bind_eq,
      Circuit.constraintsHold_bind_eq] at hh ⊢
    obtain ⟨hh1, hh2, hh3, hh4⟩ := hh
    have hc1 := hoc.complete.apply (n := n) (h := h) (env := env) (x := inp.fresh.commW)
      trivial hf1 trivial hh1
    have h1 := hoc.sound.apply (n := n) (env := env) (x := inp.fresh.commW) trivial hc1
    have hc2 := hoc.complete.apply (h := h) (env := env) (x := inp.commT) trivial hf2 trivial hh2
    have h2 := hoc.sound.apply (env := env) (x := inp.commT) trivial hc2
    simp only [assertOnCurveSpec] at h1 h2
    have hc3 := Circuit.constraintsHold_forVec_of_honest h env _ inp.fresh.x assertCanon' hh3
      (by
        intro i hi m hhm
        exact hcanon.complete.apply (n := m) (h := h) (env := env) (x := inp.fresh.x[i]) trivial
          (hxf i hi) trivial hhm)
    have hvpre : (cycleNovaNIFSVerifySpecPred (H := H) (onCurve b) hr nativePerm w mLimbs challBits).pre
        (evalShape (In := CycleNovaNIFSInput arity k) env inp) := by
      refine ⟨⟨hr1.1, hr2.1, h1.1, h2.1⟩, h1, h2, ?_⟩
      intro j hj
      simp only [evalShape_cycleNovaNIFSInput, evalShape_cycleRelaxedR1CS, evalShape_cycleR1CS,
        Vector.getElem_map]
      exact ⟨hxr j hj, (hxf j hj).1⟩
    have hvadv : (cycleNovaNIFSVerifySpecPred (H := H) (onCurve b) hr nativePerm w mLimbs challBits).advice h
        (evalShape (In := CycleNovaNIFSInput arity k) env inp) := by
      intro j hj
      simp only [evalShape_cycleNovaNIFSInput, evalShape_cycleRelaxedR1CS, Vector.getElem_map]
      exact hxrun j hj
    exact ⟨hc1, hc2, hc3, cycleNovaNIFSVerifyGadgetWith_complete_pred (P := onCurve b)
      hr w mLimbs fullBits challBits hle hw hmBd hch hchm hperm hbits hlimbs hsm' hadd hmul
      _ h env inp hvpre hvadv hh4⟩

/-- Concrete end-to-end verification theorem for `cycleNovaNIFSVerifyCheckedCompact`: backed by
`assertOnCurve b`, `assertLimbsCanonicalFast w mLimbs`, zero-constraint `Lin.compact` Poseidon,
canonical `toBitsCanonicalFast fullBits`, `limbsOfBits k w`, `scalarMulBitsFast` (when `b ≠ 0`),
`pointAddGadget` and `limbsMulAddModFast w cw mLimbs`. `Sound` assumes nothing about the
prover-supplied `fresh.commW`, `commT` or `fresh.x`. -/
theorem cycleNovaNIFSVerifyCheckedCompact_implements {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (b : F) (w cw : Nat) (mLimbs : Limbs k F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F)
    (hFull : FieldModel.modulus F ≤ 2 ^ fullBits) (hch : challBits ≤ k * w)
    (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs) :
    Implements
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := F) (H := H) hr params b w cw
        mLimbs fullBits challBits hle)
      (cycleNovaNIFSVerifyCheckedSpec hr (poseidonPerm params) b w mLimbs challBits) := by
  have hw : 2 ^ w ≤ FieldModel.modulus F := by
    have : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ w)
    omega
  have h3 : 3 < FieldModel.modulus F := by
    have : 2 ^ 2 ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  by_cases hb0 : b = 0
  · have hcond : (b != 0 && decide (3 < PrimeField.modulus F)) = false := by simp [hb0]
    have hfn : cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := F) (H := H) hr params b w cw
        mLimbs fullBits challBits hle =
      cycleNovaNIFSVerifyCheckedWith hr w mLimbs fullBits challBits hle
        (assertOnCurve b) (assertLimbsCanonicalFast w mLimbs) (poseidonPermCompactGadget params)
        (toBitsCanonicalFast fullBits) (limbsOfBits k w) scalarMulBitsGadget pointAddGadget
        (fun t => limbsMulAddModFast w cw mLimbs t.1 t.2.1 t.2.2) := by
      funext inp; simp only [cycleNovaNIFSVerifyCheckedCompact, hcond, Bool.false_eq_true, ↓reduceIte]
    rw [hfn]
    exact cycleNovaNIFSVerifyCheckedWith_implements hr b w mLimbs fullBits challBits hle hw hmBd
      hch hchm
      (assertOnCurve_implements b)
      (assertLimbsCanonicalFast_implements hw hmBd)
      (poseidonPermCompactGadget_implements params)
      (toBitsCanonicalFast_implements fullBits hFull)
      (limbsOfBits_implements k w hw)
      scalarMulBitsGadget_implements
      pointAddGadget_implements
      (limbsMulAddModFast_implements hw1 hcw hmod hmBd hmPos hAddMod)
  · have hcond : (b != 0 && decide (3 < PrimeField.modulus F)) = true := by
      simp [hb0, h3, FieldModel.primeField_modulus]
    have hfn : cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := F) (H := H) hr params b w cw
        mLimbs fullBits challBits hle =
      cycleNovaNIFSVerifyCheckedWith hr w mLimbs fullBits challBits hle
        (assertOnCurve b) (assertLimbsCanonicalFast w mLimbs) (poseidonPermCompactGadget params)
        (toBitsCanonicalFast fullBits) (limbsOfBits k w) scalarMulBitsFast pointAddGadget
        (fun t => limbsMulAddModFast w cw mLimbs t.1 t.2.1 t.2.2) := by
      funext inp; simp only [cycleNovaNIFSVerifyCheckedCompact, hcond, ↓reduceIte]
    rw [hfn]
    exact cycleNovaNIFSVerifyCheckedWith_onCurve_implements hr b w mLimbs fullBits challBits hle hw hmBd
      hch hchm
      (assertOnCurve_implements b)
      (assertLimbsCanonicalFast_implements hw hmBd)
      (poseidonPermCompactGadget_implements params)
      (toBitsCanonicalFast_implements fullBits hFull)
      (limbsOfBits_implements k w hw)
      (scalarMulBitsFast_implements h3 hb0)
      pointAddGadget_implements
      (limbsMulAddModFast_implements hw1 hcw hmod hmBd hmPos hAddMod)

end GadgetProofs

end Lurk
