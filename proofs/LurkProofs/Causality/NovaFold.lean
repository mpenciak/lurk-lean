module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Causality.Bits
public import LurkProofs.Causality.Curve
public import LurkProofs.Causality.Poseidon
public import LurkProofs.Causality.Transcript
public import LurkProofs.Causality.NonNative
public import LurkProofs.Gadgets.NovaFold
public import LurkProofs.ReferenceField

/-!
# Witness causality, `Verified` bundles, and end-to-end `Fp p` R1CS theorems for NovaFold

Proves `GadgetCausal` and `Verified` for all 16 verified gadgets in `Lurk/Gadgets/NovaFold.lean`:
- Single-field NIFS: `novaFoldWith`, `novaFoldGadget`, `novaFoldStrictWith`,
  `novaFoldStrictGadget`, `novaNIFSChallengeGadgetWith`, `novaNIFSVerifyGadgetWith`,
  `novaNIFSVerifyCompact`, `novaNIFSVerifyCheckedWith`, `novaNIFSVerifyCheckedCompact`.
- Cycle-aware NIFS (D17): `cycleFoldXWith`, `cycleNovaFoldWith`,
  `cycleNovaNIFSChallengeGadgetWith`, `cycleNovaNIFSVerifyGadgetWith`,
  `cycleNovaNIFSVerifyCompact`, `cycleNovaNIFSVerifyCheckedWith`,
  `cycleNovaNIFSVerifyCheckedCompact`.
- End-to-end compiled `R1CS.isSat` soundness and completeness on runtime `Fp p` for both
  `novaNIFSVerifyCheckedCompact` and `cycleNovaNIFSVerifyCheckedCompact`.
-/

@[expose] public section

namespace Lurk

/-! ## Private monotonicity & collection causality helpers -/

section Helpers

variable {F H : Type} [PrimeField F]

omit [PrimeField F] in
private theorem curvePoint_mono {m₁ m₂ : Nat} {p : CurvePoint (Lin F)}
    (hp : AllWires.all (Lin.auxBelow m₁) p) (hle : m₁ ≤ m₂) :
    AllWires.all (Lin.auxBelow m₂) p := by
  simp only [allWires_curvePoint] at hp ⊢
  exact ⟨hp.1.mono hle, hp.2.1.mono hle, hp.2.2.mono hle⟩

omit [PrimeField F] in
private theorem limbs_mono {k m₁ m₂ : Nat} {x : Limbs k (Lin F)}
    (hx : AllWires.all (Lin.auxBelow m₁) x) (hle : m₁ ≤ m₂) :
    AllWires.all (Lin.auxBelow m₂) x := by
  simp only [allWires_limbs] at hx ⊢
  exact fun i hi => (hx i hi).mono hle

omit [PrimeField F] in
private theorem transcriptState_mono {rate m₁ m₂ : Nat} {st : TranscriptState rate (Lin F)}
    (hst : AllWires.all (Lin.auxBelow m₁) st) (hle : m₁ ≤ m₂) :
    AllWires.all (Lin.auxBelow m₂) st := by
  simp only [allWires_transcriptState] at hst ⊢
  exact fun i hi => (hst i hi).mono hle

omit [PrimeField F] in
private theorem novaNIFSInput_mono {m₁ m₂ : Nat} {inp : NovaNIFSInput (Lin F)}
    (hinp : AllWires.all (Lin.auxBelow m₁) inp) (hle : m₁ ≤ m₂) :
    AllWires.all (Lin.auxBelow m₂) inp := by
  simp only [allWires_novaNIFSInput, allWires_relaxedR1CS, allWires_r1cs] at hinp ⊢
  exact ⟨hinp.1.mono hle,
    ⟨curvePoint_mono hinp.2.1.1 hle, curvePoint_mono hinp.2.1.2.1 hle,
      hinp.2.1.2.2.1.mono hle, hinp.2.1.2.2.2.mono hle⟩,
    ⟨curvePoint_mono hinp.2.2.1.1 hle, hinp.2.2.1.2.mono hle⟩,
    curvePoint_mono hinp.2.2.2 hle⟩

omit [PrimeField F] in
private theorem cycleNovaNIFSInput_mono {arity k m₁ m₂ : Nat}
    {inp : CycleNovaNIFSInput arity k (Lin F)}
    (hinp : AllWires.all (Lin.auxBelow m₁) inp) (hle : m₁ ≤ m₂) :
    AllWires.all (Lin.auxBelow m₂) inp := by
  simp only [allWires_cycleNovaNIFSInput, allWires_cycleRelaxedR1CS, allWires_cycleR1CS] at hinp ⊢
  exact ⟨hinp.1.mono hle,
    ⟨curvePoint_mono hinp.2.1.1 hle, curvePoint_mono hinp.2.1.2.1 hle,
      hinp.2.1.2.2.1.mono hle, fun i hi => limbs_mono (hinp.2.1.2.2.2 i hi) hle⟩,
    ⟨curvePoint_mono hinp.2.2.1.1 hle, fun i hi => limbs_mono (hinp.2.2.1.2 i hi) hle⟩,
    curvePoint_mono hinp.2.2.2 hle⟩

private theorem fromBitsLin_auxBelow {k n : Nat} {bits : Vector (Lin F) k}
    (hb : ∀ (i : Nat) (hi : i < k), bits[i].auxBelow n) :
    (fromBitsLin bits).auxBelow n := by
  have hfb := (fromBits_causal (F := F) (H := Unit) k n bits hb).2
  simpa [fromBits] using hfb

omit [PrimeField F] in
private theorem limbsVecFlat_auxBelow {arity k n : Nat} {xs : Vector (Limbs k (Lin F)) arity}
    (hxs : ∀ (j : Nat) (hj : j < arity), AllWires.all (Lin.auxBelow n) xs[j]) :
    AllWires.all (T := ListOf Single) (Lin.auxBelow n) (limbsVecFlat xs) := by
  intro w hw
  simp only [limbsVecFlat, List.mem_flatMap] at hw
  obtain ⟨l, hl, hwl⟩ := hw
  rw [List.mem_iff_getElem] at hl
  obtain ⟨j, hj, rfl⟩ := hl
  have hja : j < arity := by simpa using hj
  have hlj : xs.toList[j] = xs[j] := by simp
  rw [hlj] at hwl
  rw [List.mem_iff_getElem] at hwl
  obtain ⟨i, hi, rfl⟩ := hwl
  have hik : i < k := by simpa using hi
  simpa [allWires_single] using (hxs j hja) i hik

omit [PrimeField F] in
private theorem mapList_causal_limbs {α : Type} {k : Nat}
    (n : Nat) (xs : List α) (f : α → Circuit F H (Limbs k (Lin F)))
    (hstep : ∀ x ∈ xs, ∀ m, n ≤ m →
      OpsCausal m ((f x).ops m) ∧
        AllWires.all (Lin.auxBelow (m + (f x).size m)) ((f x).output m)) :
    OpsCausal n ((Circuit.mapList xs f).ops n) ∧
      ∀ (i : Nat) (hi : i < ((Circuit.mapList xs f).output n).length),
        AllWires.all (Lin.auxBelow (n + (Circuit.mapList xs f).size n))
          (((Circuit.mapList xs f).output n)[i]) := by
  induction xs generalizing n with
  | nil =>
      refine ⟨by simp, fun i hi => ?_⟩
      simp at hi
  | cons x xs ih =>
      have h1 := hstep x (by simp) n (Nat.le_refl n)
      have hrest := ih (n + (f x).size n) (fun y hy m hm =>
        hstep y (by simp [hy]) m (Nat.le_trans (Nat.le_add_right _ _) hm))
      have hsz : (Circuit.mapList (x :: xs) f).size n =
          (f x).size n + (Circuit.mapList xs f).size (n + (f x).size n) := by
        simp [Circuit.size]
      refine ⟨?_, ?_⟩
      · simp only [Circuit.ops_mapList_cons, opsCausal_append, Circuit.allocCount_ops]
        exact ⟨h1.1, hrest.1⟩
      · intro i hi
        simp only [Circuit.output_mapList_cons, List.length_cons] at hi ⊢
        rw [hsz, ← Nat.add_assoc]
        cases i with
        | zero =>
            simp only [List.getElem_cons_zero]
            exact limbs_mono h1.2 (Nat.le_add_right _ _)
        | succ j =>
            simp only [List.getElem_cons_succ]
            exact hrest.2 j (by simpa [Circuit.length_output_mapList] using Nat.lt_of_succ_lt_succ hi)

end Helpers

/-! ## Causality (`GadgetCausal`) -/

section Causality

variable {F H : Type} [PrimeField F]

/-! ### Single-field NovaFold & NIFS -/

theorem novaFoldWith_causal {k : Nat}
    {scalarMul' : ScalarMulInput k (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hsm : GadgetCausal (In := ScalarMulInput k) (Out := CurvePoint) scalarMul')
    (hadd : GadgetCausal (In := Both CurvePoint CurvePoint) (Out := CurvePoint) add') :
    GadgetCausal (In := NovaFoldInput k) (Out := RelaxedR1CSInstance)
      (novaFoldWith (k := k) scalarMul' add') := by
  intro n inp hinp
  simp only [novaFoldWith, allWires_novaFoldInput, allWires_relaxedR1CS, allWires_r1cs,
    opsCausal_scope, output_scope, size_scope] at hinp ⊢
  obtain ⟨⟨hW1, hE1, hu1, hx1⟩, ⟨hW2, hx2⟩, hT, hr, hrBits⟩ := hinp
  let Qout : Nat → RelaxedR1CSInstance (Lin F) → Prop :=
    fun m out => AllWires.all (Lin.auxBelow m) out
  refine causal_bind (P := fun m p => AllWires.all (Lin.auxBelow m) p) (Q := Qout)
    (hsm n ⟨inp.fresh.commW, inp.rBits⟩ ⟨hW2, hrBits⟩) fun m1 rCommW2 hm01 hrW2 => ?_
  refine causal_bind (P := fun m p => AllWires.all (Lin.auxBelow m) p) (Q := Qout)
    (hadd m1 (inp.running.commW, rCommW2) ⟨curvePoint_mono hW1 hm01, hrW2⟩)
    fun m2 commW' hm12 hcommW' => ?_
  have hm02 : n ≤ m2 := Nat.le_trans hm01 hm12
  refine causal_bind (P := fun m p => AllWires.all (Lin.auxBelow m) p) (Q := Qout)
    (hsm m2 ⟨inp.commT, inp.rBits⟩ ⟨curvePoint_mono hT hm02, fun i hi => (hrBits i hi).mono hm02⟩)
    fun m3 rCommT hm23 hrT => ?_
  have hm03 : n ≤ m3 := Nat.le_trans hm02 hm23
  refine causal_bind (P := fun m p => AllWires.all (Lin.auxBelow m) p) (Q := Qout)
    (hadd m3 (inp.running.commE, rCommT) ⟨curvePoint_mono hE1 hm03, hrT⟩)
    fun m4 commE' hm34 hcommE' => ?_
  have hm04 : n ≤ m4 := Nat.le_trans hm03 hm34
  have hm24 : m2 ≤ m4 := Nat.le_trans hm23 hm34
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m4 (inp.r, inp.fresh.x) ⟨hr.mono hm04, hx2.mono hm04⟩)
    fun m5 rx2 hm45 hrx2 => ?_
  have hm05 : n ≤ m5 := Nat.le_trans hm04 hm45
  have hm25 : m2 ≤ m5 := Nat.le_trans hm24 hm45
  simp only [opsCausal_pure, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, true_and,
    Qout, allWires_relaxedR1CS]
  exact ⟨curvePoint_mono hcommW' hm25, curvePoint_mono hcommE' hm45,
    ⟨hu1.mono hm05, hr.mono hm05⟩, ⟨hx1.mono hm05, hrx2⟩⟩

theorem novaFoldGadget_causal {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := NovaFoldInput k) (Out := RelaxedR1CSInstance)
      (novaFoldGadget (k := k)) :=
  novaFoldWith_causal scalarMulBitsGadget_causal pointAddGadget_causal

theorem novaFoldStrictWith_causal {k : Nat}
    {scalarMul' : ScalarMulInput k (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hsm : GadgetCausal (In := ScalarMulInput k) (Out := CurvePoint) scalarMul')
    (hadd : GadgetCausal (In := Both CurvePoint CurvePoint) (Out := CurvePoint) add') :
    GadgetCausal (In := NovaFoldInput k) (Out := RelaxedR1CSInstance)
      (novaFoldStrictWith (k := k) scalarMul' add') := by
  intro n inp hinp
  simp only [novaFoldStrictWith, opsCausal_scope, output_scope, size_scope]
  have hbool := assertVecBool_causal (F := F) (H := H) k n inp.rBits hinp.2.2.2.2
  refine causal_seq (Q := fun m out => AllWires.all (Lin.auxBelow m) out) hbool.1 fun m1 hm1 => ?_
  refine causal_seq (Q := fun m out => AllWires.all (Lin.auxBelow m) out)
    (by simp [assertEq]) fun m2 hm2 => ?_
  have hm02 : n ≤ m2 := Nat.le_trans hm1 hm2
  have hinp2 : AllWires.all (Lin.auxBelow m2) inp := by
    simp only [allWires_novaFoldInput, allWires_relaxedR1CS, allWires_r1cs] at hinp ⊢
    exact ⟨⟨curvePoint_mono hinp.1.1 hm02, curvePoint_mono hinp.1.2.1 hm02,
        hinp.1.2.2.1.mono hm02, hinp.1.2.2.2.mono hm02⟩,
      ⟨curvePoint_mono hinp.2.1.1 hm02, hinp.2.1.2.mono hm02⟩,
      curvePoint_mono hinp.2.2.1 hm02, hinp.2.2.2.1.mono hm02,
      fun i hi => (hinp.2.2.2.2 i hi).mono hm02⟩
  exact novaFoldWith_causal hsm hadd m2 inp hinp2

theorem novaFoldStrictGadget_causal {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := NovaFoldInput k) (Out := RelaxedR1CSInstance)
      (novaFoldStrictGadget (k := k)) :=
  novaFoldStrictWith_causal scalarMulBitsGadget_causal pointAddGadget_causal

theorem novaNIFSChallengeGadgetWith_causal {rate : Nat} (hr : 0 < rate)
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : GadgetCausal (In := Vec (rate + 1)) (Out := Vec (rate + 1)) perm') :
    GadgetCausal (In := NovaNIFSInput) (Out := Single)
      (novaNIFSChallengeGadgetWith hr perm') := by
  intro n inp hinp
  simp only [novaNIFSChallengeGadgetWith, allWires_novaNIFSInput, allWires_relaxedR1CS,
    allWires_r1cs, allWires_single, opsCausal_scope, output_scope, size_scope] at hinp ⊢
  obtain ⟨hpp, ⟨hW1, hE1, hu1, hx1⟩, ⟨hW2, hx2⟩, hT⟩ := hinp
  let Qst : Nat → TranscriptState rate (Lin F) → Prop :=
    fun m st => AllWires.all (Lin.auxBelow m) st
  let Qout : Nat → Lin F → Prop := fun m w => w.auxBelow m
  have hst0 : Qst n (Transcript.initPatternLin (F := F) (rate := rate)
      DomainTag.novaNIFSIOPattern DomainTag.novaNIFSDomainSep) :=
    Transcript.initPatternLin_auxBelow n _ _
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbFieldGadgetWith_causal hr hperm n
      (Transcript.initPatternLin DomainTag.novaNIFSIOPattern DomainTag.novaNIFSDomainSep,
        inp.ppDigest) ⟨hst0, hpp⟩)
    fun m1 st1 hm01 hst1 => ?_
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbPointGadgetWith_causal hr hperm m1 (st1, inp.running.commW)
      ⟨hst1, curvePoint_mono hW1 hm01⟩)
    fun m2 st2 hm12 hst2 => ?_
  have hm02 : n ≤ m2 := Nat.le_trans hm01 hm12
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbPointGadgetWith_causal hr hperm m2 (st2, inp.running.commE)
      ⟨hst2, curvePoint_mono hE1 hm02⟩)
    fun m3 st3 hm23 hst3 => ?_
  have hm03 : n ≤ m3 := Nat.le_trans hm02 hm23
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbFieldGadgetWith_causal hr hperm m3 (st3, inp.running.u)
      ⟨hst3, hu1.mono hm03⟩)
    fun m4 st4 hm34 hst4 => ?_
  have hm04 : n ≤ m4 := Nat.le_trans hm03 hm34
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbFieldGadgetWith_causal hr hperm m4 (st4, inp.running.x)
      ⟨hst4, hx1.mono hm04⟩)
    fun m5 st5 hm45 hst5 => ?_
  have hm05 : n ≤ m5 := Nat.le_trans hm04 hm45
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbPointGadgetWith_causal hr hperm m5 (st5, inp.fresh.commW)
      ⟨hst5, curvePoint_mono hW2 hm05⟩)
    fun m6 st6 hm56 hst6 => ?_
  have hm06 : n ≤ m6 := Nat.le_trans hm05 hm56
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbFieldGadgetWith_causal hr hperm m6 (st6, inp.fresh.x)
      ⟨hst6, hx2.mono hm06⟩)
    fun m7 st7 hm67 hst7 => ?_
  have hm07 : n ≤ m7 := Nat.le_trans hm06 hm67
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbPointGadgetWith_causal hr hperm m7 (st7, inp.commT)
      ⟨hst7, curvePoint_mono hT hm07⟩)
    fun m8 st8 _ hst8 => ?_
  refine causal_bind (P := fun m p => p.1.auxBelow m ∧ AllWires.all (Lin.auxBelow m) p.2)
    (Q := Qout)
    (Transcript.squeezeFieldGadgetWith_causal hr hperm m8 st8 hst8)
    fun m9 sqOut _ hsq => ?_
  simpa [Qout] using hsq.1

theorem novaNIFSVerifyGadgetWith_causal {rate : Nat} (hr : 0 < rate)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hperm : GadgetCausal (In := Vec (rate + 1)) (Out := Vec (rate + 1)) perm')
    (hbits : GadgetCausal (In := Single) (Out := Vec fullBits) toBitsStrict')
    (hsm : GadgetCausal (In := ScalarMulInput challBits) (Out := CurvePoint) scalarMul')
    (hadd : GadgetCausal (In := Both CurvePoint CurvePoint) (Out := CurvePoint) add') :
    GadgetCausal (In := NovaNIFSInput) (Out := RelaxedR1CSInstance)
      (novaNIFSVerifyGadgetWith hr fullBits challBits hle perm' toBitsStrict' scalarMul' add') := by
  intro n inp hinp
  simp only [novaNIFSVerifyGadgetWith, opsCausal_scope, output_scope, size_scope]
  let Qout : Nat → RelaxedR1CSInstance (Lin F) → Prop :=
    fun m out => AllWires.all (Lin.auxBelow m) out
  refine causal_bind_lin (Q := Qout)
    (novaNIFSChallengeGadgetWith_causal hr hperm n inp hinp)
    fun m1 rFull hm01 hrFull => ?_
  refine causal_bind_vec (Q := Qout)
    (hbits m1 rFull hrFull)
    fun m2 rAllBits hm12 hrAll => ?_
  let rBits : Vector (Lin F) challBits :=
    Vector.ofFn fun i : Fin challBits => rAllBits[i.val]'(Nat.lt_of_lt_of_le i.isLt hle)
  have hrBits : ∀ (i : Nat) (hi : i < challBits), rBits[i].auxBelow m2 := by
    intro i hi
    simp only [rBits, Vector.getElem_ofFn]
    exact hrAll i (Nat.lt_of_lt_of_le hi hle)
  refine causal_bind_lin (Q := Qout)
    (materialize_causal (F := F) (H := H) "challenge r_lo" m2 (fromBitsLin rBits)
      (fromBitsLin_auxBelow hrBits))
    fun m3 rLo hm23 hrLo => ?_
  have hm03 : n ≤ m3 := Nat.le_trans hm01 (Nat.le_trans hm12 hm23)
  have hinp3 := novaNIFSInput_mono hinp hm03
  simp only [allWires_novaNIFSInput, allWires_relaxedR1CS, allWires_r1cs] at hinp3
  have hFoldInp : AllWires.all (T := NovaFoldInput challBits) (Lin.auxBelow m3)
      ⟨inp.running, inp.fresh, inp.commT, rLo, rBits⟩ := by
    simp only [allWires_novaFoldInput, allWires_relaxedR1CS, allWires_r1cs]
    exact ⟨hinp3.2.1, hinp3.2.2.1, hinp3.2.2.2, hrLo,
      fun i hi => (hrBits i hi).mono hm23⟩
  exact novaFoldWith_causal hsm hadd m3 ⟨inp.running, inp.fresh, inp.commT, rLo, rBits⟩ hFoldInp

theorem novaNIFSVerifyCompact_causal {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1))
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits) :
    GadgetCausal (F := F) (H := H) (In := NovaNIFSInput) (Out := RelaxedR1CSInstance)
      (novaNIFSVerifyCompact hr params fullBits challBits hle) :=
  novaNIFSVerifyGadgetWith_causal hr fullBits challBits hle
    (poseidonPermCompactGadget_causal params)
    (toBitsCanonical_causal fullBits)
    scalarMulBitsGadget_causal
    pointAddGadget_causal

theorem novaNIFSVerifyCheckedWith_causal {rate : Nat} (hr : 0 < rate)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {assertOnCurve' : CurvePoint (Lin F) → Circuit F H Unit}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hoc : GadgetCausal (In := CurvePoint) (Out := UnitShape) assertOnCurve')
    (hperm : GadgetCausal (In := Vec (rate + 1)) (Out := Vec (rate + 1)) perm')
    (hbits : GadgetCausal (In := Single) (Out := Vec fullBits) toBitsStrict')
    (hsm : GadgetCausal (In := ScalarMulInput challBits) (Out := CurvePoint) scalarMul')
    (hadd : GadgetCausal (In := Both CurvePoint CurvePoint) (Out := CurvePoint) add') :
    GadgetCausal (In := NovaNIFSInput) (Out := RelaxedR1CSInstance)
      (novaNIFSVerifyCheckedWith hr fullBits challBits hle
        assertOnCurve' perm' toBitsStrict' scalarMul' add') := by
  intro n inp hinp
  simp only [novaNIFSVerifyCheckedWith, opsCausal_scope, output_scope, size_scope]
  have hoc1 := (hoc n inp.fresh.commW hinp.2.2.1.1).1
  refine causal_seq (Q := fun m out => AllWires.all (Lin.auxBelow m) out) hoc1 fun m1 hm01 => ?_
  have hinp1 := novaNIFSInput_mono hinp hm01
  have hoc2 := (hoc m1 inp.commT hinp1.2.2.2).1
  refine causal_seq (Q := fun m out => AllWires.all (Lin.auxBelow m) out) hoc2 fun m2 hm12 => ?_
  exact novaNIFSVerifyGadgetWith_causal hr fullBits challBits hle hperm hbits hsm hadd m2 inp
    (novaNIFSInput_mono hinp1 hm12)

theorem novaNIFSVerifyCheckedCompact_causal {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (b : F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits) :
    GadgetCausal (F := F) (H := H) (In := NovaNIFSInput) (Out := RelaxedR1CSInstance)
      (novaNIFSVerifyCheckedCompact hr params b fullBits challBits hle) :=
  novaNIFSVerifyCheckedWith_causal hr fullBits challBits hle
    (assertOnCurve_causal b)
    (poseidonPermCompactGadget_causal params)
    (toBitsCanonical_causal fullBits)
    scalarMulBitsGadget_causal
    pointAddGadget_causal

/-! ### Cycle-aware NovaFold & NIFS (D17) -/

omit [PrimeField F] in
theorem cycleFoldXWith_causal {arity k : Nat}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hmul : GadgetCausal (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k) mulAddMod') :
    GadgetCausal (In := Triple (VecOf (Limbs k) arity) (Limbs k) (VecOf (Limbs k) arity))
      (Out := VecOf (Limbs k) arity)
      (cycleFoldXWith (arity := arity) mulAddMod') := by
  intro n inp hinp
  simp only [cycleFoldXWith, allWires_both, allWires_vecOf, allWires_limbs, opsCausal_scope,
    output_scope, size_scope] at hinp ⊢
  let xs : Vector (Triple (Limbs k) (Limbs k) (Limbs k) (Lin F)) arity :=
    Vector.ofFn fun j : Fin arity => (inp.1[j], (inp.2.1, inp.2.2[j]))
  have hxs : ∀ (j : Nat) (hj : j < arity), AllWires.all (Lin.auxBelow n) xs[j] := by
    intro j hj
    simp only [xs, Vector.getElem_ofFn, allWires_both, allWires_limbs]
    exact ⟨hinp.1 j hj, hinp.2.1, hinp.2.2 j hj⟩
  have hmap := mapList_causal_limbs n xs.toList mulAddMod' fun x hx m hm => by
    rw [List.mem_iff_getElem] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hja : j < arity := by simpa using hj
    have hxj : xs.toList[j] = xs[j] := by simp
    rw [hxj]
    have hxjW := hxs j hja
    simp only [allWires_both, allWires_limbs] at hxjW
    exact hmul m xs[j] ⟨limbs_mono hxjW.1 hm, limbs_mono hxjW.2.1 hm, limbs_mono hxjW.2.2 hm⟩
  refine ⟨?_, ?_⟩
  · rw [Circuit.ops_mapVec]
    exact hmap.1
  · intro j hj
    have hget : ((Circuit.mapVec xs mulAddMod').output n)[j] =
        ((Circuit.mapList xs.toList mulAddMod').output n)[j]'(by
          rw [Circuit.length_output_mapList]; simpa using hj) := by
      simp [← Circuit.toList_output_mapVec]
    have hsz : (Circuit.mapVec xs mulAddMod').size n =
        (Circuit.mapList xs.toList mulAddMod').size n := by
      simp [Circuit.size, Circuit.ops_mapVec]
    rw [hget, hsz]
    exact hmap.2 j (by rw [Circuit.length_output_mapList]; simpa using hj)

omit [PrimeField F] in
theorem cycleNovaFoldWith_causal {arity k chBits : Nat}
    {scalarMul' : ScalarMulInput chBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hsm : GadgetCausal (In := ScalarMulInput chBits) (Out := CurvePoint) scalarMul')
    (hadd : GadgetCausal (In := Both CurvePoint CurvePoint) (Out := CurvePoint) add')
    (hmul : GadgetCausal (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k) mulAddMod') :
    GadgetCausal (In := CycleNovaFoldInput arity k chBits)
      (Out := CycleRelaxedR1CSInstance arity k)
      (cycleNovaFoldWith scalarMul' add' mulAddMod') := by
  intro n inp hinp
  simp only [cycleNovaFoldWith, allWires_cycleNovaFoldInput, allWires_cycleRelaxedR1CS,
    allWires_cycleR1CS, opsCausal_scope, output_scope, size_scope] at hinp ⊢
  obtain ⟨⟨hW1, hE1, hu1, hx1⟩, ⟨hW2, hx2⟩, hT, hr, hrBits, hrLimbs⟩ := hinp
  let Qout : Nat → CycleRelaxedR1CSInstance arity k (Lin F) → Prop :=
    fun m out => AllWires.all (Lin.auxBelow m) out
  refine causal_bind (P := fun m p => AllWires.all (Lin.auxBelow m) p) (Q := Qout)
    (hsm n ⟨inp.fresh.commW, inp.rBits⟩ ⟨hW2, hrBits⟩) fun m1 rCommW2 hm01 hrW2 => ?_
  refine causal_bind (P := fun m p => AllWires.all (Lin.auxBelow m) p) (Q := Qout)
    (hadd m1 (inp.running.commW, rCommW2) ⟨curvePoint_mono hW1 hm01, hrW2⟩)
    fun m2 commW' hm12 hcommW' => ?_
  have hm02 : n ≤ m2 := Nat.le_trans hm01 hm12
  refine causal_bind (P := fun m p => AllWires.all (Lin.auxBelow m) p) (Q := Qout)
    (hsm m2 ⟨inp.commT, inp.rBits⟩ ⟨curvePoint_mono hT hm02, fun i hi => (hrBits i hi).mono hm02⟩)
    fun m3 rCommT hm23 hrT => ?_
  have hm03 : n ≤ m3 := Nat.le_trans hm02 hm23
  refine causal_bind (P := fun m p => AllWires.all (Lin.auxBelow m) p) (Q := Qout)
    (hadd m3 (inp.running.commE, rCommT) ⟨curvePoint_mono hE1 hm03, hrT⟩)
    fun m4 commE' hm34 hcommE' => ?_
  have hm04 : n ≤ m4 := Nat.le_trans hm03 hm34
  have hm24 : m2 ≤ m4 := Nat.le_trans hm23 hm34
  have hXpre : AllWires.all (T := Triple (VecOf (Limbs k) arity) (Limbs k) (VecOf (Limbs k) arity))
      (Lin.auxBelow m4) (inp.running.x, (inp.rLimbs, inp.fresh.x)) := by
    simp only [allWires_both, allWires_vecOf]
    exact ⟨fun j hj => limbs_mono (hx1 j hj) hm04, limbs_mono hrLimbs hm04,
      fun j hj => limbs_mono (hx2 j hj) hm04⟩
  refine causal_bind (P := fun m v => AllWires.all (T := VecOf (Limbs k) arity) (Lin.auxBelow m) v)
    (Q := Qout)
    (cycleFoldXWith_causal hmul m4 (inp.running.x, (inp.rLimbs, inp.fresh.x)) hXpre)
    fun m5 xs' hm45 hxs' => ?_
  have hm05 : n ≤ m5 := Nat.le_trans hm04 hm45
  have hm25 : m2 ≤ m5 := Nat.le_trans hm24 hm45
  simp only [opsCausal_pure, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, true_and,
    Qout, allWires_cycleRelaxedR1CS]
  exact ⟨curvePoint_mono hcommW' hm25, curvePoint_mono hcommE' hm45,
    ⟨hu1.mono hm05, hr.mono hm05⟩, hxs'⟩

theorem cycleNovaNIFSChallengeGadgetWith_causal {arity k rate : Nat} (hr : 0 < rate)
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : GadgetCausal (In := Vec (rate + 1)) (Out := Vec (rate + 1)) perm') :
    GadgetCausal (In := CycleNovaNIFSInput arity k) (Out := Single)
      (cycleNovaNIFSChallengeGadgetWith hr perm') := by
  intro n inp hinp
  simp only [cycleNovaNIFSChallengeGadgetWith, allWires_cycleNovaNIFSInput,
    allWires_cycleRelaxedR1CS, allWires_cycleR1CS, allWires_single, opsCausal_scope,
    output_scope, size_scope] at hinp ⊢
  obtain ⟨hpp, ⟨hW1, hE1, hu1, hx1⟩, ⟨hW2, hx2⟩, hT⟩ := hinp
  let Qst : Nat → TranscriptState rate (Lin F) → Prop :=
    fun m st => AllWires.all (Lin.auxBelow m) st
  let Qout : Nat → Lin F → Prop := fun m w => w.auxBelow m
  have hst0 : Qst n (Transcript.initPatternLin (F := F) (rate := rate)
      (DomainTag.novaCycleNIFSIOPattern (14 + 2 * arity * k)) DomainTag.novaCycleNIFSDomainSep) :=
    Transcript.initPatternLin_auxBelow n _ _
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbFieldGadgetWith_causal hr hperm n
      (Transcript.initPatternLin (DomainTag.novaCycleNIFSIOPattern (14 + 2 * arity * k))
        DomainTag.novaCycleNIFSDomainSep, inp.ppDigest) ⟨hst0, hpp⟩)
    fun m1 st1 hm01 hst1 => ?_
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbPointGadgetWith_causal hr hperm m1 (st1, inp.running.commW)
      ⟨hst1, curvePoint_mono hW1 hm01⟩)
    fun m2 st2 hm12 hst2 => ?_
  have hm02 : n ≤ m2 := Nat.le_trans hm01 hm12
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbPointGadgetWith_causal hr hperm m2 (st2, inp.running.commE)
      ⟨hst2, curvePoint_mono hE1 hm02⟩)
    fun m3 st3 hm23 hst3 => ?_
  have hm03 : n ≤ m3 := Nat.le_trans hm02 hm23
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbFieldGadgetWith_causal hr hperm m3 (st3, inp.running.u)
      ⟨hst3, hu1.mono hm03⟩)
    fun m4 st4 hm34 hst4 => ?_
  have hm04 : n ≤ m4 := Nat.le_trans hm03 hm34
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbFieldsGadgetWith_causal hr hperm m4 (st4, limbsVecFlat inp.running.x)
      ⟨hst4, limbsVecFlat_auxBelow fun j hj => limbs_mono (hx1 j hj) hm04⟩)
    fun m5 st5 hm45 hst5 => ?_
  have hm05 : n ≤ m5 := Nat.le_trans hm04 hm45
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbPointGadgetWith_causal hr hperm m5 (st5, inp.fresh.commW)
      ⟨hst5, curvePoint_mono hW2 hm05⟩)
    fun m6 st6 hm56 hst6 => ?_
  have hm06 : n ≤ m6 := Nat.le_trans hm05 hm56
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbFieldsGadgetWith_causal hr hperm m6 (st6, limbsVecFlat inp.fresh.x)
      ⟨hst6, limbsVecFlat_auxBelow fun j hj => limbs_mono (hx2 j hj) hm06⟩)
    fun m7 st7 hm67 hst7 => ?_
  have hm07 : n ≤ m7 := Nat.le_trans hm06 hm67
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbPointGadgetWith_causal hr hperm m7 (st7, inp.commT)
      ⟨hst7, curvePoint_mono hT hm07⟩)
    fun m8 st8 _ hst8 => ?_
  refine causal_bind (P := fun m p => p.1.auxBelow m ∧ AllWires.all (Lin.auxBelow m) p.2)
    (Q := Qout)
    (Transcript.squeezeFieldGadgetWith_causal hr hperm m8 st8 hst8)
    fun m9 sqOut _ hsq => ?_
  simpa [Qout] using hsq.1

theorem cycleNovaNIFSVerifyGadgetWith_causal {arity k rate : Nat} (hr : 0 < rate)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hperm : GadgetCausal (In := Vec (rate + 1)) (Out := Vec (rate + 1)) perm')
    (hbits : GadgetCausal (In := Single) (Out := Vec fullBits) toBitsStrict')
    (hlimbs : GadgetCausal (In := Vec (k * w)) (Out := Limbs k) limbsOfBits')
    (hsm : GadgetCausal (In := ScalarMulInput challBits) (Out := CurvePoint) scalarMul')
    (hadd : GadgetCausal (In := Both CurvePoint CurvePoint) (Out := CurvePoint) add')
    (hmul : GadgetCausal (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k) mulAddMod') :
    GadgetCausal (In := CycleNovaNIFSInput arity k)
      (Out := CycleRelaxedR1CSInstance arity k)
      (cycleNovaNIFSVerifyGadgetWith hr w mLimbs fullBits challBits hle
        perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') := by
  intro n inp hinp
  simp only [cycleNovaNIFSVerifyGadgetWith, opsCausal_scope, output_scope, size_scope,
    opsCausal_bind_guard, output_bind_guard, size_bind_guard]
  let Qout : Nat → CycleRelaxedR1CSInstance arity k (Lin F) → Prop :=
    fun m out => AllWires.all (Lin.auxBelow m) out
  refine causal_bind_lin (Q := Qout)
    (cycleNovaNIFSChallengeGadgetWith_causal hr hperm n inp hinp)
    fun m1 rFull hm01 hrFull => ?_
  refine causal_bind_vec (Q := Qout)
    (hbits m1 rFull hrFull)
    fun m2 rAllBits hm12 hrAll => ?_
  let rBits : Vector (Lin F) challBits :=
    Vector.ofFn fun i : Fin challBits => rAllBits[i.val]'(Nat.lt_of_lt_of_le i.isLt hle)
  have hrBits : ∀ (i : Nat) (hi : i < challBits), rBits[i].auxBelow m2 := by
    intro i hi
    simp only [rBits, Vector.getElem_ofFn]
    exact hrAll i (Nat.lt_of_lt_of_le hi hle)
  refine causal_bind_lin (Q := Qout)
    (materialize_causal (F := F) (H := H) "challenge r_lo" m2 (fromBitsLin rBits)
      (fromBitsLin_auxBelow hrBits))
    fun m3 rLo hm23 hrLo => ?_
  let padded : Vector (Lin F) (k * w) :=
    Vector.ofFn fun i : Fin (k * w) => if h : i.val < challBits then rBits[i.val] else 0
  have hpadded : AllWires.all (T := Vec (k * w)) (Lin.auxBelow m3) padded := by
    intro i hi
    simp only [padded, Vector.getElem_ofFn, allWires_single]
    split_ifs with hlt
    · exact (hrBits i hlt).mono hm23
    · trivial
  refine causal_bind (P := fun m l => AllWires.all (Lin.auxBelow m) l) (Q := Qout)
    (hlimbs m3 padded hpadded)
    fun m4 rLimbs hm34 hrLimbs => ?_
  have hm04 : n ≤ m4 := Nat.le_trans hm01 (Nat.le_trans hm12 (Nat.le_trans hm23 hm34))
  have hm24 : m2 ≤ m4 := Nat.le_trans hm23 hm34
  have hm34' : m3 ≤ m4 := hm34
  have hinp4 := cycleNovaNIFSInput_mono hinp hm04
  simp only [allWires_cycleNovaNIFSInput, allWires_cycleRelaxedR1CS, allWires_cycleR1CS] at hinp4
  have hFoldInp : AllWires.all (T := CycleNovaFoldInput arity k challBits) (Lin.auxBelow m4)
      ⟨inp.running, inp.fresh, inp.commT, rLo, rBits, rLimbs⟩ := by
    simp only [allWires_cycleNovaFoldInput, allWires_cycleRelaxedR1CS, allWires_cycleR1CS]
    exact ⟨hinp4.2.1, hinp4.2.2.1, hinp4.2.2.2, hrLo.mono hm34',
      fun i hi => (hrBits i hi).mono hm24, hrLimbs⟩
  exact cycleNovaFoldWith_causal hsm hadd hmul m4
    ⟨inp.running, inp.fresh, inp.commT, rLo, rBits, rLimbs⟩ hFoldInp

theorem cycleNovaNIFSVerifyCompact_causal {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (w cw : Nat) (mLimbs : Limbs k F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits) :
    GadgetCausal (F := F) (H := H) (In := CycleNovaNIFSInput arity k)
      (Out := CycleRelaxedR1CSInstance arity k)
      (cycleNovaNIFSVerifyCompact hr params w cw mLimbs fullBits challBits hle) :=
  cycleNovaNIFSVerifyGadgetWith_causal hr w mLimbs fullBits challBits hle
    (poseidonPermCompactGadget_causal params)
    (toBitsCanonicalFast_causal fullBits)
    (limbsOfBits_causal k w)
    scalarMulBitsGadget_causal
    pointAddGadget_causal
    (limbsMulAddModFast_causal w cw mLimbs)

theorem cycleNovaNIFSVerifyCheckedWith_causal {arity k rate : Nat} (hr : 0 < rate)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {assertOnCurve' : CurvePoint (Lin F) → Circuit F H Unit}
    {assertCanon' : Limbs k (Lin F) → Circuit F H Unit}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hoc : GadgetCausal (In := CurvePoint) (Out := UnitShape) assertOnCurve')
    (hcanon : GadgetCausal (In := Limbs k) (Out := UnitShape) assertCanon')
    (hperm : GadgetCausal (In := Vec (rate + 1)) (Out := Vec (rate + 1)) perm')
    (hbits : GadgetCausal (In := Single) (Out := Vec fullBits) toBitsStrict')
    (hlimbs : GadgetCausal (In := Vec (k * w)) (Out := Limbs k) limbsOfBits')
    (hsm : GadgetCausal (In := ScalarMulInput challBits) (Out := CurvePoint) scalarMul')
    (hadd : GadgetCausal (In := Both CurvePoint CurvePoint) (Out := CurvePoint) add')
    (hmul : GadgetCausal (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k) mulAddMod') :
    GadgetCausal (In := CycleNovaNIFSInput arity k)
      (Out := CycleRelaxedR1CSInstance arity k)
      (cycleNovaNIFSVerifyCheckedWith hr w mLimbs fullBits challBits hle
        assertOnCurve' assertCanon' perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') := by
  intro n inp hinp
  simp only [cycleNovaNIFSVerifyCheckedWith, opsCausal_scope, output_scope, size_scope]
  have hoc1 := (hoc n inp.fresh.commW hinp.2.2.1.1).1
  refine causal_seq (Q := fun m out => AllWires.all (Lin.auxBelow m) out) hoc1 fun m1 hm01 => ?_
  have hinp1 := cycleNovaNIFSInput_mono hinp hm01
  have hoc2 := (hoc m1 inp.commT hinp1.2.2.2).1
  refine causal_seq (Q := fun m out => AllWires.all (Lin.auxBelow m) out) hoc2 fun m2 hm12 => ?_
  have hinp2 := cycleNovaNIFSInput_mono hinp1 hm12
  have hfor : OpsCausal m2 ((Circuit.forVec inp.fresh.x assertCanon').ops m2) := by
    apply opsCausal_forVec m2 inp.fresh.x assertCanon'
    intro i hi m hm2m
    exact (hcanon m inp.fresh.x[i] (limbs_mono (hinp2.2.2.1.2 i hi) hm2m)).1
  refine causal_seq (Q := fun m out => AllWires.all (Lin.auxBelow m) out) hfor fun m3 hm23 => ?_
  exact cycleNovaNIFSVerifyGadgetWith_causal hr w mLimbs fullBits challBits hle
    hperm hbits hlimbs hsm hadd hmul m3 inp (cycleNovaNIFSInput_mono hinp2 hm23)

theorem cycleNovaNIFSVerifyCheckedCompact_causal {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (b : F) (w cw : Nat) (mLimbs : Limbs k F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits) :
    GadgetCausal (F := F) (H := H) (In := CycleNovaNIFSInput arity k)
      (Out := CycleRelaxedR1CSInstance arity k)
      (cycleNovaNIFSVerifyCheckedCompact hr params b w cw mLimbs fullBits challBits hle) :=
  cycleNovaNIFSVerifyCheckedWith_causal hr w mLimbs fullBits challBits hle
    (assertOnCurve_causal b)
    (assertLimbsCanonicalFast_causal w mLimbs)
    (poseidonPermCompactGadget_causal params)
    (toBitsCanonicalFast_causal fullBits)
    (limbsOfBits_causal k w)
    (by split_ifs; exact scalarMulBitsFast_causal; exact scalarMulBitsGadget_causal)
    pointAddGadget_causal
    (limbsMulAddModFast_causal w cw mLimbs)

end Causality

/-! ## Bundled verification (`Verified`) -/

section Verified

variable {F H : Type} [FieldModel F]

theorem novaFoldWith_verified {k : Nat}
    {scalarMul' : ScalarMulInput k (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := k)).Verified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).Verified add') :
    (novaFoldSpec (F := F) (H := H) (k := k)).Verified (novaFoldWith (k := k) scalarMul' add') :=
  ⟨novaFoldWith_implements hsm.implements hadd.implements,
   novaFoldWith_causal hsm.causal hadd.causal⟩

theorem novaFoldGadget_verified {k : Nat} :
    (novaFoldSpec (F := F) (H := H) (k := k)).Verified (novaFoldGadget (F := F) (H := H) (k := k)) :=
  ⟨novaFoldGadget_implements, novaFoldGadget_causal⟩

theorem novaFoldStrictWith_verified {k : Nat}
    {scalarMul' : ScalarMulInput k (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := k)).Verified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).Verified add') :
    (novaFoldStrictSpec (F := F) (H := H) (k := k)).Verified
      (novaFoldStrictWith (k := k) scalarMul' add') :=
  ⟨novaFoldStrictWith_implements hsm.implements hadd.implements,
   novaFoldStrictWith_causal hsm.causal hadd.causal⟩

theorem novaFoldStrictGadget_verified {k : Nat} :
    (novaFoldStrictSpec (F := F) (H := H) (k := k)).Verified
      (novaFoldStrictGadget (F := F) (H := H) (k := k)) :=
  ⟨novaFoldStrictGadget_implements, novaFoldStrictGadget_causal⟩

theorem novaNIFSChallengeGadgetWith_verified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).Verified perm') :
    (novaNIFSChallengeSpec (F := F) (H := H) hr nativePerm).Verified
      (novaNIFSChallengeGadgetWith hr perm') :=
  ⟨novaNIFSChallengeGadgetWith_implements hr hperm.implements,
   novaNIFSChallengeGadgetWith_causal hr hperm.causal⟩

theorem novaNIFSVerifyGadgetWith_verified {rate : Nat} (hr : 0 < rate)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).Verified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).Verified
      (Out := Vec fullBits) toBitsStrict')
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := challBits)).Verified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).Verified add') :
    (novaNIFSVerifySpec (F := F) (H := H) hr nativePerm challBits).Verified
      (novaNIFSVerifyGadgetWith hr fullBits challBits hle perm' toBitsStrict' scalarMul' add') :=
  ⟨novaNIFSVerifyGadgetWith_implements hr fullBits challBits hle
      hperm.implements hbits.implements hsm.implements hadd.implements,
   novaNIFSVerifyGadgetWith_causal hr fullBits challBits hle
      hperm.causal hbits.causal hsm.causal hadd.causal⟩

theorem novaNIFSVerifyCompact_verified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1))
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hmod : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (novaNIFSVerifySpec (F := F) (H := H) hr (poseidonPerm params) challBits).Verified
      (novaNIFSVerifyCompact (F := F) (H := H) hr params fullBits challBits hle) :=
  ⟨novaNIFSVerifyCompact_implements hr params fullBits challBits hle hmod,
   novaNIFSVerifyCompact_causal hr params fullBits challBits hle⟩

theorem novaNIFSVerifyCheckedWith_verified {rate : Nat} (hr : 0 < rate) (b : F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {assertOnCurve' : CurvePoint (Lin F) → Circuit F H Unit}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hoc : (assertOnCurveSpec (F := F) (H := H) b).Verified assertOnCurve')
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).Verified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).Verified
      (Out := Vec fullBits) toBitsStrict')
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := challBits)).Verified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).Verified add') :
    (novaNIFSVerifyCheckedSpec (F := F) (H := H) hr nativePerm b challBits).Verified
      (novaNIFSVerifyCheckedWith hr fullBits challBits hle
        assertOnCurve' perm' toBitsStrict' scalarMul' add') :=
  ⟨novaNIFSVerifyCheckedWith_implements hr b fullBits challBits hle
      hoc.implements hperm.implements hbits.implements hsm.implements hadd.implements,
   novaNIFSVerifyCheckedWith_causal hr fullBits challBits hle
      hoc.causal hperm.causal hbits.causal hsm.causal hadd.causal⟩

theorem novaNIFSVerifyCheckedCompact_verified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (b : F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hmod : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (novaNIFSVerifyCheckedSpec (F := F) (H := H) hr (poseidonPerm params) b challBits).Verified
      (novaNIFSVerifyCheckedCompact (F := F) (H := H) hr params b fullBits challBits hle) :=
  ⟨novaNIFSVerifyCheckedCompact_implements hr params b fullBits challBits hle hmod,
   novaNIFSVerifyCheckedCompact_causal hr params b fullBits challBits hle⟩

theorem cycleFoldXWith_verified {arity k w : Nat} {mLimbs : Limbs k F}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).Verified mulAddMod') :
    (cycleFoldXSpec (F := F) (H := H) (arity := arity) w mLimbs).Verified
      (cycleFoldXWith (arity := arity) mulAddMod') :=
  ⟨cycleFoldXWith_implements hmul.implements, cycleFoldXWith_causal hmul.causal⟩

theorem cycleNovaFoldWith_verified {arity k chBits w : Nat} {mLimbs : Limbs k F}
    {scalarMul' : ScalarMulInput chBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := chBits)).Verified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).Verified add')
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).Verified mulAddMod') :
    (cycleNovaFoldSpec (F := F) (H := H) (arity := arity) (chBits := chBits) w mLimbs).Verified
      (cycleNovaFoldWith (arity := arity) scalarMul' add' mulAddMod') :=
  ⟨cycleNovaFoldWith_implements hsm.implements hadd.implements hmul.implements,
   cycleNovaFoldWith_causal hsm.causal hadd.causal hmul.causal⟩

theorem cycleNovaNIFSChallengeGadgetWith_verified {arity k rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).Verified perm') :
    (cycleNovaNIFSChallengeSpec (F := F) (H := H) (arity := arity) (k := k) hr nativePerm).Verified
      (cycleNovaNIFSChallengeGadgetWith (arity := arity) (k := k) hr perm') :=
  ⟨cycleNovaNIFSChallengeGadgetWith_implements hr hperm.implements,
   cycleNovaNIFSChallengeGadgetWith_causal hr hperm.causal⟩

theorem cycleNovaNIFSVerifyGadgetWith_verified {arity k rate : Nat} (hr : 0 < rate)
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
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).Verified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).Verified
      (Out := Vec fullBits) toBitsStrict')
    (hlimbs : (limbsOfBitsSpec (F := F) (H := H) k w).Verified limbsOfBits')
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := challBits)).Verified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).Verified add')
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).Verified mulAddMod') :
    (cycleNovaNIFSVerifySpec (F := F) (H := H) (arity := arity) hr nativePerm w mLimbs
        challBits).Verified
      (cycleNovaNIFSVerifyGadgetWith (arity := arity) hr w mLimbs fullBits challBits hle
        perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') :=
  ⟨cycleNovaNIFSVerifyGadgetWith_implements hr w mLimbs fullBits challBits hle hw hmBd hch hchm
      hperm.implements hbits.implements hlimbs.implements hsm.implements hadd.implements
      hmul.implements,
   cycleNovaNIFSVerifyGadgetWith_causal hr w mLimbs fullBits challBits hle
      hperm.causal hbits.causal hlimbs.causal hsm.causal hadd.causal hmul.causal⟩

theorem cycleNovaNIFSVerifyCompact_verified {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (w cw : Nat) (mLimbs : Limbs k F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F)
    (hFull : FieldModel.modulus F ≤ 2 ^ fullBits) (hch : challBits ≤ k * w)
    (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs) :
    (cycleNovaNIFSVerifySpec (F := F) (H := H) (arity := arity) hr (poseidonPerm params)
        w mLimbs challBits).Verified
      (cycleNovaNIFSVerifyCompact (arity := arity) (F := F) (H := H) hr params w cw mLimbs
        fullBits challBits hle) :=
  ⟨cycleNovaNIFSVerifyCompact_implements hr params w cw mLimbs fullBits challBits hle
      hw1 hcw hmod hmBd hmPos hAddMod hFull hch hchm,
   cycleNovaNIFSVerifyCompact_causal hr params w cw mLimbs fullBits challBits hle⟩

theorem cycleNovaNIFSVerifyCheckedWith_verified {arity k rate : Nat} (hr : 0 < rate) (b : F)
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
    (hoc : (assertOnCurveSpec (F := F) (H := H) b).Verified assertOnCurve')
    (hcanon : (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).Verified assertCanon')
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).Verified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).Verified
      (Out := Vec fullBits) toBitsStrict')
    (hlimbs : (limbsOfBitsSpec (F := F) (H := H) k w).Verified limbsOfBits')
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := challBits)).Verified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).Verified add')
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).Verified mulAddMod') :
    (cycleNovaNIFSVerifyCheckedSpec (F := F) (H := H) (arity := arity) hr nativePerm b w mLimbs
        challBits).Verified
      (cycleNovaNIFSVerifyCheckedWith (arity := arity) hr w mLimbs fullBits challBits hle
        assertOnCurve' assertCanon' perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') :=
  ⟨cycleNovaNIFSVerifyCheckedWith_implements hr b w mLimbs fullBits challBits hle hw hmBd hch hchm
      hoc.implements hcanon.implements hperm.implements hbits.implements hlimbs.implements
      hsm.implements hadd.implements hmul.implements,
   cycleNovaNIFSVerifyCheckedWith_causal hr w mLimbs fullBits challBits hle
      hoc.causal hcanon.causal hperm.causal hbits.causal hlimbs.causal hsm.causal hadd.causal
      hmul.causal⟩

theorem cycleNovaNIFSVerifyCheckedCompact_verified {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (b : F) (w cw : Nat) (mLimbs : Limbs k F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F)
    (hFull : FieldModel.modulus F ≤ 2 ^ fullBits) (hch : challBits ≤ k * w)
    (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs) :
    (cycleNovaNIFSVerifyCheckedSpec (F := F) (H := H) (arity := arity) hr (poseidonPerm params)
        b w mLimbs challBits).Verified
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := F) (H := H) hr params b w cw
        mLimbs fullBits challBits hle) :=
  ⟨cycleNovaNIFSVerifyCheckedCompact_implements hr params b w cw mLimbs fullBits challBits hle
      hw1 hcw hmod hmBd hmPos hAddMod hFull hch hchm,
   cycleNovaNIFSVerifyCheckedCompact_causal hr params b w cw mLimbs fullBits challBits hle⟩

end Verified

/-! ## End-to-end compiled `R1CS.isSat` theorems on runtime `Fp p` -/

section EndToEndFp

variable {p : Nat} [Fact (Nat.Prime p)] [Fact (2 < p)] {H : Type}

omit [Fact (2 < p)] in
private theorem agreeBelow_zero (pub aux₁ aux₂ : Array (Fp p)) :
    Env.AgreeBelow 0 (Env.ofArrays pub aux₁) (Env.ofArrays pub aux₂) :=
  ⟨fun _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

omit [Fact (2 < p)] in
private theorem evalShape_curvePoint_eq_of_auxBelow_zero (pub aux₁ aux₂ : Array (Fp p))
    {pt : CurvePoint (Lin (Fp p))} (hpt : AllWires.all (Lin.auxBelow 0) pt) :
    evalShape (In := CurvePoint) (Env.ofArrays pub aux₁) pt =
      evalShape (In := CurvePoint) (Env.ofArrays pub aux₂) pt := by
  have hag := agreeBelow_zero pub aux₁ aux₂
  simp only [evalShape_curvePoint]
  exact CurvePoint.ext
    (Lin.eval_eq_of_agreeBelow hag hpt.1)
    (Lin.eval_eq_of_agreeBelow hag hpt.2.1)
    (Lin.eval_eq_of_agreeBelow hag hpt.2.2)

omit [Fact (2 < p)] in
private theorem evalShape_limbs_eq_of_auxBelow_zero {k : Nat} (pub aux₁ aux₂ : Array (Fp p))
    {x : Limbs k (Lin (Fp p))} (hx : AllWires.all (Lin.auxBelow 0) x) :
    evalShape (In := Limbs k) (Env.ofArrays pub aux₁) x =
      evalShape (In := Limbs k) (Env.ofArrays pub aux₂) x := by
  have hag := agreeBelow_zero pub aux₁ aux₂
  simp only [evalShape_limbs]
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_map]
  exact Lin.eval_eq_of_agreeBelow hag (hx i hi)

omit [Fact (2 < p)] in
private theorem evalShape_novaNIFSInput_eq_of_auxBelow_zero (pub aux₁ aux₂ : Array (Fp p))
    {inp : NovaNIFSInput (Lin (Fp p))} (hinp : AllWires.all (Lin.auxBelow 0) inp) :
    evalShape (In := NovaNIFSInput) (Env.ofArrays pub aux₁) inp =
      evalShape (In := NovaNIFSInput) (Env.ofArrays pub aux₂) inp := by
  have hag := agreeBelow_zero pub aux₁ aux₂
  simp only [allWires_novaNIFSInput, allWires_relaxedR1CS, allWires_r1cs] at hinp
  simp only [evalShape_novaNIFSInput, evalShape_relaxedR1CS, evalShape_r1cs]
  congr 1
  · exact Lin.eval_eq_of_agreeBelow hag hinp.1
  · congr 1
    · exact evalShape_curvePoint_eq_of_auxBelow_zero pub aux₁ aux₂ hinp.2.1.1
    · exact evalShape_curvePoint_eq_of_auxBelow_zero pub aux₁ aux₂ hinp.2.1.2.1
    · exact Lin.eval_eq_of_agreeBelow hag hinp.2.1.2.2.1
    · exact Lin.eval_eq_of_agreeBelow hag hinp.2.1.2.2.2
  · congr 1
    · exact evalShape_curvePoint_eq_of_auxBelow_zero pub aux₁ aux₂ hinp.2.2.1.1
    · exact Lin.eval_eq_of_agreeBelow hag hinp.2.2.1.2
  · exact evalShape_curvePoint_eq_of_auxBelow_zero pub aux₁ aux₂ hinp.2.2.2

omit [Fact (2 < p)] in
private theorem evalShape_cycleNovaNIFSInput_eq_of_auxBelow_zero {arity k : Nat}
    (pub aux₁ aux₂ : Array (Fp p))
    {inp : CycleNovaNIFSInput arity k (Lin (Fp p))}
    (hinp : AllWires.all (Lin.auxBelow 0) inp) :
    evalShape (In := CycleNovaNIFSInput arity k) (Env.ofArrays pub aux₁) inp =
      evalShape (In := CycleNovaNIFSInput arity k) (Env.ofArrays pub aux₂) inp := by
  have hag := agreeBelow_zero pub aux₁ aux₂
  simp only [allWires_cycleNovaNIFSInput, allWires_cycleRelaxedR1CS, allWires_cycleR1CS] at hinp
  simp only [evalShape_cycleNovaNIFSInput, evalShape_cycleRelaxedR1CS, evalShape_cycleR1CS]
  congr 1
  · exact Lin.eval_eq_of_agreeBelow hag hinp.1
  · congr 1
    · exact evalShape_curvePoint_eq_of_auxBelow_zero pub aux₁ aux₂ hinp.2.1.1
    · exact evalShape_curvePoint_eq_of_auxBelow_zero pub aux₁ aux₂ hinp.2.1.2.1
    · exact Lin.eval_eq_of_agreeBelow hag hinp.2.1.2.2.1
    · apply Vector.ext
      intro i hi
      simp only [Vector.getElem_map]
      exact evalShape_limbs_eq_of_auxBelow_zero pub aux₁ aux₂ (hinp.2.1.2.2.2 i hi)
  · congr 1
    · exact evalShape_curvePoint_eq_of_auxBelow_zero pub aux₁ aux₂ hinp.2.2.1.1
    · apply Vector.ext
      intro i hi
      simp only [Vector.getElem_map]
      exact evalShape_limbs_eq_of_auxBelow_zero pub aux₁ aux₂ (hinp.2.2.1.2 i hi)
  · exact evalShape_curvePoint_eq_of_auxBelow_zero pub aux₁ aux₂ hinp.2.2.2

/-- End-to-end compiled **Soundness** of `novaNIFSVerifyCheckedCompact` on runtime `Fp p`:
when `running.commW` and `running.commE` are on the curve `y² = x³ + b`, any satisfying R1CS
assignment `(aux, pub)` forces prover-supplied `fresh.commW` and `commT` to be canonical on-curve
points, the folded instance to match `novaNIFSVerifyWith`, and the output commitments to stay on
the curve. -/
theorem novaNIFSVerifyCheckedCompact_fp_endToEnd_sound {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams (Fp p) (rate + 1)) (b : Fp p)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits) (hmod : p ≤ 2 ^ fullBits)
    {numPub : Nat} (inp : NovaNIFSInput (Lin (Fp p))) (c : Compiled (Fp p) H)
    (hcomp : (novaNIFSVerifyCheckedCompact (F := Fp p) (H := H) hr params b
      fullBits challBits hle inp).compile numPub = .ok c)
    {aux pub : Array (Fp p)} (haux : aux.size = c.shape.numAux) (hpub : pub.size = numPub)
    (hpre : (novaNIFSVerifyCheckedSpec (F := Fp p) (H := H) hr (poseidonPerm params) b
      challBits).pre (evalShape (In := NovaNIFSInput) (Env.ofArrays pub aux) inp))
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    (novaNIFSVerifyCheckedSpec (F := Fp p) (H := H) hr (poseidonPerm params) b
      challBits).post (evalShape (In := NovaNIFSInput) (Env.ofArrays pub aux) inp)
      (evalShape (In := RelaxedR1CSInstance) (Env.ofArrays pub aux)
        ((novaNIFSVerifyCheckedCompact (F := Fp p) (H := H) hr params b
          fullBits challBits hle inp).output 0)) :=
  (novaNIFSVerifyCheckedCompact_verified (F := Fp p) (H := H) hr params b
    fullBits challBits hle hmod).compile_sound_isSat hcomp haux hpub hpre hsat

/-- End-to-end compiled **Completeness** of `novaNIFSVerifyCheckedCompact` on runtime `Fp p`:
for any input wires `inp` with no forward auxiliary references (`AllWires.all (Lin.auxBelow 0) inp`),
whenever the running and prover-supplied commitments are canonical on-curve points, executable witness
generation `c.witgen h pub` satisfies the compiled R1CS (`c.isSat h pub = true`). -/
theorem novaNIFSVerifyCheckedCompact_fp_endToEnd_complete {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams (Fp p) (rate + 1)) (b : Fp p)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits) (hmod : p ≤ 2 ^ fullBits)
    {numPub : Nat} (inp : NovaNIFSInput (Lin (Fp p))) (c : Compiled (Fp p) H)
    (hcomp : (novaNIFSVerifyCheckedCompact (F := Fp p) (H := H) hr params b
      fullBits challBits hle inp).compile numPub = .ok c)
    (hinp : AllWires.all (Lin.auxBelow 0) inp)
    (h : H) (pub : Array (Fp p)) (hpub : pub.size = numPub)
    (hpre : (novaNIFSVerifyCheckedSpec (F := Fp p) (H := H) hr (poseidonPerm params) b
      challBits).pre (evalShape (In := NovaNIFSInput) (Env.ofArrays pub #[]) inp))
    (hadv : (novaNIFSVerifyCheckedSpec (F := Fp p) (H := H) hr (poseidonPerm params) b
      challBits).advice h (evalShape (In := NovaNIFSInput) (Env.ofArrays pub #[]) inp)) :
    c.isSat h pub = true := by
  have heq := evalShape_novaNIFSInput_eq_of_auxBelow_zero pub (c.witgen h pub) #[] hinp
  exact (novaNIFSVerifyCheckedCompact_verified (F := Fp p) (H := H) hr params b
    fullBits challBits hle hmod).compile_complete_isSat hcomp hinp hpub
    (heq ▸ hpre) (heq ▸ hadv)

/-- End-to-end compiled **Soundness** of `cycleNovaNIFSVerifyCheckedCompact` on runtime `Fp p`:
when only the running instance is trusted (`onCurve b` commitments and `w`-bounded `running.x`),
any satisfying R1CS assignment `(aux, pub)` forces prover-supplied `fresh.commW`, `commT`, and
canonical `fresh.x < m`, exact non-native folding modulo `limbsToNat w mLimbs`, maintained output
invariants, and the integer no-wrap guarantee for `u'`. -/
theorem cycleNovaNIFSVerifyCheckedCompact_fp_endToEnd_sound {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams (Fp p) (rate + 1)) (b : Fp p) (w cw : Nat) (mLimbs : Limbs k (Fp p))
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ p)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ p) (hFull : p ≤ 2 ^ fullBits)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {numPub : Nat} (inp : CycleNovaNIFSInput arity k (Lin (Fp p))) (c : Compiled (Fp p) H)
    (hcomp : (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := Fp p) (H := H) hr params b
      w cw mLimbs fullBits challBits hle inp).compile numPub = .ok c)
    {aux pub : Array (Fp p)} (haux : aux.size = c.shape.numAux) (hpub : pub.size = numPub)
    (hpre : (cycleNovaNIFSVerifyCheckedSpec (F := Fp p) (H := H) (arity := arity) hr
      (poseidonPerm params) b w mLimbs challBits).pre
      (evalShape (In := CycleNovaNIFSInput arity k) (Env.ofArrays pub aux) inp))
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    (cycleNovaNIFSVerifyCheckedSpec (F := Fp p) (H := H) (arity := arity) hr
      (poseidonPerm params) b w mLimbs challBits).post
      (evalShape (In := CycleNovaNIFSInput arity k) (Env.ofArrays pub aux) inp)
      (evalShape (In := CycleRelaxedR1CSInstance arity k) (Env.ofArrays pub aux)
        ((cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := Fp p) (H := H) hr params b
          w cw mLimbs fullBits challBits hle inp).output 0)) :=
  (cycleNovaNIFSVerifyCheckedCompact_verified (F := Fp p) (H := H) hr params b w cw mLimbs
    fullBits challBits hle hw1 hcw hmod hmBd hmPos hAddMod hFull hch hchm).compile_sound_isSat
    hcomp haux hpub hpre hsat

/-- End-to-end compiled **Completeness** of `cycleNovaNIFSVerifyCheckedCompact` on runtime `Fp p`:
for any input wires `inp` with no forward auxiliary references (`AllWires.all (Lin.auxBelow 0) inp`),
whenever the running and prover-supplied commitments are canonical on-curve points, `fresh.x[j] < m`
with `w`-bounded limbs, and `running.x[j] < m`, executable witness generation `c.witgen h pub`
satisfies the compiled R1CS (`c.isSat h pub = true`). -/
theorem cycleNovaNIFSVerifyCheckedCompact_fp_endToEnd_complete {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams (Fp p) (rate + 1)) (b : Fp p) (w cw : Nat) (mLimbs : Limbs k (Fp p))
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ p)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ p) (hFull : p ≤ 2 ^ fullBits)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {numPub : Nat} (inp : CycleNovaNIFSInput arity k (Lin (Fp p))) (c : Compiled (Fp p) H)
    (hcomp : (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := Fp p) (H := H) hr params b
      w cw mLimbs fullBits challBits hle inp).compile numPub = .ok c)
    (hinp : AllWires.all (Lin.auxBelow 0) inp)
    (h : H) (pub : Array (Fp p)) (hpub : pub.size = numPub)
    (hpre : (cycleNovaNIFSVerifyCheckedSpec (F := Fp p) (H := H) (arity := arity) hr
      (poseidonPerm params) b w mLimbs challBits).pre
      (evalShape (In := CycleNovaNIFSInput arity k) (Env.ofArrays pub #[]) inp))
    (hadv : (cycleNovaNIFSVerifyCheckedSpec (F := Fp p) (H := H) (arity := arity) hr
      (poseidonPerm params) b w mLimbs challBits).advice h
      (evalShape (In := CycleNovaNIFSInput arity k) (Env.ofArrays pub #[]) inp)) :
    c.isSat h pub = true := by
  have heq := evalShape_cycleNovaNIFSInput_eq_of_auxBelow_zero pub (c.witgen h pub) #[] hinp
  exact (cycleNovaNIFSVerifyCheckedCompact_verified (F := Fp p) (H := H) hr params b w cw mLimbs
    fullBits challBits hle hw1 hcw hmod hmBd hmPos hAddMod hFull hch hchm).compile_complete_isSat
    hcomp hinp hpub (heq ▸ hpre) (heq ▸ hadv)

end EndToEndFp

end Lurk
