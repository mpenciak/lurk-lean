module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Gadgets.Curve

/-!
# Witness causality and `Verified` bundles for curve gadgets (`Lurk/Gadgets/Curve.lean`)

Proves `GadgetCausal` and `Verified` / `AssertSpec.Verified` for:
`assertOnCurve`, `selectPoint` / `selectPointIn`, `pointDoubleWith`, `pointDoubleGadget`,
`pointAddWith`, `pointAddGadget`, `scalarMulBitsWith`, and `scalarMulBitsGadget`.
-/

@[expose] public section

namespace Lurk

/-! ## Causality (`GadgetCausal`) -/

section Causality

variable {F H : Type} [PrimeField F]

omit [PrimeField F] in
theorem curvePoint_auxBelow_mono {m₁ m₂ : Nat} {p : CurvePoint (Lin F)}
    (hp : AllWires.all (Lin.auxBelow m₁) p) (hle : m₁ ≤ m₂) :
    AllWires.all (Lin.auxBelow m₂) p := by
  simp only [allWires_curvePoint] at hp ⊢
  exact ⟨hp.1.mono hle, hp.2.1.mono hle, hp.2.2.mono hle⟩

theorem assertOnCurve_causal (b : F) :
    GadgetCausal (F := F) (H := H) (In := CurvePoint) (Out := UnitShape)
      (assertOnCurve b) := by
  intro n p hp
  simp only [assertOnCurve, allWires_curvePoint, allWires_const, opsCausal_scope,
    output_scope, size_scope] at hp ⊢
  refine ⟨?_, trivial⟩
  refine (causal_seq (Q := fun _ _ => True)
    (assertBool_causal (F := F) (H := H) "isInf is boolean" n p.isInf hp.2.2).1
    fun m1 hm1 => ?_).1
  refine causal_bind_lin (Q := fun _ _ => True)
    (square_causal (F := F) (H := H) m1 p.x (hp.1.mono hm1)) fun m2 x2 hm12 hx2 => ?_
  have hm02 : n ≤ m2 := Nat.le_trans hm1 hm12
  refine causal_bind_lin (Q := fun _ _ => True)
    (mul_causal (F := F) (H := H) m2 (x2, p.x) ⟨hx2, hp.1.mono hm02⟩) fun m3 _ hm23 _ => ?_
  have hm03 : n ≤ m3 := Nat.le_trans hm02 hm23
  refine causal_bind_lin (Q := fun _ _ => True)
    (square_causal (F := F) (H := H) m3 p.y (hp.2.1.mono hm03)) fun m4 _ _ _ => ?_
  simp

theorem selectPointIn_causal :
    GadgetCausal (F := F) (H := H)
      (In := Both Single (Both CurvePoint CurvePoint)) (Out := CurvePoint)
      selectPointIn := by
  intro n inp hinp
  simp only [selectPointIn, selectPoint, allWires_both, allWires_single, allWires_curvePoint,
    opsCausal_scope, output_scope, size_scope] at hinp ⊢
  obtain ⟨hcond, ⟨hx1, hy1, hinf1⟩, ⟨hx2, hy2, hinf2⟩⟩ := hinp
  let Qout : Nat → CurvePoint (Lin F) → Prop :=
    fun m p => AllWires.all (Lin.auxBelow m) p
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) n (inp.1, inp.2.1.x, inp.2.2.x) ⟨hcond, hx1, hx2⟩)
    fun m1 x hm01 hx => ?_
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m1 (inp.1, inp.2.1.y, inp.2.2.y)
      ⟨hcond.mono hm01, hy1.mono hm01, hy2.mono hm01⟩)
    fun m2 y hm12 hy => ?_
  have hm02 : n ≤ m2 := Nat.le_trans hm01 hm12
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m2 (inp.1, inp.2.1.isInf, inp.2.2.isInf)
      ⟨hcond.mono hm02, hinf1.mono hm02, hinf2.mono hm02⟩)
    fun m3 isInf hm23 hisInf => ?_
  simp only [Circuit.ops_pure, opsCausal_nil, Circuit.output_pure, Circuit.size_pure,
    Nat.add_zero, true_and, Qout, allWires_curvePoint]
  exact ⟨(hx.mono hm12).mono hm23, hy.mono hm23, hisInf⟩

theorem selectPoint_causal :
    GadgetCausal (F := F) (H := H)
      (In := Both Single (Both CurvePoint CurvePoint)) (Out := CurvePoint)
      (fun inp => selectPoint inp.1 inp.2.1 inp.2.2) :=
  selectPointIn_causal

theorem pointDoubleWith_causal {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : GadgetCausal (In := Single) (Out := Single) isZero') :
    GadgetCausal (In := CurvePoint) (Out := CurvePoint) (pointDoubleWith isZero') := by
  intro n p hp
  simp only [pointDoubleWith, allWires_curvePoint, opsCausal_scope, output_scope,
    size_scope] at hp ⊢
  obtain ⟨hpx, hpy, hpinf⟩ := hp
  let Qout : Nat → CurvePoint (Lin F) → Prop :=
    fun m out => AllWires.all (Lin.auxBelow m) out
  refine causal_bind_lin (Q := Qout)
    (hz n (p.y + p.y) ⟨hpy, hpy⟩) fun m1 twoYZero hm01 htwoY => ?_
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m1 (p.isInf, 1, twoYZero)
      ⟨hpinf.mono hm01, trivial, htwoY⟩) fun m2 outInf hm12 houtInf => ?_
  have hm02 : n ≤ m2 := Nat.le_trans hm01 hm12
  refine causal_bind_lin (Q := Qout)
    (square_causal (F := F) (H := H) m2 p.x (hpx.mono hm02)) fun m3 xSq hm23 hxSq => ?_
  have hm03 : n ≤ m3 := Nat.le_trans hm02 hm23
  have hm13 : m1 ≤ m3 := Nat.le_trans hm12 hm23
  let num : Lin F := .scale ((3 : Nat) : F) xSq
  let den : Lin F := p.y + p.y + twoYZero
  have hnum : num.auxBelow m3 := hxSq
  have hden : den.auxBelow m3 := ⟨⟨hpy.mono hm03, hpy.mono hm03⟩, htwoY.mono hm13⟩
  have hlamAlloc : OpsCausal m3 ((alloc (H := H) fun _ env =>
      num.eval env * (den.eval env)⁻¹).ops m3) ∧
      ((alloc (H := H) fun _ env => num.eval env * (den.eval env)⁻¹).output m3).auxBelow
        (m3 + (alloc (H := H) fun _ env => num.eval env * (den.eval env)⁻¹).size m3) := by
    refine ⟨?_, by simp⟩
    simp only [opsCausal_alloc_circuit]
    exact GenCausal.of_lin₂_map (fun _ a b => a * b⁻¹) hnum hden
  refine causal_bind_lin (Q := Qout) hlamAlloc fun m4 lam hm34 hlam => ?_
  refine causal_seq (Q := Qout) (by simp) fun m5 hm45 => ?_
  have hm05 : n ≤ m5 := Nat.le_trans hm03 (Nat.le_trans hm34 hm45)
  have hm25 : m2 ≤ m5 := Nat.le_trans hm23 (Nat.le_trans hm34 hm45)
  refine causal_bind_lin (Q := Qout)
    (square_causal (F := F) (H := H) m5 lam (hlam.mono hm45)) fun m6 lamSq hm56 hlamSq => ?_
  have hm06 : n ≤ m6 := Nat.le_trans hm05 hm56
  have hm26 : m2 ≤ m6 := Nat.le_trans hm25 hm56
  have hm46 : m4 ≤ m6 := Nat.le_trans hm45 hm56
  let x3 : Lin F := lamSq - p.x - p.x
  have hx3 : x3.auxBelow m6 := ⟨⟨hlamSq, hpx.mono hm06⟩, hpx.mono hm06⟩
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m6 (lam, p.x - x3)
      ⟨hlam.mono hm46, ⟨hpx.mono hm06, hx3⟩⟩) fun m7 lamDx hm67 hlamDx => ?_
  have hm07 : n ≤ m7 := Nat.le_trans hm06 hm67
  have hm27 : m2 ≤ m7 := Nat.le_trans hm26 hm67
  let y3 : Lin F := lamDx - p.y
  have hy3 : y3.auxBelow m7 := ⟨hlamDx, hpy.mono hm07⟩
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m7 (1 - outInf, x3)
      ⟨⟨trivial, houtInf.mono hm27⟩, hx3.mono hm67⟩) fun m8 rx hm78 hrx => ?_
  have hm28 : m2 ≤ m8 := Nat.le_trans hm27 hm78
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m8 (1 - outInf, y3)
      ⟨⟨trivial, houtInf.mono hm28⟩, hy3.mono hm78⟩) fun m9 ry hm89 hry => ?_
  simp only [Circuit.ops_pure, opsCausal_nil, Circuit.output_pure, Circuit.size_pure,
    Nat.add_zero, true_and, Qout, allWires_curvePoint]
  exact ⟨hrx.mono hm89, hry, (houtInf.mono hm28).mono hm89⟩

theorem pointDoubleGadget_causal :
    GadgetCausal (F := F) (H := H) (In := CurvePoint) (Out := CurvePoint)
      pointDoubleGadget :=
  pointDoubleWith_causal isZero_causal

theorem pointAddWith_causal {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : GadgetCausal (In := Single) (Out := Single) isZero') :
    GadgetCausal (In := Both CurvePoint CurvePoint) (Out := CurvePoint)
      (pointAddWith isZero') := by
  intro n pq hpq
  simp only [pointAddWith, allWires_both, allWires_curvePoint, opsCausal_scope,
    output_scope, size_scope] at hpq ⊢
  obtain ⟨⟨hp1x, hp1y, hp1inf⟩, ⟨hp2x, hp2y, hp2inf⟩⟩ := hpq
  let Qout : Nat → CurvePoint (Lin F) → Prop :=
    fun m out => AllWires.all (Lin.auxBelow m) out
  refine causal_bind_lin (Q := Qout)
    (isEqualWith_causal hz n (pq.1.x, pq.2.x) ⟨hp1x, hp2x⟩) fun m1 xEq hm01 hxEq => ?_
  refine causal_bind_lin (Q := Qout)
    (hz m1 (pq.1.y + pq.2.y) ⟨hp1y.mono hm01, hp2y.mono hm01⟩)
    fun m2 ySumZero hm12 hySumZero => ?_
  have hm02 : n ≤ m2 := Nat.le_trans hm01 hm12
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m2 (xEq, ySumZero) ⟨hxEq.mono hm12, hySumZero⟩)
    fun m3 addIsInf hm23 haddIsInf => ?_
  have hm03 : n ≤ m3 := Nat.le_trans hm02 hm23
  have hm13 : m1 ≤ m3 := Nat.le_trans hm12 hm23
  refine causal_bind_lin (Q := Qout)
    (square_causal (F := F) (H := H) m3 pq.1.x (hp1x.mono hm03)) fun m4 x1Sq hm34 hx1Sq => ?_
  have hm04 : n ≤ m4 := Nat.le_trans hm03 hm34
  have hm14 : m1 ≤ m4 := Nat.le_trans hm13 hm34
  have hm34' : m3 ≤ m4 := hm34
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m4
      (xEq, .scale ((3 : Nat) : F) x1Sq, pq.2.y - pq.1.y)
      ⟨hxEq.mono hm14, hx1Sq, ⟨hp2y.mono hm04, hp1y.mono hm04⟩⟩)
    fun m5 num hm45 hnum => ?_
  have hm05 : n ≤ m5 := Nat.le_trans hm04 hm45
  have hm15 : m1 ≤ m5 := Nat.le_trans hm14 hm45
  have hm35 : m3 ≤ m5 := Nat.le_trans hm34' hm45
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m5
      (xEq, pq.1.y + pq.2.y, pq.2.x - pq.1.x)
      ⟨hxEq.mono hm15, ⟨hp1y.mono hm05, hp2y.mono hm05⟩, ⟨hp2x.mono hm05, hp1x.mono hm05⟩⟩)
    fun m6 denRaw hm56 hdenRaw => ?_
  have hm06 : n ≤ m6 := Nat.le_trans hm05 hm56
  have hm36 : m3 ≤ m6 := Nat.le_trans hm35 hm56
  have hm46 : m4 ≤ m6 := Nat.le_trans hm45 hm56
  have hm56' : m5 ≤ m6 := hm56
  let den : Lin F := denRaw + addIsInf
  have hden : den.auxBelow m6 := ⟨hdenRaw, haddIsInf.mono hm36⟩
  have hlamAlloc : OpsCausal m6 ((alloc (H := H) fun _ env =>
      num.eval env * (den.eval env)⁻¹).ops m6) ∧
      ((alloc (H := H) fun _ env => num.eval env * (den.eval env)⁻¹).output m6).auxBelow
        (m6 + (alloc (H := H) fun _ env => num.eval env * (den.eval env)⁻¹).size m6) := by
    refine ⟨?_, by simp⟩
    simp only [opsCausal_alloc_circuit]
    exact GenCausal.of_lin₂_map (fun _ a b => a * b⁻¹) (hnum.mono hm56') hden
  refine causal_bind_lin (Q := Qout) hlamAlloc fun m7 lam hm67 hlam => ?_
  refine causal_seq (Q := Qout) (by simp) fun m8 hm78 => ?_
  have hm68 : m6 ≤ m8 := Nat.le_trans hm67 hm78
  have hm08 : n ≤ m8 := Nat.le_trans hm06 hm68
  have hm38 : m3 ≤ m8 := Nat.le_trans hm36 hm68
  refine causal_bind_lin (Q := Qout)
    (square_causal (F := F) (H := H) m8 lam (hlam.mono hm78)) fun m9 lamSq hm89 hlamSq => ?_
  have hm09 : n ≤ m9 := Nat.le_trans hm08 hm89
  have hm39 : m3 ≤ m9 := Nat.le_trans hm38 hm89
  have hm79 : m7 ≤ m9 := Nat.le_trans hm78 hm89
  let x3 : Lin F := lamSq - pq.1.x - pq.2.x
  have hx3 : x3.auxBelow m9 := ⟨⟨hlamSq, hp1x.mono hm09⟩, hp2x.mono hm09⟩
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m9 (lam, pq.1.x - x3)
      ⟨hlam.mono hm79, ⟨hp1x.mono hm09, hx3⟩⟩) fun m10 lamDx hm910 hlamDx => ?_
  have hm010 : n ≤ m10 := Nat.le_trans hm09 hm910
  have hm310 : m3 ≤ m10 := Nat.le_trans hm39 hm910
  let y3 : Lin F := lamDx - pq.1.y
  have hy3 : y3.auxBelow m10 := ⟨hlamDx, hp1y.mono hm010⟩
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m10 (1 - addIsInf, x3)
      ⟨⟨trivial, haddIsInf.mono hm310⟩, hx3.mono hm910⟩) fun m11 ax hm1011 hax => ?_
  have hm011 : n ≤ m11 := Nat.le_trans hm010 hm1011
  have hm311 : m3 ≤ m11 := Nat.le_trans hm310 hm1011
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m11 (1 - addIsInf, y3)
      ⟨⟨trivial, haddIsInf.mono hm311⟩, hy3.mono hm1011⟩) fun m12 ay hm1112 hay => ?_
  have hm012 : n ≤ m12 := Nat.le_trans hm011 hm1112
  have hm312 : m3 ≤ m12 := Nat.le_trans hm311 hm1112
  have haff : AllWires.all (Lin.auxBelow m12) (⟨ax, ay, addIsInf⟩ : CurvePoint (Lin F)) := by
    simp only [allWires_curvePoint]
    exact ⟨hax.mono hm1112, hay, haddIsInf.mono hm312⟩
  have hp1_12 : AllWires.all (Lin.auxBelow m12) pq.1 := by
    simp only [allWires_curvePoint]
    exact ⟨hp1x.mono hm012, hp1y.mono hm012, hp1inf.mono hm012⟩
  refine causal_bind (P := Qout) (Q := Qout)
    (selectPointIn_causal (F := F) (H := H) m12 (pq.2.isInf, (pq.1, ⟨ax, ay, addIsInf⟩))
      ⟨hp2inf.mono hm012, hp1_12, haff⟩)
    fun m13 t hm1213 ht => ?_
  have hm013 : n ≤ m13 := Nat.le_trans hm012 hm1213
  have hp2_13 : AllWires.all (Lin.auxBelow m13) pq.2 := by
    simp only [allWires_curvePoint]
    exact ⟨hp2x.mono hm013, hp2y.mono hm013, hp2inf.mono hm013⟩
  exact selectPointIn_causal (F := F) (H := H) m13 (pq.1.isInf, (pq.2, t))
    ⟨hp1inf.mono hm013, hp2_13, ht⟩

theorem pointAddGadget_causal :
    GadgetCausal (F := F) (H := H) (In := Both CurvePoint CurvePoint) (Out := CurvePoint)
      pointAddGadget :=
  pointAddWith_causal isZero_causal

omit [PrimeField F] in
private theorem scalarMulBitsAuxWith_causal {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : GadgetCausal (In := CurvePoint) (Out := CurvePoint) double')
    (ha : GadgetCausal (In := Both CurvePoint CurvePoint) (Out := CurvePoint) add')
    (hs : GadgetCausal (In := Both Single (Both CurvePoint CurvePoint)) (Out := CurvePoint) selectPt')
    (p : CurvePoint (Lin F)) (bits : Vector (Lin F) k) :
    ∀ (m : Nat) (hm : m ≤ k) (n : Nat) (acc : CurvePoint (Lin F)),
      AllWires.all (Lin.auxBelow n) p →
      (∀ (i : Nat) (hi : i < k), bits[i].auxBelow n) →
      AllWires.all (Lin.auxBelow n) acc →
      OpsCausal n ((scalarMulBitsAuxWith double' add' selectPt' p bits m hm acc).ops n) ∧
        AllWires.all
          (Lin.auxBelow
            (n + (scalarMulBitsAuxWith double' add' selectPt' p bits m hm acc).size n))
          ((scalarMulBitsAuxWith double' add' selectPt' p bits m hm acc).output n)
  | 0, _, n, acc, _, _, hacc => by
      simpa [scalarMulBitsAuxWith] using hacc
  | m + 1, hm, n, acc, hp, hbits, hacc => by
      simp only [scalarMulBitsAuxWith]
      let Qpt : Nat → CurvePoint (Lin F) → Prop :=
        fun s pt => AllWires.all (Lin.auxBelow s) pt
      refine causal_bind (P := Qpt) (Q := Qpt) (hd n acc hacc) fun m1 dbl hm01 hdbl => ?_
      have hp1 : AllWires.all (Lin.auxBelow m1) p := curvePoint_auxBelow_mono hp hm01
      refine causal_bind (P := Qpt) (Q := Qpt)
        (ha m1 (dbl, p) ⟨hdbl, hp1⟩) fun m2 added hm12 hadded => ?_
      have hm02 : n ≤ m2 := Nat.le_trans hm01 hm12
      refine causal_bind (P := Qpt) (Q := Qpt)
        (hs m2 (bits[m], (added, dbl))
          ⟨(hbits m hm).mono hm02, hadded, curvePoint_auxBelow_mono hdbl hm12⟩)
        fun m3 next hm23 hnext => ?_
      have hm03 : n ≤ m3 := Nat.le_trans hm02 hm23
      exact scalarMulBitsAuxWith_causal hd ha hs p bits m (Nat.le_of_succ_le hm) m3 next
        (curvePoint_auxBelow_mono hp hm03)
        (fun i hi => (hbits i hi).mono hm03)
        hnext

theorem scalarMulBitsWith_causal {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : GadgetCausal (In := CurvePoint) (Out := CurvePoint) double')
    (ha : GadgetCausal (In := Both CurvePoint CurvePoint) (Out := CurvePoint) add')
    (hs : GadgetCausal (In := Both Single (Both CurvePoint CurvePoint)) (Out := CurvePoint) selectPt') :
    GadgetCausal (In := ScalarMulInput k) (Out := CurvePoint)
      (scalarMulBitsWith double' add' selectPt') := by
  intro n inp hinp
  simp only [scalarMulBitsWith, allWires_scalarMulInput, opsCausal_scope,
    output_scope, size_scope] at hinp ⊢
  have hinf : AllWires.all (Lin.auxBelow n) (CurvePoint.infLin (F := F)) := by
    simp [CurvePoint.infLin, allWires_curvePoint]
  exact scalarMulBitsAuxWith_causal hd ha hs inp.point inp.bits k (Nat.le_refl k) n
    CurvePoint.infLin hinp.1 hinp.2 hinf

theorem scalarMulBitsGadget_causal {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := ScalarMulInput k) (Out := CurvePoint)
      (scalarMulBitsGadget (k := k)) :=
  scalarMulBitsWith_causal pointDoubleGadget_causal pointAddGadget_causal selectPointIn_causal

theorem pointDoubleCanonWith_causal {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : GadgetCausal (In := Single) (Out := Single) isZero') :
    GadgetCausal (In := CurvePoint) (Out := CurvePoint) (pointDoubleCanonWith isZero') := by
  intro n p hp
  simp only [pointDoubleCanonWith, allWires_curvePoint, opsCausal_scope, output_scope,
    size_scope] at hp ⊢
  obtain ⟨hpx, hpy, _⟩ := hp
  let Qout : Nat → CurvePoint (Lin F) → Prop :=
    fun m out => AllWires.all (Lin.auxBelow m) out
  refine causal_bind_lin (Q := Qout)
    (hz n (p.y + p.y) ⟨hpy, hpy⟩) fun m1 twoYZero hm01 htwoY => ?_
  refine causal_bind_lin (Q := Qout)
    (square_causal (F := F) (H := H) m1 p.x (hpx.mono hm01)) fun m2 xSq hm12 hxSq => ?_
  have hm02 : n ≤ m2 := Nat.le_trans hm01 hm12
  let num : Lin F := .scale ((3 : Nat) : F) xSq
  let den : Lin F := p.y + p.y + twoYZero
  have hnum : num.auxBelow m2 := hxSq
  have hden : den.auxBelow m2 := ⟨⟨hpy.mono hm02, hpy.mono hm02⟩, htwoY.mono hm12⟩
  have hlamAlloc : OpsCausal m2 ((alloc (H := H) fun _ env =>
      num.eval env * (den.eval env)⁻¹).ops m2) ∧
      ((alloc (H := H) fun _ env => num.eval env * (den.eval env)⁻¹).output m2).auxBelow
        (m2 + (alloc (H := H) fun _ env => num.eval env * (den.eval env)⁻¹).size m2) := by
    refine ⟨?_, by simp⟩
    simp only [opsCausal_alloc_circuit]
    exact GenCausal.of_lin₂_map (fun _ a b => a * b⁻¹) hnum hden
  refine causal_bind_lin (Q := Qout) hlamAlloc fun m3 lam hm23 hlam => ?_
  refine causal_seq (Q := Qout) (by simp) fun m4 hm34 => ?_
  have hm04 : n ≤ m4 := Nat.le_trans hm02 (Nat.le_trans hm23 hm34)
  have hm14 : m1 ≤ m4 := Nat.le_trans hm12 (Nat.le_trans hm23 hm34)
  refine causal_bind_lin (Q := Qout)
    (square_causal (F := F) (H := H) m4 lam (hlam.mono hm34)) fun m5 lamSq hm45 hlamSq => ?_
  have hm05 : n ≤ m5 := Nat.le_trans hm04 hm45
  have hm15 : m1 ≤ m5 := Nat.le_trans hm14 hm45
  have hm35 : m3 ≤ m5 := Nat.le_trans hm34 hm45
  let x3 : Lin F := lamSq - p.x - p.x
  have hx3 : x3.auxBelow m5 := ⟨⟨hlamSq, hpx.mono hm05⟩, hpx.mono hm05⟩
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m5 (lam, p.x - x3)
      ⟨hlam.mono hm35, ⟨hpx.mono hm05, hx3⟩⟩) fun m6 lamDx hm56 hlamDx => ?_
  have hm06 : n ≤ m6 := Nat.le_trans hm05 hm56
  have hm16 : m1 ≤ m6 := Nat.le_trans hm15 hm56
  let y3 : Lin F := lamDx - p.y
  have hy3 : y3.auxBelow m6 := ⟨hlamDx, hpy.mono hm06⟩
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m6 (1 - twoYZero, x3)
      ⟨⟨trivial, htwoY.mono hm16⟩, hx3.mono hm56⟩) fun m7 rx hm67 hrx => ?_
  have hm17 : m1 ≤ m7 := Nat.le_trans hm16 hm67
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m7 (1 - twoYZero, y3)
      ⟨⟨trivial, htwoY.mono hm17⟩, hy3.mono hm67⟩) fun m8 ry hm78 hry => ?_
  simp only [Circuit.ops_pure, opsCausal_nil, Circuit.output_pure, Circuit.size_pure,
    Nat.add_zero, true_and, Qout, allWires_curvePoint]
  exact ⟨hrx.mono hm78, hry, htwoY.mono (Nat.le_trans hm17 hm78)⟩

theorem pointDoubleCanonGadget_causal :
    GadgetCausal (F := F) (H := H) (In := CurvePoint) (Out := CurvePoint)
      pointDoubleCanonGadget :=
  pointDoubleCanonWith_causal isZero_causal

omit [PrimeField F] in
private theorem selectPoint4_causal
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hs : GadgetCausal (In := Both Single (Both CurvePoint CurvePoint)) (Out := CurvePoint) selectPt')
    (n : Nat) (b0 b1 : Lin F)
    (tbl : CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F))
    (hb0 : b0.auxBelow n) (hb1 : b1.auxBelow n)
    (h1 : AllWires.all (Lin.auxBelow n) tbl.1)
    (h3 : AllWires.all (Lin.auxBelow n) tbl.2.1)
    (h5 : AllWires.all (Lin.auxBelow n) tbl.2.2.1)
    (h7 : AllWires.all (Lin.auxBelow n) tbl.2.2.2) :
    OpsCausal n ((selectPoint4 selectPt' b0 b1 tbl).ops n) ∧
      AllWires.all (Lin.auxBelow (n + (selectPoint4 selectPt' b0 b1 tbl).size n))
        ((selectPoint4 selectPt' b0 b1 tbl).output n) := by
  simp only [selectPoint4]
  let Qpt : Nat → CurvePoint (Lin F) → Prop := fun s pt => AllWires.all (Lin.auxBelow s) pt
  refine causal_bind (P := Qpt) (Q := Qpt) (hs n (b0, (tbl.2.1, tbl.1)) ⟨hb0, h3, h1⟩)
    fun m1 lo hm01 hlo => ?_
  refine causal_bind (P := Qpt) (Q := Qpt)
    (hs m1 (b0, (tbl.2.2.2, tbl.2.2.1))
      ⟨hb0.mono hm01, curvePoint_auxBelow_mono h7 hm01, curvePoint_auxBelow_mono h5 hm01⟩)
    fun m2 hi hm12 hhi => ?_
  exact hs m2 (b1, (hi, lo))
    ⟨hb1.mono (Nat.le_trans hm01 hm12), hhi, curvePoint_auxBelow_mono hlo hm12⟩

private theorem selectSignedOdd3_causal
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hs : GadgetCausal (In := Both Single (Both CurvePoint CurvePoint)) (Out := CurvePoint) selectPt')
    (n : Nat) (b0 b1 b2 : Lin F)
    (tbl : CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F))
    (hb0 : b0.auxBelow n) (hb1 : b1.auxBelow n) (hb2 : b2.auxBelow n)
    (h1 : AllWires.all (Lin.auxBelow n) tbl.1)
    (h3 : AllWires.all (Lin.auxBelow n) tbl.2.1)
    (h5 : AllWires.all (Lin.auxBelow n) tbl.2.2.1)
    (h7 : AllWires.all (Lin.auxBelow n) tbl.2.2.2) :
    OpsCausal n ((selectSignedOdd3 selectPt' b0 b1 b2 tbl).ops n) ∧
      AllWires.all (Lin.auxBelow (n + (selectSignedOdd3 selectPt' b0 b1 b2 tbl).size n))
        ((selectSignedOdd3 selectPt' b0 b1 b2 tbl).output n) := by
  simp only [selectSignedOdd3]
  let Qpt : Nat → CurvePoint (Lin F) → Prop := fun s pt => AllWires.all (Lin.auxBelow s) pt
  refine causal_bind_lin (Q := Qpt)
    (select_causal (F := F) (H := H) n (b2, b0, 1 - b0) ⟨hb2, hb0, ⟨trivial, hb0⟩⟩)
    fun m1 s0 hm01 hs0 => ?_
  refine causal_bind_lin (Q := Qpt)
    (select_causal (F := F) (H := H) m1 (b2, b1, 1 - b1)
      ⟨hb2.mono hm01, hb1.mono hm01, ⟨trivial, hb1.mono hm01⟩⟩)
    fun m2 s1 hm12 hs1 => ?_
  have hm02 : n ≤ m2 := Nat.le_trans hm01 hm12
  refine causal_bind (P := Qpt) (Q := Qpt)
    (selectPoint4_causal hs m2 s0 s1 tbl (hs0.mono hm12) hs1
      (curvePoint_auxBelow_mono h1 hm02) (curvePoint_auxBelow_mono h3 hm02)
      (curvePoint_auxBelow_mono h5 hm02) (curvePoint_auxBelow_mono h7 hm02))
    fun m3 q hm23 hq => ?_
  have hm03 : n ≤ m3 := Nat.le_trans hm02 hm23
  simp only [Qpt, allWires_curvePoint] at hq
  refine causal_bind_lin (Q := Qpt)
    (select_causal (F := F) (H := H) m3 (b2, q.y, -q.y) ⟨hb2.mono hm03, hq.2.1, hq.2.1⟩)
    fun m4 y hm34 hy => ?_
  simp only [Circuit.ops_pure, opsCausal_nil, Circuit.output_pure, Circuit.size_pure,
    Nat.add_zero, true_and, Qpt, allWires_curvePoint]
  exact ⟨hq.1.mono hm34, hy, hq.2.2.mono hm34⟩

private theorem scalarMulBitsOddWindowAux_causal {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : GadgetCausal (In := CurvePoint) (Out := CurvePoint) double')
    (ha : GadgetCausal (In := Both CurvePoint CurvePoint) (Out := CurvePoint) add')
    (hs : GadgetCausal (In := Both Single (Both CurvePoint CurvePoint)) (Out := CurvePoint) selectPt')
    (bits : Vector (Lin F) k)
    (tbl : CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F)) :
    ∀ (nw : Nat) (hw : 3 * nw + 1 ≤ k) (n : Nat) (acc : CurvePoint (Lin F)),
      (∀ (i : Nat) (hi : i < k), bits[i].auxBelow n) →
      AllWires.all (Lin.auxBelow n) tbl.1 →
      AllWires.all (Lin.auxBelow n) tbl.2.1 →
      AllWires.all (Lin.auxBelow n) tbl.2.2.1 →
      AllWires.all (Lin.auxBelow n) tbl.2.2.2 →
      AllWires.all (Lin.auxBelow n) acc →
      OpsCausal n ((scalarMulBitsOddWindowAux double' add' selectPt' bits tbl nw hw acc).ops n) ∧
        AllWires.all
          (Lin.auxBelow (n + (scalarMulBitsOddWindowAux double' add' selectPt' bits tbl nw hw acc).size n))
          ((scalarMulBitsOddWindowAux double' add' selectPt' bits tbl nw hw acc).output n)
  | 0, _, n, acc, _, _, _, _, _, hacc => by
      simpa [scalarMulBitsOddWindowAux] using hacc
  | w + 1, hw, n, acc, hbits, h1, h3, h5, h7, hacc => by
      simp only [scalarMulBitsOddWindowAux]
      let Qpt : Nat → CurvePoint (Lin F) → Prop := fun s pt => AllWires.all (Lin.auxBelow s) pt
      refine causal_bind (P := Qpt) (Q := Qpt) (hd n acc hacc) fun m1 d1 hm01 hd1 => ?_
      refine causal_bind (P := Qpt) (Q := Qpt) (hd m1 d1 hd1) fun m2 d2 hm12 hd2 => ?_
      refine causal_bind (P := Qpt) (Q := Qpt) (hd m2 d2 hd2) fun m3 d3 hm23 hd3 => ?_
      have hm03 : n ≤ m3 := Nat.le_trans hm01 (Nat.le_trans hm12 hm23)
      refine causal_bind (P := Qpt) (Q := Qpt)
        (selectSignedOdd3_causal hs m3
          (bits[3 * w + 1]'(by omega)) (bits[3 * w + 2]'(by omega)) (bits[3 * w + 3]'(by omega))
          tbl ((hbits _ _).mono hm03) ((hbits _ _).mono hm03) ((hbits _ _).mono hm03)
          (curvePoint_auxBelow_mono h1 hm03) (curvePoint_auxBelow_mono h3 hm03)
          (curvePoint_auxBelow_mono h5 hm03) (curvePoint_auxBelow_mono h7 hm03))
        fun m4 term hm34 hterm => ?_
      refine causal_bind (P := Qpt) (Q := Qpt)
        (ha m4 (d3, term) ⟨curvePoint_auxBelow_mono hd3 hm34, hterm⟩)
        fun m5 next hm45 hnext => ?_
      have hm05 : n ≤ m5 := Nat.le_trans hm03 (Nat.le_trans hm34 hm45)
      exact scalarMulBitsOddWindowAux_causal hd ha hs bits tbl w (by omega) m5 next
        (fun i hi => (hbits i hi).mono hm05)
        (curvePoint_auxBelow_mono h1 hm05) (curvePoint_auxBelow_mono h3 hm05)
        (curvePoint_auxBelow_mono h5 hm05) (curvePoint_auxBelow_mono h7 hm05)
        hnext

theorem scalarMulBitsFastWith_causal {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : GadgetCausal (In := CurvePoint) (Out := CurvePoint) double')
    (ha : GadgetCausal (In := Both CurvePoint CurvePoint) (Out := CurvePoint) add')
    (hs : GadgetCausal (In := Both Single (Both CurvePoint CurvePoint)) (Out := CurvePoint) selectPt') :
    GadgetCausal (In := ScalarMulInput k) (Out := CurvePoint)
      (scalarMulBitsFastWith double' add' selectPt') := by
  intro n inp hinp
  simp only [scalarMulBitsFastWith, allWires_scalarMulInput, opsCausal_scope,
    output_scope, size_scope] at hinp ⊢
  by_cases hk : 4 ≤ k
  · simp only [dite_eq_left hk]
    let Qpt : Nat → CurvePoint (Lin F) → Prop := fun s pt => AllWires.all (Lin.auxBelow s) pt
    refine causal_bind (P := Qpt) (Q := Qpt) (hd n inp.point hinp.1) fun m1 p2 hm01 hp2 => ?_
    refine causal_bind (P := Qpt) (Q := Qpt)
      (ha m1 (p2, inp.point) ⟨hp2, curvePoint_auxBelow_mono hinp.1 hm01⟩)
      fun m2 p3 hm12 hp3 => ?_
    refine causal_bind (P := Qpt) (Q := Qpt)
      (ha m2 (p3, p2) ⟨hp3, curvePoint_auxBelow_mono hp2 hm12⟩)
      fun m3 p5 hm23 hp5 => ?_
    have hm13 : m1 ≤ m3 := Nat.le_trans hm12 hm23
    refine causal_bind (P := Qpt) (Q := Qpt)
      (ha m3 (p5, p2) ⟨hp5, curvePoint_auxBelow_mono hp2 hm13⟩)
      fun m4 p7 hm34 hp7 => ?_
    have hm04 : n ≤ m4 := Nat.le_trans hm01 (Nat.le_trans hm13 hm34)
    have hp1_4 : AllWires.all (Lin.auxBelow m4) inp.point := curvePoint_auxBelow_mono hinp.1 hm04
    have hp3_4 : AllWires.all (Lin.auxBelow m4) p3 := curvePoint_auxBelow_mono hp3 (Nat.le_trans hm23 hm34)
    have hp5_4 : AllWires.all (Lin.auxBelow m4) p5 := curvePoint_auxBelow_mono hp5 hm34
    let tbl := (inp.point, p3, p5, p7)
    have hTail : ∀ (m5 : Nat) (acc0 : CurvePoint (Lin F)), m4 ≤ m5 → Qpt m5 acc0 →
        OpsCausal m5 ((do
          let accOdd ← scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl ((k - 1) / 3) (by omega) acc0
          let accSub ← add' (accOdd, pointNegGadget inp.point)
          selectPt' (inp.bits[0]'(by omega), (accOdd, accSub))).ops m5) ∧
        Qpt (m5 + (do
          let accOdd ← scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl ((k - 1) / 3) (by omega) acc0
          let accSub ← add' (accOdd, pointNegGadget inp.point)
          selectPt' (inp.bits[0]'(by omega), (accOdd, accSub))).size m5)
          ((do
            let accOdd ← scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl ((k - 1) / 3) (by omega) acc0
            let accSub ← add' (accOdd, pointNegGadget inp.point)
            selectPt' (inp.bits[0]'(by omega), (accOdd, accSub))).output m5) := by
      intro m5 acc0 hm45 hacc0
      have hm05 : n ≤ m5 := Nat.le_trans hm04 hm45
      refine causal_bind (P := Qpt) (Q := Qpt)
        (scalarMulBitsOddWindowAux_causal hd ha hs inp.bits tbl ((k - 1) / 3) (by omega) m5 acc0
          (fun i hi => (hinp.2 i hi).mono hm05)
          (curvePoint_auxBelow_mono hp1_4 hm45) (curvePoint_auxBelow_mono hp3_4 hm45)
          (curvePoint_auxBelow_mono hp5_4 hm45) (curvePoint_auxBelow_mono hp7 hm45) hacc0)
        fun m6 accOdd hm56 haccOdd => ?_
      have hm06 : n ≤ m6 := Nat.le_trans hm05 hm56
      have hneg6 : AllWires.all (Lin.auxBelow m6) (pointNegGadget inp.point) := by
        have hp6 := curvePoint_auxBelow_mono hinp.1 hm06
        simp only [pointNegGadget, allWires_curvePoint] at hp6 ⊢
        exact hp6
      refine causal_bind (P := Qpt) (Q := Qpt)
        (ha m6 (accOdd, pointNegGadget inp.point) ⟨haccOdd, hneg6⟩)
        fun m7 accSub hm67 haccSub => ?_
      exact hs m7 (inp.bits[0]'(by omega), (accOdd, accSub))
        ⟨(hinp.2 0 (by omega)).mono (Nat.le_trans hm06 hm67),
         curvePoint_auxBelow_mono haccOdd hm67, haccSub⟩
    by_cases hr0 : (k - 1) % 3 = 0
    · simp only [hr0, ↓reduceIte]
      refine causal_bind (P := Qpt) (Q := Qpt)
        ⟨by simp, by simpa only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero] using hp1_4⟩
        fun m5 acc0 hm45 hacc0 => hTail m5 acc0 hm45 hacc0
    · by_cases hr1 : (k - 1) % 3 = 1
      · simp only [hr1, Nat.one_ne_zero, ↓reduceIte]
        refine causal_bind (P := Qpt) (Q := Qpt)
          (hs m4 (inp.bits[k - 1]'(by omega), (p3, inp.point))
            ⟨(hinp.2 (k - 1) (by omega)).mono hm04, hp3_4, hp1_4⟩)
          fun m5 acc0 hm45 hacc0 => hTail m5 acc0 hm45 hacc0
      · simp only [hr0, hr1, ↓reduceIte]
        refine causal_bind (P := Qpt) (Q := Qpt)
          (selectPoint4_causal hs m4 (inp.bits[k - 2]'(by omega)) (inp.bits[k - 1]'(by omega))
            tbl ((hinp.2 (k - 2) (by omega)).mono hm04) ((hinp.2 (k - 1) (by omega)).mono hm04)
            hp1_4 hp3_4 hp5_4 hp7)
          fun m5 acc0 hm45 hacc0 => hTail m5 acc0 hm45 hacc0
  · simp only [dite_eq_right hk]
    exact scalarMulBitsWith_causal hd ha hs n inp hinp

theorem scalarMulBitsFast_causal {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := ScalarMulInput k) (Out := CurvePoint)
      (scalarMulBitsFast (k := k)) :=
  scalarMulBitsFastWith_causal pointDoubleCanonGadget_causal pointAddGadget_causal selectPointIn_causal

end Causality

/-! ## Bundled verification (`Verified` / `AssertSpec.Verified`) -/

section Verified

variable {F H : Type} [FieldModel F]

theorem assertOnCurve_verified (b : F) :
    (assertOnCurveSpec (F := F) (H := H) b).Verified (assertOnCurve (H := H) b) :=
  ⟨assertOnCurve_implements b, assertOnCurve_causal b⟩

theorem selectPointIn_verified :
    (selectPointSpec (F := F) (H := H)).Verified (selectPointIn (F := F) (H := H)) :=
  ⟨selectPointIn_implements, selectPointIn_causal⟩

theorem selectPoint_verified :
    (selectPointSpec (F := F) (H := H)).Verified
      (fun inp => selectPoint (H := H) inp.1 inp.2.1 inp.2.2) :=
  ⟨selectPointIn_implements, selectPoint_causal⟩

theorem pointDoubleWith_verified {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : (isZeroSpec (F := F) (H := H)).Verified isZero') :
    (pointDoubleSpec (F := F) (H := H)).Verified (pointDoubleWith isZero') :=
  ⟨pointDoubleWith_implements hz.implements, pointDoubleWith_causal hz.causal⟩

theorem pointDoubleGadget_verified :
    (pointDoubleSpec (F := F) (H := H)).Verified (pointDoubleGadget (F := F) (H := H)) :=
  ⟨pointDoubleGadget_implements, pointDoubleGadget_causal⟩

theorem pointAddWith_verified {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : (isZeroSpec (F := F) (H := H)).Verified isZero') :
    (pointAddSpec (F := F) (H := H)).Verified (pointAddWith isZero') :=
  ⟨pointAddWith_implements hz.implements, pointAddWith_causal hz.causal⟩

theorem pointAddGadget_verified :
    (pointAddSpec (F := F) (H := H)).Verified (pointAddGadget (F := F) (H := H)) :=
  ⟨pointAddGadget_implements, pointAddGadget_causal⟩

theorem scalarMulBitsWith_verified {k : Nat}
    {double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hd : (pointDoubleSpec (F := F) (H := H)).Verified double')
    (ha : (pointAddSpec (F := F) (H := H)).Verified add')
    (hs : (selectPointSpec (F := F) (H := H)).Verified selectPt') :
    (scalarMulBitsSpec (F := F) (H := H) (k := k)).Verified
      (scalarMulBitsWith double' add' selectPt') :=
  ⟨scalarMulBitsWith_implements hd.implements ha.implements hs.implements,
   scalarMulBitsWith_causal hd.causal ha.causal hs.causal⟩

theorem scalarMulBitsGadget_verified {k : Nat} :
    (scalarMulBitsSpec (F := F) (H := H) (k := k)).Verified
      (scalarMulBitsGadget (F := F) (H := H) (k := k)) :=
  ⟨scalarMulBitsGadget_implements, scalarMulBitsGadget_causal⟩

end Verified

end Lurk
