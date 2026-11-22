module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Gadgets.Transcript

/-!
# Witness causality and `Verified` bundles for Transcript gadgets (`Lurk/Gadgets/Transcript.lean`)

Proves `GadgetCausal` and `Verified` for:
* `initPatternGadget`;
* `absorbFieldGadgetWith`, `absorbFieldsGadgetWith`, `absorbPointGadgetWith`, `absorbPtrGadgetWith`,
  `absorbLimbsGadgetWith`, `squeezeFieldGadgetWith`, and `squeezeFieldsGadgetWith` (parameterized by
  `GadgetCausal` / `Verified` on `perm`);
* Poseidon-backed wrappers (`absorbFieldGadget`, `absorbFieldsGadget`, `absorbPointGadget`,
  `absorbPtrGadget`, `absorbLimbsGadget`, `squeezeFieldGadget`, `squeezeFieldsGadget`) parameterized
  by `GadgetCausal` on `poseidonPermGadget` so callers can instantiate `poseidonPermGadget_causal`
  without introducing an import cycle.
-/

@[expose] public section

namespace Lurk

namespace Transcript

/-! ## Causality (`GadgetCausal`) -/

section Causality

variable {F H : Type} [PrimeField F]

@[simp] theorem initPatternLin_auxBelow {rate : Nat} (n : Nat) (pat : DomainTag.IOPattern)
    (domainSep : UInt32 := 0) :
    AllWires.all (Lin.auxBelow n) (initPatternLin (F := F) (rate := rate) pat domainSep) := by
  intro i hi
  simp only [initPatternLin, Vector.getElem_ofFn]
  split_ifs <;> trivial

theorem initPatternGadget_causal {rate : Nat} (pat : DomainTag.IOPattern)
    (domainSep : UInt32 := 0) :
    GadgetCausal (F := F) (H := H) (In := UnitShape) (Out := TranscriptState rate)
      (fun _ => initPatternGadget pat domainSep) := by
  intro n _ _
  simp only [initPatternGadget, opsCausal_pure, Circuit.output_pure, Circuit.size_pure,
    Nat.add_zero, true_and]
  exact initPatternLin_auxBelow n pat domainSep

omit [PrimeField F] in
theorem addLaneLin_auxBelow {rate n : Nat} {v : Vector (Lin F) (rate + 1)} {idx : Nat}
    {x : Lin F} (hv : ∀ (i : Nat) (hi : i < rate + 1), v[i].auxBelow n) (hx : x.auxBelow n) :
    ∀ (i : Nat) (hi : i < rate + 1), (addLaneLin v idx x)[i].auxBelow n := by
  intro i hi
  simp only [addLaneLin, Vector.getElem_ofFn]
  split_ifs
  · exact ⟨hv i hi, hx⟩
  · exact hv i hi

omit [PrimeField F] in
theorem absorbFieldGadgetWith_causal {rate : Nat} (hr : 0 < rate)
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : GadgetCausal (In := Vec (rate + 1)) (Out := Vec (rate + 1)) perm) :
    GadgetCausal (In := Both (TranscriptState rate) Single) (Out := TranscriptState rate)
      (fun stx => absorbFieldGadgetWith hr perm stx.1 stx.2) := by
  intro n ⟨st, x⟩ hstx
  simp only [allWires_both, allWires_transcriptState, allWires_single] at hstx
  by_cases hcond : (st.squeezing || decide (rate ≤ st.pos)) = true
  · simp only [absorbFieldGadgetWith, hcond, ↓reduceIte, opsCausal_scope,
      output_scope, size_scope]
    have hp := hperm n st.state hstx.1
    let Qst : Nat → TranscriptState rate (Lin F) → Prop :=
      fun m out => ∀ (i : Nat) (hi : i < rate + 1), out.state[i].auxBelow m
    refine causal_bind_vec (Q := Qst) hp fun m s' hnm hs' => ?_
    simp only [opsCausal_pure, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, true_and,
      Qst]
    exact addLaneLin_auxBelow hs' (hstx.2.mono hnm)
  · have hcondF : (st.squeezing || decide (rate ≤ st.pos)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [absorbFieldGadgetWith, hcondF, Bool.false_eq_true, ↓reduceIte,
      opsCausal_scope, output_scope, size_scope, opsCausal_pure, Circuit.output_pure,
      Circuit.size_pure, Nat.add_zero, true_and, allWires_transcriptState]
    exact addLaneLin_auxBelow hstx.1 hstx.2

omit [PrimeField F] in
private theorem absorbFieldsGadgetWith_causal_aux {rate : Nat} (hr : 0 < rate)
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : GadgetCausal (In := Vec (rate + 1)) (Out := Vec (rate + 1)) perm) :
    ∀ (xs : List (Lin F)) (st : TranscriptState rate (Lin F)) (n : Nat),
      AllWires.all (Lin.auxBelow n) st →
      (∀ x ∈ xs, x.auxBelow n) →
      OpsCausal n ((absorbFieldsGadgetWith hr perm st xs).ops n) ∧
        AllWires.all (Lin.auxBelow (n + (absorbFieldsGadgetWith hr perm st xs).size n))
          ((absorbFieldsGadgetWith hr perm st xs).output n)
  | [], st, n, hst, _ => by
      simpa [absorbFieldsGadgetWith] using hst
  | x :: xs, st, n, hst, hxs => by
      have hx : x.auxBelow n := hxs x (List.mem_cons_self ..)
      have hrest : ∀ y ∈ xs, y.auxBelow n := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      have h1 := absorbFieldGadgetWith_causal hr hperm n (st, x) ⟨hst, hx⟩
      simp only [absorbFieldsGadgetWith]
      refine causal_bind
        (P := fun m st1 => AllWires.all (Lin.auxBelow m) st1)
        (Q := fun m out => AllWires.all (Lin.auxBelow m) out)
        h1 fun m st1 hnm hst1 => ?_
      exact absorbFieldsGadgetWith_causal_aux hr hperm xs st1 m hst1
        (fun y hy => (hrest y hy).mono hnm)

omit [PrimeField F] in
theorem absorbFieldsGadgetWith_causal {rate : Nat} (hr : 0 < rate)
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : GadgetCausal (In := Vec (rate + 1)) (Out := Vec (rate + 1)) perm) :
    GadgetCausal (In := Both (TranscriptState rate) (ListOf Single)) (Out := TranscriptState rate)
      (fun stxs => absorbFieldsGadgetWith hr perm stxs.1 stxs.2) := by
  intro n ⟨st, xs⟩ hstxs
  simp only [allWires_both, allWires_listOf, allWires_single] at hstxs
  exact absorbFieldsGadgetWith_causal_aux hr hperm xs st n hstxs.1 hstxs.2

omit [PrimeField F] in
theorem absorbPointGadgetWith_causal {rate : Nat} (hr : 0 < rate)
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : GadgetCausal (In := Vec (rate + 1)) (Out := Vec (rate + 1)) perm) :
    GadgetCausal (In := Both (TranscriptState rate) CurvePoint) (Out := TranscriptState rate)
      (fun stp => absorbPointGadgetWith hr perm stp.1 stp.2) := by
  intro n ⟨st, p⟩ hstp
  simp only [absorbPointGadgetWith, allWires_both, allWires_curvePoint, opsCausal_scope,
    output_scope, size_scope] at hstp ⊢
  refine absorbFieldsGadgetWith_causal hr hperm n (st, [p.x, p.y, p.isInf]) ⟨hstp.1, ?_⟩
  intro w hw
  simp only [allWires_single, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
  rcases hw with rfl | rfl | rfl
  · exact hstp.2.1
  · exact hstp.2.2.1
  · exact hstp.2.2.2

omit [PrimeField F] in
theorem absorbPtrGadgetWith_causal {rate : Nat} (hr : 0 < rate)
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : GadgetCausal (In := Vec (rate + 1)) (Out := Vec (rate + 1)) perm) :
    GadgetCausal (In := Both (TranscriptState rate) Ptr) (Out := TranscriptState rate)
      (fun stp => absorbPtrGadgetWith hr perm stp.1 stp.2) := by
  intro n ⟨st, p⟩ hstp
  simp only [absorbPtrGadgetWith, allWires_both, allWires_ptr, opsCausal_scope,
    output_scope, size_scope] at hstp ⊢
  refine absorbFieldsGadgetWith_causal hr hperm n (st, [p.tag, p.hash]) ⟨hstp.1, ?_⟩
  intro w hw
  simp only [allWires_single, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
  rcases hw with rfl | rfl
  · exact hstp.2.1
  · exact hstp.2.2

omit [PrimeField F] in
theorem absorbLimbsGadgetWith_causal {rate k : Nat} (hr : 0 < rate)
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : GadgetCausal (In := Vec (rate + 1)) (Out := Vec (rate + 1)) perm) :
    GadgetCausal (In := Both (TranscriptState rate) (Limbs k)) (Out := TranscriptState rate)
      (fun stx => absorbLimbsGadgetWith hr perm stx.1 stx.2) := by
  intro n ⟨st, x⟩ hstx
  simp only [absorbLimbsGadgetWith, allWires_both, allWires_limbs, opsCausal_scope,
    output_scope, size_scope] at hstx ⊢
  refine absorbFieldsGadgetWith_causal hr hperm n (st, x.limbs.toList) ⟨hstx.1, ?_⟩
  intro w hw
  rw [List.mem_iff_getElem] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  have hik : i < k := by simpa using hi
  simpa [allWires_single] using hstx.2 i hik

omit [PrimeField F] in
theorem squeezeFieldGadgetWith_causal {rate : Nat} (hr : 0 < rate)
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : GadgetCausal (In := Vec (rate + 1)) (Out := Vec (rate + 1)) perm) :
    GadgetCausal (In := TranscriptState rate) (Out := Both Single (TranscriptState rate))
      (squeezeFieldGadgetWith hr perm) := by
  intro n st hst
  simp only [allWires_transcriptState] at hst
  by_cases hcond : (!st.squeezing || decide (rate ≤ st.pos)) = true
  · simp only [squeezeFieldGadgetWith, hcond, ↓reduceDIte, opsCausal_scope,
      output_scope, size_scope]
    have hp := hperm n st.state hst
    let Qout : Nat → Lin F × TranscriptState rate (Lin F) → Prop :=
      fun m out => out.1.auxBelow m ∧ AllWires.all (Lin.auxBelow m) out.2
    refine causal_bind_vec (Q := Qout) hp fun m s' _ hs' => ?_
    simp only [opsCausal_pure, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, true_and,
      Qout]
    exact ⟨hs' 1 (by omega), hs'⟩
  · have hcondF : (!st.squeezing || decide (rate ≤ st.pos)) = false :=
      Bool.eq_false_iff.mpr hcond
    have hlt : st.pos + 1 < rate + 1 := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
        Nat.not_le] at hcondF
      omega
    simp only [squeezeFieldGadgetWith, hcondF, Bool.false_eq_true, ↓reduceDIte,
      opsCausal_scope, output_scope, size_scope, opsCausal_pure, Circuit.output_pure,
      Circuit.size_pure, Nat.add_zero, true_and]
    exact ⟨hst (st.pos + 1) hlt, hst⟩

omit [PrimeField F] in
theorem squeezeFieldsGadgetWith_causal {rate : Nat} (hr : 0 < rate)
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : GadgetCausal (In := Vec (rate + 1)) (Out := Vec (rate + 1)) perm) :
    ∀ (k : Nat),
      GadgetCausal (In := TranscriptState rate)
        (Out := Both (Vec k) (TranscriptState rate))
        (squeezeFieldsGadgetWith hr perm k)
  | 0 => by
      intro n st hst
      simp only [squeezeFieldsGadgetWith, opsCausal_pure, Circuit.output_pure, Circuit.size_pure,
        Nat.add_zero, true_and]
      exact ⟨fun i hi => by omega, hst⟩
  | k + 1 => by
      intro n st hst
      simp only [squeezeFieldsGadgetWith]
      have h1 := squeezeFieldGadgetWith_causal hr hperm n st hst
      let Q1 : Nat → Lin F × TranscriptState rate (Lin F) → Prop :=
        fun m p => p.1.auxBelow m ∧ AllWires.all (Lin.auxBelow m) p.2
      let Qout : Nat → Vector (Lin F) (k + 1) × TranscriptState rate (Lin F) → Prop :=
        fun m p => (∀ (i : Nat) (hi : i < k + 1), p.1[i].auxBelow m) ∧
          AllWires.all (Lin.auxBelow m) p.2
      refine causal_bind (P := Q1) (Q := Qout) h1 fun m1 p1 _ hp1 => ?_
      have hrest := squeezeFieldsGadgetWith_causal hr hperm k m1 p1.2 hp1.2
      let Q2 : Nat → Vector (Lin F) k × TranscriptState rate (Lin F) → Prop :=
        fun m p => (∀ (i : Nat) (hi : i < k), p.1[i].auxBelow m) ∧
          AllWires.all (Lin.auxBelow m) p.2
      refine causal_bind (P := Q2) (Q := Qout) hrest fun m2 p2 hm12 hp2 => ?_
      refine ⟨by simp, ?_⟩
      simp only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero, Qout,
        Vector.getElem_ofFn]
      refine ⟨fun i hi => ?_, hp2.2⟩
      by_cases hi0 : i = 0
      · simp only [hi0, ↓reduceDIte]
        exact hp1.1.mono hm12
      · simp only [hi0, ↓reduceDIte]
        exact hp2.1 (i - 1) (by omega)

/-! ### Concrete Poseidon-backed causality wrappers (parameterized by `hperm`) -/

theorem absorbFieldGadget_causal {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1)
    (hperm : GadgetCausal (F := F) (H := H) (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)) :
    GadgetCausal (F := F) (H := H)
      (In := Both (TranscriptState rate) Single) (Out := TranscriptState rate)
      (fun stx => absorbFieldGadget (F := F) (H := H) hr params stx.1 stx.2 materializePeriod) :=
  absorbFieldGadgetWith_causal hr hperm

theorem absorbFieldsGadget_causal {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1)
    (hperm : GadgetCausal (F := F) (H := H) (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)) :
    GadgetCausal (F := F) (H := H)
      (In := Both (TranscriptState rate) (ListOf Single)) (Out := TranscriptState rate)
      (fun stxs => absorbFieldsGadget (F := F) (H := H) hr params stxs.1 stxs.2 materializePeriod) :=
  absorbFieldsGadgetWith_causal hr hperm

theorem absorbPointGadget_causal {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1)
    (hperm : GadgetCausal (F := F) (H := H) (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)) :
    GadgetCausal (F := F) (H := H)
      (In := Both (TranscriptState rate) CurvePoint) (Out := TranscriptState rate)
      (fun stp => absorbPointGadget (F := F) (H := H) hr params stp.1 stp.2 materializePeriod) :=
  absorbPointGadgetWith_causal hr hperm

theorem absorbPtrGadget_causal {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1)
    (hperm : GadgetCausal (F := F) (H := H) (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)) :
    GadgetCausal (F := F) (H := H)
      (In := Both (TranscriptState rate) Ptr) (Out := TranscriptState rate)
      (fun stp => absorbPtrGadget (F := F) (H := H) hr params stp.1 stp.2 materializePeriod) :=
  absorbPtrGadgetWith_causal hr hperm

theorem absorbLimbsGadget_causal {rate k : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1)
    (hperm : GadgetCausal (F := F) (H := H) (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)) :
    GadgetCausal (F := F) (H := H)
      (In := Both (TranscriptState rate) (Limbs k)) (Out := TranscriptState rate)
      (fun stx => absorbLimbsGadget (F := F) (H := H) hr params stx.1 stx.2 materializePeriod) :=
  absorbLimbsGadgetWith_causal hr hperm

theorem squeezeFieldGadget_causal {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1)
    (hperm : GadgetCausal (F := F) (H := H) (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)) :
    GadgetCausal (F := F) (H := H)
      (In := TranscriptState rate) (Out := Both Single (TranscriptState rate))
      (fun st => squeezeFieldGadget (F := F) (H := H) hr params st materializePeriod) :=
  squeezeFieldGadgetWith_causal hr hperm

theorem squeezeFieldsGadget_causal {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (k : Nat) (materializePeriod : Nat := 1)
    (hperm : GadgetCausal (F := F) (H := H) (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)) :
    GadgetCausal (F := F) (H := H)
      (In := TranscriptState rate) (Out := Both (Vec k) (TranscriptState rate))
      (fun st => squeezeFieldsGadget (F := F) (H := H) hr params k st materializePeriod) :=
  squeezeFieldsGadgetWith_causal hr hperm k

end Causality

/-! ## Bundled verification (`Verified`) -/

section Verified

variable {F H : Type} [FieldModel F]

theorem initPatternGadget_verified {rate : Nat} (pat : DomainTag.IOPattern)
    (domainSep : UInt32 := 0) :
    (initPatternSpec (F := F) (H := H) rate pat domainSep).Verified
      (fun _ => initPatternGadget (F := F) (H := H) pat domainSep) :=
  ⟨initPatternGadget_implements pat domainSep, initPatternGadget_causal pat domainSep⟩

theorem absorbFieldGadgetWith_verified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hv : (permSpec (F := F) (H := H) nativePerm).Verified perm) :
    (absorbFieldSpec (F := F) (H := H) hr nativePerm).Verified
      (fun stx => absorbFieldGadgetWith hr perm stx.1 stx.2) :=
  ⟨absorbFieldGadgetWith_implements hr hv.implements,
   absorbFieldGadgetWith_causal hr hv.causal⟩

theorem absorbFieldsGadgetWith_verified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hv : (permSpec (F := F) (H := H) nativePerm).Verified perm) :
    (absorbFieldsSpec (F := F) (H := H) hr nativePerm).Verified
      (fun stxs => absorbFieldsGadgetWith hr perm stxs.1 stxs.2) :=
  ⟨absorbFieldsGadgetWith_implements hr hv.implements,
   absorbFieldsGadgetWith_causal hr hv.causal⟩

theorem absorbPointGadgetWith_verified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hv : (permSpec (F := F) (H := H) nativePerm).Verified perm) :
    (absorbPointSpec (F := F) (H := H) hr nativePerm).Verified
      (fun stp => absorbPointGadgetWith hr perm stp.1 stp.2) :=
  ⟨absorbPointGadgetWith_implements hr hv.implements,
   absorbPointGadgetWith_causal hr hv.causal⟩

theorem absorbPtrGadgetWith_verified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hv : (permSpec (F := F) (H := H) nativePerm).Verified perm) :
    (absorbPtrSpec (F := F) (H := H) hr nativePerm).Verified
      (fun stp => absorbPtrGadgetWith hr perm stp.1 stp.2) :=
  ⟨absorbPtrGadgetWith_implements hr hv.implements,
   absorbPtrGadgetWith_causal hr hv.causal⟩

theorem absorbLimbsGadgetWith_verified {rate k : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hv : (permSpec (F := F) (H := H) nativePerm).Verified perm) :
    (absorbLimbsSpec (F := F) (H := H) (k := k) hr nativePerm).Verified
      (fun stx => absorbLimbsGadgetWith hr perm stx.1 stx.2) :=
  ⟨absorbLimbsGadgetWith_implements hr hv.implements,
   absorbLimbsGadgetWith_causal hr hv.causal⟩

theorem squeezeFieldGadgetWith_verified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hv : (permSpec (F := F) (H := H) nativePerm).Verified perm) :
    (squeezeFieldSpec (F := F) (H := H) hr nativePerm).Verified
      (squeezeFieldGadgetWith hr perm) :=
  ⟨squeezeFieldGadgetWith_implements hr hv.implements,
   squeezeFieldGadgetWith_causal hr hv.causal⟩

theorem squeezeFieldsGadgetWith_verified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hv : (permSpec (F := F) (H := H) nativePerm).Verified perm) (k : Nat) :
    (squeezeFieldsSpec (F := F) (H := H) hr nativePerm k).Verified
      (Out := Both (Vec k) (TranscriptState rate))
      (squeezeFieldsGadgetWith hr perm k) :=
  ⟨squeezeFieldsGadgetWith_implements hr hv.implements k,
   squeezeFieldsGadgetWith_causal hr hv.causal k⟩

/-! ### Concrete Poseidon-backed `Verified` wrappers (parameterized by `hperm`) -/

theorem absorbFieldGadget_verified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1)
    (hperm : GadgetCausal (F := F) (H := H) (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)) :
    (absorbFieldSpec (F := F) (H := H) hr (poseidonPerm params)).Verified
      (fun stx => absorbFieldGadget (F := F) (H := H) hr params stx.1 stx.2 materializePeriod) :=
  ⟨absorbFieldGadget_implements hr params materializePeriod,
   absorbFieldGadget_causal hr params materializePeriod hperm⟩

theorem absorbFieldsGadget_verified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1)
    (hperm : GadgetCausal (F := F) (H := H) (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)) :
    (absorbFieldsSpec (F := F) (H := H) hr (poseidonPerm params)).Verified
      (fun stxs => absorbFieldsGadget (F := F) (H := H) hr params stxs.1 stxs.2 materializePeriod) :=
  ⟨absorbFieldsGadgetWith_implements hr
     ⟨poseidonPermGadget_sound params materializePeriod,
      poseidonPermGadget_complete params materializePeriod⟩,
   absorbFieldsGadget_causal hr params materializePeriod hperm⟩

theorem absorbPointGadget_verified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1)
    (hperm : GadgetCausal (F := F) (H := H) (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)) :
    (absorbPointSpec (F := F) (H := H) hr (poseidonPerm params)).Verified
      (fun stp => absorbPointGadget (F := F) (H := H) hr params stp.1 stp.2 materializePeriod) :=
  ⟨absorbPointGadget_implements hr params materializePeriod,
   absorbPointGadget_causal hr params materializePeriod hperm⟩

theorem absorbPtrGadget_verified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1)
    (hperm : GadgetCausal (F := F) (H := H) (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)) :
    (absorbPtrSpec (F := F) (H := H) hr (poseidonPerm params)).Verified
      (fun stp => absorbPtrGadget (F := F) (H := H) hr params stp.1 stp.2 materializePeriod) :=
  ⟨absorbPtrGadget_implements hr params materializePeriod,
   absorbPtrGadget_causal hr params materializePeriod hperm⟩

theorem absorbLimbsGadget_verified {rate k : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1)
    (hperm : GadgetCausal (F := F) (H := H) (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)) :
    (absorbLimbsSpec (F := F) (H := H) (k := k) hr (poseidonPerm params)).Verified
      (fun stx => absorbLimbsGadget (F := F) (H := H) hr params stx.1 stx.2 materializePeriod) :=
  ⟨absorbLimbsGadget_implements hr params materializePeriod,
   absorbLimbsGadget_causal hr params materializePeriod hperm⟩

theorem squeezeFieldGadget_verified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1)
    (hperm : GadgetCausal (F := F) (H := H) (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)) :
    (squeezeFieldSpec (F := F) (H := H) hr (poseidonPerm params)).Verified
      (fun st => squeezeFieldGadget (F := F) (H := H) hr params st materializePeriod) :=
  ⟨squeezeFieldGadget_implements hr params materializePeriod,
   squeezeFieldGadget_causal hr params materializePeriod hperm⟩

theorem squeezeFieldsGadget_verified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (k : Nat) (materializePeriod : Nat := 1)
    (hperm : GadgetCausal (F := F) (H := H) (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)) :
    (squeezeFieldsSpec (F := F) (H := H) hr (poseidonPerm params) k).Verified
      (Out := Both (Vec k) (TranscriptState rate))
      (fun st => squeezeFieldsGadget (F := F) (H := H) hr params k st materializePeriod) :=
  ⟨squeezeFieldsGadget_implements hr params k materializePeriod,
   squeezeFieldsGadget_causal hr params k materializePeriod hperm⟩

end Verified

end Transcript

end Lurk
