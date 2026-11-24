module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Causality.Bits
public import LurkProofs.Causality.Curve
public import LurkProofs.Causality.Poseidon
public import LurkProofs.Causality.Transcript
public import LurkProofs.Causality.NonNative
public import LurkProofs.Causality.NovaFold
public import LurkProofs.Gadgets.NovaAugmented

/-!
# Witness Causality and `Verified` Bundles for Nova Augmented-Circuit Helpers

Provides:
1. `AllWires` instances and `@[simp]` lemmas for `IVCStateHashInput` and `IVCHashOut`, plus
   `defaultCycleRelaxedInstanceLin_auxBelow`.
2. `GadgetCausal` (`*_causal`) for every reusable gadget in `Lurk/Nova/AugmentedGadgets.lean`:
   `condAssertEq`, `condAssertVecEq`, `condAssertLimbsEq`, `condAssertCurvePointEq`,
   `condAssertCycleRelaxedEq`, `assertVecEq`, `assertCurvePointEq`, `assertCycleRelaxedEq`,
   `selectVec`, `selectLimbs`, `selectCycleRelaxedWith`, `selectCycleRelaxed`,
   `ivcStateHashFullGadgetWith`, `ivcStateHashGadgetWith`, `ivcStateHashCompact`,
   `assertNativeMatchesLimbsWith`, and `assertNativeMatchesLimbs`.
3. `Verified` / `AssertSpec.Verified` (`*_verified`) bundles for every gadget above (D12, D35, D52).
-/

@[expose] public section

namespace Lurk

/-! ## `AllWires` instances for augmented-circuit shapes -/

section AllWiresInstances

/-- `AllWires` instance for `IVCStateHashInput`. -/
instance {stateArity ioArity k : Nat} : AllWires (IVCStateHashInput stateArity ioArity k) where
  all P inp :=
    P inp.ppDigest ∧
    P inp.i ∧
    (∀ (j : Nat) (hj : j < stateArity), P inp.z0[j]) ∧
    (∀ (j : Nat) (hj : j < stateArity), P inp.zi[j]) ∧
    AllWires.all P inp.U ∧
    P inp.r

@[simp] theorem allWires_ivcStateHashInput {stateArity ioArity k : Nat} {α : Type}
    (P : α → Prop) (inp : IVCStateHashInput stateArity ioArity k α) :
    AllWires.all (T := IVCStateHashInput stateArity ioArity k) P inp ↔
      P inp.ppDigest ∧
      P inp.i ∧
      (∀ (j : Nat) (hj : j < stateArity), P inp.z0[j]) ∧
      (∀ (j : Nat) (hj : j < stateArity), P inp.zi[j]) ∧
      AllWires.all P inp.U ∧
      P inp.r := Iff.rfl

/-- `AllWires` instance for `IVCHashOut`. -/
instance {k : Nat} : AllWires (IVCHashOut k) where
  all P out := P out.hNative ∧ AllWires.all P out.hLimbs

@[simp] theorem allWires_ivcHashOut {k : Nat} {α : Type} (P : α → Prop) (out : IVCHashOut k α) :
    AllWires.all (T := IVCHashOut k) P out ↔ P out.hNative ∧ AllWires.all P out.hLimbs :=
  Iff.rfl

/-- `defaultCycleRelaxedInstanceLin` contains only constant wires, so every wire satisfies
`Lin.auxBelow n` for any `n`. -/
theorem defaultCycleRelaxedInstanceLin_auxBelow {F : Type} [PrimeField F] (arity k n : Nat) :
    AllWires.all (T := CycleRelaxedR1CSInstance arity k) (Lin.auxBelow n)
      (defaultCycleRelaxedInstanceLin (F := F) arity k) := by
  simp only [allWires_cycleRelaxedR1CS, allWires_curvePoint, allWires_limbs,
    defaultCycleRelaxedInstanceLin, CurvePoint.infLin, Vector.getElem_replicate]
  exact ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial, fun _ _ _ _ => trivial⟩

end AllWiresInstances

/-! ## Private monotonicity & collection causality helpers -/

section Helpers

variable {F H : Type} [PrimeField F]

omit [PrimeField F] in
private theorem limbs_mono {k m₁ m₂ : Nat} {x : Limbs k (Lin F)}
    (hx : AllWires.all (Lin.auxBelow m₁) x) (hle : m₁ ≤ m₂) :
    AllWires.all (Lin.auxBelow m₂) x := by
  simp only [allWires_limbs] at hx ⊢
  exact fun i hi => (hx i hi).mono hle

omit [PrimeField F] in
private theorem vecToList_auxBelow {m n : Nat} {v : Vector (Lin F) m}
    (hv : ∀ (i : Nat) (hi : i < m), v[i].auxBelow n) :
    AllWires.all (T := ListOf Single) (Lin.auxBelow n) v.toList := by
  intro w hw
  rw [List.mem_iff_getElem] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  have him : i < m := by simpa using hi
  simpa [allWires_single] using hv i him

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

private theorem fromBitsLin_auxBelow {k n : Nat} {bits : Vector (Lin F) k}
    (hb : ∀ (i : Nat) (hi : i < k), bits[i].auxBelow n) :
    (fromBitsLin bits).auxBelow n := by
  have hfb := (fromBits_causal (F := F) (H := Unit) k n bits hb).2
  simpa [fromBits] using hfb

omit [PrimeField F] in
private theorem mapList_causal_lin {α : Type}
    (n : Nat) (xs : List α) (f : α → Circuit F H (Lin F))
    (hstep : ∀ x ∈ xs, ∀ m, n ≤ m →
      OpsCausal m ((f x).ops m) ∧ ((f x).output m).auxBelow (m + (f x).size m)) :
    OpsCausal n ((Circuit.mapList xs f).ops n) ∧
      ∀ (i : Nat) (hi : i < ((Circuit.mapList xs f).output n).length),
        (((Circuit.mapList xs f).output n)[i]).auxBelow (n + (Circuit.mapList xs f).size n) := by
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
            exact h1.2.mono (Nat.le_add_right _ _)
        | succ j =>
            simp only [List.getElem_cons_succ]
            exact hrest.2 j (by simpa [Circuit.length_output_mapList] using Nat.lt_of_succ_lt_succ hi)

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

/-! ### Conditional & unconditional equality assertions -/

theorem condAssertEq_causal (label : String := "") :
    GadgetCausal (F := F) (H := H) (In := Triple Single Single Single) (Out := UnitShape)
      (fun cab => condAssertEq cab.1 cab.2.1 cab.2.2 label) := by
  intro n cab _
  simp [condAssertEq]

theorem condAssertVecEq_causal {m : Nat} :
    GadgetCausal (F := F) (H := H) (In := Triple Single (Vec m) (Vec m)) (Out := UnitShape)
      (fun cab => condAssertVecEq cab.1 cab.2.1 cab.2.2) := by
  intro n cab _
  refine ⟨?_, trivial⟩
  simp only [condAssertVecEq, opsCausal_scope]
  exact opsCausal_forVec n (Vector.ofFn fun i : Fin m => (cab.2.1[i], cab.2.2[i]))
    (fun pq => condAssertEq cab.1 pq.1 pq.2 "conditional vector element equality")
    fun _ _ _ _ => by simp [condAssertEq]

theorem condAssertLimbsEq_causal {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := Triple Single (Limbs k) (Limbs k)) (Out := UnitShape)
      (fun cab => condAssertLimbsEq cab.1 cab.2.1 cab.2.2) := by
  intro n cab hcab
  simp only [condAssertLimbsEq, opsCausal_scope, allWires_const, and_true]
  exact (condAssertVecEq_causal (F := F) (H := H) n (cab.1, (cab.2.1.limbs, cab.2.2.limbs)) hcab).1

theorem condAssertCurvePointEq_causal :
    GadgetCausal (F := F) (H := H) (In := Triple Single CurvePoint CurvePoint) (Out := UnitShape)
      (fun cpq => condAssertCurvePointEq cpq.1 cpq.2.1 cpq.2.2) := by
  intro n cpq _
  simp [condAssertCurvePointEq, condAssertEq]

theorem condAssertCycleRelaxedEq_causal {arity k : Nat} :
    GadgetCausal (F := F) (H := H)
      (In := Triple Single (CycleRelaxedR1CSInstance arity k) (CycleRelaxedR1CSInstance arity k))
      (Out := UnitShape)
      (fun cuu => condAssertCycleRelaxedEq cuu.1 cuu.2.1 cuu.2.2) := by
  intro n cuu hcuu
  refine ⟨?_, trivial⟩
  simp only [condAssertCycleRelaxedEq, opsCausal_scope]
  refine (causal_seq (Q := fun _ _ => True)
    (condAssertCurvePointEq_causal (F := F) (H := H) n
      (cuu.1, (cuu.2.1.commW, cuu.2.2.commW))
      ⟨hcuu.1, hcuu.2.1.1, hcuu.2.2.1⟩).1 fun m1 _ => ?_).1
  refine causal_seq (Q := fun _ _ => True)
    (by simp [condAssertCurvePointEq, condAssertEq]) fun m2 _ => ?_
  refine causal_seq (Q := fun _ _ => True) (by simp [condAssertEq]) fun m3 _ => ?_
  refine ⟨?_, trivial⟩
  exact opsCausal_forVec m3 (Vector.ofFn fun j : Fin arity => (cuu.2.1.x[j], cuu.2.2.x[j]))
    (fun pq => condAssertLimbsEq cuu.1 pq.1 pq.2) fun _ _ m _ => by
      simp only [condAssertLimbsEq, condAssertVecEq, opsCausal_scope]
      exact opsCausal_forVec m _ _ fun _ _ _ _ => by simp [condAssertEq]

theorem assertVecEq_causal {m : Nat} :
    GadgetCausal (F := F) (H := H) (In := Both (Vec m) (Vec m)) (Out := UnitShape)
      (fun ab => assertVecEq ab.1 ab.2) := by
  intro n ab _
  refine ⟨?_, trivial⟩
  simp only [assertVecEq, opsCausal_scope]
  exact opsCausal_forVec n (Vector.ofFn fun i : Fin m => (ab.1[i], ab.2[i]))
    (fun pq => assertEq pq.1 pq.2 "vector element equality")
    fun _ _ _ _ => by simp [assertEq]

theorem assertCurvePointEq_causal :
    GadgetCausal (F := F) (H := H) (In := Both CurvePoint CurvePoint) (Out := UnitShape)
      (fun pq => assertCurvePointEq pq.1 pq.2) := by
  intro n pq _
  simp [assertCurvePointEq, assertEq]

theorem assertCycleRelaxedEq_causal {arity k : Nat} :
    GadgetCausal (F := F) (H := H)
      (In := Both (CycleRelaxedR1CSInstance arity k) (CycleRelaxedR1CSInstance arity k))
      (Out := UnitShape)
      (fun uu => assertCycleRelaxedEq uu.1 uu.2) := by
  intro n uu _
  refine ⟨?_, trivial⟩
  simp only [assertCycleRelaxedEq, opsCausal_scope]
  refine (causal_seq (Q := fun _ _ => True)
    (by simp [assertCurvePointEq, assertEq]) fun m1 _ => ?_).1
  refine causal_seq (Q := fun _ _ => True)
    (by simp [assertCurvePointEq, assertEq]) fun m2 _ => ?_
  refine causal_seq (Q := fun _ _ => True) (by simp [assertEq]) fun m3 _ => ?_
  refine ⟨?_, trivial⟩
  exact opsCausal_forVec m3 (Vector.ofFn fun j : Fin arity => (uu.1.x[j], uu.2.x[j]))
    (fun pq => assertLimbsEq pq.1 pq.2) fun _ _ m _ => by
      simp only [assertLimbsEq, opsCausal_scope]
      exact opsCausal_forVec m _ _ fun _ _ _ _ => by simp [assertEq]

/-! ### Conditional selectors -/

theorem selectVec_causal {m : Nat} :
    GadgetCausal (F := F) (H := H) (In := Triple Single (Vec m) (Vec m)) (Out := Vec m)
      (fun cab => selectVec cab.1 cab.2.1 cab.2.2) := by
  intro n cab hcab
  simp only [selectVec, allWires_both, allWires_single, allWires_vecOf, opsCausal_scope,
    output_scope, size_scope] at hcab ⊢
  obtain ⟨hcond, ha, hb⟩ := hcab
  let xs : Vector (Lin F × Lin F) m := Vector.ofFn fun i : Fin m => (cab.2.1[i], cab.2.2[i])
  have hmap := mapList_causal_lin n xs.toList (fun pq => select cab.1 pq.1 pq.2)
    fun pq hpq s hs => by
      rw [List.mem_iff_getElem] at hpq
      obtain ⟨i, hi, rfl⟩ := hpq
      have him : i < m := by simpa using hi
      have hget : xs.toList[i] = (cab.2.1[i], cab.2.2[i]) := by simp [xs]
      rw [hget]
      exact select_causal (F := F) (H := H) s (cab.1, (cab.2.1[i], cab.2.2[i]))
        ⟨hcond.mono hs, (ha i him).mono hs, (hb i him).mono hs⟩
  refine ⟨?_, ?_⟩
  · rw [Circuit.ops_mapVec]
    exact hmap.1
  · intro i hi
    have hget : ((Circuit.mapVec xs fun pq => select (H := H) cab.1 pq.1 pq.2).output n)[i] =
        ((Circuit.mapList xs.toList fun pq => select (H := H) cab.1 pq.1 pq.2).output n)[i]'(by
          rw [Circuit.length_output_mapList]; simpa using hi) := by
      simp [← Circuit.toList_output_mapVec]
    have hsz : (Circuit.mapVec xs fun pq => select (H := H) cab.1 pq.1 pq.2).size n =
        (Circuit.mapList xs.toList fun pq => select (H := H) cab.1 pq.1 pq.2).size n := by
      simp [Circuit.size, Circuit.ops_mapVec]
    rw [hget, hsz]
    exact hmap.2 i (by rw [Circuit.length_output_mapList]; simpa using hi)

theorem selectLimbs_causal {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := Triple Single (Limbs k) (Limbs k)) (Out := Limbs k)
      (fun cab => selectLimbs cab.1 cab.2.1 cab.2.2) := by
  intro n cab hcab
  simp only [selectLimbs, allWires_both, allWires_single, allWires_limbs, opsCausal_scope,
    output_scope, size_scope] at hcab ⊢
  refine causal_bind_vec (Q := fun m out => AllWires.all (Lin.auxBelow m) out)
    (selectVec_causal (F := F) (H := H) n (cab.1, (cab.2.1.limbs, cab.2.2.limbs)) hcab)
    fun m1 limbs _ hlimbs => ?_
  simpa [allWires_limbs] using hlimbs

theorem selectCycleRelaxedWith_causal {arity k : Nat}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) →
      Circuit F H (CurvePoint (Lin F))}
    {selectLimbs' : Both Single (Both (Limbs k) (Limbs k)) (Lin F) →
      Circuit F H (Limbs k (Lin F))}
    (hpt : GadgetCausal (In := Both Single (Both CurvePoint CurvePoint)) (Out := CurvePoint)
      selectPt')
    (hlimbs : GadgetCausal (In := Both Single (Both (Limbs k) (Limbs k))) (Out := Limbs k)
      selectLimbs') :
    GadgetCausal
      (In := Triple Single (CycleRelaxedR1CSInstance arity k) (CycleRelaxedR1CSInstance arity k))
      (Out := CycleRelaxedR1CSInstance arity k)
      (fun cab => selectCycleRelaxedWith selectPt' selectLimbs' cab.1 cab.2.1 cab.2.2) := by
  intro n cab hcab
  simp only [selectCycleRelaxedWith, allWires_both, allWires_single, allWires_cycleRelaxedR1CS,
    opsCausal_scope, output_scope, size_scope] at hcab ⊢
  obtain ⟨hcond, ⟨hW1, hE1, hu1, hx1⟩, ⟨hW2, hE2, hu2, hx2⟩⟩ := hcab
  let Qout : Nat → CycleRelaxedR1CSInstance arity k (Lin F) → Prop :=
    fun m out => AllWires.all (Lin.auxBelow m) out
  refine causal_bind (P := fun m p => AllWires.all (Lin.auxBelow m) p) (Q := Qout)
    (hpt n (cab.1, (cab.2.1.commW, cab.2.2.commW)) ⟨hcond, hW1, hW2⟩)
    fun m1 commW hm01 hcommW => ?_
  refine causal_bind (P := fun m p => AllWires.all (Lin.auxBelow m) p) (Q := Qout)
    (hpt m1 (cab.1, (cab.2.1.commE, cab.2.2.commE))
      ⟨hcond.mono hm01, curvePoint_auxBelow_mono hE1 hm01, curvePoint_auxBelow_mono hE2 hm01⟩)
    fun m2 commE hm12 hcommE => ?_
  have hm02 : n ≤ m2 := Nat.le_trans hm01 hm12
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m2 (cab.1, (cab.2.1.u, cab.2.2.u))
      ⟨hcond.mono hm02, hu1.mono hm02, hu2.mono hm02⟩)
    fun m3 u hm23 hu => ?_
  have hm03 : n ≤ m3 := Nat.le_trans hm02 hm23
  have hm13 : m1 ≤ m3 := Nat.le_trans hm12 hm23
  let xs : Vector (Limbs k (Lin F) × Limbs k (Lin F)) arity :=
    Vector.ofFn fun j : Fin arity => (cab.2.1.x[j], cab.2.2.x[j])
  have hmap := mapList_causal_limbs m3 xs.toList (fun pq => selectLimbs' (cab.1, pq))
    fun pq hpq s hs => by
      rw [List.mem_iff_getElem] at hpq
      obtain ⟨j, hj, rfl⟩ := hpq
      have hja : j < arity := by simpa using hj
      have hget : xs.toList[j] = (cab.2.1.x[j], cab.2.2.x[j]) := by simp [xs]
      rw [hget]
      have hm0s : n ≤ s := Nat.le_trans hm03 hs
      exact hlimbs s (cab.1, (cab.2.1.x[j], cab.2.2.x[j]))
        ⟨hcond.mono hm0s, limbs_mono (hx1 j hja) hm0s, limbs_mono (hx2 j hja) hm0s⟩
  have hvec : OpsCausal m3 ((Circuit.mapVec xs fun pq => selectLimbs' (cab.1, pq)).ops m3) ∧
      AllWires.all (T := VecOf (Limbs k) arity)
        (Lin.auxBelow (m3 + (Circuit.mapVec xs fun pq => selectLimbs' (cab.1, pq)).size m3))
        ((Circuit.mapVec xs fun pq => selectLimbs' (cab.1, pq)).output m3) := by
    refine ⟨?_, ?_⟩
    · rw [Circuit.ops_mapVec]
      exact hmap.1
    · intro j hj
      have hget : ((Circuit.mapVec xs fun pq => selectLimbs' (cab.1, pq)).output m3)[j] =
          ((Circuit.mapList xs.toList fun pq => selectLimbs' (cab.1, pq)).output m3)[j]'(by
            rw [Circuit.length_output_mapList]; simpa using hj) := by
        simp [← Circuit.toList_output_mapVec]
      have hsz : (Circuit.mapVec xs fun pq => selectLimbs' (cab.1, pq)).size m3 =
          (Circuit.mapList xs.toList fun pq => selectLimbs' (cab.1, pq)).size m3 := by
        simp [Circuit.size, Circuit.ops_mapVec]
      rw [hget, hsz]
      exact hmap.2 j (by rw [Circuit.length_output_mapList]; simpa using hj)
  refine causal_bind (P := fun m v => AllWires.all (T := VecOf (Limbs k) arity) (Lin.auxBelow m) v)
    (Q := Qout) hvec fun m4 x hm34 hx => ?_
  have hm14 : m1 ≤ m4 := Nat.le_trans hm13 hm34
  have hm24 : m2 ≤ m4 := Nat.le_trans hm23 hm34
  simp only [opsCausal_pure, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, true_and,
    Qout, allWires_cycleRelaxedR1CS]
  exact ⟨curvePoint_auxBelow_mono hcommW hm14, curvePoint_auxBelow_mono hcommE hm24,
    hu.mono hm34, hx⟩

theorem selectCycleRelaxed_causal {arity k : Nat} :
    GadgetCausal (F := F) (H := H)
      (In := Triple Single (CycleRelaxedR1CSInstance arity k) (CycleRelaxedR1CSInstance arity k))
      (Out := CycleRelaxedR1CSInstance arity k)
      (fun cab => selectCycleRelaxed cab.1 cab.2.1 cab.2.2) :=
  selectCycleRelaxedWith_causal selectPointIn_causal selectLimbs_causal

/-! ### IVC state hash and native-to-limbs bridge -/

theorem ivcStateHashFullGadgetWith_causal {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : GadgetCausal (In := Vec (rate + 1)) (Out := Vec (rate + 1)) perm') :
    GadgetCausal (In := IVCStateHashInput stateArity ioArity k) (Out := Single)
      (ivcStateHashFullGadgetWith hr perm') := by
  intro n inp hinp
  simp only [ivcStateHashFullGadgetWith, allWires_ivcStateHashInput, allWires_cycleRelaxedR1CS,
    allWires_single, opsCausal_scope, output_scope, size_scope] at hinp ⊢
  obtain ⟨hpp, hi, hz0, hzi, ⟨hW, hE, hu, hx⟩, hrSalt⟩ := hinp
  let Qst : Nat → TranscriptState rate (Lin F) → Prop :=
    fun m st => AllWires.all (Lin.auxBelow m) st
  let Qout : Nat → Lin F → Prop := fun m w => w.auxBelow m
  set absorbed := ivcStateHashAbsorbCount stateArity ioArity k
  have hst0 : Qst n (Transcript.initPatternLin (F := F) (rate := rate)
      (DomainTag.novaIVCStateIOPattern absorbed) DomainTag.novaIVCStateDomainSep) :=
    Transcript.initPatternLin_auxBelow n _ _
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbFieldGadgetWith_causal hr hperm n
      (Transcript.initPatternLin (DomainTag.novaIVCStateIOPattern absorbed)
        DomainTag.novaIVCStateDomainSep, inp.ppDigest) ⟨hst0, hpp⟩)
    fun m1 st1 hm01 hst1 => ?_
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbFieldGadgetWith_causal hr hperm m1 (st1, inp.i) ⟨hst1, hi.mono hm01⟩)
    fun m2 st2 hm12 hst2 => ?_
  have hm02 : n ≤ m2 := Nat.le_trans hm01 hm12
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbFieldsGadgetWith_causal hr hperm m2 (st2, inp.z0.toList)
      ⟨hst2, vecToList_auxBelow fun j hj => (hz0 j hj).mono hm02⟩)
    fun m3 st3 hm23 hst3 => ?_
  have hm03 : n ≤ m3 := Nat.le_trans hm02 hm23
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbFieldsGadgetWith_causal hr hperm m3 (st3, inp.zi.toList)
      ⟨hst3, vecToList_auxBelow fun j hj => (hzi j hj).mono hm03⟩)
    fun m4 st4 hm34 hst4 => ?_
  have hm04 : n ≤ m4 := Nat.le_trans hm03 hm34
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbPointGadgetWith_causal hr hperm m4 (st4, inp.U.commW)
      ⟨hst4, curvePoint_auxBelow_mono hW hm04⟩)
    fun m5 st5 hm45 hst5 => ?_
  have hm05 : n ≤ m5 := Nat.le_trans hm04 hm45
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbPointGadgetWith_causal hr hperm m5 (st5, inp.U.commE)
      ⟨hst5, curvePoint_auxBelow_mono hE hm05⟩)
    fun m6 st6 hm56 hst6 => ?_
  have hm06 : n ≤ m6 := Nat.le_trans hm05 hm56
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbFieldGadgetWith_causal hr hperm m6 (st6, inp.U.u)
      ⟨hst6, hu.mono hm06⟩)
    fun m7 st7 hm67 hst7 => ?_
  have hm07 : n ≤ m7 := Nat.le_trans hm06 hm67
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbFieldsGadgetWith_causal hr hperm m7 (st7, limbsVecFlat inp.U.x)
      ⟨hst7, limbsVecFlat_auxBelow fun j hj => limbs_mono (hx j hj) hm07⟩)
    fun m8 st8 hm78 hst8 => ?_
  have hm08 : n ≤ m8 := Nat.le_trans hm07 hm78
  refine causal_bind (P := Qst) (Q := Qout)
    (Transcript.absorbFieldGadgetWith_causal hr hperm m8 (st8, inp.r)
      ⟨hst8, hrSalt.mono hm08⟩)
    fun m9 st9 _ hst9 => ?_
  refine causal_bind (P := fun m p => p.1.auxBelow m ∧ AllWires.all (Lin.auxBelow m) p.2)
    (Q := Qout)
    (Transcript.squeezeFieldGadgetWith_causal hr hperm m9 st9 hst9)
    fun m10 sqOut _ hsq => ?_
  simpa [Qout] using hsq.1

theorem ivcStateHashGadgetWith_causal {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (w fullBits hashBits : Nat) (hle : hashBits ≤ fullBits)
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    (hperm : GadgetCausal (In := Vec (rate + 1)) (Out := Vec (rate + 1)) perm')
    (hbits : GadgetCausal (In := Single) (Out := Vec fullBits) toBitsStrict')
    (hlimbs : GadgetCausal (In := Vec (k * w)) (Out := Limbs k) limbsOfBits') :
    GadgetCausal (In := IVCStateHashInput stateArity ioArity k) (Out := IVCHashOut k)
      (ivcStateHashGadgetWith hr w fullBits hashBits hle perm' toBitsStrict' limbsOfBits') := by
  intro n inp hinp
  simp only [ivcStateHashGadgetWith, opsCausal_scope, output_scope, size_scope,
    opsCausal_bind_guard, output_bind_guard, size_bind_guard]
  let Qout : Nat → IVCHashOut k (Lin F) → Prop :=
    fun m out => AllWires.all (Lin.auxBelow m) out
  refine causal_bind_lin (Q := Qout)
    (ivcStateHashFullGadgetWith_causal hr hperm n inp hinp)
    fun m1 hFull _ hhFull => ?_
  refine causal_bind_vec (Q := Qout)
    (hbits m1 hFull hhFull)
    fun m2 hAllBits _ hhAll => ?_
  let hBits : Vector (Lin F) hashBits :=
    Vector.ofFn fun i : Fin hashBits => hAllBits[i.val]'(Nat.lt_of_lt_of_le i.isLt hle)
  have hhBits : ∀ (i : Nat) (hi : i < hashBits), hBits[i].auxBelow m2 := by
    intro i hi
    simp only [hBits, Vector.getElem_ofFn]
    exact hhAll i (Nat.lt_of_lt_of_le hi hle)
  refine causal_bind_lin (Q := Qout)
    (materialize_causal (F := F) (H := H) "ivc state hash native" m2 (fromBitsLin hBits)
      (fromBitsLin_auxBelow hhBits))
    fun m3 hNative hm23 hhNative => ?_
  let padded : Vector (Lin F) (k * w) :=
    Vector.ofFn fun i : Fin (k * w) => if h : i.val < hashBits then hBits[i.val] else 0
  have hpadded : AllWires.all (T := Vec (k * w)) (Lin.auxBelow m3) padded := by
    intro i hi
    simp only [padded, Vector.getElem_ofFn, allWires_single]
    split_ifs with hlt
    · exact (hhBits i hlt).mono hm23
    · trivial
  refine causal_bind (P := fun m l => AllWires.all (Lin.auxBelow m) l) (Q := Qout)
    (hlimbs m3 padded hpadded)
    fun m4 hLimbs hm34 hhLimbs => ?_
  simp only [opsCausal_pure, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, true_and,
    Qout, allWires_ivcHashOut]
  exact ⟨hhNative.mono hm34, hhLimbs⟩

theorem ivcStateHashCompact_causal {stateArity ioArity rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) :
    GadgetCausal (F := F) (H := H) (In := IVCStateHashInput stateArity ioArity 4)
      (Out := IVCHashOut 4)
      (ivcStateHashCompact hr params) :=
  ivcStateHashGadgetWith_causal hr 64 255 novaHashBits (by decide)
    (poseidonPermCompactGadget_causal params)
    (toBitsCanonicalFast_causal 255)
    (limbsOfBits_causal 4 64)

theorem assertNativeMatchesLimbsWith_causal (w hashBits : Nat) {k : Nat}
    {toBits' : Lin F → Circuit F H (Vector (Lin F) hashBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    (htb : GadgetCausal (In := Single) (Out := Vec hashBits) toBits')
    (hlob : GadgetCausal (In := Vec (k * w)) (Out := Limbs k) limbsOfBits') :
    GadgetCausal (In := Both Single (Limbs k)) (Out := UnitShape)
      (assertNativeMatchesLimbsWith w hashBits toBits' limbsOfBits') := by
  intro n xl hxl
  simp only [assertNativeMatchesLimbsWith, allWires_both, allWires_single, allWires_const,
    opsCausal_scope, output_scope, size_scope, opsCausal_bind_guard, output_bind_guard,
    size_bind_guard] at hxl ⊢
  refine causal_bind_vec (Q := fun _ _ => True)
    (htb n xl.1 hxl.1)
    fun m1 bits hm01 hbits => ?_
  let padded : Vector (Lin F) (k * w) :=
    Vector.ofFn fun i : Fin (k * w) => if h : i.val < hashBits then bits[i.val] else 0
  have hpadded : AllWires.all (T := Vec (k * w)) (Lin.auxBelow m1) padded := by
    intro i hi
    simp only [padded, Vector.getElem_ofFn, allWires_single]
    split_ifs with hlt
    · exact hbits i hlt
    · trivial
  refine causal_bind (P := fun m l => AllWires.all (Lin.auxBelow m) l) (Q := fun _ _ => True)
    (hlob m1 padded hpadded)
    fun m2 fromX hm12 hfromX => ?_
  have hm02 : n ≤ m2 := Nat.le_trans hm01 hm12
  exact assertLimbsEq_causal (F := F) (H := H) m2 (fromX, xl.2) ⟨hfromX, limbs_mono hxl.2 hm02⟩

theorem assertNativeMatchesLimbs_causal (w hashBits : Nat) {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := Both Single (Limbs k)) (Out := UnitShape)
      (fun xl => assertNativeMatchesLimbs w hashBits xl.1 xl.2) :=
  assertNativeMatchesLimbsWith_causal w hashBits (toBits_causal hashBits) (limbsOfBits_causal k w)

end Causality

/-! ## Bundled Verification (`Verified` / `AssertSpec.Verified`) -/

section Verified

variable {F H : Type} [FieldModel F]

theorem condAssertEq_verified (label : String := "") :
    (condAssertEqSpec (F := F) (H := H)).Verified
      (fun cab => condAssertEq (H := H) cab.1 cab.2.1 cab.2.2 label) :=
  ⟨condAssertEq_implements label, condAssertEq_causal label⟩

theorem condAssertVecEq_verified {m : Nat} :
    (condAssertVecEqSpec (F := F) (H := H) (m := m)).Verified
      (fun cab => condAssertVecEq (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨condAssertVecEq_implements, condAssertVecEq_causal⟩

theorem condAssertLimbsEq_verified {k : Nat} :
    (condAssertLimbsEqSpec (F := F) (H := H) (k := k)).Verified
      (fun cab => condAssertLimbsEq (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨condAssertLimbsEq_implements, condAssertLimbsEq_causal⟩

theorem condAssertCurvePointEq_verified :
    (condAssertCurvePointEqSpec (F := F) (H := H)).Verified
      (fun cpq => condAssertCurvePointEq (H := H) cpq.1 cpq.2.1 cpq.2.2) :=
  ⟨condAssertCurvePointEq_implements, condAssertCurvePointEq_causal⟩

theorem condAssertCycleRelaxedEq_verified {arity k : Nat} :
    (condAssertCycleRelaxedEqSpec (F := F) (H := H) (arity := arity) (k := k)).Verified
      (fun cuu => condAssertCycleRelaxedEq (H := H) cuu.1 cuu.2.1 cuu.2.2) :=
  ⟨condAssertCycleRelaxedEq_implements, condAssertCycleRelaxedEq_causal⟩

theorem assertVecEq_verified {m : Nat} :
    (assertVecEqSpec (F := F) (H := H) (m := m)).Verified
      (fun ab => assertVecEq (H := H) ab.1 ab.2) :=
  ⟨assertVecEq_implements, assertVecEq_causal⟩

theorem assertCurvePointEq_verified :
    (assertCurvePointEqSpec (F := F) (H := H)).Verified
      (fun pq => assertCurvePointEq (H := H) pq.1 pq.2) :=
  ⟨assertCurvePointEq_implements, assertCurvePointEq_causal⟩

theorem assertCycleRelaxedEq_verified {arity k : Nat} :
    (assertCycleRelaxedEqSpec (F := F) (H := H) (arity := arity) (k := k)).Verified
      (fun uu => assertCycleRelaxedEq (H := H) uu.1 uu.2) :=
  ⟨assertCycleRelaxedEq_implements, assertCycleRelaxedEq_causal⟩

theorem selectVec_verified {m : Nat} :
    (selectVecSpec (F := F) (H := H) (m := m)).Verified
      (fun cab => selectVec (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨selectVec_implements, selectVec_causal⟩

theorem selectLimbs_verified {k : Nat} :
    (selectLimbsSpec (F := F) (H := H) (k := k)).Verified
      (fun cab => selectLimbs (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨selectLimbs_implements, selectLimbs_causal⟩

theorem selectCycleRelaxedWith_verified {arity k : Nat}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) →
      Circuit F H (CurvePoint (Lin F))}
    {selectLimbs' : Both Single (Both (Limbs k) (Limbs k)) (Lin F) →
      Circuit F H (Limbs k (Lin F))}
    (hpt : (selectPointSpec (F := F) (H := H)).Verified selectPt')
    (hlimbs : (selectLimbsSpec (F := F) (H := H) (k := k)).Verified selectLimbs') :
    (selectCycleRelaxedSpec (F := F) (H := H) (arity := arity) (k := k)).Verified
      (fun cab => selectCycleRelaxedWith selectPt' selectLimbs' cab.1 cab.2.1 cab.2.2) :=
  ⟨selectCycleRelaxedWith_implements hpt.implements hlimbs.implements,
   selectCycleRelaxedWith_causal hpt.causal hlimbs.causal⟩

theorem selectCycleRelaxed_verified {arity k : Nat} :
    (selectCycleRelaxedSpec (F := F) (H := H) (arity := arity) (k := k)).Verified
      (fun cab => selectCycleRelaxed (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨selectCycleRelaxed_implements, selectCycleRelaxed_causal⟩

theorem ivcStateHashFullGadgetWith_verified {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).Verified perm') :
    (ivcStateHashFullSpec (F := F) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := k) hr nativePerm).Verified
      (ivcStateHashFullGadgetWith hr perm') :=
  ⟨ivcStateHashFullGadgetWith_implements hr hperm.implements,
   ivcStateHashFullGadgetWith_causal hr hperm.causal⟩

theorem ivcStateHashGadgetWith_verified {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (w fullBits hashBits : Nat) (hle : hashBits ≤ fullBits)
    (hkw : hashBits ≤ k * w)
    (hhb : 2 ^ hashBits ≤ FieldModel.modulus F)
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).Verified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).Verified
      (Out := Vec fullBits) toBitsStrict')
    (hlimbs : (limbsOfBitsSpec (F := F) (H := H) k w).Verified limbsOfBits') :
    (ivcStateHashSpec (F := F) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := k) hr nativePerm w hashBits).Verified
      (ivcStateHashGadgetWith hr w fullBits hashBits hle perm' toBitsStrict' limbsOfBits') :=
  ⟨ivcStateHashGadgetWith_implements hr w fullBits hashBits hle hkw hhb hw
      hperm.implements hbits.implements hlimbs.implements,
   ivcStateHashGadgetWith_causal hr w fullBits hashBits hle
      hperm.causal hbits.causal hlimbs.causal⟩

theorem ivcStateHashCompact_verified {stateArity ioArity rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1))
    (hFull : FieldModel.modulus F ≤ 2 ^ 255)
    (h250 : 2 ^ novaHashBits ≤ FieldModel.modulus F) :
    (ivcStateHashSpec (F := F) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := 4) hr (poseidonPerm params) 64 novaHashBits).Verified
      (ivcStateHashCompact (F := F) (H := H) hr params) :=
  ⟨ivcStateHashCompact_implements hr params hFull h250,
   ivcStateHashCompact_causal hr params⟩

theorem assertNativeMatchesLimbsWith_verified (w hashBits : Nat) {k : Nat}
    (hkw : hashBits ≤ k * w)
    (hhb : 2 ^ hashBits ≤ FieldModel.modulus F)
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    {toBits' : Lin F → Circuit F H (Vector (Lin F) hashBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    (htb : (toBitsSpec (F := F) (H := H) hashBits).Verified (Out := Vec hashBits) toBits')
    (hlob : (limbsOfBitsSpec (F := F) (H := H) k w).Verified limbsOfBits') :
    (assertNativeMatchesLimbsSpec (F := F) (H := H) (k := k) w hashBits).Verified
      (assertNativeMatchesLimbsWith w hashBits toBits' limbsOfBits') :=
  ⟨assertNativeMatchesLimbsWith_implements w hashBits hkw hhb hw htb.implements hlob.implements,
   assertNativeMatchesLimbsWith_causal w hashBits htb.causal hlob.causal⟩

theorem assertNativeMatchesLimbs_verified (w hashBits : Nat) {k : Nat}
    (hkw : hashBits ≤ k * w)
    (hhb : 2 ^ hashBits ≤ FieldModel.modulus F)
    (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertNativeMatchesLimbsSpec (F := F) (H := H) (k := k) w hashBits).Verified
      (fun xl => assertNativeMatchesLimbs (H := H) w hashBits xl.1 xl.2) :=
  ⟨assertNativeMatchesLimbs_implements w hashBits hkw hhb hw,
   assertNativeMatchesLimbs_causal w hashBits⟩

end Verified

end Lurk
