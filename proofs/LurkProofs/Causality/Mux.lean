module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Causality.Bool
public import LurkProofs.Gadgets.Mux

/-!
# Witness causality and `Verified` bundles for mux/one-hot gadgets (`Lurk/Gadgets/Mux.lean`)

Proves `GadgetCausal` and `Verified` / `AssertSpec.Verified` for:
`select2`, `mux2`, `mux2Const`, `assertSumOne`, `assertListBool`, `assertOneHotStrict`,
`caseSelect`, `caseSelectVec`, `caseSelectOneHot`, and `caseSelectOneHotVec`.
-/

@[expose] public section

namespace Lurk

/-! ## Causality (`GadgetCausal`) -/

section Causality

variable {F H : Type} [PrimeField F]

theorem select2_causal_wires (n : Nat) (s0 s1 c0 c1 c2 c3 : Lin F)
    (hs0 : s0.auxBelow n) (hs1 : s1.auxBelow n)
    (hc0 : c0.auxBelow n) (hc1 : c1.auxBelow n)
    (hc2 : c2.auxBelow n) (hc3 : c3.auxBelow n) :
    OpsCausal n ((select2 (H := H) s0 s1 c0 c1 c2 c3).ops n) ∧
      ((select2 (H := H) s0 s1 c0 c1 c2 c3).output n).auxBelow
        (n + (select2 (H := H) s0 s1 c0 c1 c2 c3).size n) := by
  simp only [select2, opsCausal_scope, output_scope, size_scope]
  have hlo := select_causal (F := F) (H := H) n (s0, c1, c0) ⟨hs0, hc1, hc0⟩
  refine causal_bind_lin (Q := fun m (w : Lin F) => w.auxBelow m) hlo fun m1 lo hm1 hlo' => ?_
  have hhi := select_causal (F := F) (H := H) m1 (s0, c3, c2)
    ⟨hs0.mono hm1, hc3.mono hm1, hc2.mono hm1⟩
  refine causal_bind_lin (Q := fun m (w : Lin F) => w.auxBelow m) hhi fun m2 hi hm2 hhi' => ?_
  exact select_causal (F := F) (H := H) m2 (s1, hi, lo)
    ⟨(hs1.mono hm1).mono hm2, hhi', hlo'.mono hm2⟩

theorem select2_causal :
    GadgetCausal (F := F) (H := H)
      (In := Both Pair (Quad Single Single Single Single)) (Out := Single)
      (fun x => select2 x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  intro n x hx
  simp only [allWires_both, allWires_single] at hx
  exact select2_causal_wires n x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
    hx.1.1 hx.1.2 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2

theorem mux2_causal :
    GadgetCausal (F := F) (H := H) (In := Both Pair (Vec 4)) (Out := Single)
      (fun input => mux2 input.1.1 input.1.2 input.2) := by
  intro n input hinput
  simp only [mux2, allWires_both, allWires_single, allWires_vecOf] at hinput ⊢
  exact select2_causal_wires n input.1.1 input.1.2
    input.2[0] input.2[1] input.2[2] input.2[3]
    hinput.1.1 hinput.1.2
    (hinput.2 0 (by omega)) (hinput.2 1 (by omega))
    (hinput.2 2 (by omega)) (hinput.2 3 (by omega))

theorem mux2Const_causal (c0 c1 c2 c3 : F) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun s => mux2Const s.1 s.2 c0 c1 c2 c3) := by
  intro n s hs
  simp only [mux2Const, allWires_both, allWires_single, opsCausal_scope,
    output_scope, size_scope] at hs ⊢
  have hmul := mul_causal (F := F) (H := H) n s hs
  refine causal_bind_lin (Q := fun m (w : Lin F) => w.auxBelow m) hmul fun m s01 hm hs01 => ?_
  refine ⟨by simp, ?_⟩
  simpa using ⟨⟨hs.1.mono hm, hs.2.mono hm⟩, hs01⟩

theorem assertSumOne_causal :
    GadgetCausal (F := F) (H := H) (In := ListOf Single) (Out := UnitShape) assertSumOne := by
  intro n conds _
  simp [assertSumOne, assertEq]

theorem assertListBool_causal :
    GadgetCausal (F := F) (H := H) (In := ListOf Single) (Out := UnitShape) assertListBool := by
  intro n xs _
  refine ⟨?_, trivial⟩
  simp only [assertListBool, opsCausal_scope]
  exact opsCausal_forList n xs (fun x => assertBool x "selector is boolean")
    fun _ _ _ _ => by simp [assertBool]

theorem assertOneHotStrict_causal :
    GadgetCausal (F := F) (H := H) (In := ListOf Single) (Out := UnitShape)
      assertOneHotStrict := by
  intro n conds hconds
  simp only [assertOneHotStrict, opsCausal_scope, output_scope, size_scope,
    opsCausal_bind_guard, output_bind_guard, size_bind_guard]
  have hlist := assertListBool_causal (F := F) (H := H) n conds hconds
  refine ⟨?_, trivial⟩
  simp [assertEq, hlist.1]

private theorem caseSelectAux_causal :
    ∀ (cases : List (Lin F × Lin F)) (acc : Lin F) (n : Nat),
      acc.auxBelow n →
      (∀ p ∈ cases, p.1.auxBelow n ∧ p.2.auxBelow n) →
      OpsCausal n ((caseSelectAux (H := H) acc cases).ops n) ∧
        ((caseSelectAux (H := H) acc cases).output n).auxBelow
          (n + (caseSelectAux (H := H) acc cases).size n)
  | [], acc, n, hacc, _ => by
      simpa [caseSelectAux] using hacc
  | [(c, v)], acc, n, hacc, hcases => by
      have hcv := hcases (c, v) (List.mem_cons_self ..)
      simp only [caseSelectAux]
      refine ⟨?_, ?_⟩
      · simp only [opsCausal_bind, opsCausal_alloc_circuit, opsCausal_enforce_circuit,
          opsCausal_pure, and_true]
        exact GenCausal.of_lin₃_map (fun _ a cv1 cv2 => a + cv1 * cv2) hacc hcv.1 hcv.2
      · simp
  | (c, v) :: p2 :: rest, acc, n, hacc, hcases => by
      have hcv := hcases (c, v) (List.mem_cons_self ..)
      have hrest : ∀ q ∈ (p2 :: rest), q.1.auxBelow n ∧ q.2.auxBelow n :=
        fun q hq => hcases q (List.mem_cons_of_mem _ hq)
      simp only [caseSelectAux]
      have hmul := mul_causal (F := F) (H := H) n (c, v) ⟨hcv.1, hcv.2⟩
      refine causal_bind_lin (Q := fun m (w : Lin F) => w.auxBelow m) hmul fun m t hm ht => ?_
      exact caseSelectAux_causal (p2 :: rest) (acc + t) m ⟨hacc.mono hm, ht⟩
        (fun q hq => ⟨(hrest q hq).1.mono hm, (hrest q hq).2.mono hm⟩)

theorem caseSelect_causal :
    GadgetCausal (F := F) (H := H) (In := ListOf Pair) (Out := Single) caseSelect := by
  intro n cases hcases
  simp only [caseSelect, allWires_listOf, opsCausal_scope,
    output_scope, size_scope] at hcases ⊢
  exact caseSelectAux_causal cases 0 n trivial hcases

theorem caseSelectVec_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := VecOf Pair k) (Out := Single)
      (fun cases => caseSelectVec cases) := by
  intro n cases hcases
  simp only [allWires_vecOf] at hcases
  refine caseSelect_causal (F := F) (H := H) n cases.toList ?_
  intro p hp
  rw [List.mem_iff_getElem] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  have hik : i < k := by simpa using hi
  simpa using hcases i hik

theorem caseSelectOneHot_causal :
    GadgetCausal (F := F) (H := H) (In := ListOf Pair) (Out := Single) caseSelectOneHot := by
  intro n cases hcases
  cases cases with
  | nil => simp [caseSelectOneHot]
  | cons p0 rest =>
      simp only [caseSelectOneHot, allWires_listOf, List.mem_cons,
        forall_eq_or_imp, opsCausal_scope, output_scope, size_scope] at hcases ⊢
      refine caseSelectAux_causal (rest.map fun (c, v) => (c, v - p0.2)) p0.2 n hcases.1.2 ?_
      intro q hq
      simp only [List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact ⟨(hcases.2 p hp).1, ⟨(hcases.2 p hp).2, hcases.1.2⟩⟩

theorem caseSelectOneHotVec_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := VecOf Pair k) (Out := Single)
      (fun cases => caseSelectOneHotVec cases) := by
  intro n cases hcases
  simp only [allWires_vecOf] at hcases
  refine caseSelectOneHot_causal (F := F) (H := H) n cases.toList ?_
  intro p hp
  rw [List.mem_iff_getElem] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  have hik : i < k := by simpa using hi
  simpa using hcases i hik

end Causality

/-! ## Bundled verification (`Verified` / `AssertSpec.Verified`) -/

section Verified

variable {F H : Type} [FieldModel F]

theorem mux2_verified :
    (mux2Spec (F := F) (H := H)).Verified
      (fun input => mux2 (H := H) input.1.1 input.1.2 input.2) :=
  ⟨mux2_implements, mux2_causal⟩

theorem mux2Const_verified (c0 c1 c2 c3 : F) :
    (mux2ConstSpec (F := F) (H := H) c0 c1 c2 c3).Verified
      (fun s => mux2Const (H := H) s.1 s.2 c0 c1 c2 c3) :=
  ⟨mux2Const_implements c0 c1 c2 c3, mux2Const_causal c0 c1 c2 c3⟩

theorem assertSumOne_verified :
    (assertSumOneSpec (F := F) (H := H)).Verified (assertSumOne (H := H)) :=
  ⟨assertSumOne_implements, assertSumOne_causal⟩

theorem assertListBool_verified :
    (assertListBoolSpec (F := F) (H := H)).Verified (assertListBool (H := H)) :=
  ⟨assertListBool_implements, assertListBool_causal⟩

theorem assertOneHotStrict_verified :
    (assertOneHotStrictSpec (F := F) (H := H)).Verified (assertOneHotStrict (H := H)) :=
  ⟨assertOneHotStrict_implements, assertOneHotStrict_causal⟩

theorem caseSelect_verified :
    (caseSelectSpec (F := F) (H := H)).Verified (caseSelect (H := H)) :=
  ⟨caseSelect_implements, caseSelect_causal⟩

theorem caseSelectOneHot_verified :
    (caseSelectOneHotSpec (F := F) (H := H)).Verified (caseSelectOneHot (H := H)) :=
  ⟨caseSelectOneHot_implements, caseSelectOneHot_causal⟩

end Verified

end Lurk
