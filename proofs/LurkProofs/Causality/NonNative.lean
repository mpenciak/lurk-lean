module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Causality.Bits
public import LurkProofs.Gadgets.NonNative

/-!
# Witness causality and `Verified` bundles for non-native arithmetic (`Lurk/Gadgets/NonNative.lean`)

Proves `GadgetCausal` and `Verified` / `AssertSpec.Verified` for:
`assertRangeBits`, `assertLimbsRange`, `assertLimbsEq`, `assertLimbsLessThanConst`,
`assertLimbsCanonical`, `limbsOfBits`, `limbsToFieldGadget`, `fieldToLimbs`, `limbsAdd`,
`limbsMul`, `limbsReduceWith`, `limbsReduce`, `limbsAddModWith`, `limbsAddMod`,
`limbsMulModLazyWith`, `limbsMulModLazy`, `limbsMulModWith`, `limbsMulMod`,
`limbsMulAddModWith`, and `limbsMulAddMod`.
-/

@[expose] public section

namespace Lurk

/-! ## Causality (`GadgetCausal`) -/

section Causality

variable {F H : Type} [PrimeField F]

private theorem evalShape_limbs_eq_of_agreeBelow {k m : Nat}
    {e₁ e₂ : Env F} (hagree : Env.AgreeBelow m e₁ e₂)
    {x : Limbs k (Lin F)} (hx : ∀ (i : Nat) (hi : i < k), x.limbs[i].auxBelow m) :
    evalShape (In := Limbs k) e₁ x = evalShape (In := Limbs k) e₂ x := by
  simp only [evalShape_limbs]
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_map]
  exact Lin.eval_eq_of_agreeBelow hagree (hx i hi)

private theorem genCausal_of_limbs {k n : Nat} {α : Type}
    (f : H → Limbs k F → α) {x : Limbs k (Lin F)}
    (hx : ∀ (i : Nat) (hi : i < k), x.limbs[i].auxBelow n) :
    GenCausal n (fun h env => f h (evalShape (In := Limbs k) env x)) :=
  fun _ _ _ hagree => by
    dsimp only
    rw [evalShape_limbs_eq_of_agreeBelow hagree hx]

private theorem genCausal_of_limbs₂ {k n : Nat} {α : Type}
    (f : H → Limbs k F → Limbs k F → α) {a b : Limbs k (Lin F)}
    (ha : ∀ (i : Nat) (hi : i < k), a.limbs[i].auxBelow n)
    (hb : ∀ (i : Nat) (hi : i < k), b.limbs[i].auxBelow n) :
    GenCausal n (fun h env =>
      f h (evalShape (In := Limbs k) env a) (evalShape (In := Limbs k) env b)) :=
  fun _ _ _ hagree => by
    dsimp only
    rw [evalShape_limbs_eq_of_agreeBelow hagree ha,
      evalShape_limbs_eq_of_agreeBelow hagree hb]

omit [PrimeField F] in
private def termAuxBelow (k : Nat) : Option Var × F → Prop
  | (none, _) => True
  | (some (.pub _), _) => True
  | (some (.aux i), _) => i < k

private theorem flattenTerms_auxBelow (k : Nat) (l : Lin F) (coef : F)
    (acc : List (Option Var × F))
    (hl : l.auxBelow k) (hacc : ∀ t ∈ acc, termAuxBelow k t) :
    ∀ t ∈ l.flattenTerms coef acc, termAuxBelow k t := by
  induction l generalizing coef acc with
  | var v =>
      intro t ht
      simp only [Lin.flattenTerms, List.mem_cons] at ht
      rcases ht with rfl | ht
      · cases v with
        | pub _ => trivial
        | aux _ => exact hl
      · exact hacc t ht
  | const _ =>
      intro t ht
      simp only [Lin.flattenTerms, List.mem_cons] at ht
      rcases ht with rfl | ht
      · trivial
      · exact hacc t ht
  | add a b iha ihb =>
      exact iha coef _ hl.1 (ihb coef acc hl.2 hacc)
  | sub a b iha ihb =>
      exact iha coef _ hl.1 (ihb (-coef) acc hl.2 hacc)
  | neg a iha =>
      exact iha (-coef) acc hl hacc
  | scale c a iha =>
      exact iha (coef * c) acc hl hacc

private theorem mergeSortedAux_auxBelow (k : Nat) (rest acc : List (Option Var × F))
    (hacc : ∀ t ∈ acc, termAuxBelow k t) (hrest : ∀ t ∈ rest, termAuxBelow k t) :
    ∀ t ∈ Lin.mergeSortedAux acc rest, termAuxBelow k t := by
  induction rest generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
      rcases hd with ⟨key, c⟩
      have hhd : termAuxBelow k (key, c) := hrest (key, c) (List.mem_cons_self ..)
      have htl : ∀ t ∈ tl, termAuxBelow k t := fun t ht => hrest t (List.mem_cons_of_mem _ ht)
      cases acc with
      | nil =>
          simp only [Lin.mergeSortedAux]
          split_ifs
          · exact ih [] hacc htl
          · exact ih [(key, c)] (by simpa using hhd) htl
      | cons hd' tail =>
          rcases hd' with ⟨key', c'⟩
          have hhd' : termAuxBelow k (key', c') := hacc (key', c') (List.mem_cons_self ..)
          have htail : ∀ t ∈ tail, termAuxBelow k t :=
            fun t ht => hacc t (List.mem_cons_of_mem _ ht)
          simp only [Lin.mergeSortedAux]
          split_ifs
          · exact ih tail htail htl
          · refine ih ((key', c' + c) :: tail) ?_ htl
            intro t ht
            simp only [List.mem_cons] at ht
            rcases ht with rfl | ht
            · cases key' with
              | none => trivial
              | some v => cases v <;> exact hhd'
            · exact htail t ht
          · exact ih ((key', c') :: tail) hacc htl
          · refine ih ((key, c) :: (key', c') :: tail) ?_ htl
            intro t ht
            simp only [List.mem_cons] at ht
            rcases ht with rfl | ht
            · exact hhd
            · exact hacc t (List.mem_cons.mpr ht)

private theorem termToLin_auxBelow (k : Nat) (t : Option Var × F) (ht : termAuxBelow k t) :
    (Lin.termToLin t).auxBelow k := by
  rcases t with ⟨key, c⟩
  cases key with
  | none => trivial
  | some v =>
      simp only [Lin.termToLin]
      split_ifs <;> cases v <;> exact ht

private theorem ofTerms_auxBelow (k : Nat) (ts : List (Option Var × F))
    (hts : ∀ t ∈ ts, termAuxBelow k t) :
    (Lin.ofTerms ts).auxBelow k := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
      have ht := termToLin_auxBelow k t (hts t (List.mem_cons_self ..))
      cases ts with
      | nil => exact ht
      | cons t' ts' =>
          exact ⟨ht, ih fun x hx => hts x (List.mem_cons_of_mem _ hx)⟩

private theorem lin_auxBelow_compact (k : Nat) {l : Lin F} (hl : l.auxBelow k) :
    l.compact.auxBelow k := by
  unfold Lin.compact
  apply ofTerms_auxBelow
  apply mergeSortedAux_auxBelow
  · intro t ht; cases ht
  · intro t ht
    have hmem := (List.mergeSort_perm _ _).subset ht
    exact flattenTerms_auxBelow k l 1 [] hl (fun _ h => by cases h) t hmem

omit [PrimeField F] in
private theorem limbsConst_auxBelow {k m : Nat} (c : Limbs k F) :
    AllWires.all (T := Limbs k) (Lin.auxBelow m) (limbsConst c) := by
  intro i hi
  simp [limbsConst]

private theorem limbsZeroExtend_auxBelow {k m : Nat} {x : Limbs k (Lin F)}
    (hx : ∀ (i : Nat) (hi : i < k), x.limbs[i].auxBelow m) :
    ∀ (i : Nat) (hi : i < 2 * k), (limbsZeroExtend x).limbs[i].auxBelow m := by
  intro i hi
  simp only [limbsZeroExtend, Vector.getElem_ofFn]
  split_ifs with hik
  · exact hx i hik
  · exact trivial

theorem assertRangeBits_causal (w : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := UnitShape) (assertRangeBits w) := by
  intro n x hx
  simp only [assertRangeBits, allWires_single, allWires_const, opsCausal_scope,
    opsCausal_bind, opsCausal_pure, and_true] at hx ⊢
  exact (toBits_causal (F := F) (H := H) w n x hx).1

theorem assertLimbsRange_causal (w : Nat) {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := Limbs k) (Out := UnitShape)
      (assertLimbsRange w) := by
  intro n x hx
  simp only [assertLimbsRange, allWires_limbs, allWires_const] at hx ⊢
  refine ⟨?_, trivial⟩
  simp only [opsCausal_scope]
  exact opsCausal_forVec n x.limbs (assertRangeBits w) fun i hi m hm =>
    (assertRangeBits_causal (F := F) (H := H) w m x.limbs[i] ((hx i hi).mono hm)).1

theorem assertLimbsEq_causal {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := Both (Limbs k) (Limbs k)) (Out := UnitShape)
      (fun ab => assertLimbsEq ab.1 ab.2) := by
  intro n ab _
  refine ⟨?_, trivial⟩
  simp only [assertLimbsEq, opsCausal_scope]
  exact opsCausal_forVec n (Vector.ofFn fun i : Fin k => (ab.1.limbs[i], ab.2.limbs[i]))
    (fun pq => assertEq pq.1 pq.2 "limb equality")
    fun _ _ _ _ => by simp [assertEq]

private theorem assertLimbsLessThanConstAux_causal (w : Nat) {k : Nat} (mLimbs : Limbs k F)
    (x : Limbs k (Lin F)) (m : Nat) (hm : m ≤ k) (n : Nat)
    (hx : ∀ (i : Nat) (hi : i < k), x.limbs[i].auxBelow n) :
    OpsCausal n ((assertLimbsLessThanConstAux (H := H) w mLimbs x m hm).ops n) ∧
      ∀ (lt : Lin F), (assertLimbsLessThanConstAux (H := H) w mLimbs x m hm).output n = some lt →
        lt.auxBelow (n + (assertLimbsLessThanConstAux (H := H) w mLimbs x m hm).size n) := by
  induction m generalizing n with
  | zero =>
      simp [assertLimbsLessThanConstAux]
  | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hm) n hx
      simp only [assertLimbsLessThanConstAux]
      let Popt : Nat → Option (Lin F) → Prop :=
        fun s res => ∀ (lt : Lin F), res = some lt → lt.auxBelow s
      refine causal_bind (P := Popt) (Q := Popt) hprev fun s prev hns hres => ?_
      have hxm : x.limbs[m].auxBelow s := (hx m hm).mono hns
      cases prev with
      | none =>
          by_cases hmVal : PrimeField.toNat mLimbs.limbs[m] = 0
          · simp only [hmVal, ↓reduceIte]
            refine ⟨by simp, fun lt h => ?_⟩
            simp at h
          · simp only [hmVal, ↓reduceIte]
            have htb := toBits_causal (F := F) (H := H) w s x.limbs[m] hxm
            refine causal_bind_vec (Q := Popt) htb fun s1 bits _ hbits => ?_
            have hlt := lessThanConst_causal (F := F) (H := H) w
              (PrimeField.toNat mLimbs.limbs[m]) s1 bits hbits
            refine causal_bind_lin (Q := Popt) hlt fun s2 ltHere _ hltHere => ?_
            refine ⟨by simp, fun lt h => ?_⟩
            simp only [Circuit.output_pure, Option.some.injEq] at h
            subst h
            simpa using hltHere
      | some prevLt =>
          have hprevLt : prevLt.auxBelow s := hres prevLt rfl
          have heq := isEqual_causal (F := F) (H := H) s
            (x.limbs[m], .const mLimbs.limbs[m]) ⟨hxm, trivial⟩
          refine causal_bind_lin (Q := Popt) heq fun s1 eqHere hs1 heq' => ?_
          have hand := boolAnd_causal (F := F) (H := H) s1
            (eqHere, prevLt) ⟨heq', hprevLt.mono hs1⟩
          refine causal_bind_lin (Q := Popt) hand fun s2 tieLt hs2 htie => ?_
          by_cases hmVal : PrimeField.toNat mLimbs.limbs[m] = 0
          · simp only [hmVal, ↓reduceIte]
            refine ⟨by simp, fun lt h => ?_⟩
            simp only [Circuit.output_pure, Option.some.injEq] at h
            subst h
            simpa using htie
          · simp only [hmVal, ↓reduceIte]
            have htb := toBits_causal (F := F) (H := H) w s2 x.limbs[m]
              ((hxm.mono hs1).mono hs2)
            refine causal_bind_vec (Q := Popt) htb fun s3 bits hs3 hbits => ?_
            have hlt := lessThanConst_causal (F := F) (H := H) w
              (PrimeField.toNat mLimbs.limbs[m]) s3 bits hbits
            refine causal_bind_lin (Q := Popt) hlt fun s4 ltHere hs4 hltHere => ?_
            have hor := boolOr_causal (F := F) (H := H) s4
              (ltHere, tieLt) ⟨hltHere, (htie.mono hs3).mono hs4⟩
            refine causal_bind_lin (Q := Popt) hor fun s5 r _ hr => ?_
            refine ⟨by simp, fun lt h => ?_⟩
            simp only [Circuit.output_pure, Option.some.injEq] at h
            subst h
            simpa using hr

theorem assertLimbsLessThanConst_causal (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Limbs k) (Out := UnitShape)
      (assertLimbsLessThanConst w mLimbs) := by
  intro n x hx
  simp only [assertLimbsLessThanConst, allWires_limbs, allWires_const, opsCausal_scope,
    output_scope, size_scope, opsCausal_bind_guard, output_bind_guard, size_bind_guard,
    and_true] at hx ⊢
  have haux := assertLimbsLessThanConstAux_causal (H := H) w mLimbs x k (Nat.le_refl k) n hx
  refine (causal_bind
    (P := fun s (res : Option (Lin F)) => ∀ (lt : Lin F), res = some lt → lt.auxBelow s)
    (Q := fun _ (_ : Unit) => True) haux fun s res _ _ => ?_).1
  cases res <;> simp [assertEq]

theorem assertLimbsCanonical_causal (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Limbs k) (Out := UnitShape)
      (assertLimbsCanonical w mLimbs) := by
  intro n x hx
  simp only [assertLimbsCanonical, allWires_limbs, allWires_const, opsCausal_scope,
    output_scope, size_scope] at hx ⊢
  have hr := assertLimbsRange_causal (F := F) (H := H) w n x hx
  refine causal_seq (Q := fun _ (_ : Unit) => True) hr.1 fun m hm => ?_
  exact assertLimbsLessThanConst_causal (F := F) (H := H) w mLimbs m x
    (fun i hi => (hx i hi).mono hm)

omit [PrimeField F] in
private theorem limbBitsSlice_auxBelow {k w n : Nat} {bits : Vector (Lin F) (k * w)}
    (hb : ∀ (j : Nat) (hj : j < k * w), bits[j].auxBelow n) (i : Fin k) :
    ∀ (j : Nat) (hj : j < w), (limbBitsSlice k w bits i)[j].auxBelow n := by
  intro j hj
  simp only [limbBitsSlice, Vector.getElem_ofFn]
  exact hb _ _

theorem limbsOfBits_causal (k w : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec (k * w)) (Out := Limbs k) (limbsOfBits k w) := by
  intro n bits hbits
  simp only [limbsOfBits, allWires_vecOf, allWires_single, allWires_limbs,
    opsCausal_scope, output_scope, size_scope,
    opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hbits ⊢
  refine ⟨by simp, fun i hi => ?_⟩
  simp only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero, limbsOfBitsLin, Vector.getElem_ofFn]
  apply lin_auxBelow_compact
  have hfb := (fromBits_causal (F := F) (H := H) w n (limbBitsSlice k w bits ⟨i, hi⟩)
    (limbBitsSlice_auxBelow hbits ⟨i, hi⟩)).2
  simpa [fromBits, Circuit.output_pure, Circuit.size_pure, Nat.add_zero] using hfb

private theorem limbsToFieldAux_auxBelow (w : Nat) {k n : Nat} (xs : Vector (Lin F) k)
    (hx : ∀ (i : Nat) (hi : i < k), xs[i].auxBelow n) :
    ∀ (m : Nat) (hm : m ≤ k), (limbsToFieldAux w xs m hm).auxBelow n
  | 0, _ => trivial
  | m + 1, hm => ⟨limbsToFieldAux_auxBelow w xs hx m (Nat.le_of_succ_le hm), hx m hm⟩

theorem limbsToFieldGadget_causal (w : Nat) {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := Limbs k) (Out := Single)
      (limbsToFieldGadget w) := by
  intro n x hx
  simp only [limbsToFieldGadget, limbsToField, allWires_limbs, allWires_single] at hx ⊢
  refine ⟨by simp, ?_⟩
  simpa [Circuit.output_pure, Circuit.size_pure, Nat.add_zero] using
    limbsToFieldAux_auxBelow w x.limbs hx k (Nat.le_refl k)

theorem fieldToLimbs_causal (k w fullBits : Nat) (hle : fullBits ≤ k * w) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Limbs k)
      (fieldToLimbs k w fullBits hle) := by
  intro n x hx
  simp only [fieldToLimbs, allWires_single, allWires_limbs, opsCausal_scope,
    output_scope, size_scope] at hx ⊢
  have htb := toBitsCanonical_causal (F := F) (H := H) fullBits n x hx
  refine causal_bind_vec
    (Q := fun m (out : Limbs k (Lin F)) => ∀ (i : Nat) (hi : i < k), out.limbs[i].auxBelow m)
    htb fun m bits _ hbits => ?_
  have hpad : ∀ (i : Nat) (hi : i < k * w),
      (Vector.ofFn fun i : Fin (k * w) =>
        if h : i.val < fullBits then bits[i.val] else 0)[i].auxBelow m := by
    intro i hi
    simp only [Vector.getElem_ofFn]
    by_cases hif : i < fullBits
    · simpa [hif] using hbits i hif
    · simp [hif]
  exact limbsOfBits_causal (F := F) (H := H) k w m _ hpad

private theorem limbsAddAux_causal (w : Nat) {k : Nat} (a b : Limbs k (Lin F))
    (m : Nat) (hm : m ≤ k) (n : Nat)
    (ha : ∀ (i : Nat) (hi : i < k), a.limbs[i].auxBelow n)
    (hb : ∀ (i : Nat) (hi : i < k), b.limbs[i].auxBelow n) :
    OpsCausal n ((limbsAddAux (H := H) w a b m hm).ops n) ∧
      (∀ (i : Nat) (hi : i < m),
        ((limbsAddAux (H := H) w a b m hm).output n).1[i].auxBelow
          (n + (limbsAddAux (H := H) w a b m hm).size n)) ∧
      ((limbsAddAux (H := H) w a b m hm).output n).2.auxBelow
        (n + (limbsAddAux (H := H) w a b m hm).size n) := by
  induction m generalizing n with
  | zero =>
      simp [limbsAddAux]
  | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hm) n ha hb
      simp only [limbsAddAux]
      let Pprev : Nat → Vector (Lin F) m × Lin F → Prop := fun s out =>
        (∀ (i : Nat) (hi : i < m), out.1[i].auxBelow s) ∧ out.2.auxBelow s
      let Qnext : Nat → Vector (Lin F) (m + 1) × Lin F → Prop := fun s out =>
        (∀ (i : Nat) (hi : i < m + 1), out.1[i].auxBelow s) ∧ out.2.auxBelow s
      refine causal_bind (P := Pprev) (Q := Qnext) hprev fun n1 prev hn1 hprev' => ?_
      have hai : a.limbs[m].auxBelow n1 := (ha m hm).mono hn1
      have hbi : b.limbs[m].auxBelow n1 := (hb m hm).mono hn1
      have hcIn : prev.2.auxBelow n1 := hprev'.2
      have hgenS : GenCausal (H := H) n1 (fun _ env =>
          let tot := PrimeField.toNat (a.limbs[m].eval env) +
            PrimeField.toNat (b.limbs[m].eval env) + PrimeField.toNat (prev.2.eval env)
          ((tot % 2 ^ w : Nat) : F)) :=
        GenCausal.of_lin₃_map (fun _ av bv cv =>
          let tot := PrimeField.toNat av + PrimeField.toNat bv + PrimeField.toNat cv
          ((tot % 2 ^ w : Nat) : F)) hai hbi hcIn
      have hgenC : GenCausal (H := H) (n1 + 1) (fun _ env =>
          let tot := PrimeField.toNat (a.limbs[m].eval env) +
            PrimeField.toNat (b.limbs[m].eval env) + PrimeField.toNat (prev.2.eval env)
          ((tot / 2 ^ w : Nat) : F)) :=
        GenCausal.of_lin₃_map (fun _ av bv cv =>
          let tot := PrimeField.toNat av + PrimeField.toNat bv + PrimeField.toNat cv
          ((tot / 2 ^ w : Nat) : F))
          (hai.mono (by omega)) (hbi.mono (by omega)) (hcIn.mono (by omega))
      have hrange := assertRangeBits_causal (F := F) (H := H) w (n1 + 2)
        (.var (.aux n1)) (by simp)
      refine ⟨?_, ?_⟩
      · simp only [opsCausal_bind, opsCausal_alloc_circuit, output_alloc, size_alloc,
          assertEq, opsCausal_enforce_circuit, size_enforce, assertBool,
          opsCausal_pure, Nat.add_zero, true_and, and_true]
        exact ⟨hgenS, hgenC, hrange.1⟩
      · simp only [Circuit.output_bind, Circuit.size_bind, output_alloc, size_alloc,
          assertEq, size_enforce, assertBool, Circuit.output_pure, Circuit.size_pure,
          Nat.add_zero]
        refine ⟨fun i hi => ?_, ?_⟩
        · by_cases him : i < m
          · rw [Vector.getElem_push_lt him]
            exact (hprev'.1 i him).mono (by omega)
          · have hieq : i = m := by omega
            subst hieq
            rw [Vector.getElem_push_eq]
            simp only [Lin.auxBelow_var_aux]
            omega
        · simp only [Lin.auxBelow_var_aux]
          omega

theorem limbsAdd_causal (w : Nat) {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := Both (Limbs k) (Limbs k)) (Out := LimbsAddOut k)
      (limbsAdd w) := by
  intro n ab hab
  simp only [limbsAdd, allWires_both, allWires_limbs, allWires_limbsAddOut,
    opsCausal_scope, output_scope, size_scope,
    opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hab ⊢
  have haux := limbsAddAux_causal (H := H) w ab.1 ab.2 k (Nat.le_refl k) n hab.1 hab.2
  refine causal_bind
    (P := fun s (out : Vector (Lin F) k × Lin F) =>
      (∀ (i : Nat) (hi : i < k), out.1[i].auxBelow s) ∧ out.2.auxBelow s)
    (Q := fun s (out : LimbsAddOut k (Lin F)) =>
      (∀ (i : Nat) (hi : i < k), out.sum.limbs[i].auxBelow s) ∧ out.carry.auxBelow s)
    haux fun s out _ hout => ?_
  simpa using hout

private theorem schoolbookColGadgetAux_causal {k : Nat} (a b : Limbs k (Lin F)) (t : Nat)
    (m : Nat) (hm : m ≤ k) (n : Nat)
    (ha : ∀ (i : Nat) (hi : i < k), a.limbs[i].auxBelow n)
    (hb : ∀ (i : Nat) (hi : i < k), b.limbs[i].auxBelow n) :
    OpsCausal n ((schoolbookColGadgetAux (H := H) a b t m hm).ops n) ∧
      ((schoolbookColGadgetAux (H := H) a b t m hm).output n).auxBelow
        (n + (schoolbookColGadgetAux (H := H) a b t m hm).size n) := by
  induction m generalizing n with
  | zero =>
      simp [schoolbookColGadgetAux]
  | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hm) n ha hb
      simp only [schoolbookColGadgetAux]
      refine causal_bind_lin (Q := fun s (w : Lin F) => w.auxBelow s) hprev
        fun s prev hns hprev' => ?_
      by_cases hcond : m ≤ t ∧ t - m < k
      · simp only [dite_eq_left hcond]
        have hmul := mul_causal (F := F) (H := H) s (a.limbs[m], b.limbs[t - m])
          ⟨(ha m hm).mono hns, (hb (t - m) hcond.2).mono hns⟩
        refine causal_bind_lin (Q := fun s' (w : Lin F) => w.auxBelow s') hmul
          fun s' prod hs' hprod => ?_
        refine ⟨by simp, ?_⟩
        simpa using ⟨hprev'.mono hs', hprod⟩
      · simp only [dite_eq_right hcond]
        simpa using hprev'

theorem schoolbookColGadget_causal {k : Nat} (t : Nat) :
    GadgetCausal (F := F) (H := H) (In := Both (Limbs k) (Limbs k)) (Out := Single)
      (fun ab => schoolbookColGadget ab.1 ab.2 t) := by
  intro n ab hab
  simp only [schoolbookColGadget, allWires_both, allWires_limbs, allWires_single] at hab ⊢
  exact schoolbookColGadgetAux_causal ab.1 ab.2 t k (Nat.le_refl k) n hab.1 hab.2

private theorem limbsMulCarryAux_causal (w cw : Nat) {k : Nat} (a b : Limbs k (Lin F))
    (m : Nat) (hm : m ≤ 2 * k) (n : Nat)
    (ha : ∀ (i : Nat) (hi : i < k), a.limbs[i].auxBelow n)
    (hb : ∀ (i : Nat) (hi : i < k), b.limbs[i].auxBelow n) :
    OpsCausal n ((limbsMulCarryAux (H := H) w cw a b m hm).ops n) ∧
      (∀ (i : Nat) (hi : i < m),
        ((limbsMulCarryAux (H := H) w cw a b m hm).output n).1[i].auxBelow
          (n + (limbsMulCarryAux (H := H) w cw a b m hm).size n)) ∧
      ((limbsMulCarryAux (H := H) w cw a b m hm).output n).2.auxBelow
        (n + (limbsMulCarryAux (H := H) w cw a b m hm).size n) := by
  induction m generalizing n with
  | zero =>
      simp [limbsMulCarryAux]
  | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hm) n ha hb
      simp only [limbsMulCarryAux]
      let Pprev : Nat → Vector (Lin F) m × Lin F → Prop := fun s out =>
        (∀ (i : Nat) (hi : i < m), out.1[i].auxBelow s) ∧ out.2.auxBelow s
      let Qnext : Nat → Vector (Lin F) (m + 1) × Lin F → Prop := fun s out =>
        (∀ (i : Nat) (hi : i < m + 1), out.1[i].auxBelow s) ∧ out.2.auxBelow s
      refine causal_bind (P := Pprev) (Q := Qnext) hprev fun n1 prev hn1 hprev' => ?_
      have hcol := schoolbookColGadget_causal (F := F) (H := H) m n1 (a, b)
        ⟨fun i hi => (ha i hi).mono hn1, fun i hi => (hb i hi).mono hn1⟩
      refine causal_bind_lin (Q := Qnext) hcol fun n2 col hn2 hcol' => ?_
      have hcIn : prev.2.auxBelow n2 := hprev'.2.mono hn2
      have hgenP : GenCausal (H := H) n2 (fun _ env =>
          let tot := PrimeField.toNat (col.eval env) + PrimeField.toNat (prev.2.eval env)
          ((tot % 2 ^ w : Nat) : F)) :=
        GenCausal.of_lin₂_map (fun _ cv cinv =>
          let tot := PrimeField.toNat cv + PrimeField.toNat cinv
          ((tot % 2 ^ w : Nat) : F)) hcol' hcIn
      have hgenC : GenCausal (H := H) (n2 + 1) (fun _ env =>
          let tot := PrimeField.toNat (col.eval env) + PrimeField.toNat (prev.2.eval env)
          ((tot / 2 ^ w : Nat) : F)) :=
        GenCausal.of_lin₂_map (fun _ cv cinv =>
          let tot := PrimeField.toNat cv + PrimeField.toNat cinv
          ((tot / 2 ^ w : Nat) : F)) (hcol'.mono (by omega)) (hcIn.mono (by omega))
      have hrangeP := assertRangeBits_causal (F := F) (H := H) w (n2 + 2)
        (.var (.aux n2)) (by simp)
      have hrangeC := assertRangeBits_causal (F := F) (H := H) cw
        (n2 + 2 + (assertRangeBits (F := F) (H := H) w (.var (.aux n2))).size (n2 + 2))
        (.var (.aux (n2 + 1))) (by simp; omega)
      refine ⟨?_, ?_⟩
      · simp only [opsCausal_bind, opsCausal_alloc_circuit, output_alloc, size_alloc,
          assertEq, opsCausal_enforce_circuit, size_enforce,
          opsCausal_pure, Nat.add_zero, true_and, and_true]
        exact ⟨hgenP, hgenC, hrangeP.1, hrangeC.1⟩
      · simp only [Circuit.output_bind, Circuit.size_bind, output_alloc, size_alloc,
          assertEq, size_enforce, Circuit.output_pure, Circuit.size_pure, Nat.add_zero]
        refine ⟨fun i hi => ?_, ?_⟩
        · by_cases him : i < m
          · rw [Vector.getElem_push_lt him]
            exact (hprev'.1 i him).mono (by omega)
          · have hieq : i = m := by omega
            subst hieq
            rw [Vector.getElem_push_eq]
            simp only [Lin.auxBelow_var_aux]
            omega
        · simp only [Lin.auxBelow_var_aux]
          omega

theorem limbsMul_causal (w cw : Nat) {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := Both (Limbs k) (Limbs k)) (Out := Limbs (2 * k))
      (limbsMul w cw) := by
  intro n ab hab
  simp only [limbsMul, allWires_both, allWires_limbs, opsCausal_scope,
    output_scope, size_scope, opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hab ⊢
  have haux := limbsMulCarryAux_causal (H := H) w cw ab.1 ab.2 (2 * k) (Nat.le_refl (2 * k)) n
    hab.1 hab.2
  refine causal_bind
    (P := fun s (out : Vector (Lin F) (2 * k) × Lin F) =>
      (∀ (i : Nat) (hi : i < 2 * k), out.1[i].auxBelow s) ∧ out.2.auxBelow s)
    (Q := fun s (out : Limbs (2 * k) (Lin F)) =>
      ∀ (i : Nat) (hi : i < 2 * k), out.limbs[i].auxBelow s)
    haux fun s out _ hout => ?_
  simpa [assertEq] using hout.1

omit [PrimeField F] in
private theorem allocN_limbs_causal {k : Nat} (n : Nat) (gen : H → Env F → Vector F k)
    (hgen : GenCausal (H := H) n gen) :
    OpsCausal n ((allocN (F := F) (H := H) k gen).ops n) ∧
      ∀ (i : Nat) (hi : i < k), ((allocN (F := F) (H := H) k gen).output n)[i].auxBelow
        (n + (allocN (F := F) (H := H) k gen).size n) := by
  refine ⟨by simpa using hgen, fun i hi => ?_⟩
  simp only [output_allocN, size_allocN, Vector.getElem_ofFn, Lin.auxBelow_var_aux]
  omega

theorem limbsReduceWith_causal (w : Nat) {k : Nat} (mLimbs : Limbs k F)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : GadgetCausal (In := Both (Limbs k) (Limbs k)) (Out := Limbs (2 * k)) mul')
    (hadd : GadgetCausal (In := Both (Limbs (2 * k)) (Limbs (2 * k))) (Out := LimbsAddOut (2 * k)) add') :
    GadgetCausal (In := Limbs k) (Out := Limbs k) (limbsReduceWith w mLimbs mul' add') := by
  intro n x hx
  simp only [limbsReduceWith, allWires_limbs, opsCausal_scope, output_scope, size_scope,
    opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hx ⊢
  let Qout : Nat → Limbs k (Lin F) → Prop :=
    fun s out => ∀ (i : Nat) (hi : i < k), out.limbs[i].auxBelow s
  have hwQ := allocN_limbs_causal (F := F) (H := H) n _
    (genCausal_of_limbs (fun _ xv =>
      let qVal := if limbsToNat w mLimbs = 0 then 0 else limbsToNat w xv / limbsToNat w mLimbs
      (natToLimbs (F := F) k w qVal).limbs) hx)
  refine causal_bind_vec (Q := Qout) hwQ fun m1 qVec hm1 hqVec => ?_
  have hwR := allocN_limbs_causal (F := F) (H := H) m1 _
    (genCausal_of_limbs (fun _ xv =>
      let rVal := if limbsToNat w mLimbs = 0 then 0 else limbsToNat w xv % limbsToNat w mLimbs
      (natToLimbs (F := F) k w rVal).limbs) (fun i hi => (hx i hi).mono hm1))
  refine causal_bind_vec (Q := Qout) hwR fun m2 rVec hm2 hrVec => ?_
  let q : Limbs k (Lin F) := ⟨qVec⟩
  let r : Limbs k (Lin F) := ⟨rVec⟩
  have hq2 : ∀ (i : Nat) (hi : i < k), q.limbs[i].auxBelow m2 :=
    fun i hi => (hqVec i hi).mono hm2
  have hrq := assertLimbsRange_causal (F := F) (H := H) w m2 q hq2
  refine causal_seq (Q := Qout) hrq.1 fun m3 hm3 => ?_
  have hrr := assertLimbsRange_causal (F := F) (H := H) w m3 r
    (fun i hi => (hrVec i hi).mono hm3)
  refine causal_seq (Q := Qout) hrr.1 fun m4 hm4 => ?_
  have hlt := assertLimbsLessThanConst_causal (F := F) (H := H) w mLimbs m4 r
    (fun i hi => ((hrVec i hi).mono hm3).mono hm4)
  refine causal_seq (Q := Qout) hlt.1 fun m5 hm5 => ?_
  have hq5 : AllWires.all (T := Limbs k) (Lin.auxBelow m5) q :=
    fun i hi => (((hq2 i hi).mono hm3).mono hm4).mono hm5
  have hqm := hmul m5 (q, limbsConst mLimbs) ⟨hq5, limbsConst_auxBelow mLimbs⟩
  refine causal_bind (P := fun s p => AllWires.all (T := Limbs (2 * k)) (Lin.auxBelow s) p)
    (Q := Qout) hqm fun m6 qmProd hm6 hqmProd => ?_
  have hr6 : AllWires.all (T := Limbs (2 * k)) (Lin.auxBelow m6) (limbsZeroExtend r) :=
    limbsZeroExtend_auxBelow (fun i hi => ((((hrVec i hi).mono hm3).mono hm4).mono hm5).mono hm6)
  have hadd' := hadd m6 (qmProd, limbsZeroExtend r) ⟨hqmProd, hr6⟩
  refine causal_bind (P := fun s rhs => AllWires.all (T := LimbsAddOut (2 * k)) (Lin.auxBelow s) rhs)
    (Q := Qout) hadd' fun m7 rhs hm7 hrhs => ?_
  have hr7 : ∀ (i : Nat) (hi : i < k), r.limbs[i].auxBelow m7 :=
    fun i hi => (((((hrVec i hi).mono hm3).mono hm4).mono hm5).mono hm6).mono hm7
  refine causal_seq (Q := Qout) (by simp [assertEq]) fun m8 hm8 => ?_
  have hx8 : AllWires.all (T := Limbs (2 * k)) (Lin.auxBelow m8) (limbsZeroExtend x) :=
    limbsZeroExtend_auxBelow (fun i hi => (hx i hi).mono
      (Nat.le_trans hm1 (Nat.le_trans hm2 (Nat.le_trans hm3 (Nat.le_trans hm4
        (Nat.le_trans hm5 (Nat.le_trans hm6 (Nat.le_trans hm7 hm8))))))))
  have hrhs8 : AllWires.all (T := Limbs (2 * k)) (Lin.auxBelow m8) rhs.sum :=
    fun i hi => (hrhs.1 i hi).mono hm8
  have heq := assertLimbsEq_causal (F := F) (H := H) m8 (limbsZeroExtend x, rhs.sum) ⟨hx8, hrhs8⟩
  refine causal_seq (Q := Qout) heq.1 fun m9 hm9 => ?_
  simpa using fun i hi => ((hr7 i hi).mono hm8).mono hm9

theorem limbsReduce_causal (w cw : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Limbs k) (Out := Limbs k)
      (limbsReduce w cw mLimbs) :=
  limbsReduceWith_causal w mLimbs (limbsMul_causal w cw) (limbsAdd_causal w)

theorem limbsAddModWith_causal (w : Nat) {k : Nat} (mLimbs : Limbs k F)
    {add' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsAddOut k (Lin F))}
    (hadd : GadgetCausal (In := Both (Limbs k) (Limbs k)) (Out := LimbsAddOut k) add') :
    GadgetCausal (In := Both (Limbs k) (Limbs k)) (Out := Limbs k)
      (limbsAddModWith w mLimbs add') := by
  intro n ab hab
  simp only [limbsAddModWith, allWires_both, allWires_limbs, opsCausal_scope,
    output_scope, size_scope, opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hab ⊢
  let Qout : Nat → Limbs k (Lin F) → Prop :=
    fun s out => ∀ (i : Nat) (hi : i < k), out.limbs[i].auxBelow s
  let genQ : H → Env F → F := fun _ env =>
    let aVal := limbsToNat w (evalShape (In := Limbs k) env ab.1)
    let bVal := limbsToNat w (evalShape (In := Limbs k) env ab.2)
    if aVal + bVal < limbsToNat w mLimbs then 0 else 1
  have hgenQ : GenCausal (H := H) n genQ :=
    genCausal_of_limbs₂ (fun _ av bv =>
      if limbsToNat w av + limbsToNat w bv < limbsToNat w mLimbs then 0 else 1) hab.1 hab.2
  have hwQ : OpsCausal n ((alloc (F := F) (H := H) genQ).ops n) ∧
      ((alloc (F := F) (H := H) genQ).output n).auxBelow
        (n + (alloc (F := F) (H := H) genQ).size n) := by
    refine ⟨by simpa using hgenQ, ?_⟩
    simp
  refine causal_bind_lin (Q := Qout) hwQ fun m1 qBit hm1 hqBit => ?_
  have hwR := allocN_limbs_causal (F := F) (H := H) m1 _
    (genCausal_of_limbs₂ (fun _ av bv =>
      let rVal := if limbsToNat w mLimbs = 0 then 0
        else (limbsToNat w av + limbsToNat w bv) % limbsToNat w mLimbs
      (natToLimbs (F := F) k w rVal).limbs)
      (fun i hi => (hab.1 i hi).mono hm1) (fun i hi => (hab.2 i hi).mono hm1))
  refine causal_bind_vec (Q := Qout) hwR fun m2 rVec hm2 hrVec => ?_
  let r : Limbs k (Lin F) := ⟨rVec⟩
  refine causal_seq (Q := Qout) (by simp [assertBool]) fun m3 hm3 => ?_
  have hrr := assertLimbsRange_causal (F := F) (H := H) w m3 r
    (fun i hi => (hrVec i hi).mono hm3)
  refine causal_seq (Q := Qout) hrr.1 fun m4 hm4 => ?_
  have hlt := assertLimbsLessThanConst_causal (F := F) (H := H) w mLimbs m4 r
    (fun i hi => ((hrVec i hi).mono hm3).mono hm4)
  refine causal_seq (Q := Qout) hlt.1 fun m5 hm5 => ?_
  have h15 : n ≤ m5 := Nat.le_trans hm1 (Nat.le_trans hm2 (Nat.le_trans hm3 (Nat.le_trans hm4 hm5)))
  have h25 : m1 ≤ m5 := Nat.le_trans hm2 (Nat.le_trans hm3 (Nat.le_trans hm4 hm5))
  have ha5 : AllWires.all (T := Limbs k) (Lin.auxBelow m5) ab.1 :=
    fun i hi => (hab.1 i hi).mono h15
  have hb5 : AllWires.all (T := Limbs k) (Lin.auxBelow m5) ab.2 :=
    fun i hi => (hab.2 i hi).mono h15
  have hlhs := hadd m5 (ab.1, ab.2) ⟨ha5, hb5⟩
  refine causal_bind (P := fun s lhs => AllWires.all (T := LimbsAddOut k) (Lin.auxBelow s) lhs)
    (Q := Qout) hlhs fun m6 lhs hm6 hlhs' => ?_
  have hqm : AllWires.all (T := Limbs k) (Lin.auxBelow m6)
      ⟨mLimbs.limbs.map fun l => .scale l qBit⟩ := by
    intro i hi
    simp only [Vector.getElem_map, Lin.auxBelow_scale]
    exact (hqBit.mono h25).mono hm6
  have hr6 : AllWires.all (T := Limbs k) (Lin.auxBelow m6) r :=
    fun i hi => ((((hrVec i hi).mono hm3).mono hm4).mono hm5).mono hm6
  have hrhs := hadd m6 (⟨mLimbs.limbs.map fun l => .scale l qBit⟩, r) ⟨hqm, hr6⟩
  refine causal_bind (P := fun s rhs => AllWires.all (T := LimbsAddOut k) (Lin.auxBelow s) rhs)
    (Q := Qout) hrhs fun m7 rhs hm7 hrhs' => ?_
  have heq := assertLimbsEq_causal (F := F) (H := H) m7 (lhs.sum, rhs.sum)
    ⟨fun i hi => (hlhs'.1 i hi).mono hm7, hrhs'.1⟩
  refine causal_seq (Q := Qout) heq.1 fun m8 hm8 => ?_
  refine causal_seq (Q := Qout) (by simp [assertEq]) fun m9 hm9 => ?_
  simpa using fun i hi => (hr6 i hi).mono (Nat.le_trans hm7 (Nat.le_trans hm8 hm9))

theorem limbsAddMod_causal (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Both (Limbs k) (Limbs k)) (Out := Limbs k)
      (limbsAddMod w mLimbs) :=
  limbsAddModWith_causal w mLimbs (limbsAdd_causal w)

private theorem limbsMulModBody_causal {k : Nat} (mLimbs : Limbs k F)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : GadgetCausal (In := Both (Limbs k) (Limbs k)) (Out := Limbs (2 * k)) mul')
    (hadd : GadgetCausal (In := Both (Limbs (2 * k)) (Limbs (2 * k))) (Out := LimbsAddOut (2 * k)) add')
    (m : Nat) (ab : Both (Limbs k) (Limbs k) (Lin F)) (q r : Limbs k (Lin F))
    (ha : ∀ (i : Nat) (hi : i < k), ab.1.limbs[i].auxBelow m)
    (hb : ∀ (i : Nat) (hi : i < k), ab.2.limbs[i].auxBelow m)
    (hq : ∀ (i : Nat) (hi : i < k), q.limbs[i].auxBelow m)
    (hr : ∀ (i : Nat) (hi : i < k), r.limbs[i].auxBelow m) :
    let body : Circuit F H (LimbsMulModOut k (Lin F)) := do
      let abProd ← mul' (ab.1, ab.2)
      let qmProd ← mul' (q, limbsConst mLimbs)
      let rExt : Limbs (2 * k) (Lin F) := limbsZeroExtend r
      let rhs ← add' (qmProd, rExt)
      assertEq rhs.carry 0 "mulMod rhs carry is zero"
      assertLimbsEq abProd rhs.sum
      pure ⟨q, r⟩
    OpsCausal m (body.ops m) ∧
      (∀ (i : Nat) (hi : i < k), (body.output m).quot.limbs[i].auxBelow (m + body.size m)) ∧
      (∀ (i : Nat) (hi : i < k), (body.output m).rem.limbs[i].auxBelow (m + body.size m)) := by
  intro body
  let Qout : Nat → LimbsMulModOut k (Lin F) → Prop := fun s out =>
    (∀ (i : Nat) (hi : i < k), out.quot.limbs[i].auxBelow s) ∧
    (∀ (i : Nat) (hi : i < k), out.rem.limbs[i].auxBelow s)
  have habProd := hmul m (ab.1, ab.2) ⟨ha, hb⟩
  refine causal_bind (P := fun s p => AllWires.all (T := Limbs (2 * k)) (Lin.auxBelow s) p)
    (Q := Qout) habProd fun m1 abProd hm1 habProd' => ?_
  have hq1 : AllWires.all (T := Limbs k) (Lin.auxBelow m1) q :=
    fun i hi => (hq i hi).mono hm1
  have hqm := hmul m1 (q, limbsConst mLimbs) ⟨hq1, limbsConst_auxBelow mLimbs⟩
  refine causal_bind (P := fun s p => AllWires.all (T := Limbs (2 * k)) (Lin.auxBelow s) p)
    (Q := Qout) hqm fun m2 qmProd hm2 hqmProd => ?_
  have hr2 : AllWires.all (T := Limbs (2 * k)) (Lin.auxBelow m2) (limbsZeroExtend r) :=
    limbsZeroExtend_auxBelow (fun i hi => (hr i hi).mono (Nat.le_trans hm1 hm2))
  have hadd' := hadd m2 (qmProd, limbsZeroExtend r) ⟨hqmProd, hr2⟩
  refine causal_bind (P := fun s rhs => AllWires.all (T := LimbsAddOut (2 * k)) (Lin.auxBelow s) rhs)
    (Q := Qout) hadd' fun m3 rhs hm3 hrhs => ?_
  refine causal_seq (Q := Qout) (by simp [assertEq]) fun m4 hm4 => ?_
  have hab4 : AllWires.all (T := Limbs (2 * k)) (Lin.auxBelow m4) abProd :=
    fun i hi => (habProd' i hi).mono (Nat.le_trans hm2 (Nat.le_trans hm3 hm4))
  have hsum4 : AllWires.all (T := Limbs (2 * k)) (Lin.auxBelow m4) rhs.sum :=
    fun i hi => (hrhs.1 i hi).mono hm4
  have heq := assertLimbsEq_causal (F := F) (H := H) m4 (abProd, rhs.sum) ⟨hab4, hsum4⟩
  refine causal_seq (Q := Qout) heq.1 fun m5 hm5 => ?_
  have hq5 : ∀ (i : Nat) (hi : i < k), q.limbs[i].auxBelow m5 :=
    fun i hi => (hq1 i hi).mono (Nat.le_trans hm2 (Nat.le_trans hm3 (Nat.le_trans hm4 hm5)))
  have hr5 : ∀ (i : Nat) (hi : i < k), r.limbs[i].auxBelow m5 :=
    fun i hi => (hr i hi).mono (Nat.le_trans hm1 (Nat.le_trans hm2 (Nat.le_trans hm3 (Nat.le_trans hm4 hm5))))
  simpa using ⟨hq5, hr5⟩

theorem limbsMulModLazyWith_causal (w : Nat) {k : Nat} (mLimbs : Limbs k F)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : GadgetCausal (In := Both (Limbs k) (Limbs k)) (Out := Limbs (2 * k)) mul')
    (hadd : GadgetCausal (In := Both (Limbs (2 * k)) (Limbs (2 * k))) (Out := LimbsAddOut (2 * k)) add') :
    GadgetCausal (In := Both (Limbs k) (Limbs k)) (Out := LimbsMulModOut k)
      (limbsMulModLazyWith w mLimbs mul' add') := by
  intro n ab hab
  simp only [limbsMulModLazyWith, allWires_both, allWires_limbs, allWires_limbsMulModOut,
    opsCausal_scope, output_scope, size_scope,
    opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hab ⊢
  let Qout : Nat → LimbsMulModOut k (Lin F) → Prop := fun s out =>
    (∀ (i : Nat) (hi : i < k), out.quot.limbs[i].auxBelow s) ∧
    (∀ (i : Nat) (hi : i < k), out.rem.limbs[i].auxBelow s)
  have hwQ := allocN_limbs_causal (F := F) (H := H) n _
    (genCausal_of_limbs₂ (fun _ av bv =>
      let qVal := if limbsToNat w mLimbs = 0 then 0
        else (limbsToNat w av * limbsToNat w bv) / limbsToNat w mLimbs
      (natToLimbs (F := F) k w qVal).limbs) hab.1 hab.2)
  refine causal_bind_vec (Q := Qout) hwQ fun m1 qVec hm1 hqVec => ?_
  have hwR := allocN_limbs_causal (F := F) (H := H) m1 _
    (genCausal_of_limbs₂ (fun _ av bv =>
      let rVal := if limbsToNat w mLimbs = 0 then 0
        else (limbsToNat w av * limbsToNat w bv) % limbsToNat w mLimbs
      (natToLimbs (F := F) k w rVal).limbs)
      (fun i hi => (hab.1 i hi).mono hm1) (fun i hi => (hab.2 i hi).mono hm1))
  refine causal_bind_vec (Q := Qout) hwR fun m2 rVec hm2 hrVec => ?_
  let q : Limbs k (Lin F) := ⟨qVec⟩
  let r : Limbs k (Lin F) := ⟨rVec⟩
  have hrq := assertLimbsRange_causal (F := F) (H := H) w m2 q
    (fun i hi => (hqVec i hi).mono hm2)
  refine causal_seq (Q := Qout) hrq.1 fun m3 hm3 => ?_
  have hrr := assertLimbsRange_causal (F := F) (H := H) w m3 r
    (fun i hi => (hrVec i hi).mono hm3)
  refine causal_seq (Q := Qout) hrr.1 fun m4 hm4 => ?_
  have h14 : n ≤ m4 := Nat.le_trans hm1 (Nat.le_trans hm2 (Nat.le_trans hm3 hm4))
  exact limbsMulModBody_causal mLimbs hmul hadd m4 ab q r
    (fun i hi => (hab.1 i hi).mono h14)
    (fun i hi => (hab.2 i hi).mono h14)
    (fun i hi => ((hqVec i hi).mono hm2).mono (Nat.le_trans hm3 hm4))
    (fun i hi => ((hrVec i hi).mono hm3).mono hm4)

theorem limbsMulModLazy_causal (w cw : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Both (Limbs k) (Limbs k)) (Out := LimbsMulModOut k)
      (limbsMulModLazy w cw mLimbs) :=
  limbsMulModLazyWith_causal w mLimbs (limbsMul_causal w cw) (limbsAdd_causal w)

theorem limbsMulModWith_causal (w : Nat) {k : Nat} (mLimbs : Limbs k F)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : GadgetCausal (In := Both (Limbs k) (Limbs k)) (Out := Limbs (2 * k)) mul')
    (hadd : GadgetCausal (In := Both (Limbs (2 * k)) (Limbs (2 * k))) (Out := LimbsAddOut (2 * k)) add') :
    GadgetCausal (In := Both (Limbs k) (Limbs k)) (Out := LimbsMulModOut k)
      (limbsMulModWith w mLimbs mul' add') := by
  intro n ab hab
  simp only [limbsMulModWith, allWires_both, allWires_limbs, allWires_limbsMulModOut,
    opsCausal_scope, output_scope, size_scope,
    opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hab ⊢
  let Qout : Nat → LimbsMulModOut k (Lin F) → Prop := fun s out =>
    (∀ (i : Nat) (hi : i < k), out.quot.limbs[i].auxBelow s) ∧
    (∀ (i : Nat) (hi : i < k), out.rem.limbs[i].auxBelow s)
  have hwQ := allocN_limbs_causal (F := F) (H := H) n _
    (genCausal_of_limbs₂ (fun _ av bv =>
      let qVal := if limbsToNat w mLimbs = 0 then 0
        else (limbsToNat w av * limbsToNat w bv) / limbsToNat w mLimbs
      (natToLimbs (F := F) k w qVal).limbs) hab.1 hab.2)
  refine causal_bind_vec (Q := Qout) hwQ fun m1 qVec hm1 hqVec => ?_
  have hwR := allocN_limbs_causal (F := F) (H := H) m1 _
    (genCausal_of_limbs₂ (fun _ av bv =>
      let rVal := if limbsToNat w mLimbs = 0 then 0
        else (limbsToNat w av * limbsToNat w bv) % limbsToNat w mLimbs
      (natToLimbs (F := F) k w rVal).limbs)
      (fun i hi => (hab.1 i hi).mono hm1) (fun i hi => (hab.2 i hi).mono hm1))
  refine causal_bind_vec (Q := Qout) hwR fun m2 rVec hm2 hrVec => ?_
  let q : Limbs k (Lin F) := ⟨qVec⟩
  let r : Limbs k (Lin F) := ⟨rVec⟩
  have hrq := assertLimbsRange_causal (F := F) (H := H) w m2 q
    (fun i hi => (hqVec i hi).mono hm2)
  refine causal_seq (Q := Qout) hrq.1 fun m3 hm3 => ?_
  have hrr := assertLimbsRange_causal (F := F) (H := H) w m3 r
    (fun i hi => (hrVec i hi).mono hm3)
  refine causal_seq (Q := Qout) hrr.1 fun m4 hm4 => ?_
  have hlt := assertLimbsLessThanConst_causal (F := F) (H := H) w mLimbs m4 r
    (fun i hi => ((hrVec i hi).mono hm3).mono hm4)
  refine causal_seq (Q := Qout) hlt.1 fun m5 hm5 => ?_
  have h15 : n ≤ m5 := Nat.le_trans hm1 (Nat.le_trans hm2 (Nat.le_trans hm3 (Nat.le_trans hm4 hm5)))
  exact limbsMulModBody_causal mLimbs hmul hadd m5 ab q r
    (fun i hi => (hab.1 i hi).mono h15)
    (fun i hi => (hab.2 i hi).mono h15)
    (fun i hi => ((hqVec i hi).mono hm2).mono (Nat.le_trans hm3 (Nat.le_trans hm4 hm5)))
    (fun i hi => ((hrVec i hi).mono hm3).mono (Nat.le_trans hm4 hm5))

theorem limbsMulMod_causal (w cw : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Both (Limbs k) (Limbs k)) (Out := LimbsMulModOut k)
      (limbsMulMod w cw mLimbs) :=
  limbsMulModWith_causal w mLimbs (limbsMul_causal w cw) (limbsAdd_causal w)

omit [PrimeField F] in
theorem limbsMulAddModWith_causal {k : Nat}
    {mulMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsMulModOut k (Lin F))}
    {addMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hmulMod : GadgetCausal (In := Both (Limbs k) (Limbs k)) (Out := LimbsMulModOut k) mulMod')
    (haddMod : GadgetCausal (In := Both (Limbs k) (Limbs k)) (Out := Limbs k) addMod') :
    GadgetCausal (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k)
      (fun inp => limbsMulAddModWith mulMod' addMod' inp.1 inp.2.1 inp.2.2) := by
  intro n inp hinp
  simp only [limbsMulAddModWith, allWires_both, allWires_limbs, opsCausal_scope,
    output_scope, size_scope] at hinp ⊢
  have hm := hmulMod n (inp.2.1, inp.2.2) ⟨hinp.2.1, hinp.2.2⟩
  simp only [allWires_limbsMulModOut, allWires_limbs] at hm
  refine causal_bind
    (P := fun s (prod : LimbsMulModOut k (Lin F)) =>
      (∀ (i : Nat) (hi : i < k), prod.quot.limbs[i].auxBelow s) ∧
      (∀ (i : Nat) (hi : i < k), prod.rem.limbs[i].auxBelow s))
    (Q := fun s (out : Limbs k (Lin F)) =>
      ∀ (i : Nat) (hi : i < k), out.limbs[i].auxBelow s)
    hm fun m prod hnm hprod => ?_
  exact haddMod m (inp.1, prod.rem) ⟨fun i hi => (hinp.1 i hi).mono hnm, hprod.2⟩

theorem limbsMulAddMod_causal (w cw : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k)
      (fun inp => limbsMulAddMod w cw mLimbs inp.1 inp.2.1 inp.2.2) :=
  limbsMulAddModWith_causal (limbsMulMod_causal w cw mLimbs) (limbsAddMod_causal w mLimbs)

private theorem genCausal_of_limbs₃ {k n : Nat} {α : Type}
    (f : H → Limbs k F → Limbs k F → Limbs k F → α) {a b c : Limbs k (Lin F)}
    (ha : ∀ (i : Nat) (hi : i < k), a.limbs[i].auxBelow n)
    (hb : ∀ (i : Nat) (hi : i < k), b.limbs[i].auxBelow n)
    (hc : ∀ (i : Nat) (hi : i < k), c.limbs[i].auxBelow n) :
    GenCausal n (fun h env =>
      f h (evalShape (In := Limbs k) env a) (evalShape (In := Limbs k) env b)
        (evalShape (In := Limbs k) env c)) :=
  fun _ _ _ hagree => by
    dsimp only
    rw [evalShape_limbs_eq_of_agreeBelow hagree ha,
      evalShape_limbs_eq_of_agreeBelow hagree hb,
      evalShape_limbs_eq_of_agreeBelow hagree hc]

private theorem mapList_toBits_causal (w : Nat) :
    ∀ (xs : List (Lin F)) (n : Nat),
      (∀ (i : Nat) (hi : i < xs.length), xs[i].auxBelow n) →
      OpsCausal n ((Circuit.mapList xs (toBits (H := H) w)).ops n) ∧
        ∀ (i : Nat) (hi : i < ((Circuit.mapList xs (toBits (H := H) w)).output n).length)
          (j : Nat) (hj : j < w),
          ((Circuit.mapList xs (toBits (H := H) w)).output n)[i][j].auxBelow
            (n + (Circuit.mapList xs (toBits (H := H) w)).size n)
  | [], n, _ => by simp [Circuit.mapList]
  | x :: xs, n, hx => by
    simp only [Circuit.mapList]
    have hx0 : x.auxBelow n := hx 0 (by simp)
    have htb := toBits_causal (F := F) (H := H) w n x hx0
    refine causal_bind_vec
      (Q := fun s (ys : List (Vector (Lin F) w)) =>
        ∀ (i : Nat) (hi : i < ys.length) (j : Nat) (hj : j < w), ys[i][j].auxBelow s)
      htb fun m bits hnm hbits => ?_
    have hrest := mapList_toBits_causal w xs m fun i hi =>
      (hx (i + 1) (by simpa using Nat.succ_lt_succ hi)).mono hnm
    refine causal_bind
      (P := fun s (ys : List (Vector (Lin F) w)) =>
        ∀ (i : Nat) (hi : i < ys.length) (j : Nat) (hj : j < w), ys[i][j].auxBelow s)
      (Q := fun s (ys : List (Vector (Lin F) w)) =>
        ∀ (i : Nat) (hi : i < ys.length) (j : Nat) (hj : j < w), ys[i][j].auxBelow s)
      hrest fun s ys hms hys => ?_
    refine ⟨by simp, fun i hi j hj => ?_⟩
    simp only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero] at hi ⊢
    cases i with
    | zero => exact (hbits j hj).mono hms
    | succ i' => exact hys i' (by simpa using hi) j hj

theorem assertLimbsCanonicalFast_causal (w : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Limbs k) (Out := UnitShape)
      (assertLimbsCanonicalFast w mLimbs) := by
  intro n x hx
  simp only [assertLimbsCanonicalFast, allWires_limbs, allWires_const, opsCausal_scope,
    output_scope, size_scope, opsCausal_bind_guard, output_bind_guard, size_bind_guard,
    and_true] at hx ⊢
  have hmapList := mapList_toBits_causal (H := H) w x.limbs.toList n fun i hi => by
    have hik : i < k := by simpa using hi
    simpa using hx i hik
  have hmap : OpsCausal n ((Circuit.mapVec x.limbs (toBits (H := H) w)).ops n) ∧
      ∀ (i : Nat) (hi : i < k) (j : Nat) (hj : j < w),
        ((Circuit.mapVec x.limbs (toBits (H := H) w)).output n)[i][j].auxBelow
          (n + (Circuit.mapVec x.limbs (toBits (H := H) w)).size n) := by
    refine ⟨by rw [Circuit.ops_mapVec]; exact hmapList.1, fun i hi => ?_⟩
    have hget : ((Circuit.mapVec x.limbs (toBits (H := H) w)).output n)[i] =
        ((Circuit.mapList x.limbs.toList (toBits (H := H) w)).output n)[i]'(by
          rw [Circuit.length_output_mapList]; simpa using hi) := by
      simp [← Circuit.toList_output_mapVec]
    have hsz : (Circuit.mapVec x.limbs (toBits (H := H) w)).size n =
        (Circuit.mapList x.limbs.toList (toBits (H := H) w)).size n := by
      simp [Circuit.size, Circuit.ops_mapVec]
    rw [hget, hsz]
    exact hmapList.2 i (by rw [Circuit.length_output_mapList]; simpa using hi)
  refine (causal_bind
    (P := fun s (limbBits : Vector (Vector (Lin F) w) k) =>
      ∀ (i : Nat) (hi : i < k) (j : Nat) (hj : j < w), limbBits[i][j].auxBelow s)
    (Q := fun _ (_ : Unit) => True) hmap fun s limbBits _ hbits => ?_).1
  have hflat : ∀ (idx : Nat) (hidx : idx < k * w), (flattenLimbBits limbBits)[idx].auxBelow s := by
    intro idx hidx
    simp only [flattenLimbBits, Vector.getElem_ofFn]
    have hwPos : 0 < w := by
      rcases Nat.eq_zero_or_pos w with rfl | hpos
      · exact absurd hidx (by simp)
      · exact hpos
    exact hbits (idx / w) (Nat.div_lt_of_lt_mul (Nat.mul_comm k w ▸ hidx))
      (idx % w) (Nat.mod_lt idx hwPos)
  exact assertLessThanConstFast_causal (k * w) (limbsToNat w mLimbs) s (flattenLimbBits limbBits)
    hflat

private theorem schoolbookColConstLinAux_auxBelow {k n : Nat} (q : Limbs k (Lin F))
    (mLimbs : Limbs k F) (t : Nat) (hq : ∀ (i : Nat) (hi : i < k), q.limbs[i].auxBelow n) :
    ∀ (m : Nat) (hm : m ≤ k), (schoolbookColConstLinAux q mLimbs t m hm).auxBelow n
  | 0, _ => trivial
  | m + 1, hm => by
    simp only [schoolbookColConstLinAux]
    have hprev := schoolbookColConstLinAux_auxBelow q mLimbs t hq m (Nat.le_of_succ_le hm)
    by_cases hcond : m ≤ t ∧ t - m < k
    · simp only [dite_eq_left hcond]
      exact ⟨hprev, hq m hm⟩
    · simp only [dite_eq_right hcond]
      exact hprev

private theorem mulAddNegColLin_auxBelow {k n : Nat} (mLimbs : Limbs k F)
    (qLo : Limbs k (Lin F)) (qHi : Lin F) (rem : Limbs k (Lin F)) (t : Nat)
    (hqLo : ∀ (i : Nat) (hi : i < k), qLo.limbs[i].auxBelow n)
    (hqHi : qHi.auxBelow n)
    (hrem : ∀ (i : Nat) (hi : i < k), rem.limbs[i].auxBelow n) :
    (mulAddNegColLin mLimbs qLo qHi rem t).auxBelow n := by
  simp only [mulAddNegColLin, schoolbookColConstLin]
  have h1 := schoolbookColConstLinAux_auxBelow qLo mLimbs t hqLo k (Nat.le_refl k)
  have h2 : (if h : k ≤ t ∧ t - k < k then Lin.scale mLimbs.limbs[t - k] qHi else 0).auxBelow n := by
    by_cases h : k ≤ t ∧ t - k < k
    · simp only [dite_eq_left h]; exact hqHi
    · simp only [dite_eq_right h]; trivial
  have h3 : (if h : t < k then rem.limbs[t] else 0).auxBelow n := by
    by_cases h : t < k
    · simp only [dite_eq_left h]; exact hrem t h
    · simp only [dite_eq_right h]; trivial
  exact lin_auxBelow_compact n ⟨⟨h1, h2⟩, h3⟩

private theorem mulAddPosColGadget_causal {k : Nat} (x₁ r x₂ : Limbs k (Lin F)) (t n : Nat)
    (hx1 : ∀ (i : Nat) (hi : i < k), x₁.limbs[i].auxBelow n)
    (hr : ∀ (i : Nat) (hi : i < k), r.limbs[i].auxBelow n)
    (hx2 : ∀ (i : Nat) (hi : i < k), x₂.limbs[i].auxBelow n) :
    OpsCausal n ((mulAddPosColGadget (H := H) x₁ r x₂ t).ops n) ∧
      ((mulAddPosColGadget (H := H) x₁ r x₂ t).output n).auxBelow
        (n + (mulAddPosColGadget (H := H) x₁ r x₂ t).size n) := by
  simp only [mulAddPosColGadget]
  have hsc := schoolbookColGadget_causal (F := F) (H := H) t n (r, x₂) ⟨hr, hx2⟩
  refine causal_bind_lin (Q := fun s (w : Lin F) => w.auxBelow s) hsc fun s rx hns hrx => ?_
  by_cases h : t < k
  · simp only [dite_eq_left h]
    refine ⟨by simp, ?_⟩
    simpa only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero] using
      lin_auxBelow_compact s (l := rx + x₁.limbs[t]) ⟨hrx, (hx1 t h).mono hns⟩
  · simp only [dite_eq_right h]
    refine ⟨by simp, ?_⟩
    simpa only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero] using
      lin_auxBelow_compact s hrx

private theorem mulAddSuperColCarryAux_causal (w cw : Nat) {k : Nat} (mLimbs : Limbs k F)
    (x₁ r x₂ qLo : Limbs k (Lin F)) (qHi : Lin F) (rem : Limbs k (Lin F))
    (m n : Nat)
    (hx1 : ∀ (i : Nat) (hi : i < k), x₁.limbs[i].auxBelow n)
    (hr : ∀ (i : Nat) (hi : i < k), r.limbs[i].auxBelow n)
    (hx2 : ∀ (i : Nat) (hi : i < k), x₂.limbs[i].auxBelow n)
    (hqLo : ∀ (i : Nat) (hi : i < k), qLo.limbs[i].auxBelow n)
    (hqHi : qHi.auxBelow n)
    (hrem : ∀ (i : Nat) (hi : i < k), rem.limbs[i].auxBelow n) :
    OpsCausal n ((mulAddSuperColCarryAux (H := H) w cw mLimbs x₁ r x₂ qLo qHi rem m).ops n) ∧
      ((mulAddSuperColCarryAux (H := H) w cw mLimbs x₁ r x₂ qLo qHi rem m).output n).auxBelow
        (n + (mulAddSuperColCarryAux (H := H) w cw mLimbs x₁ r x₂ qLo qHi rem m).size n) := by
  induction m generalizing n with
  | zero =>
      simp [mulAddSuperColCarryAux]
  | succ m ih =>
      have hprev := ih n hx1 hr hx2 hqLo hqHi hrem
      simp only [mulAddSuperColCarryAux]
      refine causal_bind_lin (Q := fun s (c : Lin F) => c.auxBelow s) hprev
        fun n1 cIn hn1 hcIn => ?_
      have hp0 := mulAddPosColGadget_causal (H := H) x₁ r x₂ (2 * m) n1
        (fun i hi => (hx1 i hi).mono hn1) (fun i hi => (hr i hi).mono hn1)
        (fun i hi => (hx2 i hi).mono hn1)
      refine causal_bind_lin (Q := fun s (c : Lin F) => c.auxBelow s) hp0
        fun n2 pos0 hn2 hpos0 => ?_
      have hn12 : n ≤ n2 := Nat.le_trans hn1 hn2
      have hp1 := mulAddPosColGadget_causal (H := H) x₁ r x₂ (2 * m + 1) n2
        (fun i hi => (hx1 i hi).mono hn12) (fun i hi => (hr i hi).mono hn12)
        (fun i hi => (hx2 i hi).mono hn12)
      refine causal_bind_lin (Q := fun s (c : Lin F) => c.auxBelow s) hp1
        fun n3 pos1 hn3 hpos1 => ?_
      have hn13 : n ≤ n3 := Nat.le_trans hn12 hn3
      have hposSup : (Lin.compact (pos0 + Lin.scale ((2 ^ w : Nat) : F) pos1)).auxBelow n3 :=
        lin_auxBelow_compact n3 ⟨hpos0.mono hn3, hpos1⟩
      have hnegSup : (Lin.compact (mulAddNegColLin mLimbs qLo qHi rem (2 * m) +
          Lin.scale ((2 ^ w : Nat) : F) (mulAddNegColLin mLimbs qLo qHi rem (2 * m + 1)))).auxBelow n3 :=
        lin_auxBelow_compact n3 ⟨
          mulAddNegColLin_auxBelow mLimbs qLo qHi rem (2 * m)
            (fun i hi => (hqLo i hi).mono hn13) (hqHi.mono hn13) (fun i hi => (hrem i hi).mono hn13),
          mulAddNegColLin_auxBelow mLimbs qLo qHi rem (2 * m + 1)
            (fun i hi => (hqLo i hi).mono hn13) (hqHi.mono hn13) (fun i hi => (hrem i hi).mono hn13)⟩
      have hgenC : GenCausal (H := H) n3 (fun _ env =>
          let lhs := PrimeField.toNat ((Lin.compact (pos0 + Lin.scale ((2 ^ w : Nat) : F) pos1)).eval env) +
            PrimeField.toNat (cIn.eval env) + 2 ^ (cw + 1) * 2 ^ (2 * w)
          let rhs := PrimeField.toNat ((Lin.compact (mulAddNegColLin mLimbs qLo qHi rem (2 * m) +
            Lin.scale ((2 ^ w : Nat) : F) (mulAddNegColLin mLimbs qLo qHi rem (2 * m + 1)))).eval env) +
            2 ^ (cw + 1)
          (((lhs - rhs) / 2 ^ (2 * w) : Nat) : F)) :=
        GenCausal.of_lin₃_map (fun _ pv cv nv =>
          let lhs := PrimeField.toNat pv + PrimeField.toNat cv + 2 ^ (cw + 1) * 2 ^ (2 * w)
          let rhs := PrimeField.toNat nv + 2 ^ (cw + 1)
          (((lhs - rhs) / 2 ^ (2 * w) : Nat) : F))
          hposSup ((hcIn.mono hn2).mono hn3) hnegSup
      have hrng := assertRangeBits_causal (F := F) (H := H) (cw + 2) (n3 + 1)
        (.var (.aux n3)) (by simp)
      refine ⟨?_, ?_⟩
      · simp only [opsCausal_bind, opsCausal_alloc_circuit, output_alloc, size_alloc,
          assertEq, opsCausal_enforce_circuit, size_enforce, opsCausal_pure,
          Nat.add_zero, and_true]
        exact ⟨hgenC, hrng.1⟩
      · simp only [Circuit.output_bind, Circuit.size_bind, output_alloc, size_alloc,
          assertEq, size_enforce, Circuit.output_pure, Circuit.size_pure,
          Nat.add_zero, Lin.auxBelow_var_aux]
        omega

theorem limbsMulAddModGrouped_causal (w cw : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k)
      (fun inp => limbsMulAddModGrouped w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
  intro n inp hinp
  simp only [limbsMulAddModGrouped, allWires_both, allWires_limbs, opsCausal_scope,
    output_scope, size_scope, opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hinp ⊢
  let Qout : Nat → Limbs k (Lin F) → Prop :=
    fun s out => ∀ (i : Nat) (hi : i < k), out.limbs[i].auxBelow s
  have hwQLo := allocN_limbs_causal (F := F) (H := H) n _
    (genCausal_of_limbs₃ (fun _ x1v rv x2v =>
      let mNat := limbsToNat w mLimbs
      let bkNat := (2 ^ w) ^ k
      let qVal := if mNat = 0 then 0 else (limbsToNat w x1v + limbsToNat w rv * limbsToNat w x2v) / mNat
      (natToLimbs (F := F) k w (qVal % bkNat)).limbs) hinp.1 hinp.2.1 hinp.2.2)
  refine causal_bind_vec (Q := Qout) hwQLo fun m1 qLoVec hm1 hqLoVec => ?_
  let genQHi : H → Env F → F := fun _ env =>
    let mNat := limbsToNat w mLimbs
    let bkNat := (2 ^ w) ^ k
    let qVal := if mNat = 0 then 0 else
      (limbsToNat w (evalShape (In := Limbs k) env inp.1) +
       limbsToNat w (evalShape (In := Limbs k) env inp.2.1) *
       limbsToNat w (evalShape (In := Limbs k) env inp.2.2)) / mNat
    ((qVal / bkNat : Nat) : F)
  have hwQHi : OpsCausal m1 ((alloc (H := H) genQHi).ops m1) ∧
      ((alloc (H := H) genQHi).output m1).auxBelow (m1 + (alloc (H := H) genQHi).size m1) := by
    refine ⟨?_, by simp [output_alloc, size_alloc]⟩
    simpa only [opsCausal_alloc_circuit, genQHi] using
      genCausal_of_limbs₃ (fun _ x1v rv x2v =>
        let mNat := limbsToNat w mLimbs
        let bkNat := (2 ^ w) ^ k
        let qVal := if mNat = 0 then 0 else (limbsToNat w x1v + limbsToNat w rv * limbsToNat w x2v) / mNat
        ((qVal / bkNat : Nat) : F))
        (fun i hi => (hinp.1 i hi).mono hm1)
        (fun i hi => (hinp.2.1 i hi).mono hm1)
        (fun i hi => (hinp.2.2 i hi).mono hm1)
  refine causal_bind_lin (Q := Qout) hwQHi fun m2 qHi hm2 hqHi => ?_
  have hm12 : n ≤ m2 := Nat.le_trans hm1 hm2
  have hwRem := allocN_limbs_causal (F := F) (H := H) m2 _
    (genCausal_of_limbs₃ (fun _ x1v rv x2v =>
      let mNat := limbsToNat w mLimbs
      let rVal := if mNat = 0 then 0 else (limbsToNat w x1v + limbsToNat w rv * limbsToNat w x2v) % mNat
      (natToLimbs (F := F) k w rVal).limbs)
      (fun i hi => (hinp.1 i hi).mono hm12)
      (fun i hi => (hinp.2.1 i hi).mono hm12)
      (fun i hi => (hinp.2.2 i hi).mono hm12))
  refine causal_bind_vec (Q := Qout) hwRem fun m3 remVec hm3 hremVec => ?_
  let qLo : Limbs k (Lin F) := ⟨qLoVec⟩
  let rem : Limbs k (Lin F) := ⟨remVec⟩
  have hqLo3 : ∀ (i : Nat) (hi : i < k), qLo.limbs[i].auxBelow m3 :=
    fun i hi => ((hqLoVec i hi).mono hm2).mono hm3
  have hrq := assertLimbsRange_causal (F := F) (H := H) w m3 qLo hqLo3
  refine causal_seq (Q := Qout) hrq.1 fun m4 hm4 => ?_
  refine causal_seq (Q := Qout) (by simp [assertBool]) fun m5 hm5 => ?_
  have hrem5 : ∀ (i : Nat) (hi : i < k), rem.limbs[i].auxBelow m5 :=
    fun i hi => ((hremVec i hi).mono hm4).mono hm5
  have hcan := assertLimbsCanonicalFast_causal (F := F) (H := H) w mLimbs m5 rem hrem5
  refine causal_seq (Q := Qout) hcan.1 fun m6 hm6 => ?_
  have hm16 : n ≤ m6 := Nat.le_trans hm12 (Nat.le_trans hm3 (Nat.le_trans hm4 (Nat.le_trans hm5 hm6)))
  have hcar := mulAddSuperColCarryAux_causal (H := H) w cw mLimbs inp.1 inp.2.1 inp.2.2 qLo qHi rem
    (k - 1) m6
    (fun i hi => (hinp.1 i hi).mono hm16)
    (fun i hi => (hinp.2.1 i hi).mono hm16)
    (fun i hi => (hinp.2.2 i hi).mono hm16)
    (fun i hi => ((hqLo3 i hi).mono hm4).mono (Nat.le_trans hm5 hm6))
    (((hqHi.mono hm3).mono hm4).mono (Nat.le_trans hm5 hm6))
    (fun i hi => (hrem5 i hi).mono hm6)
  refine causal_bind_lin (Q := Qout) hcar fun m7 _ hm7 _ => ?_
  have hm17 : n ≤ m7 := Nat.le_trans hm16 hm7
  have hp0 := mulAddPosColGadget_causal (H := H) inp.1 inp.2.1 inp.2.2 (2 * (k - 1)) m7
    (fun i hi => (hinp.1 i hi).mono hm17)
    (fun i hi => (hinp.2.1 i hi).mono hm17)
    (fun i hi => (hinp.2.2 i hi).mono hm17)
  refine causal_bind_lin (Q := Qout) hp0 fun m8 _ hm8 _ => ?_
  have hm18 : n ≤ m8 := Nat.le_trans hm17 hm8
  have hp1 := mulAddPosColGadget_causal (H := H) inp.1 inp.2.1 inp.2.2 (2 * (k - 1) + 1) m8
    (fun i hi => (hinp.1 i hi).mono hm18)
    (fun i hi => (hinp.2.1 i hi).mono hm18)
    (fun i hi => (hinp.2.2 i hi).mono hm18)
  refine causal_bind_lin (Q := Qout) hp1 fun m9 _ hm9 _ => ?_
  refine causal_seq (Q := Qout) (by simp [assertEq]) fun m10 hm10 => ?_
  refine ⟨by simp, fun i hi => ?_⟩
  simp only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero]
  exact (((((hrem5 i hi).mono hm6).mono hm7).mono hm8).mono hm9).mono hm10

theorem limbsMulAddModFast_causal (w cw : Nat) {k : Nat} (mLimbs : Limbs k F) :
    GadgetCausal (F := F) (H := H) (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k)
      (fun inp => limbsMulAddModFast w cw mLimbs inp.1 inp.2.1 inp.2.2) := by
  intro n inp hinp
  by_cases hfast : 1 ≤ k ∧ 1 ≤ w ∧ k * 2 ^ w ≤ 2 ^ cw ∧
      2 ^ (2 * w + cw + 3) ≤ PrimeField.modulus F
  · simp only [limbsMulAddModFast, hfast]
    exact limbsMulAddModGrouped_causal w cw mLimbs n inp hinp
  · simp only [limbsMulAddModFast, hfast, ↓reduceIte]
    exact limbsMulAddMod_causal w cw mLimbs n inp hinp

end Causality

/-! ## Bundled verification (`Verified` / `AssertSpec.Verified`) -/

section Verified

variable {F H : Type} [FieldModel F]

theorem assertRangeBits_verified {w : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertRangeBitsSpec (F := F) (H := H) w).Verified (assertRangeBits w) :=
  ⟨assertRangeBits_implements hw, assertRangeBits_causal w⟩

theorem assertLimbsRange_verified {w k : Nat} (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertLimbsRangeSpec (F := F) (H := H) (k := k) w).Verified (assertLimbsRange w) :=
  ⟨assertLimbsRange_implements hw, assertLimbsRange_causal w⟩

theorem assertLimbsEq_verified {k : Nat} :
    (assertLimbsEqSpec (F := F) (H := H) (k := k)).Verified
      (fun ab => assertLimbsEq ab.1 ab.2) :=
  ⟨assertLimbsEq_implements, assertLimbsEq_causal⟩

theorem assertLimbsLessThanConst_verified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) :
    (assertLimbsLessThanConstSpec (F := F) (H := H) w mLimbs).Verified
      (assertLimbsLessThanConst w mLimbs) :=
  ⟨assertLimbsLessThanConst_implements hw hmBd, assertLimbsLessThanConst_causal w mLimbs⟩

theorem assertLimbsCanonical_verified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) :
    (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).Verified
      (assertLimbsCanonical w mLimbs) :=
  ⟨assertLimbsCanonical_implements hw hmBd, assertLimbsCanonical_causal w mLimbs⟩

theorem limbsOfBits_verified (k w : Nat) (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (limbsOfBitsSpec (F := F) (H := H) k w).Verified (limbsOfBits k w) :=
  ⟨limbsOfBits_implements k w hw, limbsOfBits_causal k w⟩

theorem limbsToFieldGadget_verified (w : Nat) {k : Nat} :
    (limbsToFieldSpec (F := F) (H := H) (k := k) w).Verified (limbsToFieldGadget w) :=
  ⟨limbsToFieldGadget_implements w, limbsToFieldGadget_causal w⟩

theorem fieldToLimbs_verified (k w fullBits : Nat) (hle : fullBits ≤ k * w)
    (hFull : FieldModel.modulus F ≤ 2 ^ fullBits) (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (fieldToLimbsSpec (F := F) (H := H) k w).Verified (fieldToLimbs k w fullBits hle) :=
  ⟨fieldToLimbs_implements k w fullBits hle hFull hw, fieldToLimbs_causal k w fullBits hle⟩

theorem limbsAdd_verified {w k : Nat} (hw : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsAddSpec (F := F) (H := H) (k := k) w).Verified (limbsAdd w) :=
  ⟨limbsAdd_implements hw, limbsAdd_causal w⟩

theorem limbsMul_verified {w cw k : Nat}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F) :
    (limbsMulSpec (F := F) (H := H) (k := k) w).Verified (limbsMul w cw) :=
  ⟨limbsMul_implements hw1 hcw hmod, limbsMul_causal w cw⟩

theorem limbsReduceWith_verified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : (limbsMulSpec (F := F) (H := H) w).Verified mul')
    (hadd : (limbsAddSpec (F := F) (H := H) w).Verified add') :
    (limbsReduceSpec (F := F) (H := H) w mLimbs).Verified
      (limbsReduceWith w mLimbs mul' add') :=
  ⟨limbsReduceWith_implements hw hmBd hmPos hmul.implements hadd.implements,
   limbsReduceWith_causal w mLimbs hmul.causal hadd.causal⟩

theorem limbsReduce_verified {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsReduceSpec (F := F) (H := H) w mLimbs).Verified
      (limbsReduce (F := F) (H := H) (k := k) w cw mLimbs) :=
  ⟨limbsReduce_implements hw1 hcw hmod hmBd hmPos hAddMod, limbsReduce_causal w cw mLimbs⟩

theorem limbsAddModWith_verified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {add' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsAddOut k (Lin F))}
    (hadd : (limbsAddSpec (F := F) (H := H) w).Verified add') :
    (limbsAddModSpec (F := F) (H := H) w mLimbs).Verified
      (limbsAddModWith w mLimbs add') :=
  ⟨limbsAddModWith_implements hw hmBd hmPos hadd.implements,
   limbsAddModWith_causal w mLimbs hadd.causal⟩

theorem limbsAddMod_verified {w k : Nat} {mLimbs : Limbs k F}
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs) :
    (limbsAddModSpec (F := F) (H := H) w mLimbs).Verified
      (limbsAddMod (F := F) (H := H) (k := k) w mLimbs) :=
  ⟨limbsAddMod_implements hAddMod hmBd hmPos, limbsAddMod_causal w mLimbs⟩

theorem limbsMulModLazyWith_verified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : (limbsMulSpec (F := F) (H := H) w).Verified mul')
    (hadd : (limbsAddSpec (F := F) (H := H) w).Verified add') :
    (limbsMulModLazySpec (F := F) (H := H) w mLimbs).Verified
      (limbsMulModLazyWith w mLimbs mul' add') :=
  ⟨limbsMulModLazyWith_implements hw hmBd hmPos hmul.implements hadd.implements,
   limbsMulModLazyWith_causal w mLimbs hmul.causal hadd.causal⟩

theorem limbsMulModLazy_verified {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsMulModLazySpec (F := F) (H := H) w mLimbs).Verified
      (limbsMulModLazy (F := F) (H := H) (k := k) w cw mLimbs) :=
  ⟨limbsMulModLazy_implements hw1 hcw hmod hmBd hmPos hAddMod,
   limbsMulModLazy_causal w cw mLimbs⟩

theorem limbsMulModWith_verified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    {mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F))}
    {add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F))}
    (hmul : (limbsMulSpec (F := F) (H := H) w).Verified mul')
    (hadd : (limbsAddSpec (F := F) (H := H) w).Verified add') :
    (limbsMulModSpec (F := F) (H := H) w mLimbs).Verified
      (limbsMulModWith w mLimbs mul' add') :=
  ⟨limbsMulModWith_implements hw hmBd hmPos hmul.implements hadd.implements,
   limbsMulModWith_causal w mLimbs hmul.causal hadd.causal⟩

theorem limbsMulMod_verified {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsMulModSpec (F := F) (H := H) w mLimbs).Verified
      (limbsMulMod (F := F) (H := H) (k := k) w cw mLimbs) :=
  ⟨limbsMulMod_implements hw1 hcw hmod hmBd hmPos hAddMod,
   limbsMulMod_causal w cw mLimbs⟩

theorem limbsMulAddModWith_verified {w k : Nat} {mLimbs : Limbs k F}
    {mulMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsMulModOut k (Lin F))}
    {addMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hmulMod : (limbsMulModSpec (F := F) (H := H) w mLimbs).Verified mulMod')
    (haddMod : (limbsAddModSpec (F := F) (H := H) w mLimbs).Verified addMod') :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).Verified
      (fun inp => limbsMulAddModWith mulMod' addMod' inp.1 inp.2.1 inp.2.2) :=
  ⟨limbsMulAddModWith_implements hmulMod.implements haddMod.implements,
   limbsMulAddModWith_causal hmulMod.causal haddMod.causal⟩

theorem limbsMulAddMod_verified {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).Verified
      (fun inp => limbsMulAddMod w cw mLimbs inp.1 inp.2.1 inp.2.2) :=
  ⟨limbsMulAddMod_implements hw1 hcw hmod hmBd hmPos hAddMod,
   limbsMulAddMod_causal w cw mLimbs⟩

theorem assertLimbsCanonicalFast_verified {w k : Nat} {mLimbs : Limbs k F}
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs) :
    (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).Verified
      (assertLimbsCanonicalFast w mLimbs) :=
  ⟨assertLimbsCanonicalFast_implements hw hmBd, assertLimbsCanonicalFast_causal w mLimbs⟩

theorem limbsMulAddModFast_verified {w cw k : Nat} {mLimbs : Limbs k F}
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) :
    (limbsMulAddModSpec (F := F) (H := H) w mLimbs).Verified
      (fun inp => limbsMulAddModFast w cw mLimbs inp.1 inp.2.1 inp.2.2) :=
  ⟨limbsMulAddModFast_implements hw1 hcw hmod hmBd hmPos hAddMod,
   limbsMulAddModFast_causal w cw mLimbs⟩

end Verified

end Lurk
