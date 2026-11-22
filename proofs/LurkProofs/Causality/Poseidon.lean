module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Causality.Cons
public import LurkProofs.Gadgets.Poseidon

/-!
# Witness causality and `Verified` bundles for Poseidon gadgets (`Lurk/Gadgets/Poseidon.lean`)

Proves `GadgetCausal` and `Verified` for every materialized and `Lin.compact` Poseidon gadget:
- `sboxGadget`, `materializeTailAux`, `materializeTail`, `mapVecCircuit`
- `fullRoundGadget`, `partialRoundGadget`, `partialRoundCompactGadget`
- `poseidonPermGadget`, `poseidonPermCompactGadget`
- `poseidonHash2Gadget`, `poseidonHash2CompactGadget`
- `poseidonHash4Gadget`, `poseidonHash4CompactGadget`
- `poseidonSpongeAbsorbGadget`, `poseidonSpongeGadget`
- `poseidonHashPtrsGadget`, `poseidonHashPtrsCompactGadget`
- `consPoseidon`, `consPoseidonCompact`
- `unconsPoseidonUnchecked`, `unconsPoseidon`, `unconsPoseidonCompactUnchecked`,
  `unconsPoseidonCompact`
-/

@[expose] public section

namespace Lurk

/-! ## Pure linear-layer & compaction causality helpers -/

section PureHelpers

variable {F : Type} [PrimeField F]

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

private theorem compact_auxBelow (k : Nat) {l : Lin F} (hl : l.auxBelow k) :
    l.compact.auxBelow k := by
  unfold Lin.compact
  apply ofTerms_auxBelow
  apply mergeSortedAux_auxBelow
  · intro t ht; cases ht
  · intro t ht
    have hmem := (List.mergeSort_perm _ _).subset ht
    exact flattenTerms_auxBelow k l 1 [] hl (fun _ h => by cases h) t hmem

omit [PrimeField F] in
private theorem addRoundConstantsLin_auxBelow {t n : Nat} (rc : Vector F t)
    {s : Vector (Lin F) t} (hs : ∀ (i : Nat) (hi : i < t), s[i].auxBelow n) :
    ∀ (i : Nat) (hi : i < t), (addRoundConstantsLin rc s)[i].auxBelow n := by
  intro i hi
  simp only [addRoundConstantsLin, Vector.getElem_ofFn, Lin.auxBelow_add, Lin.auxBelow_const,
    and_true]
  exact hs i hi

private theorem linDotAux_auxBelow {t n : Nat} (row : Vector F t) {s : Vector (Lin F) t}
    (hs : ∀ (i : Nat) (hi : i < t), s[i].auxBelow n) :
    ∀ (k : Nat) (hk : k ≤ t), (linDotAux row s k hk).auxBelow n := by
  intro k hk
  induction k with
  | zero => trivial
  | succ k ih =>
      cases k with
      | zero => exact hs 0 (by omega)
      | succ k' => exact ⟨ih (by omega), hs (k' + 1) (by omega)⟩

private theorem mdsMulLin_auxBelow {t n : Nat} (mds : Vector (Vector F t) t)
    {s : Vector (Lin F) t} (hs : ∀ (i : Nat) (hi : i < t), s[i].auxBelow n) :
    ∀ (i : Nat) (hi : i < t), (mdsMulLin mds s)[i].auxBelow n := by
  intro i hi
  simp only [mdsMulLin, Vector.getElem_ofFn, linDot]
  exact linDotAux_auxBelow mds[i] hs t (Nat.le_refl t)

private theorem compactState_auxBelow {t n : Nat} {s : Vector (Lin F) t}
    (hs : ∀ (i : Nat) (hi : i < t), s[i].auxBelow n) :
    ∀ (i : Nat) (hi : i < t), (compactState s)[i].auxBelow n := by
  intro i hi
  simp only [compactState, Vector.getElem_map]
  exact compact_auxBelow n (hs i hi)

end PureHelpers

/-! ## Causality (`GadgetCausal`) -/

section Causality

variable {F H : Type} [PrimeField F]

theorem sboxGadget_causal (exp : SboxExp) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single) (sboxGadget exp) := by
  intro n x hx
  simp only [sboxGadget, allWires_single, opsCausal_scope, output_scope, size_scope] at hx ⊢
  cases exp with
  | pow5 =>
      have h1 := square_causal (F := F) (H := H) n x hx
      refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h1 fun m1 x2 hnm1 hx2 => ?_
      have h2 := square_causal (F := F) (H := H) m1 x2 hx2
      refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h2 fun m2 x4 hm12 hx4 => ?_
      exact mul_causal m2 (x4, x) ⟨hx4, hx.mono (Nat.le_trans hnm1 hm12)⟩
  | pow7 =>
      have h1 := square_causal (F := F) (H := H) n x hx
      refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h1 fun m1 x2 hnm1 hx2 => ?_
      have h2 := square_causal (F := F) (H := H) m1 x2 hx2
      refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h2 fun m2 x4 hm12 hx4 => ?_
      have h3 := mul_causal (F := F) (H := H) m2 (x4, x2) ⟨hx4, hx2.mono hm12⟩
      refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h3 fun m3 x6 hm23 hx6 => ?_
      exact mul_causal m3 (x6, x) ⟨hx6, hx.mono (Nat.le_trans hnm1 (Nat.le_trans hm12 hm23))⟩

omit [PrimeField F] in
theorem mapPrefixAux_causal {t : Nat} {f : Lin F → Circuit F H (Lin F)}
    (hf : GadgetCausal (In := Single) (Out := Single) f) :
    ∀ (k : Nat) (hk : k ≤ t),
      GadgetCausal (In := Vec t) (Out := Vec k) (fun s => mapPrefixAux f s k hk) := by
  intro k
  induction k with
  | zero =>
      intro _ n s _
      refine ⟨by simp [mapPrefixAux], fun i hi => by omega⟩
  | succ k ih =>
      intro hk n s hs
      simp only [mapPrefixAux, allWires_vecOf, allWires_single] at hs ⊢
      let Qk : Nat → Vector (Lin F) (k + 1) → Prop :=
        fun m v => ∀ (i : Nat) (hi : i < k + 1), v[i].auxBelow m
      have hinit := ih (Nat.le_of_succ_le hk) n s hs
      refine causal_bind_vec (Q := Qk) hinit fun m1 v hnm1 hv => ?_
      have hy := hf m1 s[k] ((hs k hk).mono hnm1)
      refine causal_bind_lin (Q := Qk) hy fun m2 y hm12 hy' => ?_
      refine ⟨by simp, fun i hi => ?_⟩
      simp only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero]
      by_cases hlt : i < k
      · rw [Vector.getElem_push_lt hlt]
        exact (hv i hlt).mono hm12
      · have heq : i = k := by omega
        subst heq
        rw [Vector.getElem_push_eq]
        exact hy'

omit [PrimeField F] in
theorem mapVecCircuit_causal {t : Nat} {f : Lin F → Circuit F H (Lin F)}
    (hf : GadgetCausal (In := Single) (Out := Single) f) :
    GadgetCausal (In := Vec t) (Out := Vec t) (mapVecCircuit f) :=
  mapPrefixAux_causal hf t (Nat.le_refl t)

theorem materializeTailAux_causal {t : Nat} :
    ∀ (k : Nat) (hk : k ≤ t),
      GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec k)
        (fun s => materializeTailAux s k hk) := by
  intro k
  induction k with
  | zero =>
      intro _ n s _
      refine ⟨by simp [materializeTailAux], fun i hi => by omega⟩
  | succ k ih =>
      cases k with
      | zero =>
          intro hk n s hs
          simp only [allWires_vecOf, allWires_single] at hs ⊢
          refine ⟨by simp [materializeTailAux], fun i hi => ?_⟩
          have hi0 : i = 0 := by omega
          subst hi0
          simpa [materializeTailAux] using hs 0 (by omega)
      | succ k' =>
          intro hk n s hs
          simp only [allWires_vecOf, allWires_single] at hs ⊢
          unfold materializeTailAux
          let Qk : Nat → Vector (Lin F) (k' + 2) → Prop :=
            fun m v => ∀ (i : Nat) (hi : i < k' + 2), v[i].auxBelow m
          have hinit := ih (Nat.le_of_succ_le hk) n s hs
          refine causal_bind_vec (Q := Qk) hinit fun m1 v hnm1 hv => ?_
          have hy := materialize_causal (F := F) (H := H) "materialize" m1 s[k' + 1]
            ((hs (k' + 1) hk).mono hnm1)
          refine causal_bind_lin (Q := Qk) hy fun m2 y hm12 hy' => ?_
          refine ⟨by simp, fun i hi => ?_⟩
          simp only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero]
          by_cases hlt : i < k' + 1
          · rw [Vector.getElem_push_lt hlt]
            exact (hv i hlt).mono hm12
          · have heq : i = k' + 1 := by omega
            subst heq
            rw [Vector.getElem_push_eq]
            exact hy'

theorem materializeTail_causal {t : Nat} :
    GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t) materializeTail :=
  materializeTailAux_causal t (Nat.le_refl t)

theorem fullRoundGadget_causal {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t)
    (rc : Vector F t) :
    GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
      (fullRoundGadget exp mds rc) := by
  intro n s hs
  simp only [fullRoundGadget, allWires_vecOf, allWires_single,
    opsCausal_scope, output_scope, size_scope] at hs ⊢
  let Qt : Nat → Vector (Lin F) t → Prop :=
    fun m v => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m
  have hs1 := addRoundConstantsLin_auxBelow rc hs
  have hmap := mapVecCircuit_causal (sboxGadget_causal (F := F) (H := H) exp)
    n (addRoundConstantsLin rc s) hs1
  refine causal_bind_vec (Q := Qt) hmap fun m v _ hv => ?_
  simpa using mdsMulLin_auxBelow mds hv

omit [PrimeField F] in
private theorem partialRound_s2_auxBelow {t m1 n : Nat} (rc : Vector F t)
    {s : Vector (Lin F) t} {y0 : Lin F} (hnm1 : n ≤ m1)
    (hs1 : ∀ (i : Nat) (hi : i < t), (addRoundConstantsLin rc s)[i].auxBelow n)
    (hy0 : y0.auxBelow m1) :
    ∀ (i : Nat) (hi : i < t),
      (Vector.ofFn fun j : Fin t =>
        if j.val = 0 then y0 else (addRoundConstantsLin rc s)[j])[i].auxBelow m1 := by
  intro i hi
  simp only [Vector.getElem_ofFn]
  split_ifs
  · exact hy0
  · exact (hs1 i hi).mono hnm1

theorem partialRoundGadget_causal {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t)
    (rc : Vector F t) (doMaterialize : Bool := true) :
    GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
      (fun s => partialRoundGadget exp mds rc s doMaterialize) := by
  intro n s hs
  simp only [partialRoundGadget, allWires_vecOf, allWires_single, opsCausal_scope,
    output_scope, size_scope] at hs ⊢
  let Qt : Nat → Vector (Lin F) t → Prop :=
    fun m v => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m
  have hs1 := addRoundConstantsLin_auxBelow rc hs
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceDIte]
    have hy0 := sboxGadget_causal (F := F) (H := H) exp n (addRoundConstantsLin rc s)[0]
      (hs1 0 ht)
    refine causal_bind_lin (Q := Qt) hy0 fun m1 y0 hnm1 hy0' => ?_
    have hs2 := partialRound_s2_auxBelow rc hnm1 hs1 hy0'
    cases doMaterialize with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine causal_bind_vec (Q := Qt) (c := pure _) ⟨by simp, by simpa using hs2⟩
          fun m2 v _ hv => ?_
        simpa using mdsMulLin_auxBelow mds hv
    | true =>
        simp only [↓reduceIte]
        have hmat := materializeTail_causal (F := F) (H := H) m1
          (Vector.ofFn fun j : Fin t => if j.val = 0 then y0 else (addRoundConstantsLin rc s)[j])
          hs2
        refine causal_bind_vec (Q := Qt) hmat fun m2 v _ hv => ?_
        simpa using mdsMulLin_auxBelow mds hv
  · simp only [ht, ↓reduceDIte]
    simpa using mdsMulLin_auxBelow mds hs1

theorem partialRoundCompactGadget_causal {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t)
    (rc : Vector F t) :
    GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
      (partialRoundCompactGadget exp mds rc) := by
  intro n s hs
  simp only [partialRoundCompactGadget, allWires_vecOf, allWires_single, opsCausal_scope,
    output_scope, size_scope] at hs ⊢
  let Qt : Nat → Vector (Lin F) t → Prop :=
    fun m v => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m
  have hs1 := addRoundConstantsLin_auxBelow rc hs
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceDIte]
    have hy0 := sboxGadget_causal (F := F) (H := H) exp n (addRoundConstantsLin rc s)[0]
      (hs1 0 ht)
    refine causal_bind_lin (Q := Qt) hy0 fun m1 y0 hnm1 hy0' => ?_
    have hs2 := partialRound_s2_auxBelow rc hnm1 hs1 hy0'
    simpa using compactState_auxBelow (mdsMulLin_auxBelow mds hs2)
  · simp only [ht, ↓reduceDIte]
    simpa using compactState_auxBelow (mdsMulLin_auxBelow mds hs1)

private theorem fullRoundsLoopGadget_causal {t : Nat} (params : PoseidonParams F t) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds),
      GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
        (fullRoundsLoopGadget params offset k hk) := by
  intro k
  induction k with
  | zero =>
      intro offset _ n s hs
      simpa [fullRoundsLoopGadget] using hs
  | succ k ih =>
      intro offset hk n s hs
      simp only [fullRoundsLoopGadget, allWires_vecOf, allWires_single] at hs ⊢
      let Qt : Nat → Vector (Lin F) t → Prop :=
        fun m v => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m
      have h1 := fullRoundGadget_causal (F := F) (H := H) params.sboxExp params.mds
        params.roundConstants[offset] n s hs
      refine causal_bind_vec (Q := Qt) h1 fun m v _ hv => ?_
      exact ih (offset + 1) (by omega) m v hv

private theorem partialRoundsLoopGadget_causal {t : Nat} (params : PoseidonParams F t)
    (materializePeriod : Nat) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds),
      GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
        (partialRoundsLoopGadget params materializePeriod offset k hk) := by
  intro k
  induction k with
  | zero =>
      intro offset _ n s hs
      simpa [partialRoundsLoopGadget] using hs
  | succ k ih =>
      intro offset hk n s hs
      simp only [partialRoundsLoopGadget, allWires_vecOf, allWires_single] at hs ⊢
      let Qt : Nat → Vector (Lin F) t → Prop :=
        fun m v => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m
      have h1 := partialRoundGadget_causal (F := F) (H := H) params.sboxExp params.mds
        params.roundConstants[offset]
        (materializePeriod > 0 &&
          (offset - params.halfFullRounds + 1) % materializePeriod == 0) n s hs
      refine causal_bind_vec (Q := Qt) h1 fun m v _ hv => ?_
      exact ih (offset + 1) (by omega) m v hv

private theorem partialRoundsCompactLoopGadget_causal {t : Nat} (params : PoseidonParams F t) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds),
      GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
        (partialRoundsCompactLoopGadget params offset k hk) := by
  intro k
  induction k with
  | zero =>
      intro offset _ n s hs
      simpa [partialRoundsCompactLoopGadget] using hs
  | succ k ih =>
      intro offset hk n s hs
      simp only [partialRoundsCompactLoopGadget, allWires_vecOf, allWires_single] at hs ⊢
      let Qt : Nat → Vector (Lin F) t → Prop :=
        fun m v => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m
      have h1 := partialRoundCompactGadget_causal (F := F) (H := H) params.sboxExp params.mds
        params.roundConstants[offset] n s hs
      refine causal_bind_vec (Q := Qt) h1 fun m v _ hv => ?_
      exact ih (offset + 1) (by omega) m v hv

private theorem poseidonPermWith_causal {t : Nat} (params : PoseidonParams F t)
    (partialLoop : Vector (Lin F) t → Circuit F H (Vector (Lin F) t))
    (hpartial : GadgetCausal (In := Vec t) (Out := Vec t) partialLoop) :
    GadgetCausal (In := Vec t) (Out := Vec t) (fun state => do
      let rf := params.halfFullRounds
      let rp := params.partialRounds
      let s1 ← fullRoundsLoopGadget params 0 rf (by omega) state
      let s2 ← partialLoop s1
      fullRoundsLoopGadget params (rf + rp) rf (by omega) s2) := by
  intro n s hs
  simp only [allWires_vecOf, allWires_single] at hs ⊢
  let Qt : Nat → Vector (Lin F) t → Prop :=
    fun m v => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m
  have h1 := fullRoundsLoopGadget_causal (F := F) (H := H) params params.halfFullRounds 0
    (by omega) n s hs
  refine causal_bind_vec (Q := Qt) h1 fun m1 v1 _ hv1 => ?_
  have h2 := hpartial m1 v1 hv1
  refine causal_bind_vec (Q := Qt) h2 fun m2 v2 _ hv2 => ?_
  exact fullRoundsLoopGadget_causal (F := F) (H := H) params params.halfFullRounds
    (params.halfFullRounds + params.partialRounds) (by omega) m2 v2 hv2

theorem poseidonPermGadget_causal {t : Nat} (params : PoseidonParams F t)
    (materializePeriod : Nat := 1) :
    GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
      (fun s => poseidonPermGadget params s materializePeriod) := by
  intro n s hs
  simpa [poseidonPermGadget, opsCausal_scope, output_scope, size_scope] using
    poseidonPermWith_causal params
      (partialRoundsLoopGadget params materializePeriod params.halfFullRounds
        params.partialRounds (by omega))
      (partialRoundsLoopGadget_causal params materializePeriod params.partialRounds
        params.halfFullRounds (by omega)) n s hs

theorem poseidonPermCompactGadget_causal {t : Nat} (params : PoseidonParams F t) :
    GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
      (poseidonPermCompactGadget params) := by
  intro n s hs
  simpa [poseidonPermCompactGadget, opsCausal_scope, output_scope, size_scope] using
    poseidonPermWith_causal params
      (partialRoundsCompactLoopGadget params params.halfFullRounds params.partialRounds (by omega))
      (partialRoundsCompactLoopGadget_causal params params.partialRounds params.halfFullRounds
        (by omega)) n s hs

private theorem poseidonHash2With_causal
    (perm : Vector (Lin F) 3 → Circuit F H (Vector (Lin F) 3))
    (hperm : GadgetCausal (In := Vec 3) (Out := Vec 3) perm) :
    GadgetCausal (In := Pair) (Out := Single) (fun xy => do
      let out ← perm #v[.const ((DomainTag.merkleArity2 : Nat) : F), xy.1, xy.2]
      pure out[1]) := by
  intro n xy hxy
  simp only [allWires_both, allWires_single] at hxy ⊢
  have hinit : ∀ (i : Nat) (hi : i < 3),
      (#v[.const ((DomainTag.merkleArity2 : Nat) : F), xy.1, xy.2])[i].auxBelow n := by
    intro i hi
    match i with
    | 0 => trivial
    | 1 => exact hxy.1
    | 2 => exact hxy.2
  have hp := hperm n #v[.const ((DomainTag.merkleArity2 : Nat) : F), xy.1, xy.2] hinit
  refine causal_bind_vec (Q := fun m (w : Lin F) => w.auxBelow m) hp fun m out _ hout => ?_
  simpa using hout 1 (by omega)

theorem poseidonHash2Gadget_causal (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => poseidonHash2Gadget params xy.1 xy.2 materializePeriod) := by
  intro n xy hxy
  simpa [poseidonHash2Gadget, opsCausal_scope, output_scope, size_scope] using
    poseidonHash2With_causal (fun s => poseidonPermGadget params s materializePeriod)
      (poseidonPermGadget_causal params materializePeriod) n xy hxy

theorem poseidonHash2CompactGadget_causal (params : PoseidonParams F 3) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => poseidonHash2CompactGadget params xy.1 xy.2) := by
  intro n xy hxy
  simpa [poseidonHash2CompactGadget, opsCausal_scope, output_scope, size_scope] using
    poseidonHash2With_causal (poseidonPermCompactGadget params)
      (poseidonPermCompactGadget_causal params) n xy hxy

private theorem poseidonHash4With_causal
    (perm : Vector (Lin F) 5 → Circuit F H (Vector (Lin F) 5))
    (hperm : GadgetCausal (In := Vec 5) (Out := Vec 5) perm) :
    GadgetCausal (In := Both (Both Single Single) (Both Single Single)) (Out := Single)
      (fun abcd => do
        let out ← perm #v[.const ((DomainTag.merkleArity4 : Nat) : F),
          abcd.1.1, abcd.1.2, abcd.2.1, abcd.2.2]
        pure out[1]) := by
  intro n abcd habcd
  simp only [allWires_both, allWires_single] at habcd ⊢
  have hinit : ∀ (i : Nat) (hi : i < 5),
      (#v[.const ((DomainTag.merkleArity4 : Nat) : F),
        abcd.1.1, abcd.1.2, abcd.2.1, abcd.2.2])[i].auxBelow n := by
    intro i hi
    match i with
    | 0 => trivial
    | 1 => exact habcd.1.1
    | 2 => exact habcd.1.2
    | 3 => exact habcd.2.1
    | 4 => exact habcd.2.2
  have hp := hperm n
    #v[.const ((DomainTag.merkleArity4 : Nat) : F),
      abcd.1.1, abcd.1.2, abcd.2.1, abcd.2.2] hinit
  refine causal_bind_vec (Q := fun m (w : Lin F) => w.auxBelow m) hp fun m out _ hout => ?_
  simpa using hout 1 (by omega)

theorem poseidonHash4Gadget_causal (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    GadgetCausal (F := F) (H := H)
      (In := Both (Both Single Single) (Both Single Single)) (Out := Single)
      (fun abcd => poseidonHash4Gadget params abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2 materializePeriod) := by
  intro n abcd habcd
  simpa [poseidonHash4Gadget, opsCausal_scope, output_scope, size_scope] using
    poseidonHash4With_causal (fun s => poseidonPermGadget params s materializePeriod)
      (poseidonPermGadget_causal params materializePeriod) n abcd habcd

theorem poseidonHash4CompactGadget_causal (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H)
      (In := Both (Both Single Single) (Both Single Single)) (Out := Single)
      (fun abcd => poseidonHash4CompactGadget params abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2) := by
  intro n abcd habcd
  simpa [poseidonHash4CompactGadget, opsCausal_scope, output_scope, size_scope] using
    poseidonHash4With_causal (poseidonPermCompactGadget params)
      (poseidonPermCompactGadget_causal params) n abcd habcd

theorem poseidonSpongeAbsorbGadget_causal {r : Nat} (params : PoseidonParams F (r + 1))
    (materializePeriod : Nat := 1) :
    GadgetCausal (F := F) (H := H)
      (In := Both (Vec (r + 1)) (ListOf (Vec r))) (Out := Vec (r + 1))
      (fun sb => poseidonSpongeAbsorbGadget params materializePeriod sb.1 sb.2) := by
  intro n ⟨state, blocks⟩ hsb
  simp only [allWires_both, allWires_vecOf, allWires_listOf, allWires_single] at hsb ⊢
  rcases hsb with ⟨hstate, hblocks⟩
  induction blocks generalizing n state with
  | nil =>
      simpa [poseidonSpongeAbsorbGadget] using hstate
  | cons blk rest ih =>
      have hblk : ∀ (i : Nat) (hi : i < r), blk[i].auxBelow n :=
        hblocks blk (List.mem_cons_self ..)
      have hrest : ∀ b ∈ rest, ∀ (i : Nat) (hi : i < r), b[i].auxBelow n :=
        fun b hb => hblocks b (List.mem_cons_of_mem _ hb)
      let absorbed : Vector (Lin F) (r + 1) := Vector.ofFn fun i : Fin (r + 1) =>
        if h : i.val = 0 then state[0] else state[i] + blk[i.val - 1]'(by omega)
      have habsorbed : ∀ (i : Nat) (hi : i < r + 1), absorbed[i].auxBelow n := by
        intro i hi
        simp only [absorbed, Vector.getElem_ofFn]
        split_ifs
        · exact hstate 0 (by omega)
        · exact ⟨hstate i hi, hblk (i - 1) (by omega)⟩
      simp only [poseidonSpongeAbsorbGadget]
      let Qr : Nat → Vector (Lin F) (r + 1) → Prop :=
        fun m v => ∀ (i : Nat) (hi : i < r + 1), v[i].auxBelow m
      have hperm := poseidonPermGadget_causal (F := F) (H := H) params materializePeriod n
        absorbed habsorbed
      refine causal_bind_vec (Q := Qr) hperm fun m next hnm hnext => ?_
      exact ih m next hnext (fun b hb i hi => (hrest b hb i hi).mono hnm)

theorem poseidonSpongeGadget_causal {r : Nat} (hr : 0 < r)
    (params : PoseidonParams F (r + 1)) (domainTag : F)
    (materializePeriod : Nat := 1) :
    GadgetCausal (F := F) (H := H) (In := ListOf (Vec r)) (Out := Single)
      (fun blocks => poseidonSpongeGadget hr params domainTag blocks materializePeriod) := by
  intro n blocks hblocks
  simp only [poseidonSpongeGadget, allWires_listOf, allWires_vecOf, allWires_single,
    opsCausal_scope, output_scope, size_scope] at hblocks ⊢
  let init : Vector (Lin F) (r + 1) := Vector.ofFn fun i : Fin (r + 1) =>
    if i.val = 0 then .const domainTag else 0
  have hinit : ∀ (i : Nat) (hi : i < r + 1), init[i].auxBelow n := by
    intro i hi
    simp only [init, Vector.getElem_ofFn]
    split_ifs <;> trivial
  cases blocks with
  | nil =>
      have hperm := poseidonPermGadget_causal (F := F) (H := H) params materializePeriod n
        init hinit
      refine causal_bind_vec (Q := fun m (w : Lin F) => w.auxBelow m) hperm fun m out _ hout => ?_
      simpa using hout 1 (by omega)
  | cons blk rest =>
      have habs := poseidonSpongeAbsorbGadget_causal (F := F) (H := H) params materializePeriod
        n (init, blk :: rest) ⟨hinit, hblocks⟩
      refine causal_bind_vec (Q := fun m (w : Lin F) => w.auxBelow m) habs fun m out _ hout => ?_
      simpa using hout 1 (by omega)

theorem poseidonHashPtrsGadget_causal (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    GadgetCausal (F := F) (H := H) (In := Both Ptr Ptr) (Out := Single)
      (fun cd => poseidonHashPtrsGadget params cd materializePeriod) := by
  intro n cd hcd
  simp only [poseidonHashPtrsGadget, allWires_both, allWires_ptr, allWires_single] at hcd ⊢
  exact poseidonHash4Gadget_causal (F := F) (H := H) params materializePeriod n
    ((cd.1.tag, cd.1.hash), (cd.2.tag, cd.2.hash)) ⟨hcd.1, hcd.2⟩

theorem poseidonHashPtrsCompactGadget_causal (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H) (In := Both Ptr Ptr) (Out := Single)
      (poseidonHashPtrsCompactGadget params) := by
  intro n cd hcd
  simp only [poseidonHashPtrsCompactGadget, allWires_both, allWires_ptr, allWires_single] at hcd ⊢
  exact poseidonHash4CompactGadget_causal (F := F) (H := H) params n
    ((cd.1.tag, cd.1.hash), (cd.2.tag, cd.2.hash)) ⟨hcd.1, hcd.2⟩

theorem consPoseidon_causal (params : PoseidonParams F 5) (materializePeriod : Nat := 1) :
    GadgetCausal (F := F) (H := H) (In := Both Ptr Ptr) (Out := Ptr)
      (fun cd => consPoseidon params cd materializePeriod) :=
  consWith_causal (poseidonHashPtrsGadget_causal params materializePeriod)

theorem consPoseidonCompact_causal (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H) (In := Both Ptr Ptr) (Out := Ptr)
      (consPoseidonCompact params) :=
  consWith_causal (poseidonHashPtrsCompactGadget_causal params)

theorem unconsPoseidonUnchecked_causal [HasConsPreimage H F] (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    GadgetCausal (F := F) (H := H) (In := Ptr) (Out := Both Ptr Ptr)
      (fun p => unconsPoseidonUnchecked params p materializePeriod) :=
  unconsUnchecked_causal (poseidonHashPtrsGadget_causal params materializePeriod)

theorem unconsPoseidon_causal [HasConsPreimage H F] (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    GadgetCausal (F := F) (H := H) (In := Ptr) (Out := Both Ptr Ptr)
      (fun p => unconsPoseidon params p materializePeriod) :=
  uncons_causal (poseidonHashPtrsGadget_causal params materializePeriod)

theorem unconsPoseidonCompactUnchecked_causal [HasConsPreimage H F]
    (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H) (In := Ptr) (Out := Both Ptr Ptr)
      (unconsPoseidonCompactUnchecked params) :=
  unconsUnchecked_causal (poseidonHashPtrsCompactGadget_causal params)

theorem unconsPoseidonCompact_causal [HasConsPreimage H F] (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H) (In := Ptr) (Out := Both Ptr Ptr)
      (unconsPoseidonCompact params) :=
  uncons_causal (poseidonHashPtrsCompactGadget_causal params)

end Causality

/-! ## Bundled verification (`Verified`) & sponge/aux `Implements` -/

section Verified

variable {F H : Type} [FieldModel F]

private theorem materializeTailAux_succ_succ {t : Nat} (s : Vector (Lin F) t)
    (k : Nat) (hk : k + 2 ≤ t) :
    materializeTailAux (H := H) s (k + 2) hk = (do
      let init ← materializeTailAux (H := H) s (k + 1) (Nat.le_of_succ_le hk)
      let y ← materialize s[k + 1]
      pure (init.push y)) := by
  rw [materializeTailAux]
  intro _ _ h; exact Nat.succ_ne_zero k h

/-- Specification for `materializeTailAux`: preserves the prefix `0 .. k-1` of lane values. -/
def materializeTailAuxSpec (t k : Nat) (hk : k ≤ t) : Spec F H (Vec t) (Vec k) where
  post s out := out = Vector.ofFn fun i : Fin k => s[i.val]

theorem materializeTailAux_implements {t : Nat} :
    ∀ (k : Nat) (hk : k ≤ t),
      (materializeTailAuxSpec (F := F) (H := H) t k hk).Implements
        (fun s => materializeTailAux (H := H) s k hk) := by
  intro k
  induction k with
  | zero =>
      intro hk
      refine ⟨?_, ?_⟩
      · intro n env s _ _
        simp only [materializeTailAuxSpec, evalShape_vec]
        ext i hi; omega
      · intro n h env s _ _ _
        dsimp only
        unfold materializeTailAux; circuit_simp
  | succ k ih =>
      cases k with
      | zero =>
          intro hk
          refine ⟨?_, ?_⟩
          · intro n env s _ _
            simp only [materializeTailAuxSpec, evalShape_vec]
            ext i hi
            have hi0 : i = 0 := by omega
            subst hi0
            unfold materializeTailAux; circuit_simp; simp
          · intro n h env s _ _ _
            unfold materializeTailAux; circuit_simp
      | succ k' =>
          intro hk
          have hih := ih (Nat.le_of_succ_le hk)
          refine ⟨?_, ?_⟩
          · intro n env s _ hc
            dsimp only at hc ⊢
            rw [materializeTailAux_succ_succ] at hc ⊢
            circuit_simp at hc ⊢
            obtain ⟨hinitC, hmatC⟩ := hc
            have hinit := hih.sound n env s trivial hinitC
            have hlast : env.aux (n + (materializeTailAux (H := H) s (k' + 1)
                (Nat.le_of_succ_le hk)).size n) = s[k' + 1].eval env := by
              simpa [mul_one] using hmatC.symm
            simp only [materializeTailAuxSpec, evalShape_vec] at hinit ⊢
            ext i hi
            simp only [Vector.getElem_map, Vector.getElem_ofFn]
            by_cases hlt : i < k' + 1
            · rw [Vector.getElem_push_lt hlt]
              have hentry := congrArg (fun v : Vector F (k' + 1) => v[i]) hinit
              simpa using hentry
            · have heq : i = k' + 1 := by omega
              subst heq
              rw [Vector.getElem_push_eq]
              exact hlast
          · intro n h env s _ _ hh
            dsimp only at hh ⊢
            rw [materializeTailAux_succ_succ] at hh ⊢
            circuit_simp at hh ⊢
            obtain ⟨hinitH, hmatH⟩ := hh
            exact ⟨hih.complete n h env s trivial trivial hinitH,
              by simpa [mul_one, Circuit.size] using hmatH.symm⟩

theorem materializeTailAux_verified {t : Nat} (k : Nat) (hk : k ≤ t) :
    (materializeTailAuxSpec (F := F) (H := H) t k hk).Verified
      (fun s => materializeTailAux (H := H) s k hk) :=
  ⟨materializeTailAux_implements k hk, materializeTailAux_causal k hk⟩

theorem sboxGadget_verified (exp : SboxExp) :
    (sboxSpec (F := F) (H := H) exp).Verified (sboxGadget (F := F) (H := H) exp) :=
  ⟨sboxGadget_implements exp, sboxGadget_causal exp⟩

theorem materializeTail_verified {t : Nat} :
    (materializeTailSpec (F := F) (H := H) t).Verified (materializeTail (F := F) (H := H)) :=
  ⟨materializeTail_implements, materializeTail_causal⟩

theorem fullRoundGadget_verified {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) :
    (fullRoundSpec (F := F) (H := H) exp mds rc).Verified
      (fullRoundGadget (F := F) (H := H) exp mds rc) :=
  ⟨fullRoundGadget_implements exp mds rc, fullRoundGadget_causal exp mds rc⟩

theorem partialRoundGadget_verified {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) (doMaterialize : Bool := true) :
    (partialRoundSpec (F := F) (H := H) exp mds rc).Verified
      (fun s => partialRoundGadget (F := F) (H := H) exp mds rc s doMaterialize) :=
  ⟨partialRoundGadget_implements exp mds rc doMaterialize,
   partialRoundGadget_causal exp mds rc doMaterialize⟩

theorem partialRoundCompactGadget_verified {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) :
    (partialRoundSpec (F := F) (H := H) exp mds rc).Verified
      (partialRoundCompactGadget (F := F) (H := H) exp mds rc) :=
  ⟨partialRoundCompactGadget_implements exp mds rc,
   partialRoundCompactGadget_causal exp mds rc⟩

theorem poseidonPermGadget_verified {t : Nat} (params : PoseidonParams F t)
    (materializePeriod : Nat := 1) :
    (poseidonPermSpec (F := F) (H := H) params).Verified
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod) :=
  ⟨poseidonPermGadget_implements params materializePeriod,
   poseidonPermGadget_causal params materializePeriod⟩

theorem poseidonPermCompactGadget_verified {t : Nat} (params : PoseidonParams F t) :
    (poseidonPermSpec (F := F) (H := H) params).Verified
      (poseidonPermCompactGadget (F := F) (H := H) params) :=
  ⟨poseidonPermCompactGadget_implements params, poseidonPermCompactGadget_causal params⟩

theorem poseidonHash2Gadget_verified (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    (poseidonHash2Spec (F := F) (H := H) params).Verified
      (fun xy => poseidonHash2Gadget (F := F) (H := H) params xy.1 xy.2 materializePeriod) :=
  ⟨poseidonHash2Gadget_implements params materializePeriod,
   poseidonHash2Gadget_causal params materializePeriod⟩

theorem poseidonHash2CompactGadget_verified (params : PoseidonParams F 3) :
    (poseidonHash2Spec (F := F) (H := H) params).Verified
      (fun xy => poseidonHash2CompactGadget (F := F) (H := H) params xy.1 xy.2) :=
  ⟨poseidonHash2CompactGadget_implements params, poseidonHash2CompactGadget_causal params⟩

theorem poseidonHash4Gadget_verified (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    (poseidonHash4Spec (F := F) (H := H) params).Verified
      (fun abcd => poseidonHash4Gadget (F := F) (H := H) params
        abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2 materializePeriod) :=
  ⟨poseidonHash4Gadget_implements params materializePeriod,
   poseidonHash4Gadget_causal params materializePeriod⟩

theorem poseidonHash4CompactGadget_verified (params : PoseidonParams F 5) :
    (poseidonHash4Spec (F := F) (H := H) params).Verified
      (fun abcd => poseidonHash4CompactGadget (F := F) (H := H) params
        abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2) :=
  ⟨poseidonHash4CompactGadget_implements params, poseidonHash4CompactGadget_causal params⟩

/-- Specification for `poseidonSpongeAbsorbGadget`: exact agreement with native
`poseidonSpongeAbsorb`. -/
def poseidonSpongeAbsorbSpec {r : Nat} (params : PoseidonParams F (r + 1)) :
    Spec F H (Both (Vec (r + 1)) (ListOf (Vec r))) (Vec (r + 1)) where
  post sb out := out = poseidonSpongeAbsorb params sb.1 sb.2

theorem poseidonSpongeAbsorbGadget_implements {r : Nat} (params : PoseidonParams F (r + 1))
    (materializePeriod : Nat := 1) :
    (poseidonSpongeAbsorbSpec (F := F) (H := H) params).Implements
      (fun sb => poseidonSpongeAbsorbGadget (H := H) params materializePeriod sb.1 sb.2) where
  sound := by
    intro n env ⟨state, blocks⟩ _ hc
    simp only [poseidonSpongeAbsorbSpec, evalShape_both, evalShape_vec, evalShape_listOf]
    exact poseidonSpongeAbsorbGadget_sound (H := H) params materializePeriod blocks state n env hc
  complete := by
    intro n h env ⟨state, blocks⟩ _ _ hh
    exact poseidonSpongeAbsorbGadget_complete (H := H) params materializePeriod blocks state n h env hh

theorem poseidonSpongeAbsorbGadget_verified {r : Nat} (params : PoseidonParams F (r + 1))
    (materializePeriod : Nat := 1) :
    (poseidonSpongeAbsorbSpec (F := F) (H := H) params).Verified
      (fun sb => poseidonSpongeAbsorbGadget (H := H) params materializePeriod sb.1 sb.2) :=
  ⟨poseidonSpongeAbsorbGadget_implements params materializePeriod,
   poseidonSpongeAbsorbGadget_causal params materializePeriod⟩

/-- Specification for `poseidonSpongeGadget`: exact agreement with native `poseidonSponge`. -/
def poseidonSpongeSpec {r : Nat} (hr : 0 < r) (params : PoseidonParams F (r + 1))
    (domainTag : F) : Spec F H (ListOf (Vec r)) Single where
  post blocks out := out = poseidonSponge hr params domainTag blocks

theorem poseidonSpongeGadget_implements {r : Nat} (hr : 0 < r)
    (params : PoseidonParams F (r + 1)) (domainTag : F)
    (materializePeriod : Nat := 1) :
    (poseidonSpongeSpec (F := F) (H := H) hr params domainTag).Implements
      (fun blocks => poseidonSpongeGadget (H := H) hr params domainTag blocks materializePeriod) where
  sound := by
    intro n env blocks _ hc
    simp only [poseidonSpongeSpec, evalShape_single, evalShape_listOf]
    exact poseidonSpongeGadget_sound (H := H) hr params domainTag blocks materializePeriod n env hc
  complete := by
    intro n h env blocks _ _ hh
    exact poseidonSpongeGadget_complete (H := H) hr params domainTag blocks materializePeriod
      n h env hh

theorem poseidonSpongeGadget_verified {r : Nat} (hr : 0 < r)
    (params : PoseidonParams F (r + 1)) (domainTag : F)
    (materializePeriod : Nat := 1) :
    (poseidonSpongeSpec (F := F) (H := H) hr params domainTag).Verified
      (fun blocks => poseidonSpongeGadget (H := H) hr params domainTag blocks materializePeriod) :=
  ⟨poseidonSpongeGadget_implements hr params domainTag materializePeriod,
   poseidonSpongeGadget_causal hr params domainTag materializePeriod⟩

theorem poseidonHashPtrsGadget_verified (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    (ptrHashSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).Verified
      (fun cd => poseidonHashPtrsGadget (F := F) (H := H) params cd materializePeriod) :=
  ⟨poseidonHashPtrsGadget_implements params materializePeriod,
   poseidonHashPtrsGadget_causal params materializePeriod⟩

theorem poseidonHashPtrsCompactGadget_verified (params : PoseidonParams F 5) :
    (ptrHashSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).Verified
      (poseidonHashPtrsCompactGadget (F := F) (H := H) params) :=
  ⟨poseidonHashPtrsCompactGadget_implements params, poseidonHashPtrsCompactGadget_causal params⟩

theorem consPoseidon_verified (params : PoseidonParams F 5) (materializePeriod : Nat := 1) :
    (consSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).Verified
      (fun cd => consPoseidon (F := F) (H := H) params cd materializePeriod) :=
  ⟨consPoseidon_implements params materializePeriod, consPoseidon_causal params materializePeriod⟩

theorem consPoseidonCompact_verified (params : PoseidonParams F 5) :
    (consSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).Verified
      (consPoseidonCompact (F := F) (H := H) params) :=
  ⟨consPoseidonCompact_implements params, consPoseidonCompact_causal params⟩

theorem unconsPoseidonUnchecked_verified [HasConsPreimage H F] (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    (unconsSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).Verified
      (fun p => unconsPoseidonUnchecked (F := F) (H := H) params p materializePeriod) :=
  ⟨unconsPoseidonUnchecked_implements params materializePeriod,
   unconsPoseidonUnchecked_causal params materializePeriod⟩

theorem unconsPoseidon_verified [HasConsPreimage H F] (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    (unconsCheckedSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).Verified
      (fun p => unconsPoseidon (F := F) (H := H) params p materializePeriod) :=
  ⟨unconsPoseidon_implements params materializePeriod,
   unconsPoseidon_causal params materializePeriod⟩

theorem unconsPoseidonCompactUnchecked_verified [HasConsPreimage H F]
    (params : PoseidonParams F 5) :
    (unconsSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).Verified
      (unconsPoseidonCompactUnchecked (F := F) (H := H) params) :=
  ⟨unconsPoseidonCompactUnchecked_implements params,
   unconsPoseidonCompactUnchecked_causal params⟩

theorem unconsPoseidonCompact_verified [HasConsPreimage H F] (params : PoseidonParams F 5) :
    (unconsCheckedSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).Verified
      (unconsPoseidonCompact (F := F) (H := H) params) :=
  ⟨unconsPoseidonCompact_implements params, unconsPoseidonCompact_causal params⟩

end Verified

end Lurk
