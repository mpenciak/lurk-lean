module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Compiler
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.Cons
public import Lurk.Gadgets.Poseidon
import Mathlib.FieldTheory.Finite.Basic

/-!
# Verification of Poseidon Hash and Poseidon-backed Lurk Cons Gadgets

Proves single-pass 4-mode `RelocVerified` (`Sound`, `Complete`, `GadgetCausal`, `Reloc.OpsNoPub`,
and `Reloc.OpsAuxOnlyCausal`) for:
* `materializeTailAux`, `materializeTail` (tree-resetting wire allocations via `materialize`);
* `sboxGadget` (`x^5` and `x^7`, matching both native `sbox` and algebraic `x ^ exp.exponent`);
* `addRoundConstantsLin`, `linDot`, `mdsMulLin`, `compactState` (zero-constraint linear layers);
* `fullRoundGadget`, `partialRoundGadget`, and `partialRoundCompactGadget`;
* `poseidonPermGadget` and `poseidonPermCompactGadget` (by induction on round loops — O(1) proof
  size independent of round count, holding for all `PoseidonParams F t`);
* `poseidonHash2Gadget`, `poseidonHash2CompactGadget`, `poseidonHash4Gadget`,
  `poseidonHash4CompactGadget`, `poseidonSpongeAbsorbGadget`, and `poseidonSpongeGadget`;
* D12 compositional verification of `poseidonHashPtrsGadget`, `poseidonHashPtrsCompactGadget`,
  `consPoseidon`, `consPoseidonCompact`, `unconsPoseidon`, `unconsPoseidonCompact`,
  `unconsPoseidonUnchecked`, and `unconsPoseidonCompactUnchecked`;
* Parameter validity (`PoseidonParams.Valid`) and permutation bijectivity (`poseidonPerm_bijective`).
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk

open scoped Std.WP

/-! ## Structural `wfBelow` & `[PrimeField F]` causality helpers -/

section PrimeFieldHelpers

variable {F H : Type} [PrimeField F]

omit [PrimeField F] in
theorem addRoundConstantsLin_wfBelow {t : Nat} {noPub : Bool} {n : Nat}
    (rc : Vector F t) {state : Vector (Lin F) t}
    (hs : ∀ (i : Nat) (hi : i < t), state[i].wfBelow noPub n) :
    ∀ (i : Nat) (hi : i < t), (addRoundConstantsLin rc state)[i].wfBelow noPub n := by
  intro i hi
  simp only [addRoundConstantsLin, Vector.getElem_ofFn, Lin.wfBelow_add, Lin.wfBelow_const, and_true]
  exact hs i hi

theorem linDotAux_wfBelow {t : Nat} {noPub : Bool} {n : Nat}
    (row : Vector F t) {state : Vector (Lin F) t}
    (hs : ∀ (i : Nat) (hi : i < t), state[i].wfBelow noPub n) :
    ∀ (k : Nat) (hk : k ≤ t), (linDotAux row state k hk).wfBelow noPub n
  | 0, _ => by simp [linDotAux]
  | 1, hk => by
      simp only [linDotAux, Lin.wfBelow_scale]
      exact hs 0 (by omega)
  | k + 2, hk => by
      have hstep : linDotAux row state (k + 2) hk =
          linDotAux row state (k + 1) (Nat.le_of_succ_le hk) + .scale row[k + 1] state[k + 1] := by
        rw [linDotAux]
        intro _ _ h; exact Nat.succ_ne_zero k h
      rw [hstep, Lin.wfBelow_add, Lin.wfBelow_scale]
      exact ⟨linDotAux_wfBelow row hs (k + 1) (Nat.le_of_succ_le hk), hs (k + 1) (by omega)⟩

theorem linDot_wfBelow {t : Nat} {noPub : Bool} {n : Nat}
    (row : Vector F t) {state : Vector (Lin F) t}
    (hs : ∀ (i : Nat) (hi : i < t), state[i].wfBelow noPub n) :
    (linDot row state).wfBelow noPub n :=
  linDotAux_wfBelow row hs t (Nat.le_refl t)

theorem mdsMulLin_wfBelow {t : Nat} {noPub : Bool} {n : Nat}
    (mds : Vector (Vector F t) t) {state : Vector (Lin F) t}
    (hs : ∀ (i : Nat) (hi : i < t), state[i].wfBelow noPub n) :
    ∀ (i : Nat) (hi : i < t), (mdsMulLin mds state)[i].wfBelow noPub n := by
  intro i hi
  simp only [mdsMulLin, Vector.getElem_ofFn]
  exact linDot_wfBelow mds[i] hs

theorem compactState_wfBelow {t : Nat} {noPub : Bool} {n : Nat}
    {state : Vector (Lin F) t}
    (hs : ∀ (i : Nat) (hi : i < t), state[i].wfBelow noPub n) :
    ∀ (i : Nat) (hi : i < t), (compactState state)[i].wfBelow noPub n := by
  intro i hi
  simp only [compactState, Vector.getElem_map]
  exact Lin.wfBelow_compact (hs i hi)

/-! ### `[PrimeField F]` causality projections (for downstream `[PrimeField F]` callers) -/

theorem sboxGadget_causal (exp : SboxExp) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single) (sboxGadget exp) := by
  intro n x hx
  simp only [sboxGadget, allWires_single, opsCausal_scope, output_scope, size_scope] at hx ⊢
  cases exp with
  | pow5 =>
      refine causal_bind_lin (Q := fun m (w : Lin F) => w.auxBelow m)
        (square_causal (F := F) (H := H) n x hx) fun m1 x2 hm1 hx2 => ?_
      refine causal_bind_lin (Q := fun m (w : Lin F) => w.auxBelow m)
        (square_causal (F := F) (H := H) m1 x2 hx2) fun m2 x4 hm2 hx4 => ?_
      exact mul_causal (F := F) (H := H) m2 (x4, x) ⟨hx4, hx.mono (Nat.le_trans hm1 hm2)⟩
  | pow7 =>
      refine causal_bind_lin (Q := fun m (w : Lin F) => w.auxBelow m)
        (square_causal (F := F) (H := H) n x hx) fun m1 x2 hm1 hx2 => ?_
      refine causal_bind_lin (Q := fun m (w : Lin F) => w.auxBelow m)
        (square_causal (F := F) (H := H) m1 x2 hx2) fun m2 x4 hm2 hx4 => ?_
      refine causal_bind_lin (Q := fun m (w : Lin F) => w.auxBelow m)
        (mul_causal (F := F) (H := H) m2 (x4, x2) ⟨hx4, hx2.mono hm2⟩) fun m3 x6 hm3 hx6 => ?_
      exact mul_causal (F := F) (H := H) m3 (x6, x)
        ⟨hx6, hx.mono (Nat.le_trans hm1 (Nat.le_trans hm2 hm3))⟩

omit [PrimeField F] in
theorem mapPrefixAux_causal {t : Nat} {f : Lin F → Circuit F H (Lin F)}
    (hf : GadgetCausal (In := Single) (Out := Single) f) :
    ∀ (k : Nat) (hk : k ≤ t),
      GadgetCausal (In := Vec t) (Out := Vec k) (fun s => mapPrefixAux f s k hk)
  | 0, _ => by
      intro n _ _
      simp only [mapPrefixAux, opsCausal_pure, Circuit.output_pure, Circuit.size_pure,
        Nat.add_zero, true_and]
      intro i hi; omega
  | k + 1, hk => by
      intro n s hs
      simp only [mapPrefixAux] at hs ⊢
      refine causal_bind_vec (Q := fun m (v : Vector (Lin F) (k + 1)) =>
          ∀ (i : Nat) (hi : i < k + 1), v[i].auxBelow m)
        (mapPrefixAux_causal hf k (Nat.le_of_succ_le hk) n s hs) fun m1 init hm01 hinit => ?_
      refine causal_bind_lin (Q := fun m (v : Vector (Lin F) (k + 1)) =>
          ∀ (i : Nat) (hi : i < k + 1), v[i].auxBelow m)
        (hf m1 s[k] ((hs k hk).mono hm01)) fun m2 y hm12 hy => ?_
      refine ⟨by simp, ?_⟩
      simp only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero]
      intro i hi
      by_cases hik : i < k
      · rw [Vector.getElem_push_lt hik]
        exact (hinit i hik).mono hm12
      · have hieq : i = k := by omega
        subst hieq
        rw [Vector.getElem_push_eq]
        exact hy

omit [PrimeField F] in
theorem mapVecCircuit_causal {t : Nat} {f : Lin F → Circuit F H (Lin F)}
    (hf : GadgetCausal (In := Single) (Out := Single) f) :
    GadgetCausal (In := Vec t) (Out := Vec t) (mapVecCircuit f) :=
  mapPrefixAux_causal hf t (Nat.le_refl t)

theorem fullRoundGadget_causal {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t)
    (rc : Vector F t) :
    GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t) (fullRoundGadget exp mds rc) := by
  intro n s hs
  simp only [fullRoundGadget, opsCausal_scope, output_scope, size_scope] at hs ⊢
  have hs1 : ∀ (i : Nat) (hi : i < t), (addRoundConstantsLin rc s)[i].auxBelow n := fun i hi =>
    (addRoundConstantsLin_wfBelow (noPub := false) rc (fun j hj => ⟨trivial, hs j hj⟩) i hi).2
  refine causal_bind_vec (Q := fun m (v : Vector (Lin F) t) => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m)
    (mapVecCircuit_causal (sboxGadget_causal exp) n (addRoundConstantsLin rc s) hs1)
    fun m1 s2 _ hs2 => ?_
  refine ⟨by simp, ?_⟩
  simp only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero]
  exact fun i hi =>
    (mdsMulLin_wfBelow (noPub := false) mds (fun j hj => ⟨trivial, hs2 j hj⟩) i hi).2

theorem partialRoundCompactGadget_causal {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t)
    (rc : Vector F t) :
    GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
      (partialRoundCompactGadget exp mds rc) := by
  intro n s hs
  simp only [partialRoundCompactGadget, opsCausal_scope, output_scope, size_scope] at hs ⊢
  have hs1 : ∀ (i : Nat) (hi : i < t), (addRoundConstantsLin rc s)[i].auxBelow n := fun i hi =>
    (addRoundConstantsLin_wfBelow (noPub := false) rc (fun j hj => ⟨trivial, hs j hj⟩) i hi).2
  by_cases ht : 0 < t
  · simp only [dite_eq_left ht]
    refine causal_bind_lin (Q := fun m (v : Vector (Lin F) t) => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m)
      (sboxGadget_causal exp n (addRoundConstantsLin rc s)[0] (hs1 0 ht)) fun m1 y0 hm01 hy0 => ?_
    have hs2 : ∀ (i : Nat) (hi : i < t),
        (Vector.ofFn fun j : Fin t => if j.val = 0 then y0 else (addRoundConstantsLin rc s)[j])[i].auxBelow m1 := by
      intro i hi; simp only [Vector.getElem_ofFn]; split_ifs
      · exact hy0
      · exact (hs1 i hi).mono hm01
    refine ⟨by simp, ?_⟩
    simp only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero]
    exact fun i hi => (compactState_wfBelow (noPub := false)
      (mdsMulLin_wfBelow (noPub := false) mds (fun j hj => ⟨trivial, hs2 j hj⟩)) i hi).2
  · simp only [dite_eq_right ht, opsCausal_pure, Circuit.output_pure, Circuit.size_pure,
      Nat.add_zero, true_and]
    exact fun i hi => (compactState_wfBelow (noPub := false)
      (mdsMulLin_wfBelow (noPub := false) mds (fun j hj => ⟨trivial, hs1 j hj⟩)) i hi).2

private theorem fullRoundsLoopGadget_causal {t : Nat} (params : PoseidonParams F t) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds),
      GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
        (fullRoundsLoopGadget params offset k hk)
  | 0, _, _ => fun n s hs => by simpa [fullRoundsLoopGadget] using hs
  | k + 1, offset, hk => fun n s hs => by
      simp only [fullRoundsLoopGadget]
      exact causal_bind_vec (Q := fun m (v : Vector (Lin F) t) => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m)
        (fullRoundGadget_causal params.sboxExp params.mds params.roundConstants[offset] n s hs)
        fun m1 s' _ hs' => fullRoundsLoopGadget_causal params k (offset + 1) (by omega) m1 s' hs'

private theorem partialRoundsCompactLoopGadget_causal {t : Nat} (params : PoseidonParams F t) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds),
      GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
        (partialRoundsCompactLoopGadget params offset k hk)
  | 0, _, _ => fun n s hs => by simpa [partialRoundsCompactLoopGadget] using hs
  | k + 1, offset, hk => fun n s hs => by
      simp only [partialRoundsCompactLoopGadget]
      exact causal_bind_vec (Q := fun m (v : Vector (Lin F) t) => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m)
        (partialRoundCompactGadget_causal params.sboxExp params.mds params.roundConstants[offset] n s hs)
        fun m1 s' _ hs' =>
          partialRoundsCompactLoopGadget_causal params k (offset + 1) (by omega) m1 s' hs'

theorem poseidonPermCompactGadget_causal {t : Nat} (params : PoseidonParams F t) :
    GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
      (poseidonPermCompactGadget (F := F) (H := H) params) := by
  intro n s hs
  simp only [poseidonPermCompactGadget, opsCausal_scope, output_scope, size_scope]
  refine causal_bind_vec (Q := fun m (v : Vector (Lin F) t) => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m)
    (fullRoundsLoopGadget_causal params params.halfFullRounds 0 (by omega) n s hs)
    fun m1 s1 _ hs1 => ?_
  refine causal_bind_vec (Q := fun m (v : Vector (Lin F) t) => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m)
    (partialRoundsCompactLoopGadget_causal params params.partialRounds
      params.halfFullRounds (by omega) m1 s1 hs1)
    fun m2 s2 _ hs2 => ?_
  exact fullRoundsLoopGadget_causal params params.halfFullRounds
    (params.halfFullRounds + params.partialRounds) (by omega) m2 s2 hs2

end PrimeFieldHelpers

section PoseidonGadgets

variable {F H : Type} [FieldModel F]

/-! ## Algebraic S-box identities -/

theorem sbox_pow5_eq_pow (x : F) : sbox .pow5 x = x ^ 5 := by
  simp only [sbox]; ring

theorem sbox_pow7_eq_pow (x : F) : sbox .pow7 x = x ^ 7 := by
  simp only [sbox]; ring

theorem sbox_eq_pow (exp : SboxExp) (x : F) : sbox exp x = x ^ exp.exponent := by
  cases exp
  · exact sbox_pow5_eq_pow x
  · exact sbox_pow7_eq_pow x

/-! ## Pure linear layer evaluation lemmas (0 constraints) -/

theorem eval_addRoundConstantsLin {t : Nat} (env : Env F)
    (rc : Vector F t) (state : Vector (Lin F) t) :
    (addRoundConstantsLin rc state).map (Lin.eval env) =
      addRoundConstants rc (state.map (Lin.eval env)) := by
  ext i hi
  simp [addRoundConstantsLin, addRoundConstants]

theorem eval_linDotAux {t : Nat} (env : Env F)
    (row : Vector F t) (state : Vector (Lin F) t) :
    ∀ (k : Nat) (hk : k ≤ t),
      (linDotAux row state k hk).eval env = dotAux row (state.map (Lin.eval env)) k hk
  | 0, _ => by simp [linDotAux, dotAux]
  | 1, hk => by simp [linDotAux, dotAux]
  | k + 2, hk => by
      have hstep : linDotAux row state (k + 2) hk =
          linDotAux row state (k + 1) (Nat.le_of_succ_le hk) + .scale row[k + 1] state[k + 1] := by
        rw [linDotAux]
        intro _ _ h; exact Nat.succ_ne_zero k h
      rw [hstep, Lin.eval_add, Lin.eval_scale,
        eval_linDotAux env row state (k + 1) (Nat.le_of_succ_le hk)]
      simp [dotAux]

theorem eval_linDot {t : Nat} (env : Env F)
    (row : Vector F t) (state : Vector (Lin F) t) :
    (linDot row state).eval env = dotProd row (state.map (Lin.eval env)) :=
  eval_linDotAux env row state t (Nat.le_refl t)

theorem eval_mdsMulLin {t : Nat} (env : Env F)
    (mds : Vector (Vector F t) t) (state : Vector (Lin F) t) :
    (mdsMulLin mds state).map (Lin.eval env) =
      mdsMul mds (state.map (Lin.eval env)) := by
  ext i hi
  simp [mdsMulLin, mdsMul, eval_linDot]

theorem eval_compactState {t : Nat} (env : Env F) (state : Vector (Lin F) t) :
    (compactState state).map (Lin.eval env) = state.map (Lin.eval env) := by
  ext i hi
  simp [compactState, Lin.eval_compact]

/-! ## Tail wire materialization (`materializeTailAux`, `materializeTail`) -/

/-- Specification for `materializeTailAux`: returns the `k`-element prefix of `s` unchanged. -/
def materializeTailAuxSpec (t k : Nat) (hk : k ≤ t) : Spec F H (Vec t) (Vec k) where
  post s out := out = Vector.ofFn fun i : Fin k => s[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)

private theorem materializeTailAux_triple {t : Nat} (s : Vector (Lin F) t) :
    ∀ (k : Nat) (hk : k ≤ t)
      (post : Vector (Lin F) k → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (materializeTailAux (H := H) s k hk)
        (fun mode n =>
          (match mode with
            | .sound _ | .complete _ _ => True
            | .causal noPub => ∀ (i : Nat) (hi : i < t), s[i].wfBelow noPub n) ∧
          ∀ (r : Vector (Lin F) k) (m : Nat), n ≤ m →
            (match mode with
              | .sound env | .complete _ env =>
                  ∀ (i : Nat) (hi : i < k), r[i].eval env = (s[i]'(Nat.lt_of_lt_of_le hi hk)).eval env
              | .causal noPub => ∀ (i : Nat) (hi : i < k), r[i].wfBelow noPub m) →
            post r mode m)
        post eposts
  | 0, _, post, eposts => by
      unfold materializeTailAux
      sym =>
        vcgen
        · tactic =>
            split_cmode
            all_goals (rename_i hpre; exact hpre.2 #v[] _ (Nat.le_refl _) (fun i hi => by omega))
  | 1, hk, post, eposts => by
      have h1 : materializeTailAux (H := H) s 1 hk = pure #v[s[0]] := rfl
      rw [h1]
      sym =>
        vcgen
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i env hpre
              refine hpre.2 _ _ (Nat.le_refl _) (fun i hi => ?_)
              have hi0 : i = 0 := by omega
              subst hi0; rfl
            case causal.false | causal.true =>
              rename_i hpre
              refine hpre.2 _ _ (Nat.le_refl _) (fun i hi => ?_)
              have hi0 : i = 0 := by omega
              subst hi0; exact hpre.1 0 hk
  | k + 2, hk, post, eposts => by
      have hstep : materializeTailAux (H := H) s (k + 2) hk = (do
          let init ← materializeTailAux (H := H) s (k + 1) (Nat.le_of_succ_le hk)
          let y ← materialize s[k + 1]
          pure (init.push y)) := by
        rw [materializeTailAux]
        intro _ _ h; exact Nat.succ_ne_zero k h
      rw [hstep]
      have hih := materializeTailAux_triple s (k + 1) (Nat.le_of_succ_le hk)
      sym =>
        vcgen [hih]
        · tactic => split_cmode; all_goals grind
        · tactic =>
            split_cmode
            case causal.false | causal.true =>
              rename_i hpre _
              exact (hpre.1 (k + 1) hk).mono (by omega)
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i env hpre hinit hy
              refine hpre.2 _ _ (by omega) (fun i hi => ?_)
              by_cases hik : i < k + 1
              · rw [Vector.getElem_push_lt hik]; exact hinit i hik
              · have hieq : i = k + 1 := by omega
                subst hieq; rw [Vector.getElem_push_eq]; exact hy
            case causal.false | causal.true =>
              rename_i hpre hinit hy
              refine hpre.2 _ _ (by omega) (fun i hi => ?_)
              by_cases hik : i < k + 1
              · rw [Vector.getElem_push_lt hik]; exact (hinit i hik).mono (by omega)
              · have hieq : i = k + 1 := by omega
                subst hieq; rw [Vector.getElem_push_eq]; exact hy

theorem materializeTailAux_relocVerified {t : Nat} (k : Nat) (hk : k ≤ t) :
    (materializeTailAuxSpec (F := F) (H := H) t k hk).RelocVerified
      (fun s => materializeTailAux (H := H) s k hk) := by
  apply cwp_to_relocVerified
  intro s
  unfold materializeTailAuxSpec
  have ht := materializeTailAux_triple (F := F) (H := H) s k hk
  sym =>
    vcgen [ht]
    · tactic => split_cmode; all_goals grind
    · tactic =>
        split_cmode
        case sound | complete =>
          rename_i env hres
          ext i hi
          simpa using hres i hi
        case causal.false | causal.true => exact ‹_›

/-- Specification for `materializeTail`: preserves every lane of the state vector. -/
def materializeTailSpec (t : Nat) : Spec F H (fun α => Vector α t) (fun α => Vector α t) where
  post s out := out = s

theorem materializeTail_relocVerified {t : Nat} :
    (materializeTailSpec (F := F) (H := H) t).RelocVerified
      (materializeTail (F := F) (H := H) (t := t)) := by
  apply cwp_to_relocVerified
  intro s
  unfold materializeTail materializeTailSpec
  have ht := materializeTailAux_triple (F := F) (H := H) s t (Nat.le_refl t)
  sym =>
    vcgen [ht]
    · tactic => split_cmode; all_goals grind
    · tactic =>
        split_cmode
        case sound | complete =>
          rename_i env hres
          ext i hi
          simpa using hres i hi
        case causal.false | causal.true => exact ‹_›

@[spec] theorem materializeTail_spec {t : Nat} (s : Vector (Lin F) t)
    (post : Vector (Lin F) t → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (materializeTail (H := H) s)
      (fun mode n =>
        (match mode with
          | .sound _ | .complete _ _ => True
          | .causal noPub => ∀ (i : Nat) (hi : i < t), s[i].wfBelow noPub n) ∧
        ∀ (r : Vector (Lin F) t) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env => r.map (Lin.eval env) = s.map (Lin.eval env)
            | .causal noPub => ∀ (i : Nat) (hi : i < t), r[i].wfBelow noPub m) →
          post r mode m)
      post eposts := by
  have ht := (materializeTail_relocVerified (F := F) (H := H) (t := t)).spec s post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨trivial, fun r m hnm hr => hcont r m hnm (by simpa [materializeTailSpec] using hr)⟩
  | complete _ _ =>
      exact ⟨⟨trivial, trivial⟩, fun r m hnm hr => hcont r m hnm (by simpa [materializeTailSpec] using hr)⟩
  | causal _ => exact ⟨hpre, hcont⟩

/-! ## S-box gadget (`sboxGadget`) -/

/-- Specification for `sboxGadget exp`: outputs `sbox exp x` (`x^5` or `x^7`). -/
def sboxSpec (exp : SboxExp) : Spec F H Single Single where
  post x y := y = sbox exp x

theorem sboxGadget_relocVerified (exp : SboxExp) :
    (sboxSpec (F := F) (H := H) exp).RelocVerified (sboxGadget (F := F) (H := H) exp) := by
  apply cwp_to_relocVerified
  intro x
  cases exp <;> (unfold sboxGadget sboxSpec sbox; circuit_verify)

@[spec] theorem sboxGadget_spec (exp : SboxExp) (x : Lin F)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (sboxGadget (H := H) exp x)
      (fun mode n =>
        (match mode with
          | .sound _ | .complete _ _ => True
          | .causal noPub => x.wfBelow noPub n) ∧
        ∀ (y : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env => y.eval env = sbox exp (x.eval env)
            | .causal noPub => y.wfBelow noPub m) →
          post y mode m)
      post eposts := by
  have ht := (sboxGadget_relocVerified (F := F) (H := H) exp).spec x post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨trivial, hcont⟩
  | complete _ _ => exact ⟨⟨trivial, trivial⟩, hcont⟩
  | causal _ => exact ⟨hpre, hcont⟩

theorem sboxGadget_sound (exp : SboxExp) :
    Sound (sboxGadget (F := F) (H := H) exp) (sboxSpec exp) :=
  (sboxGadget_relocVerified exp).sound
theorem sboxGadget_sound_pow (exp : SboxExp) (n : Nat) (env : Env F) (x : Lin F)
    (hc : ConstraintsHold env ((sboxGadget (H := H) exp x).ops n)) :
    ((sboxGadget (H := H) exp x).output n).eval env = (x.eval env) ^ exp.exponent := by
  have h := sboxGadget_sound (F := F) (H := H) exp n env x trivial hc
  simpa [sboxSpec, sbox_eq_pow] using h

/-! ## Vector map helper (`mapPrefixAux`, `mapVecCircuit`) -/

private theorem mapPrefixAux_triple {t : Nat} {g : F → F}
    {f : Lin F → Circuit F H (Lin F)}
    (hf : (Spec.ofFun (F := F) (H := H) (In := Single) (Out := Single) g).RelocVerified f)
    (s : Vector (Lin F) t) :
    ∀ (k : Nat) (hk : k ≤ t)
      (post : Vector (Lin F) k → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (mapPrefixAux f s k hk)
        (fun mode n =>
          (match mode with
            | .sound _ | .complete _ _ => True
            | .causal noPub => ∀ (i : Nat) (hi : i < t), s[i].wfBelow noPub n) ∧
          ∀ (r : Vector (Lin F) k) (m : Nat), n ≤ m →
            (match mode with
              | .sound env | .complete _ env =>
                  ∀ (i : Nat) (hi : i < k), r[i].eval env = g ((s[i]'(Nat.lt_of_lt_of_le hi hk)).eval env)
              | .causal noPub => ∀ (i : Nat) (hi : i < k), r[i].wfBelow noPub m) →
            post r mode m)
        post eposts
  | 0, _, post, eposts => by
      unfold mapPrefixAux
      sym =>
        vcgen
        · tactic =>
            split_cmode
            all_goals (rename_i hpre; exact hpre.2 #v[] _ (Nat.le_refl _) (fun i hi => by omega))
  | k + 1, hk, post, eposts => by
      have hfS := hf.spec
      have hih := mapPrefixAux_triple hf s k (Nat.le_of_succ_le hk)
      unfold mapPrefixAux
      sym =>
        vcgen [hfS, hih]
        · tactic => split_cmode; all_goals grind
        · tactic =>
            split_cmode
            case sound => trivial
            case complete => exact ⟨trivial, trivial⟩
            case causal.false | causal.true =>
              rename_i hpre _
              exact (hpre.1 k hk).mono (by omega)
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i env hpre hinit hy
              refine hpre.2 _ _ (by omega) (fun i hi => ?_)
              by_cases hik : i < k
              · rw [Vector.getElem_push_lt hik]; exact hinit i hik
              · have hieq : i = k := by omega
                subst hieq; rw [Vector.getElem_push_eq]; exact hy
            case causal.false | causal.true =>
              rename_i hpre hinit hy
              refine hpre.2 _ _ (by omega) (fun i hi => ?_)
              by_cases hik : i < k
              · rw [Vector.getElem_push_lt hik]; exact (hinit i hik).mono (by omega)
              · have hieq : i = k := by omega
                subst hieq; rw [Vector.getElem_push_eq]; exact hy

private theorem mapVecCircuit_triple {t : Nat} {g : F → F}
    {f : Lin F → Circuit F H (Lin F)}
    (hf : (Spec.ofFun (F := F) (H := H) (In := Single) (Out := Single) g).RelocVerified f)
    (s : Vector (Lin F) t)
    (post : Vector (Lin F) t → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (mapVecCircuit f s)
      (fun mode n =>
        (match mode with
          | .sound _ | .complete _ _ => True
          | .causal noPub => ∀ (i : Nat) (hi : i < t), s[i].wfBelow noPub n) ∧
        ∀ (r : Vector (Lin F) t) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                r.map (Lin.eval env) = (s.map (Lin.eval env)).map g
            | .causal noPub => ∀ (i : Nat) (hi : i < t), r[i].wfBelow noPub m) →
          post r mode m)
      post eposts := by
  have ht := mapPrefixAux_triple hf s t (Nat.le_refl t) post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound env =>
      refine ⟨trivial, fun r m hnm hr => hcont r m hnm ?_⟩
      ext i hi; simpa using hr i hi
  | complete _ env =>
      refine ⟨trivial, fun r m hnm hr => hcont r m hnm ?_⟩
      ext i hi; simpa using hr i hi
  | causal _ => exact ⟨hpre, hcont⟩

/-! ## Full and partial round gadgets (`fullRoundGadget`, `partialRoundGadget`, `partialRoundCompactGadget`) -/

/-- Specification for `fullRoundGadget`. -/
def fullRoundSpec {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t) (rc : Vector F t) :
    Spec F H (fun α => Vector α t) (fun α => Vector α t) where
  post s out := out = fullRound exp mds rc s

theorem fullRoundGadget_relocVerified {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) :
    (fullRoundSpec (F := F) (H := H) exp mds rc).RelocVerified
      (fullRoundGadget (F := F) (H := H) exp mds rc) := by
  apply cwp_to_relocVerified
  intro s
  unfold fullRoundGadget fullRoundSpec
  have hsbox : (Spec.ofFun (F := F) (H := H) (In := Single) (Out := Single) (sbox exp)).RelocVerified
      (sboxGadget (F := F) (H := H) exp) := sboxGadget_relocVerified exp
  have hmap := mapVecCircuit_triple (t := t) hsbox
  sym =>
    vcgen [hmap]
    · tactic =>
        split_cmode
        case causal.false | causal.true =>
          rename_i hpre
          exact addRoundConstantsLin_wfBelow rc hpre
    · tactic =>
        split_cmode
        case sound | complete =>
          rename_i env hs2
          rw [eval_mdsMulLin, hs2, eval_addRoundConstantsLin]
          simp only [fullRound]
          congr 1; ext i hi; simp
        case causal.false | causal.true =>
          rename_i _ hs2
          exact mdsMulLin_wfBelow mds hs2

@[spec] theorem fullRoundGadget_spec {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) (s : Vector (Lin F) t)
    (post : Vector (Lin F) t → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (fullRoundGadget (H := H) exp mds rc s)
      (fun mode n =>
        (match mode with
          | .sound _ | .complete _ _ => True
          | .causal noPub => ∀ (i : Nat) (hi : i < t), s[i].wfBelow noPub n) ∧
        ∀ (r : Vector (Lin F) t) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                r.map (Lin.eval env) = fullRound exp mds rc (s.map (Lin.eval env))
            | .causal noPub => ∀ (i : Nat) (hi : i < t), r[i].wfBelow noPub m) →
          post r mode m)
      post eposts := by
  have ht := (fullRoundGadget_relocVerified (F := F) (H := H) exp mds rc).spec s post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨trivial, fun r m hnm hr => hcont r m hnm (by simpa [fullRoundSpec] using hr)⟩
  | complete _ _ =>
      exact ⟨⟨trivial, trivial⟩, fun r m hnm hr => hcont r m hnm (by simpa [fullRoundSpec] using hr)⟩
  | causal _ => exact ⟨hpre, hcont⟩

/-- Specification for `partialRoundGadget` and `partialRoundCompactGadget`. -/
def partialRoundSpec {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t) (rc : Vector F t) :
    Spec F H (fun α => Vector α t) (fun α => Vector α t) where
  post s out := out = partialRound exp mds rc s

private theorem eval_partialRound_s2 {t : Nat} (env : Env F) (exp : SboxExp)
    (rc : Vector F t) (s : Vector (Lin F) t) {y0 : Lin F} (ht : 0 < t)
    (hy0 : y0.eval env = sbox exp ((addRoundConstantsLin rc s)[0].eval env)) :
    (Vector.ofFn fun i : Fin t =>
        if i.val = 0 then y0 else (addRoundConstantsLin rc s)[i]).map (Lin.eval env) =
      Vector.ofFn fun i : Fin t =>
        if i.val = 0 then sbox exp (addRoundConstants rc (s.map (Lin.eval env)))[i]
        else (addRoundConstants rc (s.map (Lin.eval env)))[i] := by
  ext i hi
  by_cases hi0 : i = 0
  · subst hi0
    simp [addRoundConstantsLin, addRoundConstants, hy0]
  · simp [hi0, addRoundConstantsLin, addRoundConstants]

theorem partialRoundGadget_relocVerified {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) (doMaterialize : Bool := true) :
    (partialRoundSpec (F := F) (H := H) exp mds rc).RelocVerified
      (fun s => partialRoundGadget (F := F) (H := H) exp mds rc s doMaterialize) := by
  apply cwp_to_relocVerified
  intro s
  unfold partialRoundGadget partialRoundSpec
  by_cases ht : 0 < t
  · simp only [dite_eq_left ht]
    cases doMaterialize with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        sym =>
          vcgen
          · tactic =>
              split_cmode
              case causal.false | causal.true =>
                rename_i hpre
                exact addRoundConstantsLin_wfBelow rc hpre 0 ht
          · tactic =>
              split_cmode
              case sound | complete =>
                rename_i _ hy0
                rw [eval_mdsMulLin, eval_partialRound_s2 _ exp rc s ht hy0]
                rfl
              case causal.false | causal.true =>
                rename_i hpre hy0
                refine mdsMulLin_wfBelow mds (fun i hi => ?_)
                simp only [Vector.getElem_ofFn]; split_ifs
                · exact hy0
                · exact (addRoundConstantsLin_wfBelow rc hpre i hi).mono (by omega)
    | true =>
        simp only [↓reduceIte]
        sym =>
          vcgen
          · tactic =>
              split_cmode
              case causal.false | causal.true =>
                rename_i hpre
                exact addRoundConstantsLin_wfBelow rc hpre 0 ht
          · tactic =>
              split_cmode
              case causal.false | causal.true =>
                rename_i hpre hy0
                intro i hi
                simp only [Vector.getElem_ofFn]; split_ifs
                · exact hy0
                · exact (addRoundConstantsLin_wfBelow rc hpre i hi).mono (by omega)
          · tactic =>
              split_cmode
              case sound | complete =>
                rename_i _ hy0 hs3
                rw [eval_mdsMulLin, hs3, eval_partialRound_s2 _ exp rc s ht hy0]
                rfl
              case causal.false | causal.true =>
                rename_i _ _ hs3
                exact mdsMulLin_wfBelow mds hs3
  · simp only [dite_eq_right ht]
    sym =>
      vcgen
      · tactic =>
          split_cmode
          case sound | complete =>
            ext i hi; omega
          case causal.false | causal.true =>
            rename_i hpre
            exact mdsMulLin_wfBelow mds (addRoundConstantsLin_wfBelow rc hpre)

@[spec] theorem partialRoundGadget_spec {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) (s : Vector (Lin F) t)
    (doMaterialize : Bool := true)
    (post : Vector (Lin F) t → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (partialRoundGadget (H := H) exp mds rc s doMaterialize)
      (fun mode n =>
        (match mode with
          | .sound _ | .complete _ _ => True
          | .causal noPub => ∀ (i : Nat) (hi : i < t), s[i].wfBelow noPub n) ∧
        ∀ (r : Vector (Lin F) t) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                r.map (Lin.eval env) = partialRound exp mds rc (s.map (Lin.eval env))
            | .causal noPub => ∀ (i : Nat) (hi : i < t), r[i].wfBelow noPub m) →
          post r mode m)
      post eposts := by
  have ht := (partialRoundGadget_relocVerified (F := F) (H := H) exp mds rc doMaterialize).spec s post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨trivial, fun r m hnm hr => hcont r m hnm (by simpa [partialRoundSpec] using hr)⟩
  | complete _ _ =>
      exact ⟨⟨trivial, trivial⟩, fun r m hnm hr => hcont r m hnm (by simpa [partialRoundSpec] using hr)⟩
  | causal _ => exact ⟨hpre, hcont⟩

theorem partialRoundCompactGadget_relocVerified {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) :
    (partialRoundSpec (F := F) (H := H) exp mds rc).RelocVerified
      (partialRoundCompactGadget (F := F) (H := H) exp mds rc) := by
  apply cwp_to_relocVerified
  intro s
  unfold partialRoundCompactGadget partialRoundSpec
  by_cases ht : 0 < t
  · simp only [dite_eq_left ht]
    sym =>
      vcgen
      · tactic =>
          split_cmode
          case causal.false | causal.true =>
            rename_i hpre
            exact addRoundConstantsLin_wfBelow rc hpre 0 ht
      · tactic =>
          split_cmode
          case sound | complete =>
            rename_i _ hy0
            rw [eval_compactState, eval_mdsMulLin, eval_partialRound_s2 _ exp rc s ht hy0]
            rfl
          case causal.false | causal.true =>
            rename_i hpre hy0
            refine compactState_wfBelow (mdsMulLin_wfBelow mds (fun i hi => ?_))
            simp only [Vector.getElem_ofFn]; split_ifs
            · exact hy0
            · exact (addRoundConstantsLin_wfBelow rc hpre i hi).mono (by omega)
  · simp only [dite_eq_right ht]
    sym =>
      vcgen
      · tactic =>
          split_cmode
          case sound | complete =>
            ext i hi; omega
          case causal.false | causal.true =>
            rename_i hpre
            exact compactState_wfBelow (mdsMulLin_wfBelow mds (addRoundConstantsLin_wfBelow rc hpre))

@[spec] theorem partialRoundCompactGadget_spec {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) (s : Vector (Lin F) t)
    (post : Vector (Lin F) t → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (partialRoundCompactGadget (H := H) exp mds rc s)
      (fun mode n =>
        (match mode with
          | .sound _ | .complete _ _ => True
          | .causal noPub => ∀ (i : Nat) (hi : i < t), s[i].wfBelow noPub n) ∧
        ∀ (r : Vector (Lin F) t) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                r.map (Lin.eval env) = partialRound exp mds rc (s.map (Lin.eval env))
            | .causal noPub => ∀ (i : Nat) (hi : i < t), r[i].wfBelow noPub m) →
          post r mode m)
      post eposts := by
  have ht := (partialRoundCompactGadget_relocVerified (F := F) (H := H) exp mds rc).spec s post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨trivial, fun r m hnm hr => hcont r m hnm (by simpa [partialRoundSpec] using hr)⟩
  | complete _ _ =>
      exact ⟨⟨trivial, trivial⟩, fun r m hnm hr => hcont r m hnm (by simpa [partialRoundSpec] using hr)⟩
  | causal _ => exact ⟨hpre, hcont⟩

/-! ## Round loops and full Poseidon permutations -/

private theorem fullRoundsLoopGadget_triple {t : Nat} (params : PoseidonParams F t) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds)
      (s : Vector (Lin F) t)
      (post : Vector (Lin F) t → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (fullRoundsLoopGadget (H := H) params offset k hk s)
        (fun mode n =>
          (match mode with
            | .sound _ | .complete _ _ => True
            | .causal noPub => ∀ (i : Nat) (hi : i < t), s[i].wfBelow noPub n) ∧
          ∀ (r : Vector (Lin F) t) (m : Nat), n ≤ m →
            (match mode with
              | .sound env | .complete _ env =>
                  r.map (Lin.eval env) = fullRoundsLoop params offset k hk (s.map (Lin.eval env))
              | .causal noPub => ∀ (i : Nat) (hi : i < t), r[i].wfBelow noPub m) →
            post r mode m)
        post eposts
  | 0, _, _, s, post, eposts => by
      unfold fullRoundsLoopGadget
      sym =>
        vcgen
        · tactic =>
            split_cmode
            all_goals (rename_i hpre; exact hpre.2 s _ (Nat.le_refl _) (by grind [fullRoundsLoop]))
  | k + 1, offset, hk, s, post, eposts => by
      have hih := fullRoundsLoopGadget_triple params k (offset + 1) (by omega)
      unfold fullRoundsLoopGadget
      sym =>
        vcgen [hih]
        · tactic => split_cmode; all_goals grind
        · tactic => split_cmode; all_goals grind
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i env hpre hs' hrec
              exact hpre.2 _ _ (by omega) (by rw [hrec, hs']; rfl)
            case causal.false | causal.true =>
              rename_i hpre _ hrec
              exact hpre.2 _ _ (by omega) hrec

private theorem partialRoundsLoopGadget_triple {t : Nat} (params : PoseidonParams F t)
    (materializePeriod : Nat) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds)
      (s : Vector (Lin F) t)
      (post : Vector (Lin F) t → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (partialRoundsLoopGadget (H := H) params materializePeriod offset k hk s)
        (fun mode n =>
          (match mode with
            | .sound _ | .complete _ _ => True
            | .causal noPub => ∀ (i : Nat) (hi : i < t), s[i].wfBelow noPub n) ∧
          ∀ (r : Vector (Lin F) t) (m : Nat), n ≤ m →
            (match mode with
              | .sound env | .complete _ env =>
                  r.map (Lin.eval env) = partialRoundsLoop params offset k hk (s.map (Lin.eval env))
              | .causal noPub => ∀ (i : Nat) (hi : i < t), r[i].wfBelow noPub m) →
            post r mode m)
        post eposts
  | 0, _, _, s, post, eposts => by
      unfold partialRoundsLoopGadget
      sym =>
        vcgen
        · tactic =>
            split_cmode
            all_goals (rename_i hpre; exact hpre.2 s _ (Nat.le_refl _) (by grind [partialRoundsLoop]))
  | k + 1, offset, hk, s, post, eposts => by
      have hih := partialRoundsLoopGadget_triple params materializePeriod k (offset + 1) (by omega)
      unfold partialRoundsLoopGadget
      sym =>
        vcgen [hih]
        · tactic => split_cmode; all_goals grind
        · tactic => split_cmode; all_goals grind
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i env hpre hs' hrec
              exact hpre.2 _ _ (by omega) (by rw [hrec, hs']; rfl)
            case causal.false | causal.true =>
              rename_i hpre _ hrec
              exact hpre.2 _ _ (by omega) hrec

private theorem partialRoundsCompactLoopGadget_triple {t : Nat} (params : PoseidonParams F t) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds)
      (s : Vector (Lin F) t)
      (post : Vector (Lin F) t → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (partialRoundsCompactLoopGadget (H := H) params offset k hk s)
        (fun mode n =>
          (match mode with
            | .sound _ | .complete _ _ => True
            | .causal noPub => ∀ (i : Nat) (hi : i < t), s[i].wfBelow noPub n) ∧
          ∀ (r : Vector (Lin F) t) (m : Nat), n ≤ m →
            (match mode with
              | .sound env | .complete _ env =>
                  r.map (Lin.eval env) = partialRoundsLoop params offset k hk (s.map (Lin.eval env))
              | .causal noPub => ∀ (i : Nat) (hi : i < t), r[i].wfBelow noPub m) →
            post r mode m)
        post eposts
  | 0, _, _, s, post, eposts => by
      unfold partialRoundsCompactLoopGadget
      sym =>
        vcgen
        · tactic =>
            split_cmode
            all_goals (rename_i hpre; exact hpre.2 s _ (Nat.le_refl _) (by grind [partialRoundsLoop]))
  | k + 1, offset, hk, s, post, eposts => by
      have hih := partialRoundsCompactLoopGadget_triple params k (offset + 1) (by omega)
      unfold partialRoundsCompactLoopGadget
      sym =>
        vcgen [hih]
        · tactic => split_cmode; all_goals grind
        · tactic => split_cmode; all_goals grind
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i env hpre hs' hrec
              exact hpre.2 _ _ (by omega) (by rw [hrec, hs']; rfl)
            case causal.false | causal.true =>
              rename_i hpre _ hrec
              exact hpre.2 _ _ (by omega) hrec

/-- Generic specification for any width-`t` permutation gadget matching `nativePerm` (D12). -/
def permSpec {t : Nat} (nativePerm : Vector F t → Vector F t) :
    Spec F H (fun α => Vector α t) (fun α => Vector α t) where
  post s out := out = nativePerm s

/-- Specification for `poseidonPermGadget` and `poseidonPermCompactGadget`. -/
abbrev poseidonPermSpec {t : Nat} (params : PoseidonParams F t) :
    Spec F H (fun α => Vector α t) (fun α => Vector α t) :=
  permSpec (poseidonPerm params)

theorem poseidonPermGadget_relocVerified {t : Nat} (params : PoseidonParams F t)
    (materializePeriod : Nat := 1) :
    (poseidonPermSpec (F := F) (H := H) params).RelocVerified
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod) := by
  apply cwp_to_relocVerified
  intro s
  unfold poseidonPermGadget poseidonPermSpec permSpec
  have hf := fullRoundsLoopGadget_triple (F := F) (H := H) params
  have hp := partialRoundsLoopGadget_triple (F := F) (H := H) params materializePeriod
  sym =>
    vcgen [hf, hp]
    all_goals tactic =>
      clear hf hp
      split_cmode
      all_goals first
        | exact ‹_›
        | (rename_i _ _ h1 h2 h3; rw [h3, h2, h1]; rfl)

@[spec] theorem poseidonPermGadget_spec {t : Nat} (params : PoseidonParams F t)
    (s : Vector (Lin F) t) (materializePeriod : Nat := 1)
    (post : Vector (Lin F) t → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (poseidonPermGadget (H := H) params s materializePeriod)
      (fun mode n =>
        (match mode with
          | .sound _ | .complete _ _ => True
          | .causal noPub => ∀ (i : Nat) (hi : i < t), s[i].wfBelow noPub n) ∧
        ∀ (r : Vector (Lin F) t) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                r.map (Lin.eval env) = poseidonPerm params (s.map (Lin.eval env))
            | .causal noPub => ∀ (i : Nat) (hi : i < t), r[i].wfBelow noPub m) →
          post r mode m)
      post eposts := by
  have ht := (poseidonPermGadget_relocVerified (F := F) (H := H) params materializePeriod).spec s post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨trivial, fun r m hnm hr => hcont r m hnm (by simpa [poseidonPermSpec, permSpec] using hr)⟩
  | complete _ _ =>
      exact ⟨⟨trivial, trivial⟩, fun r m hnm hr => hcont r m hnm (by simpa [poseidonPermSpec, permSpec] using hr)⟩
  | causal _ => exact ⟨hpre, hcont⟩

theorem poseidonPermCompactGadget_relocVerified {t : Nat} (params : PoseidonParams F t) :
    (poseidonPermSpec (F := F) (H := H) params).RelocVerified
      (poseidonPermCompactGadget (F := F) (H := H) params) := by
  apply cwp_to_relocVerified
  intro s
  unfold poseidonPermCompactGadget poseidonPermSpec permSpec
  have hf := fullRoundsLoopGadget_triple (F := F) (H := H) params
  have hp := partialRoundsCompactLoopGadget_triple (F := F) (H := H) params
  sym =>
    vcgen [hf, hp]
    all_goals tactic =>
      clear hf hp
      split_cmode
      all_goals first
        | exact ‹_›
        | (rename_i _ _ h1 h2 h3; rw [h3, h2, h1]; rfl)

@[spec] theorem poseidonPermCompactGadget_spec {t : Nat} (params : PoseidonParams F t)
    (s : Vector (Lin F) t)
    (post : Vector (Lin F) t → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (poseidonPermCompactGadget (H := H) params s)
      (fun mode n =>
        (match mode with
          | .sound _ | .complete _ _ => True
          | .causal noPub => ∀ (i : Nat) (hi : i < t), s[i].wfBelow noPub n) ∧
        ∀ (r : Vector (Lin F) t) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                r.map (Lin.eval env) = poseidonPerm params (s.map (Lin.eval env))
            | .causal noPub => ∀ (i : Nat) (hi : i < t), r[i].wfBelow noPub m) →
          post r mode m)
      post eposts := by
  have ht := (poseidonPermCompactGadget_relocVerified (F := F) (H := H) params).spec s post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨trivial, fun r m hnm hr => hcont r m hnm (by simpa [poseidonPermSpec, permSpec] using hr)⟩
  | complete _ _ =>
      exact ⟨⟨trivial, trivial⟩, fun r m hnm hr => hcont r m hnm (by simpa [poseidonPermSpec, permSpec] using hr)⟩
  | causal _ => exact ⟨hpre, hcont⟩

theorem poseidonPermCompactGadget_sound {t : Nat} (params : PoseidonParams F t) :
    Sound (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (poseidonPermCompactGadget (F := F) (H := H) params) (poseidonPermSpec params) :=
  (poseidonPermCompactGadget_relocVerified params).sound
theorem poseidonPermCompactGadget_complete {t : Nat} (params : PoseidonParams F t) :
    Complete (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (poseidonPermCompactGadget (F := F) (H := H) params) (poseidonPermSpec params) :=
  (poseidonPermCompactGadget_relocVerified params).complete

/-! ## Fixed-arity hash gadgets (`poseidonHash2*`, `poseidonHash4*`) -/

/-- Generic specification for any 2-to-1 hash gadget matching `hash2` (D12). -/
def hash2Spec (hash2 : F → F → F) : Spec F H Pair Single where
  post xy out := out = hash2 xy.1 xy.2

/-- Specification for `poseidonHash2Gadget` and `poseidonHash2CompactGadget`. -/
abbrev poseidonHash2Spec (params : PoseidonParams F 3) : Spec F H Pair Single :=
  hash2Spec (poseidonHash2 params)

theorem poseidonHash2Gadget_relocVerified (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    (poseidonHash2Spec (F := F) (H := H) params).RelocVerified
      (fun xy => poseidonHash2Gadget (F := F) (H := H) params xy.1 xy.2 materializePeriod) := by
  apply cwp_to_relocVerified
  intro xy
  unfold poseidonHash2Gadget poseidonHash2Spec hash2Spec
  sym =>
    vcgen
    · tactic =>
        split_cmode
        case causal.false | causal.true =>
          rename_i hpre
          intro i hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          · simp
          · exact hpre.1
          · exact hpre.2
    · tactic =>
        split_cmode
        case sound | complete =>
          rename_i env hout
          have h1 := congrArg (fun v : Vector F 3 => v[1]) hout
          simpa [poseidonHash2] using h1
        case causal.false | causal.true =>
          rename_i _ hout
          exact hout 1 (by omega)

theorem poseidonHash2Gadget_implements (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    Implements (In := Both Single Single) (Out := Single)
      (fun xy => poseidonHash2Gadget (F := F) (H := H) params xy.1 xy.2 materializePeriod)
      (poseidonHash2Spec params) :=
  (poseidonHash2Gadget_relocVerified params materializePeriod).implements
theorem poseidonHash2Gadget_causal (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => poseidonHash2Gadget params xy.1 xy.2 materializePeriod) :=
  (poseidonHash2Gadget_relocVerified params materializePeriod).causal

theorem poseidonHash2CompactGadget_relocVerified (params : PoseidonParams F 3) :
    (poseidonHash2Spec (F := F) (H := H) params).RelocVerified
      (fun xy => poseidonHash2CompactGadget (F := F) (H := H) params xy.1 xy.2) := by
  apply cwp_to_relocVerified
  intro xy
  unfold poseidonHash2CompactGadget poseidonHash2Spec hash2Spec
  sym =>
    vcgen
    · tactic =>
        split_cmode
        case causal.false | causal.true =>
          rename_i hpre
          intro i hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          · simp
          · exact hpre.1
          · exact hpre.2
    · tactic =>
        split_cmode
        case sound | complete =>
          rename_i env hout
          have h1 := congrArg (fun v : Vector F 3 => v[1]) hout
          simpa [poseidonHash2] using h1
        case causal.false | causal.true =>
          rename_i _ hout
          exact hout 1 (by omega)

/-- Specification for `poseidonHash4Gadget` and `poseidonHash4CompactGadget`. -/
def poseidonHash4Spec (params : PoseidonParams F 5) :
    Spec F H (Both Pair Pair) Single where
  post abcd out := out = poseidonHash4 params abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2

theorem poseidonHash4Gadget_relocVerified (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    (poseidonHash4Spec (F := F) (H := H) params).RelocVerified
      (fun abcd => poseidonHash4Gadget (F := F) (H := H) params
        abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2 materializePeriod) := by
  apply cwp_to_relocVerified
  intro abcd
  unfold poseidonHash4Gadget poseidonHash4Spec
  sym =>
    vcgen
    · tactic =>
        split_cmode
        case causal.false | causal.true =>
          rename_i hpre
          intro i hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact hpre.1.1
          · exact hpre.1.2
          · exact hpre.2.1
          · exact hpre.2.2
    · tactic =>
        split_cmode
        case sound | complete =>
          rename_i env hout
          have h1 := congrArg (fun v : Vector F 5 => v[1]) hout
          simpa [poseidonHash4] using h1
        case causal.false | causal.true =>
          rename_i _ hout
          exact hout 1 (by omega)

@[spec] theorem poseidonHash4Gadget_spec (params : PoseidonParams F 5)
    (a b c d : Lin F) (materializePeriod : Nat := 1)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (poseidonHash4Gadget (H := H) params a b c d materializePeriod)
      (fun mode n =>
        (match mode with
          | .sound _ | .complete _ _ => True
          | .causal noPub =>
              a.wfBelow noPub n ∧ b.wfBelow noPub n ∧ c.wfBelow noPub n ∧ d.wfBelow noPub n) ∧
        ∀ (r : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                r.eval env = poseidonHash4 params (a.eval env) (b.eval env) (c.eval env) (d.eval env)
            | .causal noPub => r.wfBelow noPub m) →
          post r mode m)
      post eposts := by
  have ht := (poseidonHash4Gadget_relocVerified (F := F) (H := H) params materializePeriod).spec
    ((a, b), (c, d)) post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨trivial, fun r m hnm hr => hcont r m hnm (by simpa [poseidonHash4Spec] using hr)⟩
  | complete _ _ =>
      exact ⟨⟨trivial, trivial⟩, fun r m hnm hr => hcont r m hnm (by simpa [poseidonHash4Spec] using hr)⟩
  | causal _ => exact ⟨⟨⟨hpre.1, hpre.2.1⟩, ⟨hpre.2.2.1, hpre.2.2.2⟩⟩, hcont⟩

theorem poseidonHash4CompactGadget_relocVerified (params : PoseidonParams F 5) :
    (poseidonHash4Spec (F := F) (H := H) params).RelocVerified
      (fun abcd => poseidonHash4CompactGadget (F := F) (H := H) params
        abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2) := by
  apply cwp_to_relocVerified
  intro abcd
  unfold poseidonHash4CompactGadget poseidonHash4Spec
  sym =>
    vcgen
    · tactic =>
        split_cmode
        case causal.false | causal.true =>
          rename_i hpre
          intro i hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact hpre.1.1
          · exact hpre.1.2
          · exact hpre.2.1
          · exact hpre.2.2
    · tactic =>
        split_cmode
        case sound | complete =>
          rename_i env hout
          have h1 := congrArg (fun v : Vector F 5 => v[1]) hout
          simpa [poseidonHash4] using h1
        case causal.false | causal.true =>
          rename_i _ hout
          exact hout 1 (by omega)

@[spec] theorem poseidonHash4CompactGadget_spec (params : PoseidonParams F 5)
    (a b c d : Lin F)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (poseidonHash4CompactGadget (H := H) params a b c d)
      (fun mode n =>
        (match mode with
          | .sound _ | .complete _ _ => True
          | .causal noPub =>
              a.wfBelow noPub n ∧ b.wfBelow noPub n ∧ c.wfBelow noPub n ∧ d.wfBelow noPub n) ∧
        ∀ (r : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                r.eval env = poseidonHash4 params (a.eval env) (b.eval env) (c.eval env) (d.eval env)
            | .causal noPub => r.wfBelow noPub m) →
          post r mode m)
      post eposts := by
  have ht := (poseidonHash4CompactGadget_relocVerified (F := F) (H := H) params).spec
    ((a, b), (c, d)) post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨trivial, fun r m hnm hr => hcont r m hnm (by simpa [poseidonHash4Spec] using hr)⟩
  | complete _ _ =>
      exact ⟨⟨trivial, trivial⟩, fun r m hnm hr => hcont r m hnm (by simpa [poseidonHash4Spec] using hr)⟩
  | causal _ => exact ⟨⟨⟨hpre.1, hpre.2.1⟩, ⟨hpre.2.2.1, hpre.2.2.2⟩⟩, hcont⟩

/-! ## Sponge gadgets (`poseidonSpongeAbsorbGadget`, `poseidonSpongeGadget`) -/

/-- Specification for `poseidonSpongeAbsorbGadget`. -/
def poseidonSpongeAbsorbSpec {r : Nat} (params : PoseidonParams F (r + 1)) :
    Spec F H (Both (Vec (r + 1)) (ListOf (Vec r))) (Vec (r + 1)) where
  post sb out := out = poseidonSpongeAbsorb params sb.1 sb.2

private theorem poseidonSpongeAbsorbGadget_triple {r : Nat} (params : PoseidonParams F (r + 1))
    (materializePeriod : Nat := 1) :
    ∀ (blocks : List (Vector (Lin F) r)) (state : Vector (Lin F) (r + 1))
      (post : Vector (Lin F) (r + 1) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (poseidonSpongeAbsorbGadget (H := H) params materializePeriod state blocks)
        (fun mode n =>
          (match mode with
            | .sound _ | .complete _ _ => True
            | .causal noPub =>
                (∀ (i : Nat) (hi : i < r + 1), state[i].wfBelow noPub n) ∧
                ∀ blk ∈ blocks, ∀ (i : Nat) (hi : i < r), blk[i].wfBelow noPub n) ∧
          ∀ (out : Vector (Lin F) (r + 1)) (m : Nat), n ≤ m →
            (match mode with
              | .sound env | .complete _ env =>
                  out.map (Lin.eval env) =
                    poseidonSpongeAbsorb params (state.map (Lin.eval env))
                      (blocks.map fun blk => blk.map (Lin.eval env))
              | .causal noPub => ∀ (i : Nat) (hi : i < r + 1), out[i].wfBelow noPub m) →
            post out mode m)
        post eposts
  | [], state, post, eposts => by
      unfold poseidonSpongeAbsorbGadget
      sym =>
        vcgen
        · tactic =>
            split_cmode
            all_goals (rename_i hpre; exact hpre.2 state _ (Nat.le_refl _) (by grind [poseidonSpongeAbsorb]))
  | blk :: rest, state, post, eposts => by
      have hih := poseidonSpongeAbsorbGadget_triple params materializePeriod rest
      unfold poseidonSpongeAbsorbGadget
      sym =>
        vcgen [hih]
        · tactic =>
            split_cmode
            case causal.false | causal.true =>
              rename_i hpre
              intro i hi
              simp only [absorbed, Vector.getElem_ofFn]
              split_ifs
              · exact hpre.1.1 0 (by omega)
              · rw [Lin.wfBelow_add]
                exact ⟨hpre.1.1 i hi, hpre.1.2 blk (List.mem_cons_self ..) (i - 1) (by omega)⟩
        · tactic =>
            split_cmode
            case causal.false | causal.true =>
              rename_i hpre hperm
              refine ⟨hperm, fun b hb i hi =>
                (hpre.1.2 b (List.mem_cons_of_mem _ hb) i hi).mono (by omega)⟩
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i env hpre hperm hrec
              refine hpre.2 _ _ (by omega) ?_
              rw [hrec, hperm]
              simp only [poseidonSpongeAbsorb, List.map_cons]
              congr 2
              ext i hi
              by_cases hi0 : i = 0
              · subst hi0; simp [absorbed]
              · simp [absorbed, hi0]
            case causal.false | causal.true =>
              rename_i hpre _ hrec
              exact hpre.2 _ _ (by omega) hrec

theorem poseidonSpongeAbsorbGadget_relocVerified {r : Nat} (params : PoseidonParams F (r + 1))
    (materializePeriod : Nat := 1) :
    (poseidonSpongeAbsorbSpec (F := F) (H := H) params).RelocVerified
      (fun sb => poseidonSpongeAbsorbGadget (F := F) (H := H) params materializePeriod sb.1 sb.2) := by
  apply cwp_to_relocVerified
  intro ⟨state, blocks⟩
  unfold poseidonSpongeAbsorbSpec
  dsimp only
  have ht := poseidonSpongeAbsorbGadget_triple (F := F) (H := H) params materializePeriod
  sym =>
    vcgen [ht]
    · tactic => split_cmode; all_goals grind
    · tactic =>
        split_cmode
        case sound | complete =>
          rename_i hres
          simpa [evalShape, Shape.map] using hres
        case causal.false | causal.true => exact ‹_›

/-- Specification for `poseidonSpongeGadget`. -/
def poseidonSpongeSpec {r : Nat} (hr : 0 < r) (params : PoseidonParams F (r + 1))
    (domainTag : F) : Spec F H (ListOf (Vec r)) Single where
  post blocks out := out = poseidonSponge hr params domainTag blocks

theorem poseidonSpongeGadget_relocVerified {r : Nat} (hr : 0 < r)
    (params : PoseidonParams F (r + 1)) (domainTag : F) (materializePeriod : Nat := 1) :
    (poseidonSpongeSpec (F := F) (H := H) hr params domainTag).RelocVerified
      (fun blocks => poseidonSpongeGadget (F := F) (H := H) hr params domainTag blocks
        materializePeriod) := by
  apply cwp_to_relocVerified
  intro blocks
  unfold poseidonSpongeGadget poseidonSpongeSpec
  have hinit_eval : ∀ env : Env F,
      (Vector.ofFn fun i : Fin (r + 1) =>
        if i.val = 0 then Lin.const domainTag else (0 : Lin F)).map (Lin.eval env) =
      Vector.ofFn (fun i : Fin (r + 1) => if i.val = 0 then domainTag else 0) := by
    intro env; ext i hi; by_cases hi0 : i = 0 <;> simp [hi0]
  have hinit_wf : ∀ (noPub : Bool) (n : Nat) (i : Nat) (hi : i < r + 1),
      (Vector.ofFn fun i : Fin (r + 1) =>
        if i.val = 0 then Lin.const domainTag else (0 : Lin F))[i].wfBelow noPub n := by
    intro noPub n i hi; simp only [Vector.getElem_ofFn]; split_ifs <;> simp
  cases blocks with
  | nil =>
      sym =>
        vcgen
        · tactic =>
            split_cmode
            case causal.false | causal.true => exact hinit_wf _ _
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i env _ hperm
              have h1 := congrArg (fun v : Vector F (r + 1) => v[1]'(by omega)) hperm
              have h2 : Vector.map (Lin.eval env) _ =
                  Vector.ofFn (fun i : Fin (r + 1) => if i.val = 0 then domainTag else 0) :=
                hinit_eval env
              rw [h2] at h1
              simpa [poseidonSponge] using h1
            case causal.false | causal.true =>
              rename_i _ hperm
              exact hperm 1 (by omega)
  | cons blk rest =>
      have habs := poseidonSpongeAbsorbGadget_triple (F := F) (H := H) params materializePeriod
      sym =>
        vcgen [habs]
        · tactic =>
            split_cmode
            case causal.false | causal.true =>
              rename_i hpre
              exact ⟨hinit_wf _ _, hpre⟩
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i env _ hres
              have h1 := congrArg (fun v : Vector F (r + 1) => v[1]'(by omega)) hres
              have h2 : Vector.map (Lin.eval env) _ =
                  Vector.ofFn (fun i : Fin (r + 1) => if i.val = 0 then domainTag else 0) :=
                hinit_eval env
              rw [h2] at h1
              simpa [poseidonSponge, evalShape, Shape.map] using h1
            case causal.false | causal.true =>
              rename_i _ hres
              exact hres 1 (by omega)

/-! ## D12 Compositional Verification: Poseidon-backed Lurk Cons Gadgets -/

theorem poseidonHashPtrsGadget_relocVerified (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    (ptrHashSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified
      (fun cd => poseidonHashPtrsGadget (F := F) (H := H) params cd materializePeriod) := by
  apply cwp_to_relocVerified
  intro ⟨a, d⟩
  unfold poseidonHashPtrsGadget ptrHashSpec
  sym =>
    vcgen
    · tactic => split_cmode; all_goals grind
    · tactic =>
        split_cmode
        case sound | complete =>
          rename_i hres
          simpa [poseidonHashPtrs] using hres
        case causal.false | causal.true => exact ‹_›

theorem consPoseidon_relocVerified (params : PoseidonParams F 5) (materializePeriod : Nat := 1) :
    (consSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified
      (fun cd => consPoseidon (F := F) (H := H) params cd materializePeriod) :=
  consWith_relocVerified (poseidonHashPtrsGadget_relocVerified params materializePeriod)
theorem unconsPoseidonUnchecked_relocVerified [HasConsPreimage H F] (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    (unconsSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified
      (fun p => unconsPoseidonUnchecked (F := F) (H := H) params p materializePeriod) :=
  unconsUnchecked_relocVerified (poseidonHashPtrsGadget_relocVerified params materializePeriod)
theorem unconsPoseidon_relocVerified [HasConsPreimage H F] (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    (unconsCheckedSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified
      (fun p => unconsPoseidon (F := F) (H := H) params p materializePeriod) :=
  uncons_relocVerified (poseidonHashPtrsGadget_relocVerified params materializePeriod)
theorem unconsPoseidon_sound_uncond [HasConsPreimage H F] (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) (n : Nat) (env : Env F) (p : Ptr (Lin F))
    (hc : ConstraintsHold env ((unconsPoseidon (H := H) params p materializePeriod).ops n)) :
    (evalShape (In := Ptr) env p).tag = consTag ∧
      let cd := evalShape (In := Both Ptr Ptr) env
        ((unconsPoseidon (H := H) params p materializePeriod).output n)
      poseidonHashPtrs params cd.1 cd.2 = (evalShape (In := Ptr) env p).hash :=
  (unconsPoseidon_relocVerified params materializePeriod).sound n env p trivial hc

theorem poseidonHashPtrsCompactGadget_relocVerified (params : PoseidonParams F 5) :
    (ptrHashSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified
      (poseidonHashPtrsCompactGadget (F := F) (H := H) params) := by
  apply cwp_to_relocVerified
  intro ⟨a, d⟩
  unfold poseidonHashPtrsCompactGadget ptrHashSpec
  sym =>
    vcgen
    · tactic => split_cmode; all_goals grind
    · tactic =>
        split_cmode
        case sound | complete =>
          rename_i hres
          simpa [poseidonHashPtrs] using hres
        case causal.false | causal.true => exact ‹_›

theorem consPoseidonCompact_relocVerified (params : PoseidonParams F 5) :
    (consSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified
      (consPoseidonCompact (F := F) (H := H) params) :=
  consWith_relocVerified (poseidonHashPtrsCompactGadget_relocVerified params)
theorem unconsPoseidonCompactUnchecked_relocVerified [HasConsPreimage H F]
    (params : PoseidonParams F 5) :
    (unconsSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified
      (unconsPoseidonCompactUnchecked (F := F) (H := H) params) :=
  unconsUnchecked_relocVerified (poseidonHashPtrsCompactGadget_relocVerified params)
theorem unconsPoseidonCompact_relocVerified [HasConsPreimage H F]
    (params : PoseidonParams F 5) :
    (unconsCheckedSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified
      (unconsPoseidonCompact (F := F) (H := H) params) :=
  uncons_relocVerified (poseidonHashPtrsCompactGadget_relocVerified params)
theorem unconsPoseidonCompact_sound_uncond [HasConsPreimage H F]
    (params : PoseidonParams F 5) (n : Nat) (env : Env F) (p : Ptr (Lin F))
    (hc : ConstraintsHold env ((unconsPoseidonCompact (H := H) params p).ops n)) :
    (evalShape (In := Ptr) env p).tag = consTag ∧
      let cd := evalShape (In := Both Ptr Ptr) env
        ((unconsPoseidonCompact (H := H) params p).output n)
      poseidonHashPtrs params cd.1 cd.2 = (evalShape (In := Ptr) env p).hash :=
  (unconsPoseidonCompact_relocVerified params).sound n env p trivial hc

end PoseidonGadgets

/-! ## Parameter validity and permutation bijectivity (AUD-9, D21) -/

namespace PoseidonParams

/-- Validity predicate for width-`t` Poseidon parameters over a `FieldModel F`:
1. Positive half full rounds (`0 < params.halfFullRounds`).
2. S-box exponent coprime to `modulus F - 1` (ensuring `x ↦ x^α` is bijective on `F`).
3. MDS matrix multiplication `mdsMul params.mds` is bijective on `Vector F t`. -/
structure Valid {F : Type} [FieldModel F] {t : Nat} (params : PoseidonParams F t) : Prop where
  halfFullRounds_pos : 0 < params.halfFullRounds
  sbox_coprime : Nat.Coprime params.sboxExp.exponent (FieldModel.modulus F - 1)
  mds_bijective : Function.Bijective (mdsMul params.mds)

/-- Minimum 128-bit security round-count floor (`R_F ≥ 8`, `R_P ≥ 55`), matching Neptune's
minimum Pasta `Strength::Standard` parameters (`t = 3`: `R_F = 8, R_P = 55`). -/
def SecureRounds {F : Type} {t : Nat} (params : PoseidonParams F t) : Prop :=
  4 ≤ params.halfFullRounds ∧ 55 ≤ params.partialRounds

theorem SecureRounds.halfFullRounds_pos {F : Type} {t : Nat} {params : PoseidonParams F t}
    (hs : params.SecureRounds) : 0 < params.halfFullRounds :=
  Nat.lt_of_lt_of_le (by decide) hs.1

end PoseidonParams

section Bijectivity

variable {F : Type} [FieldModel F]

private theorem fieldModel_pow_modulus_sub_one {x : F} (hx : x ≠ 0) :
    x ^ (FieldModel.modulus F - 1) = 1 := by
  have hp : Nat.Prime (FieldModel.modulus F) := FieldModel.modulus_prime (F := F)
  have : Fact (FieldModel.modulus F).Prime := ⟨hp⟩
  let toZMod : F → ZMod (FieldModel.modulus F) := fun a => (FieldModel.toNat a : ZMod (FieldModel.modulus F))
  have hInj : Function.Injective toZMod := by
    intro a b hab
    have hval := congrArg ZMod.val hab
    simp only [toZMod, ZMod.val_natCast] at hval
    rw [Nat.mod_eq_of_lt (FieldModel.toNat_lt a), Nat.mod_eq_of_lt (FieldModel.toNat_lt b)] at hval
    exact FieldModel.toNat_injective hval
  have hZero : toZMod 0 = 0 := by simp [toZMod]
  have hOne : toZMod 1 = 1 := by simp [toZMod]
  have hMul : ∀ a b : F, toZMod (a * b) = toZMod a * toZMod b := by
    intro a b
    simp only [toZMod, FieldModel.toNat_mul, ZMod.natCast_mod, Nat.cast_mul]
  have hPow : ∀ (a : F) (k : Nat), toZMod (a ^ k) = (toZMod a) ^ k := by
    intro a k
    induction k with
    | zero => simp [hOne]
    | succ k ih => rw [pow_succ, pow_succ, hMul, ih]
  have hxZ : toZMod x ≠ 0 := fun h => hx (hInj (h.trans hZero.symm))
  have hfermat : (toZMod x) ^ (FieldModel.modulus F - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one hxZ
  exact hInj (by rw [hPow, hfermat, hOne])

private theorem exists_mul_mod_eq_one {e m : Nat} (he : 0 < e) (hm : 0 < m)
    (hcop : Nat.Coprime e m) : ∃ d k : Nat, 0 < d ∧ e * d = 1 + k * m := by
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨1, e - 1, Nat.one_pos, by omega⟩
  · have hm_gt : 1 < m := by omega
    have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    have : Fact (1 < m) := ⟨hm_gt⟩
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime e hcop
    let d : Nat := (u⁻¹ : (ZMod m)ˣ).val.val
    have hud : ((e * d : Nat) : ZMod m) = 1 := by
      have hu : (u : ZMod m) = (e : ZMod m) := by simp [u]
      have huinv : ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = (d : ZMod m) := by
        simp [d]
      rw [Nat.cast_mul, ← hu, ← huinv]
      exact_mod_cast Units.mul_inv u
    have hmod : (e * d) % m = 1 := by
      have hval := congrArg ZMod.val hud
      rw [ZMod.val_natCast, ZMod.val_one] at hval
      exact hval
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      rw [hd_eq, Nat.mul_zero, Nat.zero_mod] at hmod
      omega
    refine ⟨d, (e * d) / m, hd_pos, ?_⟩
    have hdiv := Nat.div_add_mod (e * d) m
    rw [hmod, add_comm, mul_comm m] at hdiv
    exact hdiv.symm

/-- An S-box `x ↦ x^α` is a bijection on `F` whenever `Nat.Coprime α (modulus F - 1)`. -/
theorem sbox_bijective {exp : SboxExp}
    (hcop : Nat.Coprime exp.exponent (FieldModel.modulus F - 1)) :
    Function.Bijective (sbox (F := F) exp) := by
  have he_pos : 0 < exp.exponent := by cases exp <;> decide
  have hm_pos : 0 < FieldModel.modulus F - 1 :=
    Nat.sub_pos_of_lt (FieldModel.one_lt_modulus (F := F))
  obtain ⟨d, k, hd_pos, hed⟩ := exists_mul_mod_eq_one he_pos hm_pos hcop
  have hpow_id : ∀ x : F, x ^ (exp.exponent * d) = x := by
    intro x
    rw [hed]
    by_cases hx : x = 0
    · subst hx
      rw [zero_pow (by omega)]
    · rw [pow_add, pow_one, mul_comm k (FieldModel.modulus F - 1), pow_mul,
        fieldModel_pow_modulus_sub_one hx, one_pow, mul_one]
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y => y ^ d, ?_, ?_⟩
  · intro x
    dsimp only
    rw [sbox_eq_pow, ← pow_mul, hpow_id]
  · intro y
    dsimp only
    rw [sbox_eq_pow, ← pow_mul, mul_comm d exp.exponent, hpow_id]

private theorem addRoundConstants_bijective {t : Nat} (rc : Vector F t) :
    Function.Bijective (addRoundConstants rc) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun s => Vector.ofFn fun i : Fin t => s[i] - rc[i], ?_, ?_⟩
  · intro s
    ext i hi
    simp [addRoundConstants]
  · intro s
    ext i hi
    simp [addRoundConstants]

private theorem fullRound_bijective {t : Nat} {exp : SboxExp}
    {mds : Vector (Vector F t) t} (rc : Vector F t)
    (hsbox : Function.Bijective (sbox (F := F) exp))
    (hmds : Function.Bijective (mdsMul mds)) :
    Function.Bijective (fullRound exp mds rc) := by
  obtain ⟨g, hgl, hgr⟩ := Function.bijective_iff_has_inverse.mp hsbox
  have hlayer : Function.Bijective (fun s : Vector F t => Vector.ofFn fun i : Fin t => sbox exp s[i]) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun s => Vector.ofFn fun i : Fin t => g s[i], ?_, ?_⟩
    · intro s; ext i hi; simp [hgl _]
    · intro s; ext i hi; simp [hgr _]
  exact hmds.comp (hlayer.comp (addRoundConstants_bijective rc))

private theorem partialRound_bijective {t : Nat} {exp : SboxExp}
    {mds : Vector (Vector F t) t} (rc : Vector F t)
    (hsbox : Function.Bijective (sbox (F := F) exp))
    (hmds : Function.Bijective (mdsMul mds)) :
    Function.Bijective (partialRound exp mds rc) := by
  obtain ⟨g, hgl, hgr⟩ := Function.bijective_iff_has_inverse.mp hsbox
  have hlayer : Function.Bijective (fun s : Vector F t =>
      Vector.ofFn fun i : Fin t => if i.val = 0 then sbox exp s[i] else s[i]) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun s => Vector.ofFn fun i : Fin t => if i.val = 0 then g s[i] else s[i], ?_, ?_⟩
    · intro s; ext i hi; by_cases hi0 : i = 0 <;> simp [hi0, hgl _]
    · intro s; ext i hi; by_cases hi0 : i = 0 <;> simp [hi0, hgr _]
  exact hmds.comp (hlayer.comp (addRoundConstants_bijective rc))

private theorem fullRoundsLoop_bijective {t : Nat} (params : PoseidonParams F t)
    (hsbox : Function.Bijective (sbox (F := F) params.sboxExp))
    (hmds : Function.Bijective (mdsMul params.mds)) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds),
      Function.Bijective (fullRoundsLoop params offset k hk)
  | 0, _, _ => by
      exact (Function.bijective_id : Function.Bijective (fullRoundsLoop params _ 0 _))
  | k + 1, offset, hk => by
      have hrest := fullRoundsLoop_bijective params hsbox hmds k (offset + 1) (by omega)
      have hround := fullRound_bijective params.roundConstants[offset] hsbox hmds
      exact (hrest.comp hround : Function.Bijective (fun s =>
        fullRoundsLoop params (offset + 1) k (by omega)
          (fullRound params.sboxExp params.mds params.roundConstants[offset] s)))

private theorem partialRoundsLoop_bijective {t : Nat} (params : PoseidonParams F t)
    (hsbox : Function.Bijective (sbox (F := F) params.sboxExp))
    (hmds : Function.Bijective (mdsMul params.mds)) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds),
      Function.Bijective (partialRoundsLoop params offset k hk)
  | 0, _, _ => by
      exact (Function.bijective_id : Function.Bijective (partialRoundsLoop params _ 0 _))
  | k + 1, offset, hk => by
      have hrest := partialRoundsLoop_bijective params hsbox hmds k (offset + 1) (by omega)
      have hround := partialRound_bijective params.roundConstants[offset] hsbox hmds
      exact (hrest.comp hround : Function.Bijective (fun s =>
        partialRoundsLoop params (offset + 1) k (by omega)
          (partialRound params.sboxExp params.mds params.roundConstants[offset] s)))

/-- Every valid Poseidon parameter set (`PoseidonParams.Valid`) induces a bijective permutation
`poseidonPerm params : Vector F t → Vector F t`. -/
theorem poseidonPerm_bijective {t : Nat} {params : PoseidonParams F t}
    (h : params.Valid) :
    Function.Bijective (poseidonPerm params) := by
  have hsbox := sbox_bijective (F := F) h.sbox_coprime
  have h1 := fullRoundsLoop_bijective params hsbox h.mds_bijective params.halfFullRounds 0 (by omega)
  have h2 := partialRoundsLoop_bijective params hsbox h.mds_bijective
    params.partialRounds params.halfFullRounds (by omega)
  have h3 := fullRoundsLoop_bijective params hsbox h.mds_bijective
    params.halfFullRounds (params.halfFullRounds + params.partialRounds) (by omega)
  exact (h3.comp (h2.comp h1) : Function.Bijective (poseidonPerm params))

end Bijectivity

end Lurk
