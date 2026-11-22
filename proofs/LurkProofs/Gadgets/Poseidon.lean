module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Compiler
public import LurkProofs.Gadgets.Cons
public import Lurk.Gadgets.Poseidon
import Mathlib.FieldTheory.Finite.Basic

/-!
# Verification of Poseidon Hash and Poseidon-backed Lurk Cons Gadgets

Proves `Spec`, `Sound`, `Complete`, and `Implements` for:
* `materialize` and `materializeTail` (tree-resetting wire allocations);
* `sboxGadget` (`x^5` and `x^7`, matching both native `sbox` and algebraic `x ^ exp.exponent`);
* `addRoundConstantsLin`, `linDot`, `mdsMulLin` (zero-constraint linear layers);
* `fullRoundGadget` and `partialRoundGadget` (for both materialized and unmaterialized variants);
* `poseidonPermGadget` (by induction on round loops — O(1) proof size independent of round count,
  holding for all `PoseidonParams F t` and all `materializePeriod : Nat`);
* `poseidonHash2Gadget`, `poseidonHash4Gadget`, and `poseidonSpongeGadget`;
* D12 compositional verification of `poseidonHashPtrsGadget`, `consPoseidon`, `unconsPoseidon`,
  and `unconsCheckedPoseidon` (including unconditional tag-check soundness).
-/

@[expose] public section

namespace Lurk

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

/-! ## Wire materialization (`materializeWire` and `materializeTail`) -/

/-- Specification for `materializeWire`: output wire evaluates to the same field value as input. -/
def materializeWireSpec : Spec F H Single Single where
  post x y := y = x

theorem materializeWire_sound :
    Sound (materializeWire (F := F) (H := H)) materializeWireSpec := by
  circuit_sound! [materializeWireSpec, materializeWire, assertEq]

theorem materializeWire_complete :
    Complete (materializeWire (F := F) (H := H)) materializeWireSpec := by
  circuit_complete! [materializeWireSpec, materializeWire, assertEq]

theorem materializeWire_implements :
    Implements (materializeWire (F := F) (H := H)) materializeWireSpec :=
  ⟨materializeWire_sound, materializeWire_complete⟩

private theorem materializeTailAux_succ_succ {t : Nat} (s : Vector (Lin F) t)
    (k : Nat) (hk : k + 2 ≤ t) :
    materializeTailAux (H := H) s (k + 2) hk = (do
      let init ← materializeTailAux (H := H) s (k + 1) (Nat.le_of_succ_le hk)
      let y ← materializeWire s[k + 1]
      pure (init.push y)) := by
  rw [materializeTailAux]
  intro _ _ h; exact Nat.succ_ne_zero k h

private theorem materializeTailAux_sound {t : Nat} (s : Vector (Lin F) t) :
    ∀ (k : Nat) (hk : k ≤ t) (n : Nat) (env : Env F),
      ConstraintsHold env ((materializeTailAux (H := H) s k hk).ops n) →
      ∀ (i : Nat) (hi : i < k),
        ((materializeTailAux (H := H) s k hk).output n)[i].eval env = s[i].eval env
  | 0, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | 1, hk, _, _, _, i, hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      rw [materializeTailAux]
      circuit_simp
      rfl
  | k + 2, hk, n, env, hc, i, hi => by
      rw [materializeTailAux_succ_succ] at hc ⊢
      circuit_simp at hc ⊢
      obtain ⟨hinit, hmat⟩ := hc
      have hih := materializeTailAux_sound s (k + 1) (Nat.le_of_succ_le hk) n env hinit
      have hlast := materializeWire_sound (n + (materializeTailAux (H := H) s (k + 1)
        (Nat.le_of_succ_le hk)).size n) env s[k + 1] trivial hmat
      simp [materializeWireSpec] at hlast
      by_cases hlt : i < k + 1
      · rw [Vector.getElem_push_lt hlt]
        exact hih i hlt
      · have heq : i = k + 1 := by omega
        subst heq
        rw [Vector.getElem_push_eq]
        exact hlast

private theorem materializeTailAux_complete {t : Nat} (s : Vector (Lin F) t) :
    ∀ (k : Nat) (hk : k ≤ t) (n : Nat) (h : H) (env : Env F),
      Honest h env n ((materializeTailAux (H := H) s k hk).ops n) →
      ConstraintsHold env ((materializeTailAux (H := H) s k hk).ops n)
  | 0, _, _, _, _, _ => by rw [materializeTailAux]; circuit_simp
  | 1, _, _, _, _, _ => by rw [materializeTailAux]; circuit_simp
  | k + 2, hk, n, h, env, hh => by
      rw [materializeTailAux_succ_succ] at hh ⊢
      circuit_simp at hh ⊢
      obtain ⟨hinit, hmat⟩ := hh
      exact ⟨materializeTailAux_complete s (k + 1) (Nat.le_of_succ_le hk) n h env hinit,
        materializeWire_complete _ h env s[k + 1] trivial trivial hmat⟩

/-- Specification for `materializeTail`: preserves all lane values. -/
def materializeTailSpec (t : Nat) : Spec F H (fun α => Vector α t) (fun α => Vector α t) where
  post s out := out = s

theorem materializeTail_sound {t : Nat} :
    Sound (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (materializeTail (F := F) (H := H)) (materializeTailSpec t) := by
  intro n env s _ hc
  simp only [materializeTailSpec, evalShape_vec]
  ext i hi
  simp only [Vector.getElem_map]
  exact materializeTailAux_sound s t (Nat.le_refl t) n env hc i hi

theorem materializeTail_complete {t : Nat} :
    Complete (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (materializeTail (F := F) (H := H)) (materializeTailSpec t) := by
  intro n h env s _ _ hh
  exact materializeTailAux_complete s t (Nat.le_refl t) n h env hh

theorem materializeTail_implements {t : Nat} :
    Implements (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (materializeTail (F := F) (H := H)) (materializeTailSpec t) :=
  ⟨materializeTail_sound, materializeTail_complete⟩

/-! ## S-box gadget (`sboxGadget`) -/

/-- Specification for `sboxGadget`: exact agreement with native `sbox exp` (`x^5` or `x^7`). -/
def sboxSpec (exp : SboxExp) : Spec F H Single Single where
  post x y := y = sbox exp x

theorem sboxGadget_sound (exp : SboxExp) :
    Sound (sboxGadget (F := F) (H := H) exp) (sboxSpec exp) := by
  cases exp
  · circuit_sound! [sboxSpec, sbox, sboxGadget, square, mul]
  · circuit_sound! [sboxSpec, sbox, sboxGadget, square, mul]

theorem sboxGadget_complete (exp : SboxExp) :
    Complete (sboxGadget (F := F) (H := H) exp) (sboxSpec exp) := by
  cases exp
  · circuit_complete! [sboxSpec, sbox, sboxGadget, square, mul]
  · circuit_complete! [sboxSpec, sbox, sboxGadget, square, mul]

theorem sboxGadget_implements (exp : SboxExp) :
    Implements (sboxGadget (F := F) (H := H) exp) (sboxSpec exp) :=
  ⟨sboxGadget_sound exp, sboxGadget_complete exp⟩

/-- Algebraic form of `sboxGadget` soundness: output equals `x ^ exp.exponent`. -/
theorem sboxGadget_sound_pow (exp : SboxExp) (n : Nat) (env : Env F) (x : Lin F)
    (hc : ConstraintsHold env ((sboxGadget (H := H) exp x).ops n)) :
    ((sboxGadget (H := H) exp x).output n).eval env = (x.eval env) ^ exp.exponent := by
  have h := sboxGadget_sound (F := F) (H := H) exp n env x trivial hc
  simp only [sboxSpec, evalShape_single] at h
  rw [h, sbox_eq_pow]

/-! ## Vector-mapping combinator (`mapVecCircuit`) -/

private theorem mapPrefixAux_sound {t : Nat} {g : F → F}
    {f : Lin F → Circuit F H (Lin F)}
    (hf : Sound f (⟨fun _ => True, fun _ _ => True, fun x y => y = g x⟩ : Spec F H Single Single))
    (s : Vector (Lin F) t) :
    ∀ (k : Nat) (hk : k ≤ t) (n : Nat) (env : Env F),
      ConstraintsHold env ((mapPrefixAux f s k hk).ops n) →
      ∀ (i : Nat) (hi : i < k),
        ((mapPrefixAux f s k hk).output n)[i].eval env = g (s[i].eval env)
  | 0, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, n, env, hc, i, hi => by
      circuit_simp [mapPrefixAux] at hc
      obtain ⟨hinit, hlastC⟩ := hc
      have hih := mapPrefixAux_sound hf s k (Nat.le_of_succ_le hk) n env hinit
      have hlast := hf (n + (mapPrefixAux f s k (Nat.le_of_succ_le hk)).size n)
        env s[k] trivial hlastC
      simp only [evalShape_single] at hlast
      circuit_simp [mapPrefixAux]
      by_cases hlt : i < k
      · rw [Vector.getElem_push_lt hlt]
        exact hih i hlt
      · have heq : i = k := by omega
        subst heq
        rw [Vector.getElem_push_eq]
        exact hlast

private theorem mapPrefixAux_complete {t : Nat} {g : F → F}
    {f : Lin F → Circuit F H (Lin F)}
    (hf : Complete f (⟨fun _ => True, fun _ _ => True, fun x y => y = g x⟩ : Spec F H Single Single))
    (s : Vector (Lin F) t) :
    ∀ (k : Nat) (hk : k ≤ t) (n : Nat) (h : H) (env : Env F),
      Honest h env n ((mapPrefixAux f s k hk).ops n) →
      ConstraintsHold env ((mapPrefixAux f s k hk).ops n)
  | 0, _, _, _, _, _ => by circuit_simp [mapPrefixAux]
  | k + 1, hk, n, h, env, hh => by
      circuit_simp [mapPrefixAux] at hh ⊢
      obtain ⟨hinit, hlastH⟩ := hh
      exact ⟨mapPrefixAux_complete hf s k (Nat.le_of_succ_le hk) n h env hinit,
        hf _ h env s[k] trivial trivial hlastH⟩

/-! ## Full round gadget (`fullRoundGadget`) -/

/-- Specification for `fullRoundGadget`: exact agreement with native `fullRound`. -/
def fullRoundSpec {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t) (rc : Vector F t) :
    Spec F H (fun α => Vector α t) (fun α => Vector α t) where
  post s out := out = fullRound exp mds rc s

theorem fullRoundGadget_sound {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) :
    Sound (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (fullRoundGadget (F := F) (H := H) exp mds rc) (fullRoundSpec exp mds rc) := by
  intro n env state _ hc
  circuit_simp [fullRoundGadget, mapVecCircuit] at hc
  have hsbox := mapPrefixAux_sound (sboxGadget_sound (F := F) (H := H) exp)
    (addRoundConstantsLin rc state) t (Nat.le_refl t) n env hc
  simp only [fullRoundSpec, evalShape_vec, fullRoundGadget, fullRound, mapVecCircuit]
  circuit_simp
  rw [eval_mdsMulLin]
  congr 1
  ext i hi
  simp only [Vector.getElem_map, Vector.getElem_ofFn]
  rw [hsbox i hi]
  simp [addRoundConstantsLin, addRoundConstants]

theorem fullRoundGadget_complete {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) :
    Complete (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (fullRoundGadget (F := F) (H := H) exp mds rc) (fullRoundSpec exp mds rc) := by
  intro n h env state _ _ hh
  circuit_simp [fullRoundGadget, mapVecCircuit] at hh ⊢
  exact mapPrefixAux_complete (sboxGadget_complete (F := F) (H := H) exp)
    (addRoundConstantsLin rc state) t (Nat.le_refl t) n h env hh

theorem fullRoundGadget_implements {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) :
    Implements (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (fullRoundGadget (F := F) (H := H) exp mds rc) (fullRoundSpec exp mds rc) :=
  ⟨fullRoundGadget_sound exp mds rc, fullRoundGadget_complete exp mds rc⟩

/-! ## Partial round gadget (`partialRoundGadget`) -/

/-- Specification for `partialRoundGadget`: exact agreement with native `partialRound`,
regardless of whether non-S-box lanes are materialized. -/
def partialRoundSpec {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t) (rc : Vector F t) :
    Spec F H (fun α => Vector α t) (fun α => Vector α t) where
  post s out := out = partialRound exp mds rc s

theorem partialRoundGadget_sound {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) (doMaterialize : Bool := true) :
    Sound (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (fun s => partialRoundGadget (F := F) (H := H) exp mds rc s doMaterialize)
      (partialRoundSpec exp mds rc) := by
  intro n env state _ hc
  by_cases ht : 0 < t
  · simp only [partialRoundGadget, ht, ↓reduceDIte] at hc ⊢
    cases doMaterialize
    · circuit_simp [Bool.false_eq_true, ↓reduceIte] at hc
      have hy0 := sboxGadget_sound (F := F) (H := H) exp n env
        (addRoundConstantsLin rc state)[0] trivial hc
      simp only [sboxSpec, evalShape_single] at hy0
      simp only [partialRoundSpec, evalShape_vec, partialRound]
      circuit_simp [Bool.false_eq_true, ↓reduceIte]
      rw [eval_mdsMulLin]
      congr 1
      ext i hi
      by_cases hi0 : i = 0
      · subst hi0
        simpa [addRoundConstantsLin, addRoundConstants] using hy0
      · simp [hi0, addRoundConstantsLin, addRoundConstants]
    · circuit_simp [↓reduceIte] at hc
      obtain ⟨hsboxC, hmatC⟩ := hc
      have hy0 := sboxGadget_sound (F := F) (H := H) exp n env
        (addRoundConstantsLin rc state)[0] trivial hsboxC
      simp only [sboxSpec, evalShape_single] at hy0
      let s2 : Vector (Lin F) t := Vector.ofFn fun i : Fin t =>
        if i.val = 0 then (sboxGadget (H := H) exp (addRoundConstantsLin rc state)[0]).output n
        else (addRoundConstantsLin rc state)[i]
      have hmat := materializeTail_sound (F := F) (H := H)
        (n + (sboxGadget (H := H) exp (addRoundConstantsLin rc state)[0]).size n)
        env s2 trivial hmatC
      simp only [materializeTailSpec, evalShape_vec] at hmat
      simp only [partialRoundSpec, evalShape_vec, partialRound]
      circuit_simp [↓reduceIte]
      rw [eval_mdsMulLin]
      congr 1
      rw [hmat]
      ext i hi
      by_cases hi0 : i = 0
      · subst hi0
        simpa [s2, addRoundConstantsLin, addRoundConstants] using hy0
      · simp [s2, hi0, addRoundConstantsLin, addRoundConstants]
  · simp only [partialRoundGadget, ht, ↓reduceDIte]
    simp only [partialRoundSpec, evalShape_vec, partialRound]
    circuit_simp
    rw [eval_mdsMulLin]
    congr 1
    ext i hi
    omega

theorem partialRoundGadget_complete {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) (doMaterialize : Bool := true) :
    Complete (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (fun s => partialRoundGadget (F := F) (H := H) exp mds rc s doMaterialize)
      (partialRoundSpec exp mds rc) := by
  intro n h env state _ _ hh
  by_cases ht : 0 < t
  · simp only [partialRoundGadget, ht, ↓reduceDIte] at hh ⊢
    cases doMaterialize
    · circuit_simp [Bool.false_eq_true, ↓reduceIte] at hh ⊢
      exact sboxGadget_complete (F := F) (H := H) exp n h env _ trivial trivial hh
    · circuit_simp [↓reduceIte] at hh ⊢
      obtain ⟨hsboxH, hmatH⟩ := hh
      exact ⟨sboxGadget_complete (F := F) (H := H) exp n h env _ trivial trivial hsboxH,
        materializeTail_complete (F := F) (H := H) _ h env _ trivial trivial hmatH⟩
  · simp only [partialRoundGadget, ht, ↓reduceDIte]
    circuit_simp

theorem partialRoundGadget_implements {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) (doMaterialize : Bool := true) :
    Implements (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (fun s => partialRoundGadget (F := F) (H := H) exp mds rc s doMaterialize)
      (partialRoundSpec exp mds rc) :=
  ⟨partialRoundGadget_sound exp mds rc doMaterialize,
   partialRoundGadget_complete exp mds rc doMaterialize⟩

/-! ## Round-loop inductions (O(1) proof size independent of round count) -/

private theorem fullRoundsLoopGadget_sound {t : Nat} (params : PoseidonParams F t) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds)
      (n : Nat) (env : Env F) (state : Vector (Lin F) t),
      ConstraintsHold env ((fullRoundsLoopGadget (H := H) params offset k hk state).ops n) →
      ((fullRoundsLoopGadget (H := H) params offset k hk state).output n).map (Lin.eval env) =
        fullRoundsLoop params offset k hk (state.map (Lin.eval env))
  | 0, _, _, _, _, _, _ => by
      simp [fullRoundsLoopGadget, fullRoundsLoop]
  | k + 1, offset, hk, n, env, state, hc => by
      circuit_simp [fullRoundsLoopGadget] at hc
      obtain ⟨hroundC, hrestC⟩ := hc
      have hround := fullRoundGadget_sound (F := F) (H := H)
        params.sboxExp params.mds params.roundConstants[offset] n env state trivial hroundC
      simp only [fullRoundSpec, evalShape_vec] at hround
      have hrest := fullRoundsLoopGadget_sound params k (offset + 1) (by omega)
        (n + (fullRoundGadget (H := H) params.sboxExp params.mds
          params.roundConstants[offset] state).size n)
        env _ hrestC
      simp only [fullRoundsLoopGadget, fullRoundsLoop]
      circuit_simp
      rw [hrest, hround]

private theorem fullRoundsLoopGadget_complete {t : Nat} (params : PoseidonParams F t) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds)
      (n : Nat) (h : H) (env : Env F) (state : Vector (Lin F) t),
      Honest h env n ((fullRoundsLoopGadget (H := H) params offset k hk state).ops n) →
      ConstraintsHold env ((fullRoundsLoopGadget (H := H) params offset k hk state).ops n)
  | 0, _, _, _, _, _, _, _ => by circuit_simp [fullRoundsLoopGadget]
  | k + 1, offset, hk, n, h, env, state, hh => by
      circuit_simp [fullRoundsLoopGadget] at hh ⊢
      obtain ⟨hroundH, hrestH⟩ := hh
      exact ⟨fullRoundGadget_complete (F := F) (H := H)
          params.sboxExp params.mds params.roundConstants[offset] n h env state trivial trivial hroundH,
        fullRoundsLoopGadget_complete params k (offset + 1) (by omega) _ h env _ hrestH⟩

private theorem partialRoundsLoopGadget_sound {t : Nat} (params : PoseidonParams F t)
    (materializePeriod : Nat) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds)
      (n : Nat) (env : Env F) (state : Vector (Lin F) t),
      ConstraintsHold env
        ((partialRoundsLoopGadget (H := H) params materializePeriod offset k hk state).ops n) →
      ((partialRoundsLoopGadget (H := H) params materializePeriod offset k hk state).output n).map
          (Lin.eval env) =
        partialRoundsLoop params offset k hk (state.map (Lin.eval env))
  | 0, _, _, _, _, _, _ => by
      simp [partialRoundsLoopGadget, partialRoundsLoop]
  | k + 1, offset, hk, n, env, state, hc => by
      circuit_simp [partialRoundsLoopGadget] at hc
      obtain ⟨hroundC, hrestC⟩ := hc
      let doMat := decide (materializePeriod > 0) &&
        ((offset - params.halfFullRounds + 1) % materializePeriod == 0)
      have hround := partialRoundGadget_sound (F := F) (H := H)
        params.sboxExp params.mds params.roundConstants[offset] doMat n env state trivial hroundC
      simp only [partialRoundSpec, evalShape_vec] at hround
      have hrest := partialRoundsLoopGadget_sound params materializePeriod k (offset + 1) (by omega)
        (n + (partialRoundGadget (H := H) params.sboxExp params.mds
          params.roundConstants[offset] state doMat).size n)
        env _ hrestC
      simp only [partialRoundsLoopGadget, partialRoundsLoop]
      circuit_simp
      rw [hrest, hround]

private theorem partialRoundsLoopGadget_complete {t : Nat} (params : PoseidonParams F t)
    (materializePeriod : Nat) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds)
      (n : Nat) (h : H) (env : Env F) (state : Vector (Lin F) t),
      Honest h env n
        ((partialRoundsLoopGadget (H := H) params materializePeriod offset k hk state).ops n) →
      ConstraintsHold env
        ((partialRoundsLoopGadget (H := H) params materializePeriod offset k hk state).ops n)
  | 0, _, _, _, _, _, _, _ => by circuit_simp [partialRoundsLoopGadget]
  | k + 1, offset, hk, n, h, env, state, hh => by
      circuit_simp [partialRoundsLoopGadget] at hh ⊢
      obtain ⟨hroundH, hrestH⟩ := hh
      let doMat := decide (materializePeriod > 0) &&
        ((offset - params.halfFullRounds + 1) % materializePeriod == 0)
      exact ⟨partialRoundGadget_complete (F := F) (H := H)
          params.sboxExp params.mds params.roundConstants[offset] doMat
          n h env state trivial trivial hroundH,
        partialRoundsLoopGadget_complete params materializePeriod k (offset + 1) (by omega)
          _ h env _ hrestH⟩

/-! ## Full Poseidon permutation gadget (`poseidonPermGadget`) -/

/-- Specification for `poseidonPermGadget`: exact agreement with native `poseidonPerm`. -/
def poseidonPermSpec {t : Nat} (params : PoseidonParams F t) :
    Spec F H (fun α => Vector α t) (fun α => Vector α t) where
  post s out := out = poseidonPerm params s

theorem poseidonPermGadget_sound {t : Nat} (params : PoseidonParams F t)
    (materializePeriod : Nat := 1) :
    Sound (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)
      (poseidonPermSpec params) := by
  intro n env state _ hc
  circuit_simp [poseidonPermGadget] at hc
  obtain ⟨h1C, h2C, h3C⟩ := hc
  have h1 := fullRoundsLoopGadget_sound (H := H) params params.halfFullRounds 0 _ n env state h1C
  have h2 := partialRoundsLoopGadget_sound (H := H) params materializePeriod
    params.partialRounds params.halfFullRounds _ _ env _ h2C
  have h3 := fullRoundsLoopGadget_sound (H := H) params params.halfFullRounds
    (params.halfFullRounds + params.partialRounds) _ _ env _ h3C
  simp only [poseidonPermSpec, evalShape_vec, poseidonPermGadget, poseidonPerm]
  circuit_simp
  rw [h3, h2, h1]

theorem poseidonPermGadget_complete {t : Nat} (params : PoseidonParams F t)
    (materializePeriod : Nat := 1) :
    Complete (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)
      (poseidonPermSpec params) := by
  intro n h env state _ _ hh
  circuit_simp [poseidonPermGadget] at hh ⊢
  obtain ⟨h1H, h2H, h3H⟩ := hh
  exact ⟨fullRoundsLoopGadget_complete (H := H) params params.halfFullRounds 0 _ n h env state h1H,
    partialRoundsLoopGadget_complete (H := H) params materializePeriod
      params.partialRounds params.halfFullRounds _ _ h env _ h2H,
    fullRoundsLoopGadget_complete (H := H) params params.halfFullRounds
      (params.halfFullRounds + params.partialRounds) _ _ h env _ h3H⟩

theorem poseidonPermGadget_implements {t : Nat} (params : PoseidonParams F t)
    (materializePeriod : Nat := 1) :
    Implements (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)
      (poseidonPermSpec params) :=
  ⟨poseidonPermGadget_sound params materializePeriod,
   poseidonPermGadget_complete params materializePeriod⟩

/-! ## Fixed-arity hash gadgets (`poseidonHash2Gadget`, `poseidonHash4Gadget`) -/

/-- Specification for `poseidonHash2Gadget`: exact agreement with native `poseidonHash2`. -/
def poseidonHash2Spec (params : PoseidonParams F 3) : Spec F H (Both Single Single) Single where
  post xy out := out = poseidonHash2 params xy.1 xy.2

theorem poseidonHash2Gadget_sound (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    Sound (In := Both Single Single) (Out := Single)
      (fun xy => poseidonHash2Gadget (F := F) (H := H) params xy.1 xy.2 materializePeriod)
      (poseidonHash2Spec params) := by
  intro n env ⟨x, y⟩ _ hc
  circuit_simp [poseidonHash2Gadget] at hc
  have hperm := poseidonPermGadget_sound (F := F) (H := H) params materializePeriod
    n env #v[.const ((DomainTag.merkleArity2 : Nat) : F), x, y] trivial hc
  simp only [poseidonPermSpec, evalShape_vec] at hperm
  simp only [poseidonHash2Spec, evalShape_both, evalShape_single, poseidonHash2Gadget,
    poseidonHash2]
  circuit_simp
  have h1 := congrArg (fun v : Vector F 3 => v[1]) hperm
  simpa using h1

theorem poseidonHash2Gadget_complete (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    Complete (In := Both Single Single) (Out := Single)
      (fun xy => poseidonHash2Gadget (F := F) (H := H) params xy.1 xy.2 materializePeriod)
      (poseidonHash2Spec params) := by
  intro n h env ⟨x, y⟩ _ _ hh
  circuit_simp [poseidonHash2Gadget] at hh ⊢
  exact poseidonPermGadget_complete (F := F) (H := H) params materializePeriod
    n h env #v[.const ((DomainTag.merkleArity2 : Nat) : F), x, y] trivial trivial hh

theorem poseidonHash2Gadget_implements (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    Implements (In := Both Single Single) (Out := Single)
      (fun xy => poseidonHash2Gadget (F := F) (H := H) params xy.1 xy.2 materializePeriod)
      (poseidonHash2Spec params) :=
  ⟨poseidonHash2Gadget_sound params materializePeriod,
   poseidonHash2Gadget_complete params materializePeriod⟩

/-- Specification for `poseidonHash4Gadget`: exact agreement with native `poseidonHash4`. -/
def poseidonHash4Spec (params : PoseidonParams F 5) :
    Spec F H (Both (Both Single Single) (Both Single Single)) Single where
  post abcd out := out = poseidonHash4 params abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2

theorem poseidonHash4Gadget_sound (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    Sound (In := Both (Both Single Single) (Both Single Single)) (Out := Single)
      (fun abcd => poseidonHash4Gadget (F := F) (H := H) params
        abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2 materializePeriod)
      (poseidonHash4Spec params) := by
  intro n env ⟨⟨a, b⟩, ⟨c, d⟩⟩ _ hc
  circuit_simp [poseidonHash4Gadget] at hc
  have hperm := poseidonPermGadget_sound (F := F) (H := H) params materializePeriod
    n env #v[.const ((DomainTag.merkleArity4 : Nat) : F), a, b, c, d] trivial hc
  simp only [poseidonPermSpec, evalShape_vec] at hperm
  simp only [poseidonHash4Spec, evalShape_both, evalShape_single, poseidonHash4Gadget,
    poseidonHash4]
  circuit_simp
  have h1 := congrArg (fun v : Vector F 5 => v[1]) hperm
  simpa using h1

theorem poseidonHash4Gadget_complete (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    Complete (In := Both (Both Single Single) (Both Single Single)) (Out := Single)
      (fun abcd => poseidonHash4Gadget (F := F) (H := H) params
        abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2 materializePeriod)
      (poseidonHash4Spec params) := by
  intro n h env ⟨⟨a, b⟩, ⟨c, d⟩⟩ _ _ hh
  circuit_simp [poseidonHash4Gadget] at hh ⊢
  exact poseidonPermGadget_complete (F := F) (H := H) params materializePeriod
    n h env #v[.const ((DomainTag.merkleArity4 : Nat) : F), a, b, c, d] trivial trivial hh

theorem poseidonHash4Gadget_implements (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    Implements (In := Both (Both Single Single) (Both Single Single)) (Out := Single)
      (fun abcd => poseidonHash4Gadget (F := F) (H := H) params
        abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2 materializePeriod)
      (poseidonHash4Spec params) :=
  ⟨poseidonHash4Gadget_sound params materializePeriod,
   poseidonHash4Gadget_complete params materializePeriod⟩

/-! ## Sponge gadget (`poseidonSpongeGadget`) -/

theorem poseidonSpongeAbsorbGadget_sound {r : Nat} (params : PoseidonParams F (r + 1))
    (materializePeriod : Nat := 1) :
    ∀ (blocks : List (Vector (Lin F) r)) (state : Vector (Lin F) (r + 1))
      (n : Nat) (env : Env F),
      ConstraintsHold env
        ((poseidonSpongeAbsorbGadget (H := H) params materializePeriod state blocks).ops n) →
      ((poseidonSpongeAbsorbGadget (H := H) params materializePeriod state blocks).output n).map
          (Lin.eval env) =
        poseidonSpongeAbsorb params (state.map (Lin.eval env))
          (blocks.map fun blk => blk.map (Lin.eval env))
  | [], state, _, _, _ => by
      simp [poseidonSpongeAbsorbGadget, poseidonSpongeAbsorb]
  | blk :: rest, state, n, env, hc => by
      circuit_simp [poseidonSpongeAbsorbGadget] at hc
      obtain ⟨hpermC, hrestC⟩ := hc
      let absorbed : Vector (Lin F) (r + 1) := Vector.ofFn fun i : Fin (r + 1) =>
        if h : i.val = 0 then state[0] else state[i] + blk[i.val - 1]'(by omega)
      have hperm := poseidonPermGadget_sound (F := F) (H := H) params materializePeriod
        n env absorbed trivial hpermC
      simp only [poseidonPermSpec, evalShape_vec] at hperm
      have hrest := poseidonSpongeAbsorbGadget_sound params materializePeriod rest _
        (n + (poseidonPermGadget (H := H) params absorbed materializePeriod).size n) env hrestC
      simp only [poseidonSpongeAbsorbGadget, poseidonSpongeAbsorb, List.map_cons]
      circuit_simp
      rw [hrest, hperm]
      congr 2
      ext i hi
      by_cases hi0 : i = 0
      · subst hi0; simp [absorbed]
      · simp [absorbed, hi0]

theorem poseidonSpongeAbsorbGadget_complete {r : Nat} (params : PoseidonParams F (r + 1))
    (materializePeriod : Nat := 1) :
    ∀ (blocks : List (Vector (Lin F) r)) (state : Vector (Lin F) (r + 1))
      (n : Nat) (h : H) (env : Env F),
      Honest h env n
        ((poseidonSpongeAbsorbGadget (H := H) params materializePeriod state blocks).ops n) →
      ConstraintsHold env
        ((poseidonSpongeAbsorbGadget (H := H) params materializePeriod state blocks).ops n)
  | [], _, _, _, _, _ => by circuit_simp [poseidonSpongeAbsorbGadget]
  | blk :: rest, state, n, h, env, hh => by
      circuit_simp [poseidonSpongeAbsorbGadget] at hh ⊢
      obtain ⟨hpermH, hrestH⟩ := hh
      exact ⟨poseidonPermGadget_complete (F := F) (H := H) params materializePeriod
          n h env _ trivial trivial hpermH,
        poseidonSpongeAbsorbGadget_complete params materializePeriod rest _ _ h env hrestH⟩

theorem poseidonSpongeGadget_sound {r : Nat} (hr : 0 < r) (params : PoseidonParams F (r + 1))
    (domainTag : F) (blocks : List (Vector (Lin F) r)) (materializePeriod : Nat := 1)
    (n : Nat) (env : Env F)
    (hc : ConstraintsHold env
      ((poseidonSpongeGadget (H := H) hr params domainTag blocks materializePeriod).ops n)) :
    ((poseidonSpongeGadget (H := H) hr params domainTag blocks materializePeriod).output n).eval env =
      poseidonSponge hr params domainTag (blocks.map fun blk => blk.map (Lin.eval env)) := by
  let init : Vector (Lin F) (r + 1) := Vector.ofFn fun i : Fin (r + 1) =>
    if i.val = 0 then .const domainTag else 0
  have hinit : init.map (Lin.eval env) =
      Vector.ofFn (fun i : Fin (r + 1) => if i.val = 0 then domainTag else 0) := by
    ext i hi
    by_cases hi0 : i = 0 <;> simp [init, hi0]
  cases blocks with
  | nil =>
      circuit_simp [poseidonSpongeGadget] at hc
      have hperm := poseidonPermGadget_sound (F := F) (H := H) params materializePeriod
        n env init trivial hc
      simp only [poseidonPermSpec, evalShape_vec, hinit] at hperm
      simp only [poseidonSpongeGadget, poseidonSponge, List.map_nil]
      circuit_simp
      have h1 := congrArg (fun v : Vector F (r + 1) => v[1]'(by omega)) hperm
      simpa [init] using h1
  | cons blk rest =>
      circuit_simp [poseidonSpongeGadget] at hc
      have habs := poseidonSpongeAbsorbGadget_sound (H := H) params materializePeriod
        (blk :: rest) init n env hc
      rw [hinit] at habs
      simp only [poseidonSpongeGadget, poseidonSponge, List.map_cons]
      circuit_simp
      have h1 := congrArg (fun v : Vector F (r + 1) => v[1]'(by omega)) habs
      simpa [init] using h1

theorem poseidonSpongeGadget_complete {r : Nat} (hr : 0 < r) (params : PoseidonParams F (r + 1))
    (domainTag : F) (blocks : List (Vector (Lin F) r)) (materializePeriod : Nat := 1)
    (n : Nat) (h : H) (env : Env F)
    (hh : Honest h env n
      ((poseidonSpongeGadget (H := H) hr params domainTag blocks materializePeriod).ops n)) :
    ConstraintsHold env
      ((poseidonSpongeGadget (H := H) hr params domainTag blocks materializePeriod).ops n) := by
  cases blocks with
  | nil =>
      circuit_simp [poseidonSpongeGadget] at hh ⊢
      exact poseidonPermGadget_complete (H := H) params materializePeriod n h env _ trivial trivial hh
  | cons blk rest =>
      circuit_simp [poseidonSpongeGadget] at hh ⊢
      exact poseidonSpongeAbsorbGadget_complete (H := H) params materializePeriod
        (blk :: rest) _ n h env hh

/-! ## D12 Compositional Verification: Poseidon-backed Lurk Cons Gadgets -/

theorem poseidonHashPtrsGadget_implements (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    Implements (In := Both Ptr Ptr) (Out := Single)
      (fun cd => poseidonHashPtrsGadget (F := F) (H := H) params cd materializePeriod)
      (ptrHashSpec (fun cd => poseidonHashPtrs params cd.1 cd.2)) where
  sound := by
    intro n env ⟨a, d⟩ _ hc
    have h4 := poseidonHash4Gadget_sound (F := F) (H := H) params materializePeriod
      n env ((a.tag, a.hash), (d.tag, d.hash)) trivial hc
    simpa [poseidonHash4Spec, ptrHashSpec, poseidonHashPtrs, poseidonHashPtrsGadget] using h4
  complete := by
    intro n h env ⟨a, d⟩ _ _ hh
    exact poseidonHash4Gadget_complete (F := F) (H := H) params materializePeriod
      n h env ((a.tag, a.hash), (d.tag, d.hash)) trivial trivial hh

/-- `consPoseidon` constructs `⟨consTag, poseidonHashPtrs params car cdr⟩`, proved purely
compositionally from `consWith_implements` and `poseidonHashPtrsGadget_implements` (D12). -/
theorem consPoseidon_implements (params : PoseidonParams F 5) (materializePeriod : Nat := 1) :
    Implements (In := Both Ptr Ptr) (Out := Ptr)
      (fun cd => consPoseidon (F := F) (H := H) params cd materializePeriod)
      (consSpec (fun cd => poseidonHashPtrs params cd.1 cd.2)) :=
  consWith_implements (poseidonHashPtrsGadget_implements params materializePeriod)

/-- `unconsPoseidon` opens a Poseidon-hashed cons cell, proved purely compositionally (D12). -/
theorem unconsPoseidon_implements [HasConsPreimage H F] (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    Implements (In := Ptr) (Out := Both Ptr Ptr)
      (fun p => unconsPoseidon (F := F) (H := H) params p materializePeriod)
      (unconsSpec (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)) :=
  unconsWith_implements (poseidonHashPtrsGadget_implements params materializePeriod)

/-- Unconditional soundness of `unconsCheckedPoseidon`: enforces `p.tag = consTag` and
`poseidonHashPtrs params car cdr = p.hash` with NO precondition on `p.tag`. -/
theorem unconsCheckedPoseidon_sound_uncond [HasConsPreimage H F] (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) (n : Nat) (env : Env F) (p : Ptr (Lin F))
    (hc : ConstraintsHold env ((unconsCheckedPoseidon (H := H) params p materializePeriod).ops n)) :
    (evalShape (In := Ptr) env p).tag = consTag ∧
      let cd := evalShape (In := Both Ptr Ptr) env
        ((unconsCheckedPoseidon (H := H) params p materializePeriod).output n)
      poseidonHashPtrs params cd.1 cd.2 = (evalShape (In := Ptr) env p).hash :=
  unconsCheckedWith_sound_uncond
    (poseidonHashPtrsGadget_implements (F := F) (H := H) params materializePeriod).sound n env p hc

/-- `unconsCheckedPoseidon` implements `unconsCheckedSpec` for Poseidon-4, proved purely
compositionally (D12). -/
theorem unconsCheckedPoseidon_implements [HasConsPreimage H F] (params : PoseidonParams F 5)
    (materializePeriod : Nat := 1) :
    Implements (In := Ptr) (Out := Both Ptr Ptr)
      (fun p => unconsCheckedPoseidon (F := F) (H := H) params p materializePeriod)
      (unconsCheckedSpec (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)) :=
  unconsCheckedWith_implements (poseidonHashPtrsGadget_implements params materializePeriod)

/-! ## R4/D12 Refinement: Zero-Extra-Constraint `Lin.compact` Poseidon Verification (B8) -/

/-- `compactState` preserves every lane's field value (uses `Lin.eval_compact` from `Compiler`). -/
theorem eval_compactState {t : Nat} (env : Env F) (state : Vector (Lin F) t) :
    (compactState state).map (Lin.eval env) = state.map (Lin.eval env) := by
  ext i hi
  simp [compactState, Lin.eval_compact]

/-- `partialRoundCompactGadget` implements the EXACT SAME `partialRoundSpec` as
`partialRoundGadget`, at zero extra constraints beyond the lane-0 S-box. -/
theorem partialRoundCompactGadget_sound {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) :
    Sound (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (partialRoundCompactGadget (F := F) (H := H) exp mds rc)
      (partialRoundSpec exp mds rc) := by
  intro n env state _ hc
  by_cases ht : 0 < t
  · simp only [partialRoundCompactGadget, ht, ↓reduceDIte] at hc
    circuit_simp at hc
    have hy0 := sboxGadget_sound (F := F) (H := H) exp n env
      (addRoundConstantsLin rc state)[0] trivial hc
    simp only [sboxSpec, evalShape_single] at hy0
    simp only [partialRoundSpec, evalShape_vec, partialRoundCompactGadget, partialRound,
      ht, ↓reduceDIte]
    circuit_simp
    rw [eval_compactState, eval_mdsMulLin]
    congr 1
    ext i hi
    by_cases hi0 : i = 0
    · subst hi0
      simpa [addRoundConstantsLin, addRoundConstants] using hy0
    · simp [hi0, addRoundConstantsLin, addRoundConstants]
  · simp only [partialRoundSpec, evalShape_vec, partialRoundCompactGadget, partialRound,
      ht, ↓reduceDIte]
    circuit_simp
    rw [eval_compactState, eval_mdsMulLin]
    congr 1
    ext i hi
    omega

theorem partialRoundCompactGadget_complete {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) :
    Complete (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (partialRoundCompactGadget (F := F) (H := H) exp mds rc)
      (partialRoundSpec exp mds rc) := by
  intro n h env state _ _ hh
  by_cases ht : 0 < t
  · simp only [partialRoundCompactGadget, ht, ↓reduceDIte] at hh ⊢
    circuit_simp at hh ⊢
    exact sboxGadget_complete (F := F) (H := H) exp n h env _ trivial trivial hh
  · simp only [partialRoundCompactGadget, ht, ↓reduceDIte]
    circuit_simp

theorem partialRoundCompactGadget_implements {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) :
    Implements (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (partialRoundCompactGadget (F := F) (H := H) exp mds rc)
      (partialRoundSpec exp mds rc) :=
  ⟨partialRoundCompactGadget_sound exp mds rc, partialRoundCompactGadget_complete exp mds rc⟩

private theorem partialRoundsCompactLoopGadget_sound {t : Nat} (params : PoseidonParams F t) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds)
      (n : Nat) (env : Env F) (state : Vector (Lin F) t),
      ConstraintsHold env ((partialRoundsCompactLoopGadget (H := H) params offset k hk state).ops n) →
      ((partialRoundsCompactLoopGadget (H := H) params offset k hk state).output n).map
          (Lin.eval env) =
        partialRoundsLoop params offset k hk (state.map (Lin.eval env))
  | 0, _, _, _, _, _, _ => by
      simp [partialRoundsCompactLoopGadget, partialRoundsLoop]
  | k + 1, offset, hk, n, env, state, hc => by
      circuit_simp [partialRoundsCompactLoopGadget] at hc
      obtain ⟨hroundC, hrestC⟩ := hc
      have hround := partialRoundCompactGadget_sound (F := F) (H := H)
        params.sboxExp params.mds params.roundConstants[offset] n env state trivial hroundC
      simp only [partialRoundSpec, evalShape_vec] at hround
      have hrest := partialRoundsCompactLoopGadget_sound params k (offset + 1) (by omega)
        (n + (partialRoundCompactGadget (H := H) params.sboxExp params.mds
          params.roundConstants[offset] state).size n)
        env _ hrestC
      simp only [partialRoundsCompactLoopGadget, partialRoundsLoop]
      circuit_simp
      rw [hrest, hround]

private theorem partialRoundsCompactLoopGadget_complete {t : Nat} (params : PoseidonParams F t) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds)
      (n : Nat) (h : H) (env : Env F) (state : Vector (Lin F) t),
      Honest h env n ((partialRoundsCompactLoopGadget (H := H) params offset k hk state).ops n) →
      ConstraintsHold env ((partialRoundsCompactLoopGadget (H := H) params offset k hk state).ops n)
  | 0, _, _, _, _, _, _, _ => by circuit_simp [partialRoundsCompactLoopGadget]
  | k + 1, offset, hk, n, h, env, state, hh => by
      circuit_simp [partialRoundsCompactLoopGadget] at hh ⊢
      obtain ⟨hroundH, hrestH⟩ := hh
      exact ⟨partialRoundCompactGadget_complete (F := F) (H := H)
          params.sboxExp params.mds params.roundConstants[offset] n h env state trivial trivial hroundH,
        partialRoundsCompactLoopGadget_complete params k (offset + 1) (by omega) _ h env _ hrestH⟩

/-- R4/D12 refinement: `poseidonPermCompactGadget` implements the EXACT SAME `poseidonPermSpec`
as `poseidonPermGadget` (240c vs 352c for `t = 3, R_F = 8, R_P = 56, α = 5`; 288c vs 512c for
`t = 5`), so it can be substituted into `Transcript` or any parent circuit with zero re-proof. -/
theorem poseidonPermCompactGadget_sound {t : Nat} (params : PoseidonParams F t) :
    Sound (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (poseidonPermCompactGadget (F := F) (H := H) params)
      (poseidonPermSpec params) := by
  intro n env state _ hc
  circuit_simp [poseidonPermCompactGadget] at hc
  obtain ⟨h1C, h2C, h3C⟩ := hc
  have h1 := fullRoundsLoopGadget_sound (H := H) params params.halfFullRounds 0 _ n env state h1C
  have h2 := partialRoundsCompactLoopGadget_sound (H := H) params
    params.partialRounds params.halfFullRounds _ _ env _ h2C
  have h3 := fullRoundsLoopGadget_sound (H := H) params params.halfFullRounds
    (params.halfFullRounds + params.partialRounds) _ _ env _ h3C
  simp only [poseidonPermSpec, evalShape_vec, poseidonPermCompactGadget, poseidonPerm]
  circuit_simp
  rw [h3, h2, h1]

theorem poseidonPermCompactGadget_complete {t : Nat} (params : PoseidonParams F t) :
    Complete (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (poseidonPermCompactGadget (F := F) (H := H) params)
      (poseidonPermSpec params) := by
  intro n h env state _ _ hh
  circuit_simp [poseidonPermCompactGadget] at hh ⊢
  obtain ⟨h1H, h2H, h3H⟩ := hh
  exact ⟨fullRoundsLoopGadget_complete (H := H) params params.halfFullRounds 0 _ n h env state h1H,
    partialRoundsCompactLoopGadget_complete (H := H) params
      params.partialRounds params.halfFullRounds _ _ h env _ h2H,
    fullRoundsLoopGadget_complete (H := H) params params.halfFullRounds
      (params.halfFullRounds + params.partialRounds) _ _ h env _ h3H⟩

theorem poseidonPermCompactGadget_implements {t : Nat} (params : PoseidonParams F t) :
    Implements (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (poseidonPermCompactGadget (F := F) (H := H) params)
      (poseidonPermSpec params) :=
  ⟨poseidonPermCompactGadget_sound params, poseidonPermCompactGadget_complete params⟩

theorem poseidonHash2CompactGadget_implements (params : PoseidonParams F 3) :
    Implements (In := Both Single Single) (Out := Single)
      (fun xy => poseidonHash2CompactGadget (F := F) (H := H) params xy.1 xy.2)
      (poseidonHash2Spec params) where
  sound := by
    intro n env ⟨x, y⟩ _ hc
    circuit_simp [poseidonHash2CompactGadget] at hc
    have hperm := poseidonPermCompactGadget_sound (F := F) (H := H) params
      n env #v[.const ((DomainTag.merkleArity2 : Nat) : F), x, y] trivial hc
    simp only [poseidonPermSpec, evalShape_vec] at hperm
    simp only [poseidonHash2Spec, evalShape_both, evalShape_single, poseidonHash2CompactGadget,
      poseidonHash2]
    circuit_simp
    have h1 := congrArg (fun v : Vector F 3 => v[1]) hperm
    simpa using h1
  complete := by
    intro n h env ⟨x, y⟩ _ _ hh
    circuit_simp [poseidonHash2CompactGadget] at hh ⊢
    exact poseidonPermCompactGadget_complete (F := F) (H := H) params
      n h env #v[.const ((DomainTag.merkleArity2 : Nat) : F), x, y] trivial trivial hh

theorem poseidonHash4CompactGadget_implements (params : PoseidonParams F 5) :
    Implements (In := Both (Both Single Single) (Both Single Single)) (Out := Single)
      (fun abcd => poseidonHash4CompactGadget (F := F) (H := H) params
        abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2)
      (poseidonHash4Spec params) where
  sound := by
    intro n env ⟨⟨a, b⟩, ⟨c, d⟩⟩ _ hc
    circuit_simp [poseidonHash4CompactGadget] at hc
    have hperm := poseidonPermCompactGadget_sound (F := F) (H := H) params
      n env #v[.const ((DomainTag.merkleArity4 : Nat) : F), a, b, c, d] trivial hc
    simp only [poseidonPermSpec, evalShape_vec] at hperm
    simp only [poseidonHash4Spec, evalShape_both, evalShape_single, poseidonHash4CompactGadget,
      poseidonHash4]
    circuit_simp
    have h1 := congrArg (fun v : Vector F 5 => v[1]) hperm
    simpa using h1
  complete := by
    intro n h env ⟨⟨a, b⟩, ⟨c, d⟩⟩ _ _ hh
    circuit_simp [poseidonHash4CompactGadget] at hh ⊢
    exact poseidonPermCompactGadget_complete (F := F) (H := H) params
      n h env #v[.const ((DomainTag.merkleArity4 : Nat) : F), a, b, c, d] trivial trivial hh

theorem poseidonHashPtrsCompactGadget_implements (params : PoseidonParams F 5) :
    Implements (In := Both Ptr Ptr) (Out := Single)
      (poseidonHashPtrsCompactGadget (F := F) (H := H) params)
      (ptrHashSpec (fun cd => poseidonHashPtrs params cd.1 cd.2)) where
  sound := by
    intro n env ⟨a, d⟩ _ hc
    have h4 := (poseidonHash4CompactGadget_implements (F := F) (H := H) params).sound
      n env ((a.tag, a.hash), (d.tag, d.hash)) trivial hc
    simpa [poseidonHash4Spec, ptrHashSpec, poseidonHashPtrs, poseidonHashPtrsCompactGadget] using h4
  complete := by
    intro n h env ⟨a, d⟩ _ _ hh
    exact (poseidonHash4CompactGadget_implements (F := F) (H := H) params).complete
      n h env ((a.tag, a.hash), (d.tag, d.hash)) trivial trivial hh

/-- `consPoseidonCompact` implements `consSpec` for Poseidon-4, saving 224 constraints per cons
cell (`R_P = 56`) with zero new proof beyond `consWith_implements` (R4/D12). -/
theorem consPoseidonCompact_implements (params : PoseidonParams F 5) :
    Implements (In := Both Ptr Ptr) (Out := Ptr)
      (consPoseidonCompact (F := F) (H := H) params)
      (consSpec (fun cd => poseidonHashPtrs params cd.1 cd.2)) :=
  consWith_implements (poseidonHashPtrsCompactGadget_implements params)

theorem unconsPoseidonCompact_implements [HasConsPreimage H F] (params : PoseidonParams F 5) :
    Implements (In := Ptr) (Out := Both Ptr Ptr)
      (unconsPoseidonCompact (F := F) (H := H) params)
      (unconsSpec (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)) :=
  unconsWith_implements (poseidonHashPtrsCompactGadget_implements params)

theorem unconsCheckedPoseidonCompact_sound_uncond [HasConsPreimage H F]
    (params : PoseidonParams F 5) (n : Nat) (env : Env F) (p : Ptr (Lin F))
    (hc : ConstraintsHold env ((unconsCheckedPoseidonCompact (H := H) params p).ops n)) :
    (evalShape (In := Ptr) env p).tag = consTag ∧
      let cd := evalShape (In := Both Ptr Ptr) env
        ((unconsCheckedPoseidonCompact (H := H) params p).output n)
      poseidonHashPtrs params cd.1 cd.2 = (evalShape (In := Ptr) env p).hash :=
  unconsCheckedWith_sound_uncond
    (poseidonHashPtrsCompactGadget_implements (F := F) (H := H) params).sound n env p hc

theorem unconsCheckedPoseidonCompact_implements [HasConsPreimage H F]
    (params : PoseidonParams F 5) :
    Implements (In := Ptr) (Out := Both Ptr Ptr)
      (unconsCheckedPoseidonCompact (F := F) (H := H) params)
      (unconsCheckedSpec (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)) :=
  unconsCheckedWith_implements (poseidonHashPtrsCompactGadget_implements params)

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
