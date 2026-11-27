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

Single-pass 4-mode `RelocVerified` for all gadgets in `Lurk.Gadgets.Poseidon`, plus
parameter validity (`PoseidonParams.Valid`) and permutation bijectivity (`poseidonPerm_bijective`).
-/

set_option experimental.vcgen true
@[expose] public section
namespace Lurk
open scoped Std.WP

/-! ## Structural `wfBelow` and linear-layer evaluation helpers -/

section PrimeFieldHelpers
variable {F : Type} [PrimeField F]
omit [PrimeField F] in
theorem addRoundConstantsLin_wfBelow {t : Nat} {noPub : Bool} {n : Nat} (rc : Vector F t)
    {state : Vector (Lin F) t} (hs : ∀ (i : Nat) (hi : i < t), state[i].wfBelow noPub n) :
    ∀ (i : Nat) (hi : i < t), (addRoundConstantsLin rc state)[i].wfBelow noPub n :=
  fun i hi => by simp [addRoundConstantsLin, hs i hi]
theorem linDotAux_wfBelow {t : Nat} {noPub : Bool} {n : Nat} (row : Vector F t)
    {state : Vector (Lin F) t} (hs : ∀ (i : Nat) (hi : i < t), state[i].wfBelow noPub n) :
    ∀ (k : Nat) (hk : k ≤ t), (linDotAux row state k hk).wfBelow noPub n
  | 0, _ => by simp [linDotAux]
  | 1, hk => by simpa [linDotAux] using hs 0 (by omega)
  | k + 2, hk => by
      have hstep : linDotAux row state (k + 2) hk =
          linDotAux row state (k + 1) (Nat.le_of_succ_le hk) + .scale row[k + 1] state[k + 1] := by
        rw [linDotAux]; intro _ _ h; exact Nat.succ_ne_zero k h
      rw [hstep, Lin.wfBelow_add, Lin.wfBelow_scale]
      exact ⟨linDotAux_wfBelow row hs (k + 1) (Nat.le_of_succ_le hk), hs (k + 1) (by omega)⟩
theorem linDot_wfBelow {t : Nat} {noPub : Bool} {n : Nat} (row : Vector F t)
    {state : Vector (Lin F) t} (hs : ∀ (i : Nat) (hi : i < t), state[i].wfBelow noPub n) :
    (linDot row state).wfBelow noPub n := linDotAux_wfBelow row hs t (Nat.le_refl t)
theorem mdsMulLin_wfBelow {t : Nat} {noPub : Bool} {n : Nat} (mds : Vector (Vector F t) t)
    {state : Vector (Lin F) t} (hs : ∀ (i : Nat) (hi : i < t), state[i].wfBelow noPub n) :
    ∀ (i : Nat) (hi : i < t), (mdsMulLin mds state)[i].wfBelow noPub n :=
  fun i hi => by simp only [mdsMulLin, Vector.getElem_ofFn]; exact linDot_wfBelow mds[i] hs
theorem compactState_wfBelow {t : Nat} {noPub : Bool} {n : Nat} {state : Vector (Lin F) t}
    (hs : ∀ (i : Nat) (hi : i < t), state[i].wfBelow noPub n) :
    ∀ (i : Nat) (hi : i < t), (compactState state)[i].wfBelow noPub n :=
  fun i hi => by simp only [compactState, Vector.getElem_map]; exact Lin.wfBelow_compact (hs i hi)
end PrimeFieldHelpers

section PoseidonGadgets
variable {F H : Type} [FieldModel F]
theorem sbox_pow5_eq_pow (x : F) : sbox .pow5 x = x ^ 5 := by simp only [sbox]; ring
theorem sbox_pow7_eq_pow (x : F) : sbox .pow7 x = x ^ 7 := by simp only [sbox]; ring
theorem sbox_eq_pow (exp : SboxExp) (x : F) : sbox exp x = x ^ exp.exponent := by
  cases exp; exact sbox_pow5_eq_pow x; exact sbox_pow7_eq_pow x
theorem eval_addRoundConstantsLin {t : Nat} (env : Env F) (rc : Vector F t) (state : Vector (Lin F) t) :
    (addRoundConstantsLin rc state).map (Lin.eval env) = addRoundConstants rc (state.map (Lin.eval env)) := by
  ext i hi; simp [addRoundConstantsLin, addRoundConstants]
theorem eval_linDotAux {t : Nat} (env : Env F) (row : Vector F t) (state : Vector (Lin F) t) :
    ∀ (k : Nat) (hk : k ≤ t),
      (linDotAux row state k hk).eval env = dotAux row (state.map (Lin.eval env)) k hk
  | 0, _ => by simp [linDotAux, dotAux]
  | 1, _ => by simp [linDotAux, dotAux]
  | k + 2, hk => by
      have hstep : linDotAux row state (k + 2) hk =
          linDotAux row state (k + 1) (Nat.le_of_succ_le hk) + .scale row[k + 1] state[k + 1] := by
        rw [linDotAux]; intro _ _ h; exact Nat.succ_ne_zero k h
      rw [hstep, Lin.eval_add, Lin.eval_scale, eval_linDotAux env row state (k + 1) (Nat.le_of_succ_le hk)]
      simp [dotAux]
theorem eval_linDot {t : Nat} (env : Env F) (row : Vector F t) (state : Vector (Lin F) t) :
    (linDot row state).eval env = dotProd row (state.map (Lin.eval env)) :=
  eval_linDotAux env row state t (Nat.le_refl t)
theorem eval_mdsMulLin {t : Nat} (env : Env F) (mds : Vector (Vector F t) t) (state : Vector (Lin F) t) :
    (mdsMulLin mds state).map (Lin.eval env) = mdsMul mds (state.map (Lin.eval env)) := by
  ext i hi; simp [mdsMulLin, mdsMul, eval_linDot]
theorem eval_compactState {t : Nat} (env : Env F) (state : Vector (Lin F) t) :
    (compactState state).map (Lin.eval env) = state.map (Lin.eval env) := by
  ext i hi; simp [compactState, Lin.eval_compact]

/-! ## Generic `Spec.ofFun` `RelocVerified` combinators -/

private theorem reloc_ofFun_pure {In Out : Type → Type} [Shape In] [Shape Out]
    [AllWires In] [AllWires Out] [LawfulShape In] [LawfulShape Out]
    {f : In F → Out F} {g : In (Lin F) → Out (Lin F)}
    (heval : ∀ env x, evalShape (In := Out) env (g x) = f (evalShape (In := In) env x))
    (hwf : ∀ b n x, AllWires.all (Lin.wfBelow b n) x → AllWires.all (Lin.wfBelow b n) (g x)) :
    (Spec.ofFun (F := F) (H := H) f).RelocVerified (fun x => pure (g x)) := by
  apply cwp_to_relocVerified; intro x
  refine Std.WP.Triple.intro fun mode n hpre => ?_
  rw [wp_circuit_eq, cwp_pure_eq]
  cases mode with
  | sound env | complete _ env => exact heval env x
  | causal b => exact hwf b n x hpre

private theorem reloc_ofFun_bind {A B C : Type → Type} [Shape A] [Shape B] [Shape C]
    [AllWires A] [AllWires B] [AllWires C] [LawfulShape A] [LawfulShape B] [LawfulShape C]
    {f₁ : A F → B F} {f₂ : B F → C F}
    {g₁ : A (Lin F) → Circuit F H (B (Lin F))} {g₂ : B (Lin F) → Circuit F H (C (Lin F))}
    (h₁ : (Spec.ofFun (F := F) (H := H) f₁).RelocVerified g₁)
    (h₂ : (Spec.ofFun (F := F) (H := H) f₂).RelocVerified g₂) :
    (Spec.ofFun (F := F) (H := H) (fun a => f₂ (f₁ a))).RelocVerified (fun a => g₁ a >>= g₂) := by
  have hs₁ := h₁.spec; have hs₂ := h₂.spec
  apply cwp_to_relocVerified; intro a
  sym => vcgen [hs₁, hs₂]; all_goals tactic => clear hs₁ hs₂; split_cmode; all_goals grind

private theorem reloc_ofFun_pre {A B C : Type → Type} [Shape A] [Shape B] [Shape C]
    [AllWires A] [AllWires B] [AllWires C] [LawfulShape A] [LawfulShape B] [LawfulShape C]
    {f₁ : A F → B F} {f₂ : B F → C F}
    {g₁ : A (Lin F) → B (Lin F)} {g₂ : B (Lin F) → Circuit F H (C (Lin F))}
    (heval : ∀ env a, evalShape (In := B) env (g₁ a) = f₁ (evalShape (In := A) env a))
    (hwf : ∀ b n a, AllWires.all (Lin.wfBelow b n) a → AllWires.all (Lin.wfBelow b n) (g₁ a))
    (h₂ : (Spec.ofFun (F := F) (H := H) f₂).RelocVerified g₂) :
    (Spec.ofFun (F := F) (H := H) (fun a => f₂ (f₁ a))).RelocVerified (fun a => g₂ (g₁ a)) := by
  have hs₂ := h₂.spec
  apply cwp_to_relocVerified; intro a
  sym =>
    vcgen [hs₂]
    · tactic =>
        clear hs₂; split_cmode
        case sound | complete => grind
        case causal.false | causal.true => exact hwf _ _ a ‹_›
    · tactic =>
        clear hs₂; split_cmode
        case sound | complete => rename_i h; rwa [heval] at h
        case causal.false | causal.true => exact ‹_›

private theorem reloc_ofFun_scope {A B : Type → Type} [Shape A] [Shape B]
    [AllWires A] [AllWires B] [LawfulShape A] [LawfulShape B]
    {f : A F → B F} {g : A (Lin F) → Circuit F H (B (Lin F))} (name : String)
    (h : (Spec.ofFun (F := F) (H := H) f).RelocVerified g) :
    (Spec.ofFun (F := F) (H := H) f).RelocVerified (fun a => scope name (g a)) := by
  have hs := h.spec
  apply cwp_to_relocVerified; intro a
  sym => vcgen [hs]; all_goals tactic => clear hs; split_cmode; all_goals grind

private theorem reloc_ofFun_push {t k : Nat} (hk : k + 1 ≤ t) {f : F → F}
    {g : Lin F → Circuit F H (Lin F)} {pref : Vector (Lin F) t → Circuit F H (Vector (Lin F) k)}
    (hpref : (Spec.ofFun (F := F) (H := H) (In := Vec t) (Out := Vec k)
      (fun s => Vector.ofFn fun i : Fin k => f (s[i.val]'(by omega)))).RelocVerified pref)
    (hg : (Spec.ofFun (F := F) (H := H) (In := Single) (Out := Single) f).RelocVerified g) :
    (Spec.ofFun (F := F) (H := H) (In := Vec t) (Out := Vec (k + 1))
      (fun s => Vector.ofFn fun i : Fin (k + 1) => f (s[i.val]'(by omega)))).RelocVerified
      (fun s => do let init ← pref s; let y ← g s[k]; pure (init.push y)) := by
  have hpS := hpref.spec; have hgS := hg.spec
  apply cwp_to_relocVerified; intro s
  sym =>
    vcgen [hpS, hgS]
    · tactic => clear hpS hgS; split_cmode; all_goals grind
    · tactic =>
        clear hpS hgS; split_cmode
        case sound | complete => grind
        case causal.false | causal.true => rename_i hpre _; exact (hpre k hk).mono (by omega)
    · tactic =>
        clear hpS hgS; split_cmode
        case sound | complete =>
          rename_i _ hinit hy; ext i hi
          by_cases hik : i < k
          · simpa [Vector.getElem_push_lt hik] using congrArg (fun v : Vector F k => v[i]'hik) hinit
          · obtain rfl : i = k := by omega
            simpa [Vector.getElem_push_eq] using hy
        case causal.false | causal.true =>
          rename_i _ hinit hy; intro i hi
          by_cases hik : i < k
          · rw [Vector.getElem_push_lt hik]; exact (hinit i hik).mono (by omega)
          · obtain rfl : i = k := by omega
            rw [Vector.getElem_push_eq]; exact hy

/-! ## Tail wire materialization, S-box, and vector map -/

/-- Specification for `materializeTailAux`: returns the `k`-element prefix of `s` unchanged. -/
def materializeTailAuxSpec (t k : Nat) (hk : k ≤ t) : Spec F H (Vec t) (Vec k) where
  post s out := out = Vector.ofFn fun i : Fin k => s[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)

private theorem materialize_reloc :
    (Spec.ofFun (F := F) (H := H) (In := Single) (Out := Single) id).RelocVerified
      (materialize (F := F) (H := H)) := by
  apply cwp_to_relocVerified; intro x
  sym => vcgen; all_goals tactic => split_cmode; all_goals grind

theorem materializeTailAux_relocVerified {t : Nat} :
    ∀ (k : Nat) (hk : k ≤ t),
      (materializeTailAuxSpec (F := F) (H := H) t k hk).RelocVerified
        (fun s => materializeTailAux (H := H) s k hk)
  | 0, _ => reloc_ofFun_pure (fun _ _ => by ext i hi; omega) (fun _ _ _ _ i hi => by omega)
  | 1, hk => reloc_ofFun_pure
      (fun _ _ => by ext i hi; obtain rfl : i = 0 := (by omega); simp [evalShape_vec])
      (fun _ _ _ h i hi => by obtain rfl : i = 0 := (by omega); exact h 0 hk)
  | k + 2, hk => by
      have hstep : (fun s => materializeTailAux (H := H) s (k + 2) hk) =
          (fun s => do
            let init ← materializeTailAux (H := H) s (k + 1) (Nat.le_of_succ_le hk)
            let y ← materialize (F := F) s[k + 1]
            pure (init.push y)) := by
        funext s; rw [materializeTailAux]; intro _ _ h; exact Nat.succ_ne_zero k h
      rw [hstep]
      exact reloc_ofFun_push (f := id) hk
        (materializeTailAux_relocVerified (k + 1) (Nat.le_of_succ_le hk)) materialize_reloc

/-- Specification for `materializeTail`: preserves every lane of the state vector. -/
def materializeTailSpec (t : Nat) : Spec F H (fun α => Vector α t) (fun α => Vector α t) where
  post s out := out = s

theorem materializeTail_relocVerified {t : Nat} :
    (materializeTailSpec (F := F) (H := H) t).RelocVerified
      (materializeTail (F := F) (H := H) (t := t)) := by
  have h := materializeTailAux_relocVerified (F := F) (H := H) t (Nat.le_refl t)
  have hspec : materializeTailAuxSpec (F := F) (H := H) t t (Nat.le_refl t) = materializeTailSpec t := by
    simp only [materializeTailAuxSpec, materializeTailSpec, Vector.ofFn_getElem]
  rwa [hspec] at h

/-- Specification for `sboxGadget exp`: outputs `sbox exp x` (`x^5` or `x^7`). -/
def sboxSpec (exp : SboxExp) : Spec F H Single Single where
  post x y := y = sbox exp x

theorem sboxGadget_relocVerified (exp : SboxExp) :
    (sboxSpec (F := F) (H := H) exp).RelocVerified (sboxGadget (F := F) (H := H) exp) := by
  apply cwp_to_relocVerified; intro x
  cases exp <;> (unfold sboxGadget sboxSpec sbox; circuit_verify)

private theorem mapPrefixAux_reloc {t : Nat} {g : F → F} {f : Lin F → Circuit F H (Lin F)}
    (hf : (Spec.ofFun (F := F) (H := H) (In := Single) (Out := Single) g).RelocVerified f) :
    ∀ (k : Nat) (hk : k ≤ t),
      (Spec.ofFun (F := F) (H := H) (In := Vec t) (Out := Vec k)
        (fun s => Vector.ofFn fun i : Fin k => g (s[i.val]'(by omega)))).RelocVerified
        (fun s => mapPrefixAux f s k hk)
  | 0, _ => reloc_ofFun_pure (fun _ _ => by ext i hi; omega) (fun _ _ _ _ i hi => by omega)
  | k + 1, hk => reloc_ofFun_push hk (mapPrefixAux_reloc hf k (Nat.le_of_succ_le hk)) hf

/-! ## Full and partial round gadgets -/

/-- Specification for `fullRoundGadget`. -/
def fullRoundSpec {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t) (rc : Vector F t) :
    Spec F H (fun α => Vector α t) (fun α => Vector α t) where
  post s out := out = fullRound exp mds rc s

theorem fullRoundGadget_relocVerified {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) :
    (fullRoundSpec (F := F) (H := H) exp mds rc).RelocVerified
      (fullRoundGadget (F := F) (H := H) exp mds rc) :=
  reloc_ofFun_scope "fullRound" <|
    reloc_ofFun_pre (A := Vec t) (B := Vec t) (C := Vec t)
      (fun env s => eval_addRoundConstantsLin env rc s)
      (fun _ _ _ h => addRoundConstantsLin_wfBelow rc h) <|
    reloc_ofFun_bind (A := Vec t) (B := Vec t) (C := Vec t)
      (mapPrefixAux_reloc (sboxGadget_relocVerified (F := F) (H := H) exp) t (Nat.le_refl t))
      (reloc_ofFun_pure (fun env v => eval_mdsMulLin env mds v) (fun _ _ _ h => mdsMulLin_wfBelow mds h))

/-- Specification for `partialRoundGadget` and `partialRoundCompactGadget`. -/
def partialRoundSpec {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t) (rc : Vector F t) :
    Spec F H (fun α => Vector α t) (fun α => Vector α t) where
  post s out := out = partialRound exp mds rc s

private theorem partialRoundCore_reloc {t : Nat} (scopeName : String) (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t)
    (postStep elseStep : Vector (Lin F) t → Circuit F H (Vector (Lin F) t))
    (hpost : (Spec.ofFun (F := F) (H := H) (In := Vec t) (Out := Vec t) (mdsMul mds)).RelocVerified postStep)
    (helse : (Spec.ofFun (F := F) (H := H) (In := Vec t) (Out := Vec t) (mdsMul mds)).RelocVerified elseStep) :
    (partialRoundSpec (F := F) (H := H) exp mds rc).RelocVerified (fun s =>
      scope scopeName do
        let s1 := addRoundConstantsLin rc s
        if h : 0 < t then
          let y0 ← sboxGadget exp s1[0]
          postStep (Vector.ofFn fun i : Fin t => if i.val = 0 then y0 else s1[i])
        else elseStep s1) := by
  unfold partialRoundSpec partialRound
  refine reloc_ofFun_scope scopeName <| reloc_ofFun_pre (A := Vec t) (B := Vec t) (C := Vec t)
    (f₁ := addRoundConstants rc)
    (f₂ := fun s1 => mdsMul mds (Vector.ofFn fun i : Fin t => if i.val = 0 then sbox exp s1[i] else s1[i]))
    (g₂ := fun s1 => if h : 0 < t then
      do let y0 ← sboxGadget exp s1[0]; postStep (Vector.ofFn fun i : Fin t => if i.val = 0 then y0 else s1[i])
      else elseStep s1)
    (fun env s => eval_addRoundConstantsLin env rc s) (fun _ _ _ h => addRoundConstantsLin_wfBelow rc h) ?_
  by_cases ht : 0 < t
  · simp only [dite_eq_left ht]
    have hs := (sboxGadget_relocVerified (F := F) (H := H) exp).spec
    have hp := hpost.spec
    apply cwp_to_relocVerified; intro s1
    sym =>
      vcgen [hs, hp]
      · tactic =>
          clear hs hp; split_cmode
          case sound | complete => grind [sboxSpec]
          case causal.false | causal.true => rename_i hpre; exact hpre 0 ht
      · tactic =>
          clear hs hp; split_cmode
          case sound | complete => grind
          case causal.false | causal.true =>
            rename_i hpre hy0; intro i hi; simp only [Vector.getElem_ofFn]; split_ifs
            · exact hy0
            · exact (hpre i hi).mono (by omega)
      · tactic =>
          clear hs hp; split_cmode
          case sound | complete =>
            rename_i _ hy0 hres; rw [hres]; congr 1; ext i hi
            by_cases hi0 : i = 0
            · subst hi0; simpa [sboxSpec] using hy0
            · simp [hi0]
          case causal.false | causal.true => exact ‹_›
  · have hfn : (fun s1 : Vector F t => mdsMul mds (Vector.ofFn fun i : Fin t => if i.val = 0 then sbox exp s1[i] else s1[i])) =
        mdsMul mds := by funext s1; congr 1; ext i hi; omega
    simpa only [dite_eq_right ht, hfn] using helse

theorem partialRoundGadget_relocVerified {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) (doMaterialize : Bool := true) :
    (partialRoundSpec (F := F) (H := H) exp mds rc).RelocVerified
      (fun s => partialRoundGadget (F := F) (H := H) exp mds rc s doMaterialize) := by
  have hmds : (Spec.ofFun (F := F) (H := H) (In := Vec t) (Out := Vec t) (mdsMul mds)).RelocVerified
      (fun v => pure (mdsMulLin mds v)) :=
    reloc_ofFun_pure (fun env v => eval_mdsMulLin env mds v) (fun _ _ _ h => mdsMulLin_wfBelow mds h)
  cases doMaterialize with
  | false =>
      convert partialRoundCore_reloc (F := F) (H := H) "partialRound" exp mds rc _ _ hmds hmds using 1
      funext s; simp [partialRoundGadget]
  | true =>
      have hpost := reloc_ofFun_bind (materializeTail_relocVerified (F := F) (H := H) (t := t)) hmds
      convert partialRoundCore_reloc (F := F) (H := H) "partialRound" exp mds rc _ _ hpost hmds using 1
      funext s; simp [partialRoundGadget]

theorem partialRoundCompactGadget_relocVerified {t : Nat} (exp : SboxExp)
    (mds : Vector (Vector F t) t) (rc : Vector F t) :
    (partialRoundSpec (F := F) (H := H) exp mds rc).RelocVerified
      (partialRoundCompactGadget (F := F) (H := H) exp mds rc) := by
  have hpost : (Spec.ofFun (F := F) (H := H) (In := Vec t) (Out := Vec t) (mdsMul mds)).RelocVerified
      (fun v => pure (compactState (mdsMulLin mds v))) :=
    reloc_ofFun_pure
      (fun env v => by dsimp only [evalShape_vec]; rw [eval_compactState, eval_mdsMulLin])
      (fun _ _ _ h => compactState_wfBelow (mdsMulLin_wfBelow mds h))
  exact partialRoundCore_reloc (F := F) (H := H) "partialRoundCompact" exp mds rc _ _ hpost hpost

/-! ## Round loops and full Poseidon permutations -/

private theorem fullRoundsLoopGadget_reloc {t : Nat} (params : PoseidonParams F t) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds),
      (Spec.ofFun (F := F) (H := H) (In := Vec t) (Out := Vec t) (fullRoundsLoop params offset k hk)).RelocVerified
        (fullRoundsLoopGadget (H := H) params offset k hk)
  | 0, _, _ => reloc_ofFun_pure (fun _ _ => rfl) (fun _ _ _ h => h)
  | k + 1, offset, hk => by
      simpa only [fullRoundsLoopGadget, fullRoundsLoop] using reloc_ofFun_bind (A := Vec t) (B := Vec t) (C := Vec t)
        (f₁ := fullRound params.sboxExp params.mds params.roundConstants[offset])
        (fullRoundGadget_relocVerified params.sboxExp params.mds params.roundConstants[offset])
        (fullRoundsLoopGadget_reloc params k (offset + 1) (by omega))
private theorem partialRoundsLoopGadget_reloc {t : Nat} (params : PoseidonParams F t) (materializePeriod : Nat) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds),
      (Spec.ofFun (F := F) (H := H) (In := Vec t) (Out := Vec t) (partialRoundsLoop params offset k hk)).RelocVerified
        (partialRoundsLoopGadget (H := H) params materializePeriod offset k hk)
  | 0, _, _ => reloc_ofFun_pure (fun _ _ => rfl) (fun _ _ _ h => h)
  | k + 1, offset, hk => by
      simpa only [partialRoundsLoopGadget, partialRoundsLoop] using reloc_ofFun_bind (A := Vec t) (B := Vec t) (C := Vec t)
        (f₁ := partialRound params.sboxExp params.mds params.roundConstants[offset])
        (partialRoundGadget_relocVerified params.sboxExp params.mds params.roundConstants[offset] _)
        (partialRoundsLoopGadget_reloc params materializePeriod k (offset + 1) (by omega))
private theorem partialRoundsCompactLoopGadget_reloc {t : Nat} (params : PoseidonParams F t) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds),
      (Spec.ofFun (F := F) (H := H) (In := Vec t) (Out := Vec t) (partialRoundsLoop params offset k hk)).RelocVerified
        (partialRoundsCompactLoopGadget (H := H) params offset k hk)
  | 0, _, _ => reloc_ofFun_pure (fun _ _ => rfl) (fun _ _ _ h => h)
  | k + 1, offset, hk => by
      simpa only [partialRoundsCompactLoopGadget, partialRoundsLoop] using reloc_ofFun_bind (A := Vec t) (B := Vec t) (C := Vec t)
        (f₁ := partialRound params.sboxExp params.mds params.roundConstants[offset])
        (partialRoundCompactGadget_relocVerified params.sboxExp params.mds params.roundConstants[offset])
        (partialRoundsCompactLoopGadget_reloc params k (offset + 1) (by omega))

/-- Generic specification for any width-`t` permutation gadget matching `nativePerm` (D12). -/
def permSpec {t : Nat} (nativePerm : Vector F t → Vector F t) :
    Spec F H (fun α => Vector α t) (fun α => Vector α t) where
  post s out := out = nativePerm s
/-- Specification for `poseidonPermGadget` and `poseidonPermCompactGadget`. -/
abbrev poseidonPermSpec {t : Nat} (params : PoseidonParams F t) :
    Spec F H (fun α => Vector α t) (fun α => Vector α t) := permSpec (poseidonPerm params)
theorem poseidonPermGadget_relocVerified {t : Nat} (params : PoseidonParams F t) (materializePeriod : Nat := 1) :
    (poseidonPermSpec (F := F) (H := H) params).RelocVerified
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod) :=
  reloc_ofFun_scope "poseidonPerm" <|
    reloc_ofFun_bind (fullRoundsLoopGadget_reloc params params.halfFullRounds 0 (by omega)) <|
      reloc_ofFun_bind
        (partialRoundsLoopGadget_reloc params materializePeriod params.partialRounds params.halfFullRounds (by omega))
        (fullRoundsLoopGadget_reloc params params.halfFullRounds (params.halfFullRounds + params.partialRounds) (by omega))
theorem poseidonPermCompactGadget_relocVerified {t : Nat} (params : PoseidonParams F t) :
    (poseidonPermSpec (F := F) (H := H) params).RelocVerified
      (poseidonPermCompactGadget (F := F) (H := H) params) :=
  reloc_ofFun_scope "poseidonPermCompact" <|
    reloc_ofFun_bind (fullRoundsLoopGadget_reloc params params.halfFullRounds 0 (by omega)) <|
      reloc_ofFun_bind
        (partialRoundsCompactLoopGadget_reloc params params.partialRounds params.halfFullRounds (by omega))
        (fullRoundsLoopGadget_reloc params params.halfFullRounds (params.halfFullRounds + params.partialRounds) (by omega))

@[spec] theorem poseidonPermCompactGadget_spec {t : Nat} (params : PoseidonParams F t) (s : Vector (Lin F) t)
    (post : Vector (Lin F) t → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (poseidonPermCompactGadget (H := H) params s)
      (fun mode n =>
        (match mode with | .sound _ | .complete _ _ => True | .causal noPub => ∀ (i : Nat) (hi : i < t), s[i].wfBelow noPub n) ∧
        ∀ (r : Vector (Lin F) t) (m : Nat), n ≤ m →
          (match mode with | .sound env | .complete _ env => r.map (Lin.eval env) = poseidonPerm params (s.map (Lin.eval env)) | .causal noPub => ∀ (i : Nat) (hi : i < t), r[i].wfBelow noPub m) → post r mode m)
      post eposts := by
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ((poseidonPermCompactGadget_relocVerified params).spec s post eposts) ?_)
  intro mode n ⟨hpre, hcont⟩; cases mode with
  | sound _ => exact ⟨trivial, fun r m hnm hr => hcont r m hnm (by simpa [poseidonPermSpec, permSpec] using hr)⟩
  | complete _ _ => exact ⟨⟨trivial, trivial⟩, fun r m hnm hr => hcont r m hnm (by simpa [poseidonPermSpec, permSpec] using hr)⟩
  | causal _ => exact ⟨hpre, hcont⟩

/-! ## Fixed-arity hash gadgets (`poseidonHash2*`, `poseidonHash4*`) -/

/-- Generic specification for any 2-to-1 hash gadget matching `hash2` (D12). -/
def hash2Spec (hash2 : F → F → F) : Spec F H Pair Single where
  post xy out := out = hash2 xy.1 xy.2

/-- Specification for `poseidonHash2Gadget` and `poseidonHash2CompactGadget`. -/
abbrev poseidonHash2Spec (params : PoseidonParams F 3) : Spec F H Pair Single := hash2Spec (poseidonHash2 params)

private theorem reloc_proj1 {t : Nat} (ht : 1 < t) :
    (Spec.ofFun (F := F) (H := H) (In := Vec t) (Out := Single) (fun v => v[1]'ht)).RelocVerified
      (fun v => pure (v[1]'ht)) :=
  reloc_ofFun_pure (fun _ _ => by simp) (fun _ _ _ h => h 1 ht)

private theorem poseidonHash2_reloc_of_perm (params : PoseidonParams F 3) (name : String)
    {perm : Vector (Lin F) 3 → Circuit F H (Vector (Lin F) 3)}
    (hperm : (poseidonPermSpec (F := F) (H := H) params).RelocVerified perm) :
    (poseidonHash2Spec (F := F) (H := H) params).RelocVerified
      (fun xy => scope name do let out ← perm #v[Lin.const ((DomainTag.merkleArity2 : Nat) : F), xy.1, xy.2]; pure out[1]) :=
  reloc_ofFun_scope name <|
    reloc_ofFun_pre (A := Pair) (B := Vec 3) (C := Single)
      (f₁ := fun xy => #v[((DomainTag.merkleArity2 : Nat) : F), xy.1, xy.2])
      (fun _ _ => by ext i hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [evalShape_vec])
      (fun _ _ _ h i hi => by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl; simp; exact h.1; exact h.2)
      (reloc_ofFun_bind (A := Vec 3) (B := Vec 3) (C := Single) hperm (reloc_proj1 (by omega)))

theorem poseidonHash2Gadget_relocVerified (params : PoseidonParams F 3) (materializePeriod : Nat := 1) :
    (poseidonHash2Spec (F := F) (H := H) params).RelocVerified
      (fun xy => poseidonHash2Gadget (F := F) (H := H) params xy.1 xy.2 materializePeriod) :=
  poseidonHash2_reloc_of_perm params "poseidonHash2" (poseidonPermGadget_relocVerified params materializePeriod)
theorem poseidonHash2Gadget_implements (params : PoseidonParams F 3) (materializePeriod : Nat := 1) :
    Implements (In := Both Single Single) (Out := Single)
      (fun xy => poseidonHash2Gadget (F := F) (H := H) params xy.1 xy.2 materializePeriod) (poseidonHash2Spec params) :=
  (poseidonHash2Gadget_relocVerified params materializePeriod).implements
theorem poseidonHash2Gadget_causal (params : PoseidonParams F 3) (materializePeriod : Nat := 1) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => poseidonHash2Gadget params xy.1 xy.2 materializePeriod) :=
  (poseidonHash2Gadget_relocVerified params materializePeriod).causal
theorem poseidonHash2CompactGadget_relocVerified (params : PoseidonParams F 3) :
    (poseidonHash2Spec (F := F) (H := H) params).RelocVerified
      (fun xy => poseidonHash2CompactGadget (F := F) (H := H) params xy.1 xy.2) :=
  poseidonHash2_reloc_of_perm params "poseidonHash2Compact" (poseidonPermCompactGadget_relocVerified params)

/-- Specification for `poseidonHash4Gadget` and `poseidonHash4CompactGadget`. -/
def poseidonHash4Spec (params : PoseidonParams F 5) : Spec F H (Both Pair Pair) Single where
  post abcd out := out = poseidonHash4 params abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2

private theorem poseidonHash4_reloc_of_perm (params : PoseidonParams F 5) (name : String)
    {perm : Vector (Lin F) 5 → Circuit F H (Vector (Lin F) 5)}
    (hperm : (poseidonPermSpec (F := F) (H := H) params).RelocVerified perm) :
    (poseidonHash4Spec (F := F) (H := H) params).RelocVerified
      (fun abcd => scope name do
        let out ← perm #v[Lin.const ((DomainTag.merkleArity4 : Nat) : F), abcd.1.1, abcd.1.2, abcd.2.1, abcd.2.2]
        pure out[1]) :=
  reloc_ofFun_scope name <|
    reloc_ofFun_pre (A := Both Pair Pair) (B := Vec 5) (C := Single)
      (f₁ := fun abcd => #v[((DomainTag.merkleArity4 : Nat) : F), abcd.1.1, abcd.1.2, abcd.2.1, abcd.2.2])
      (fun _ _ => by ext i hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> simp [evalShape_vec])
      (fun _ _ _ h i hi => by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl; simp; exact h.1.1; exact h.1.2; exact h.2.1; exact h.2.2)
      (reloc_ofFun_bind (A := Vec 5) (B := Vec 5) (C := Single) hperm (reloc_proj1 (by omega)))

theorem poseidonHash4Gadget_relocVerified (params : PoseidonParams F 5) (materializePeriod : Nat := 1) :
    (poseidonHash4Spec (F := F) (H := H) params).RelocVerified
      (fun abcd => poseidonHash4Gadget (F := F) (H := H) params abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2 materializePeriod) :=
  poseidonHash4_reloc_of_perm params "poseidonHash4" (poseidonPermGadget_relocVerified params materializePeriod)
theorem poseidonHash4CompactGadget_relocVerified (params : PoseidonParams F 5) :
    (poseidonHash4Spec (F := F) (H := H) params).RelocVerified
      (fun abcd => poseidonHash4CompactGadget (F := F) (H := H) params abcd.1.1 abcd.1.2 abcd.2.1 abcd.2.2) :=
  poseidonHash4_reloc_of_perm params "poseidonHash4Compact" (poseidonPermCompactGadget_relocVerified params)

/-! ## Sponge gadgets (`poseidonSpongeAbsorbGadget`, `poseidonSpongeGadget`) -/

/-- Specification for `poseidonSpongeAbsorbGadget`. -/
def poseidonSpongeAbsorbSpec {r : Nat} (params : PoseidonParams F (r + 1)) :
    Spec F H (Both (Vec (r + 1)) (ListOf (Vec r))) (Vec (r + 1)) where
  post sb out := out = poseidonSpongeAbsorb params sb.1 sb.2

theorem poseidonSpongeAbsorbGadget_relocVerified {r : Nat} (params : PoseidonParams F (r + 1))
    (materializePeriod : Nat := 1) :
    (poseidonSpongeAbsorbSpec (F := F) (H := H) params).RelocVerified
      (fun sb => poseidonSpongeAbsorbGadget (F := F) (H := H) params materializePeriod sb.1 sb.2) := by
  have hstep : (Spec.ofFun (F := F) (H := H) (In := Both (Vec (r + 1)) (Vec r)) (Out := Vec (r + 1))
      (fun sb => poseidonPerm params (Vector.ofFn fun i : Fin (r + 1) =>
        if h : i.val = 0 then sb.1[0] else sb.1[i] + sb.2[i.val - 1]'(by omega)))).RelocVerified
      (fun sb => poseidonPermGadget (H := H) params (Vector.ofFn fun i : Fin (r + 1) =>
        if h : i.val = 0 then sb.1[0] else sb.1[i] + sb.2[i.val - 1]'(by omega)) materializePeriod) :=
    reloc_ofFun_pre (A := Both (Vec (r + 1)) (Vec r)) (B := Vec (r + 1)) (C := Vec (r + 1))
      (fun env sb => by ext i hi; by_cases hi0 : i = 0 <;> simp [hi0, evalShape_vec])
      (fun _ _ sb h i hi => by
        simp only [Vector.getElem_ofFn]; split_ifs
        · exact h.1 0 (by omega)
        · exact (Lin.wfBelow_add ..).mpr ⟨h.1 i hi, h.2 (i - 1) (by omega)⟩)
      (poseidonPermGadget_relocVerified params materializePeriod)
  apply cwp_to_relocVerified; intro ⟨state, blocks⟩
  induction blocks generalizing state with
  | nil =>
      unfold poseidonSpongeAbsorbGadget poseidonSpongeAbsorbSpec
      sym => vcgen; · tactic => split_cmode; all_goals grind [poseidonSpongeAbsorb]
  | cons blk rest ih =>
      refine Std.WP.Triple.intro fun mode n hpre => ?_
      rw [wp_circuit_eq]; unfold poseidonSpongeAbsorbGadget
      refine cwp_bind_le _ _ _ mode n ?_
      rw [← wp_circuit_eq]
      refine (hstep.spec (state, blk) _ Std.WP.EStackEnd.mk).le_wp mode n ?_
      cases mode with
      | sound env =>
          refine ⟨trivial, fun s' m _ hs' => ?_⟩
          have hih := (ih s').le_wp (.sound env) m trivial
          rw [wp_circuit_eq] at hih; intro hc; have hout := hih hc
          simp only [poseidonSpongeAbsorbSpec, poseidonSpongeAbsorb, evalShape, Shape.map, List.map_cons] at hout ⊢
          rw [hout, show s'.map (Lin.eval env) = _ from hs']; rfl
      | complete h env =>
          refine ⟨⟨trivial, trivial⟩, fun s' m _ hs' => ?_⟩
          have hih := (ih s').le_wp (.complete h env) m ⟨trivial, trivial⟩
          rw [wp_circuit_eq] at hih; intro hh; obtain ⟨hc, hout⟩ := hih hh; refine ⟨hc, ?_⟩
          simp only [poseidonSpongeAbsorbSpec, poseidonSpongeAbsorb, evalShape, Shape.map, List.map_cons] at hout ⊢
          rw [hout, show s'.map (Lin.eval env) = _ from hs']; rfl
      | causal b =>
          refine ⟨⟨hpre.1, hpre.2 blk (List.mem_cons_self ..)⟩, fun s' m hnm hs' => ?_⟩
          have hih := (ih s').le_wp (.causal b) m ⟨hs', fun x hx i hi => (hpre.2 x (List.mem_cons_of_mem _ hx) i hi).mono hnm⟩
          rw [wp_circuit_eq] at hih; cases b <;> exact hih

/-- Specification for `poseidonSpongeGadget`. -/
def poseidonSpongeSpec {r : Nat} (hr : 0 < r) (params : PoseidonParams F (r + 1)) (domainTag : F) :
    Spec F H (ListOf (Vec r)) Single where
  post blocks out := out = poseidonSponge hr params domainTag blocks

theorem poseidonSpongeGadget_relocVerified {r : Nat} (hr : 0 < r)
    (params : PoseidonParams F (r + 1)) (domainTag : F) (materializePeriod : Nat := 1) :
    (poseidonSpongeSpec (F := F) (H := H) hr params domainTag).RelocVerified
      (fun blocks => poseidonSpongeGadget (F := F) (H := H) hr params domainTag blocks materializePeriod) := by
  let initLin : Vector (Lin F) (r + 1) := Vector.ofFn fun i : Fin (r + 1) => if i.val = 0 then Lin.const domainTag else 0
  let initVal : Vector F (r + 1) := Vector.ofFn fun i : Fin (r + 1) => if i.val = 0 then domainTag else 0
  have hinit_eval : ∀ env : Env F, initLin.map (Lin.eval env) = initVal :=
    fun env => by ext i hi; by_cases hi0 : i = 0 <;> simp [initLin, initVal, hi0]
  have hinit_wf : ∀ (b : Bool) (n : Nat) (i : Nat) (hi : i < r + 1), initLin[i].wfBelow b n :=
    fun _ _ i hi => by simp only [initLin, Vector.getElem_ofFn]; split_ifs <;> simp
  have hnil := (reloc_ofFun_scope "poseidonSponge" <| reloc_ofFun_bind (A := Vec (r + 1)) (B := Vec (r + 1)) (C := Single)
    (poseidonPermGadget_relocVerified (F := F) (H := H) params materializePeriod) (reloc_proj1 (by omega))).spec initLin
  have hcons := (reloc_ofFun_scope "poseidonSponge" <| reloc_ofFun_bind (A := Both (Vec (r + 1)) (ListOf (Vec r))) (B := Vec (r + 1)) (C := Single)
    (poseidonSpongeAbsorbGadget_relocVerified (F := F) (H := H) params materializePeriod) (reloc_proj1 (by omega))).spec
  apply cwp_to_relocVerified; intro blocks
  refine Std.WP.Triple.intro fun mode n hpre => ?_
  unfold poseidonSpongeGadget
  cases blocks with
  | nil =>
      refine (hnil _ Std.WP.EStackEnd.mk).le_wp mode n ?_
      cases mode with
      | sound env => exact ⟨trivial, fun out _ _ hout => by simpa [poseidonSpongeSpec, poseidonSponge, hinit_eval, initVal] using hout⟩
      | complete _ env => exact ⟨⟨trivial, trivial⟩, fun out _ _ hout => by simpa [poseidonSpongeSpec, poseidonSponge, hinit_eval, initVal] using hout⟩
      | causal b => exact ⟨hinit_wf b n, fun _ _ _ hout => hout⟩
  | cons blk rest =>
      refine (hcons (initLin, blk :: rest) _ Std.WP.EStackEnd.mk).le_wp mode n ?_
      cases mode with
      | sound env => exact ⟨trivial, fun out _ _ hout => by simpa [poseidonSpongeSpec, poseidonSponge, hinit_eval, initVal, evalShape, Shape.map] using hout⟩
      | complete _ env => exact ⟨⟨trivial, trivial⟩, fun out _ _ hout => by simpa [poseidonSpongeSpec, poseidonSponge, hinit_eval, initVal, evalShape, Shape.map] using hout⟩
      | causal b => exact ⟨⟨hinit_wf b n, hpre⟩, fun _ _ _ hout => hout⟩

/-! ## D12 Compositional Verification: Poseidon-backed Lurk Cons Gadgets -/

private theorem poseidonHashPtrs_reloc_of_hash4 (params : PoseidonParams F 5)
    {h4 : Both Pair Pair (Lin F) → Circuit F H (Lin F)}
    (hh4 : (poseidonHash4Spec (F := F) (H := H) params).RelocVerified h4) :
    (ptrHashSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified
      (fun cd => h4 ((cd.1.tag, cd.1.hash), (cd.2.tag, cd.2.hash))) :=
  reloc_ofFun_pre (A := Both Ptr Ptr) (B := Both Pair Pair) (C := Single)
    (f₁ := fun cd => ((cd.1.tag, cd.1.hash), (cd.2.tag, cd.2.hash)))
    (fun _ _ => rfl) (fun _ _ _ h => ⟨⟨h.1.1, h.1.2⟩, ⟨h.2.1, h.2.2⟩⟩) hh4

theorem poseidonHashPtrsGadget_relocVerified (params : PoseidonParams F 5) (materializePeriod : Nat := 1) :
    (ptrHashSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified (fun cd => poseidonHashPtrsGadget (F := F) (H := H) params cd materializePeriod) :=
  poseidonHashPtrs_reloc_of_hash4 params (poseidonHash4Gadget_relocVerified params materializePeriod)
theorem consPoseidon_relocVerified (params : PoseidonParams F 5) (materializePeriod : Nat := 1) :
    (consSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified (fun cd => consPoseidon (F := F) (H := H) params cd materializePeriod) :=
  consWith_relocVerified (poseidonHashPtrsGadget_relocVerified params materializePeriod)
theorem unconsPoseidonUnchecked_relocVerified [HasConsPreimage H F] (params : PoseidonParams F 5) (materializePeriod : Nat := 1) :
    (unconsSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified (fun p => unconsPoseidonUnchecked (F := F) (H := H) params p materializePeriod) :=
  unconsUnchecked_relocVerified (poseidonHashPtrsGadget_relocVerified params materializePeriod)
theorem unconsPoseidon_relocVerified [HasConsPreimage H F] (params : PoseidonParams F 5) (materializePeriod : Nat := 1) :
    (unconsCheckedSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified (fun p => unconsPoseidon (F := F) (H := H) params p materializePeriod) :=
  uncons_relocVerified (poseidonHashPtrsGadget_relocVerified params materializePeriod)
theorem poseidonHashPtrsCompactGadget_relocVerified (params : PoseidonParams F 5) :
    (ptrHashSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified (poseidonHashPtrsCompactGadget (F := F) (H := H) params) :=
  poseidonHashPtrs_reloc_of_hash4 params (poseidonHash4CompactGadget_relocVerified params)
theorem consPoseidonCompact_relocVerified (params : PoseidonParams F 5) :
    (consSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified (consPoseidonCompact (F := F) (H := H) params) :=
  consWith_relocVerified (poseidonHashPtrsCompactGadget_relocVerified params)
theorem unconsPoseidonCompactUnchecked_relocVerified [HasConsPreimage H F] (params : PoseidonParams F 5) :
    (unconsSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified (unconsPoseidonCompactUnchecked (F := F) (H := H) params) :=
  unconsUnchecked_relocVerified (poseidonHashPtrsCompactGadget_relocVerified params)
theorem unconsPoseidonCompact_relocVerified [HasConsPreimage H F] (params : PoseidonParams F 5) :
    (unconsCheckedSpec (F := F) (H := H) (fun cd => poseidonHashPtrs params cd.1 cd.2)).RelocVerified (unconsPoseidonCompact (F := F) (H := H) params) :=
  uncons_relocVerified (poseidonHashPtrsCompactGadget_relocVerified params)

end PoseidonGadgets

/-! ## Parameter validity and permutation bijectivity (AUD-9, D21) -/

namespace PoseidonParams
/-- Validity predicate for width-`t` Poseidon parameters over a `FieldModel F`. -/
structure Valid {F : Type} [FieldModel F] {t : Nat} (params : PoseidonParams F t) : Prop where
  halfFullRounds_pos : 0 < params.halfFullRounds
  sbox_coprime : Nat.Coprime params.sboxExp.exponent (FieldModel.modulus F - 1)
  mds_bijective : Function.Bijective (mdsMul params.mds)
/-- Minimum 128-bit security round-count floor (`R_F ≥ 8`, `R_P ≥ 55`). -/
def SecureRounds {F : Type} {t : Nat} (params : PoseidonParams F t) : Prop :=
  4 ≤ params.halfFullRounds ∧ 55 ≤ params.partialRounds
theorem SecureRounds.halfFullRounds_pos {F : Type} {t : Nat} {params : PoseidonParams F t}
    (hs : params.SecureRounds) : 0 < params.halfFullRounds := Nat.lt_of_lt_of_le (by decide) hs.1
end PoseidonParams

section Bijectivity
variable {F : Type} [FieldModel F]
private theorem fieldModel_pow_modulus_sub_one {x : F} (hx : x ≠ 0) : x ^ (FieldModel.modulus F - 1) = 1 := by
  have : Fact (FieldModel.modulus F).Prime := ⟨FieldModel.modulus_prime (F := F)⟩
  let toZMod : F → ZMod (FieldModel.modulus F) := fun a => (FieldModel.toNat a : ZMod (FieldModel.modulus F))
  have hInj : Function.Injective toZMod := fun a b hab => by
    have hval := congrArg ZMod.val hab
    simp only [toZMod, ZMod.val_natCast, Nat.mod_eq_of_lt (FieldModel.toNat_lt _)] at hval
    exact FieldModel.toNat_injective hval
  have hPow : ∀ (a : F) (k : Nat), toZMod (a ^ k) = (toZMod a) ^ k := fun a k => by
    induction k with | zero => simp [toZMod] | succ k ih => simp [pow_succ, toZMod, FieldModel.toNat_mul, ← ih]
  exact hInj (by rw [hPow, ZMod.pow_card_sub_one_eq_one (fun h => hx (hInj (by simpa [toZMod] using h)))]; simp [toZMod])
private theorem exists_mul_mod_eq_one {e m : Nat} (he : 0 < e) (hm : 0 < m) (hcop : Nat.Coprime e m) :
    ∃ d k : Nat, 0 < d ∧ e * d = 1 + k * m := by
  by_cases hm1 : m = 1
  · subst hm1; exact ⟨1, e - 1, Nat.one_pos, by omega⟩
  · have : NeZero m := ⟨by omega⟩; have : Fact (1 < m) := ⟨by omega⟩
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime e hcop; let d : Nat := (u⁻¹ : (ZMod m)ˣ).val.val
    have hud : ((e * d : Nat) : ZMod m) = 1 := by
      have hu : (u : ZMod m) = (e : ZMod m) := by simp [u]
      have huinv : ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = (d : ZMod m) := by simp [d]
      rw [Nat.cast_mul, ← hu, ← huinv]; exact_mod_cast Units.mul_inv u
    have hmod : (e * d) % m = 1 := by have hval := congrArg ZMod.val hud; rwa [ZMod.val_natCast, ZMod.val_one] at hval
    have hd_pos : 0 < d := by by_contra hd0; have hd : d = 0 := (by omega); simp [hd] at hmod
    have hdiv := Nat.div_add_mod (e * d) m; rw [hmod, add_comm, mul_comm m] at hdiv; exact ⟨d, (e * d) / m, hd_pos, hdiv.symm⟩
/-- An S-box `x ↦ x^α` is a bijection on `F` whenever `Nat.Coprime α (modulus F - 1)`. -/
theorem sbox_bijective {exp : SboxExp} (hcop : Nat.Coprime exp.exponent (FieldModel.modulus F - 1)) :
    Function.Bijective (sbox (F := F) exp) := by
  obtain ⟨d, k, hd_pos, hed⟩ := exists_mul_mod_eq_one (by cases exp <;> decide)
    (Nat.sub_pos_of_lt (FieldModel.one_lt_modulus (F := F))) hcop
  have hpow_id : ∀ x : F, x ^ (exp.exponent * d) = x := fun x => by
    rw [hed]; by_cases hx : x = 0
    · subst hx; rw [zero_pow (by omega)]
    · rw [pow_add, pow_one, mul_comm k _, pow_mul, fieldModel_pow_modulus_sub_one hx, one_pow, mul_one]
  exact Function.bijective_iff_has_inverse.mpr ⟨fun y => y ^ d,
    fun x => by dsimp; rw [sbox_eq_pow, ← pow_mul, hpow_id],
    fun y => by dsimp; rw [sbox_eq_pow, ← pow_mul, mul_comm d _, hpow_id]⟩
private theorem round_bijective {t : Nat} {exp : SboxExp} {mds : Vector (Vector F t) t}
    (rc : Vector F t) (mask : Fin t → Bool)
    (hsbox : Function.Bijective (sbox (F := F) exp)) (hmds : Function.Bijective (mdsMul mds)) :
    Function.Bijective (fun s : Vector F t =>
      mdsMul mds (Vector.ofFn fun i : Fin t =>
        if mask i = true then sbox exp (addRoundConstants rc s)[i] else (addRoundConstants rc s)[i])) := by
  obtain ⟨g, hgl, hgr⟩ := Function.bijective_iff_has_inverse.mp hsbox
  have harc : Function.Bijective (addRoundConstants rc) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun s => Vector.ofFn fun i : Fin t => s[i] - rc[i],
      fun s => by ext i hi; simp [addRoundConstants], fun s => by ext i hi; simp [addRoundConstants]⟩
  have hlayer : Function.Bijective (fun s : Vector F t =>
      Vector.ofFn fun i : Fin t => if mask i = true then sbox exp s[i] else s[i]) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun s => Vector.ofFn fun i : Fin t => if mask i = true then g s[i] else s[i],
       fun s => by ext i hi; by_cases hm : mask ⟨i, hi⟩ = true <;> simp [hm, hgl _],
       fun s => by ext i hi; by_cases hm : mask ⟨i, hi⟩ = true <;> simp [hm, hgr _]⟩
  exact hmds.comp (hlayer.comp harc)
private theorem fullRoundsLoop_bijective {t : Nat} (params : PoseidonParams F t)
    (hsbox : Function.Bijective (sbox (F := F) params.sboxExp)) (hmds : Function.Bijective (mdsMul params.mds)) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds),
      Function.Bijective (fullRoundsLoop params offset k hk)
  | 0, _, _ => Function.bijective_id
  | k + 1, offset, hk => (fullRoundsLoop_bijective params hsbox hmds k (offset + 1) (by omega)).comp (by
      convert round_bijective params.roundConstants[offset] (fun _ => true) hsbox hmds using 1; funext s; simp [fullRound])
private theorem partialRoundsLoop_bijective {t : Nat} (params : PoseidonParams F t)
    (hsbox : Function.Bijective (sbox (F := F) params.sboxExp)) (hmds : Function.Bijective (mdsMul params.mds)) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds),
      Function.Bijective (partialRoundsLoop params offset k hk)
  | 0, _, _ => Function.bijective_id
  | k + 1, offset, hk => (partialRoundsLoop_bijective params hsbox hmds k (offset + 1) (by omega)).comp (by
      convert round_bijective params.roundConstants[offset] (fun i => i.val == 0) hsbox hmds using 1; funext s; simp [partialRound])
/-- Every valid Poseidon parameter set (`PoseidonParams.Valid`) induces a bijective permutation
`poseidonPerm params : Vector F t → Vector F t`. -/
theorem poseidonPerm_bijective {t : Nat} {params : PoseidonParams F t} (h : params.Valid) :
    Function.Bijective (poseidonPerm params) := by
  have hsbox := sbox_bijective (F := F) h.sbox_coprime
  exact (fullRoundsLoop_bijective params hsbox h.mds_bijective
    params.halfFullRounds (params.halfFullRounds + params.partialRounds) (by omega)).comp
    ((partialRoundsLoop_bijective params hsbox h.mds_bijective
      params.partialRounds params.halfFullRounds (by omega)).comp
      (fullRoundsLoop_bijective params hsbox h.mds_bijective params.halfFullRounds 0 (by omega)))
end Bijectivity

end Lurk
