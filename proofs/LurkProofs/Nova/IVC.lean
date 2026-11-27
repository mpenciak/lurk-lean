module

public import LurkProofs.Nova.NIFS
public import LurkProofs.Nova.Augmented
public import Lurk.Nova.IVC
import all Lurk.Nova.IVC
import all Lurk.Curve.Pedersen

/-!
# Formal Verification of Nova `RecursiveSNARK` IVC (AUD-23)

Formally verifies the end-to-end Nova IVC protocol in `Lurk/Nova/IVC.lean` (`PublicParams`,
`RecursiveSNARK.proveStep`, `init`, `step`, `verify`, `verifyChecked`) with zero `sorry` and
standard Lean axioms only:
1. `PublicParams` specifications (`isValid_iff`, `isValidForCompression_iff`, `fromComponents_spec`,
   `setupWithAdvice_compiled`, `setupWithAdvice_isValidForCompression`, `evalStep_post`, `evalStep_exact`).
2. Exact iff specs for `RecursiveSNARK.verify` and `verifyChecked` (`IVCVerifyProp`).
3. Multi-step `RecursiveSNARK` completeness (`init_complete_exact`, `step_complete_exact`,
   `proveSteps_complete_exact`, plus `StepDeterministic` corollaries `init_complete`,
   `step_complete`, `proveSteps_complete`).
4. Constructive inductive algebraic soundness (`verify_sound`, `verifyChecked_sound`,
   `unwindIVCPadded_sound`) returning either a `StepChain` or a concrete hash-collision pair.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk.Nova

open Lurk
open scoped Std.WP

/-! ## Section 1: Helpers, Step Chains, and `PublicParams` Specifications -/

section Helpers

private theorem getD_of_lt_ivc {α : Type} (a : Array α) (d : α) {i : Nat} (h : i < a.size) :
    a.getD i d = a[i] := by simp [Array.getD, h]

private theorem two_pow_250_lt_p : 2 ^ novaHashBits < Pasta.p := by change 2 ^ 250 < Pasta.p; decide
private theorem two_pow_250_lt_q : 2 ^ novaHashBits < Pasta.q := by change 2 ^ 250 < Pasta.q; decide
private theorem two_pow_128_lt_min_pasta : 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
  change 2 ^ 128 < min Pasta.p Pasta.q; decide

private theorem encodePub_vec_eq {F : Type} {k : Nat} (v : Vector F k) :
    PubShape.encodePub (T := Vec k) v = v.toArray := by
  have hfold : ∀ (l : List F) (acc : Array F),
      l.foldl (fun a e => a.push e) acc = acc ++ l.toArray := fun l => by
    induction l with | nil => intro acc; simp | cons x xs ih => intro acc; simp [ih]
  change v.toArray.foldl (init := Array.emptyWithCapacity (k * 1)) (fun acc elem => acc ++ #[elem]) = v.toArray
  simp only [Array.emptyWithCapacity_eq, Array.append_singleton]
  rw [← Array.foldl_toList, hfold]; simp

private theorem encodePub_vec2_size {F : Type} (a b : F) :
    (PubShape.encodePub (T := Vec 2) #v[a, b]).size = 2 := by simp [PubShape.encodePub]

private theorem encodePub_vec2_getD0 {F : Type} [Zero F] (a b : F) :
    (PubShape.encodePub (T := Vec 2) #v[a, b]).getD 0 0 = a := by simp [PubShape.encodePub, Array.getD]

private theorem encodePub_vec2_getD1 {F : Type} [Zero F] (a b : F) :
    (PubShape.encodePub (T := Vec 2) #v[a, b]).getD 1 0 = b := by simp [PubShape.encodePub, Array.getD]

private theorem decodePub_vec2_eq {F : Type} [Zero F] (pub : Array F) :
    PubShape.decodePub (T := Vec 2) pub 0 = #v[pub.getD 0 0, pub.getD 1 0] := by
  refine Vector.ext fun i hi => ?_
  match i with
  | 0 | 1 => simp [PubShape.decodePub]
  | i + 2 => omega

private theorem ivcStateHash_hLimbs_eq {F : Type} [FieldModel F] {arity rate : Nat}
    (hrate : 0 < rate) (params : PoseidonParams F (rate + 1))
    (hlt : 2 ^ novaHashBits < FieldModel.modulus F)
    (inp : IVCStateHashInput arity 2 4 F) :
    (ivcStateHash hrate params inp).hLimbs =
      natToLimbs (F := F) 4 64 (FieldModel.toNat (ivcStateHash hrate params inp).hNative) := by
  unfold ivcStateHash ivcStateHashWith; dsimp only
  have hlt' : PrimeField.toNat (ivcStateHashFullWith hrate (poseidonPerm params) inp) % 2 ^ novaHashBits <
      FieldModel.modulus F := lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) hlt
  rw [FieldModel.toNat_natCast, Nat.mod_eq_of_lt hlt']

private theorem fp_ofNat_add_one {F : Type} [FieldModel F] (k : Nat) :
    (k : F) + (1 : F) = ((k + 1 : Nat) : F) := by simp

private theorem fp_ofNat_ne_zero {F : Type} [FieldModel F] {k : Nat}
    (hpos : 0 < k) (hlt : k < FieldModel.modulus F) : (k : F) ≠ 0 := by
  intro h
  have hnat := congrArg FieldModel.toNat h
  rw [FieldModel.toNat_natCast, Nat.mod_eq_of_lt hlt, FieldModel.toNat_zero] at hnat
  omega

private theorem pallas_commitWitness_toCycleInstance_x
    (ck : Lurk.Pallas.GeneratorParams) (w : R1CSWitness VestaFp) (x : Array VestaFp)
    (j : Nat) (hj : j < 2) :
    (Pallas.commitWitness ck w x).toCycleInstance.x[j] =
      natToLimbs (F := PallasFp) 4 64 (x.getD j 0).toNat := by
  simp [Pallas.commitWitness, Pallas.R1CSInstance.toCycleInstance,
    Pallas.R1CSInstance.toCycleInstanceWith]

private theorem natToLimbs_zero_eq_default_pallas :
    natToLimbs (F := PallasFp) 4 64 0 = defaultZeroLimbs (F := PallasFp) 4 := by
  unfold natToLimbs defaultZeroLimbs; congr 1

private theorem except_bind_ok {ε α β : Type} (x : Except ε α) (f : α → Except ε β) {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem except_forIn_list_step_size {α : Type}
    (xs : List Nat) (init : Array α)
    (step : Nat → Array α → Except String (ForInStep (Array α)))
    (hstep : ∀ i acc s, step i acc = .ok s → ∃ acc', s = .yield acc' ∧ acc'.size = acc.size + 1)
    {res : Array α} (h : forIn (m := Except String) xs init step = .ok res) :
    res.size = init.size + xs.length := by
  induction xs generalizing init with
  | nil => simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨s, hx, hrest⟩ := except_bind_ok _ _ h
    obtain ⟨acc', rfl, hsz⟩ := hstep x init s hx
    have := ih acc' hrest
    simp only [hsz, List.length_cons] at this ⊢; omega

private theorem forIn_list_yield_foldl {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (xs : List α) (init : β) (f : α → β → β)
    (step : α → β → m (ForInStep β))
    (hstep : ∀ a b, step a b = pure (ForInStep.yield (f a b))) :
    forIn (m := m) xs init step = pure (xs.foldl (fun b a => f a b) init) := by
  rw [show step = fun a b => pure (ForInStep.yield (f a b)) from funext fun a => funext (hstep a),
    List.forIn_pure_yield_eq_foldl]

private theorem except_forIn_tasks_step_sum {α : Type}
    (tasks : List (Task (Except String (Array α × ByteArray)))) (sizes : List Nat)
    (hmatch : tasks.length = sizes.length)
    (hget : ∀ i (hi : i < tasks.length), ∀ p, tasks[i].get = .ok p → p.1.size = sizes[i]'(hmatch ▸ hi))
    (step : Task (Except String (Array α × ByteArray)) → Array α × ByteArray →
      Except String (ForInStep (Array α × ByteArray)))
    (hstep : ∀ t acc s, step t acc = .ok s →
      ∃ p, t.get = .ok p ∧ s = .yield (acc.1 ++ p.1, acc.2 ++ p.2))
    (init : Array α × ByteArray) {res : Array α × ByteArray}
    (h : forIn (m := Except String) tasks init step = .ok res) :
    res.1.size = init.1.size + sizes.sum := by
  induction tasks generalizing sizes init with
  | nil =>
    cases sizes with
    | nil => simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
    | cons _ _ => simp at hmatch
  | cons t ts ih =>
    cases sizes with
    | nil => simp at hmatch
    | cons s ss =>
      rw [List.forIn_cons] at h
      obtain ⟨st, ht, hrest⟩ := except_bind_ok _ _ h
      obtain ⟨p, hpget, rfl⟩ := hstep t init st ht
      have hs : p.1.size = s := hget 0 (by simp) p hpget
      have hts : ts.length = ss.length := by simpa using hmatch
      have := ih ss hts (fun i hi q hq => by simpa using hget (i + 1) (Nat.succ_lt_succ hi) q hq)
        (init.1 ++ p.1, init.2 ++ p.2) hrest
      simp only [Array.size_append, hs, List.sum_cons] at this ⊢; omega

private theorem generateChecked_tasks_sizes {α : Type} (n numChunks chunkSize : Nat)
    (mkTask : Nat → Nat → Task (Except String (Array α × ByteArray)))
    (hbody : ∀ lo hi p, lo < hi → hi ≤ n → (mkTask lo hi).get = .ok p → p.1.size = hi - lo) (k : Nat) :
      let tasks := (List.range' 0 k).foldl
        (fun (tasks : Array (Task (Except String (Array α × ByteArray)))) t =>
          let lo := t * chunkSize; let hi := min n (lo + chunkSize)
          if lo < hi then tasks.push (mkTask lo hi) else tasks)
        (Array.emptyWithCapacity numChunks)
      ∃ sizes : List Nat, ∃ hlen : tasks.toList.length = sizes.length,
        (∀ i (hi : i < tasks.toList.length), ∀ p, tasks.toList[i].get = .ok p → p.1.size = sizes[i]'(hlen ▸ hi)) ∧
        sizes.sum = min n (k * chunkSize) := by
  induction k with
  | zero => exact ⟨[], by simp, fun _ hi => by simp at hi, by simp⟩
  | succ k ih =>
    obtain ⟨sizes, hlen, hget, hsum⟩ := ih
    rw [show List.range' 0 (k + 1) = List.range' 0 k ++ [k] from by rw [← List.range'_append]; simp,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only at hlen hget ⊢
    set prev := (List.range' 0 k).foldl (fun (tasks : Array (Task (Except String (Array α × ByteArray)))) t =>
        if t * chunkSize < min n (t * chunkSize + chunkSize) then tasks.push (mkTask (t * chunkSize) (min n (t * chunkSize + chunkSize))) else tasks)
      (Array.emptyWithCapacity numChunks)
    set lo := k * chunkSize; set hi := min n (lo + chunkSize)
    have hsucc : (k + 1) * chunkSize = lo + chunkSize := by simp only [lo, Nat.add_mul, Nat.one_mul]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte, Array.toList_push]
      refine ⟨sizes ++ [hi - lo], by simp only [List.length_append, List.length_singleton, hlen], fun i hi_lt p hp => ?_,
        by rw [List.sum_append, List.sum_singleton, hsum, hsucc, show min n lo = lo by omega]; omega⟩
      by_cases hi_old : i < sizes.length
      · have hi_t : i < prev.toList.length := hlen.symm ▸ hi_old
        rw [List.getElem_append_left hi_t] at hp; rw [List.getElem_append_left hi_old]; exact hget i hi_t p hp
      · simp only [List.length_append, List.length_singleton] at hi_lt
        have hi_eq : i = sizes.length := by omega
        subst hi_eq; rw [List.getElem_append_right (show prev.toList.length ≤ sizes.length by omega)] at hp
        simp only [show sizes.length - prev.toList.length = 0 by omega, List.getElem_singleton] at hp
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
        exact hbody lo hi p hlt (Nat.min_le_left _ _) hp
    · simp only [hlt, ↓reduceIte]; exact ⟨sizes, hlen, hget, by rw [hsum, hsucc]; omega⟩

private theorem generateChecked_dispatch {α GP : Type} (n : Nat) (if0 : GP)
    (step : Nat → Array α → Except String (ForInStep (Array α))) (pack : Array α → ByteArray)
    (wrapSmall : Array α → GP)
    (taskStep : Task (Except String (Array α × ByteArray)) → Array α × ByteArray → Except String (ForInStep (Array α × ByteArray)))
    (wrapLarge : Array α × ByteArray → GP) (getGens : GP → Array α)
    (h0 : getGens if0 = #[]) (hwrapSmall : ∀ a, getGens (wrapSmall a) = a) (hwrapLarge : ∀ p, getGens (wrapLarge p) = p.1)
    (hstep : ∀ i acc s, step i acc = .ok s → ∃ acc', s = .yield acc' ∧ acc'.size = acc.size + 1)
    (htaskStep : ∀ t acc s, taskStep t acc = .ok s → ∃ p, t.get = .ok p ∧ s = .yield (acc.1 ++ p.1, acc.2 ++ p.2))
    {ck : GP}
    (h : ((if n == 0 then pure if0
      else if n < 64 then do
        let __s ← forIn (m := Except String) [:n] (Array.mkEmpty n) step; pure (wrapSmall __s)
      else
        let numChunks := min 16 ((n + 15) / 16); let chunkSize := (n + numChunks - 1) / numChunks
        do
          let __s ← forIn (m := Except String) [:numChunks] (Array.mkEmpty numChunks) (fun t __s =>
            if t * chunkSize < min n (t * chunkSize + chunkSize) then
              pure (ForInStep.yield (__s.push (Task.spawn fun _ => do
                let __s ← forIn (m := Except String) [t * chunkSize : min n (t * chunkSize + chunkSize)]
                  (Array.mkEmpty (min n (t * chunkSize + chunkSize) - t * chunkSize)) step
                pure (__s, pack __s))))
            else pure (ForInStep.yield __s))
          let __s ← forIn (m := Except String) __s (Array.mkEmpty n, ByteArray.emptyWithCapacity (n * 64)) taskStep
          pure (wrapLarge __s)) : Except String GP) = .ok ck) :
    (getGens ck).size = n := by
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst h; simp [h0]
  · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hn64 : n < 64
    · simp only [hn64, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h
      obtain ⟨gens, hloop, hmk⟩ := except_bind_ok _ _ h
      simp only [pure, Except.pure, Except.ok.injEq] at hmk; subst hmk; rw [hwrapSmall]
      simpa using except_forIn_list_step_size (List.range' 0 n) (Array.mkEmpty n) step hstep hloop
    · simp only [hn64, ↓reduceIte] at h
      set numChunks := min 16 ((n + 15) / 16); set chunkSize := (n + numChunks - 1) / numChunks
      have hnt : 1 ≤ numChunks := by dsimp [numChunks]; omega
      have hcover : n ≤ numChunks * chunkSize := by
        dsimp [chunkSize]; have := (Nat.div_add_mod (n + numChunks - 1) numChunks).symm
        have := Nat.mod_lt (n + numChunks - 1) (by omega : 0 < numChunks); omega
      let mkTask : Nat → Nat → Task (Except String (Array α × ByteArray)) := fun lo hi =>
        Task.spawn fun _ => do let __s ← forIn (m := Except String) [lo:hi] (Array.mkEmpty (hi - lo)) step; pure (__s, pack __s)
      have hbody : ∀ lo hi p, lo < hi → hi ≤ n → (mkTask lo hi).get = .ok p → p.1.size = hi - lo := fun lo hi p _ _ hb => by
        change (do let __s ← forIn (m := Except String) [lo:hi] (Array.mkEmpty (hi - lo)) step; pure (__s, pack __s)) = .ok p at hb
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hb; simp only [Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one] at hb
        obtain ⟨ch, hloop, hmk⟩ := except_bind_ok _ _ hb; simp only [pure, Except.pure, Except.ok.injEq] at hmk; subst hmk
        simpa using except_forIn_list_step_size (List.range' lo (hi - lo)) (Array.mkEmpty (hi - lo)) step hstep hloop
      obtain ⟨sizes, hlen, hget, hsum⟩ := generateChecked_tasks_sizes n numChunks chunkSize mkTask hbody numChunks
      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
      simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h
      have hfold := forIn_list_yield_foldl (m := Except String) (List.range' 0 numChunks) (Array.mkEmpty numChunks)
        (fun t (tasks : Array (Task (Except String (Array α × ByteArray)))) =>
          let lo := t * chunkSize; let hi := min n (lo + chunkSize); if lo < hi then tasks.push (mkTask lo hi) else tasks)
        (fun t __s => if t * chunkSize < min n (t * chunkSize + chunkSize) then
            pure (ForInStep.yield (__s.push (mkTask (t * chunkSize) (min n (t * chunkSize + chunkSize))))) else pure (ForInStep.yield __s))
        (fun _ _ => by dsimp only; split_ifs <;> rfl)
      change (forIn (m := Except String) (List.range' 0 numChunks) (Array.mkEmpty numChunks) _ >>= _) = .ok ck at h
      rw [hfold, pure_bind, ← Array.forIn_toList] at h
      obtain ⟨res, hloop, hmk⟩ := except_bind_ok _ _ h
      simp only [pure, Except.pure, Except.ok.injEq] at hmk; subst hmk; rw [hwrapLarge]
      simpa [hsum, Nat.min_eq_left hcover] using
        except_forIn_tasks_step_sum _ sizes hlen hget taskStep htaskStep (Array.mkEmpty n, ByteArray.emptyWithCapacity (n * 64)) hloop

private theorem taskStep_ok {α : Type} (t : Task (Except String (Array α × ByteArray))) (acc : Array α × ByteArray)
    (s : ForInStep (Array α × ByteArray))
    (hs : (do let p ← t.get; pure (ForInStep.yield (acc.1 ++ p.1, acc.2 ++ p.2))) = .ok s) :
    ∃ p, t.get = .ok p ∧ s = .yield (acc.1 ++ p.1, acc.2 ++ p.2) := by
  cases ht : t.get with
  | error _ => simp [ht, bind, Except.bind] at hs
  | ok p => simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hs; subst hs; exact ⟨p, rfl, rfl⟩

private theorem pallas_generateChecked_gens_size {n : Nat} {ck : Lurk.Pallas.GeneratorParams}
    (h : Lurk.Pallas.GeneratorParams.generateChecked n = .ok ck) : ck.gens.size = n := by
  unfold Lurk.Pallas.GeneratorParams.generateChecked at h; dsimp only at h
  split at h
  · refine generateChecked_dispatch n _ _ Lurk.Pallas.packBases _ _ _ Lurk.Pallas.GeneratorParams.gens
      rfl (fun _ => rfl) (fun _ => rfl) (fun _ acc s hs => by
        split at hs
        · simp only [pure, Except.pure, Except.ok.injEq] at hs; subst hs; exact ⟨acc.push _, rfl, by simp⟩
        · simp [throw, throwThe, MonadExceptOf.throw] at hs) taskStep_ok h
  · cases h

private theorem vesta_generateChecked_gens_size {n : Nat} {ck : Lurk.Vesta.GeneratorParams}
    (h : Lurk.Vesta.GeneratorParams.generateChecked n = .ok ck) : ck.gens.size = n := by
  unfold Lurk.Vesta.GeneratorParams.generateChecked at h; dsimp only at h
  split at h
  · refine generateChecked_dispatch n _ _ Lurk.Vesta.packBases _ _ _ Lurk.Vesta.GeneratorParams.gens
      rfl (fun _ => rfl) (fun _ => rfl) (fun _ acc s hs => by
        split at hs
        · simp only [pure, Except.pure, Except.ok.injEq] at hs; subst hs; exact ⟨acc.push _, rfl, by simp⟩
        · simp [throw, throwThe, MonadExceptOf.throw] at hs) taskStep_ok h
  · cases h

end Helpers

/-! ### Multi-Step Execution Chain Predicates -/

/-- Inductive `n`-step execution trace of a binary state transition relation `R` from `z0` to `zi`. -/
inductive StepChain {α : Type} (R : α → α → Prop) : Nat → α → α → Prop where
  | zero (z : α) : StepChain R 0 z z
  | succ {n : Nat} {z0 zi zNext : α} :
      StepChain R n z0 zi → R zi zNext → StepChain R (n + 1) z0 zNext

/-- Inductive `n`-step conditional trace where every step satisfies `pre z_t → post z_t z_{t+1}`. -/
inductive ImpliesStepChain {α : Type} (pre : α → Prop) (post : α → α → Prop) :
    Nat → α → α → Prop where
  | zero (z : α) : ImpliesStepChain pre post 0 z z
  | succ {n : Nat} {z0 zi zNext : α} :
      ImpliesStepChain pre post n z0 zi →
      (pre zi → post zi zNext) →
      ImpliesStepChain pre post (n + 1) z0 zNext

/-- If `pre` holds on `z0` and is preserved by `post`, any `ImpliesStepChain` upgrades to an
unconditional `StepChain post n z0 zi` (and preserves `pre zi`). -/
theorem ImpliesStepChain.toStepChain {α : Type} {pre : α → Prop} {post : α → α → Prop}
    {n : Nat} {z0 zi : α}
    (hchain : ImpliesStepChain pre post n z0 zi) (hpre0 : pre z0)
    (hpres : ∀ z z', pre z → post z z' → pre z') :
    StepChain post n z0 zi ∧ pre zi := by
  induction hchain with
  | zero z => exact ⟨StepChain.zero z, hpre0⟩
  | succ _ hstep ih =>
    obtain ⟨hSC, hpreI⟩ := ih hpre0
    have hpost := hstep hpreI
    exact ⟨StepChain.succ hSC hpost, hpres _ _ hpreI hpost⟩

/-! ### `PublicParams` Specifications -/

/-- Formal characterization of a `PublicParams` record compiled for a given user step circuit `step`
(as produced by `PublicParams.setupWithAdvice step`). -/
structure CompiledPublicParams {arity : Nat} {UserH : Type}
    (step : StepCircuitWithAdvice arity UserH) (pp : PublicParams arity UserH) : Prop where
  valid : pp.isValid = true
  primComp : compilePrimaryAugmented step = .ok pp.compiledPrimary
  secComp : compileSecondaryAugmented = .ok pp.compiledSecondary
  stepComp : compileWithPubShape (In := Vec arity) (step.synthesize id) = .ok pp.compiledStep
  stepOut : pp.stepOutWires =
    (step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).output 0
  shapePrim : pp.shapePrimary = R1CSShape.ofCompiled pp.compiledPrimary
  shapeSec : pp.shapeSecondary = R1CSShape.ofCompiled pp.compiledSecondary

/-- Named specification structure for `PublicParams.isValid`. -/
structure PublicParams.Valid {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH) : Prop where
  arity_lt : arity < UInt64.size
  shapePrimary_wf : pp.shapePrimary.isWellFormed = true
  shapeSecondary_wf : pp.shapeSecondary.isWellFormed = true
  ckPrimary_min : pp.ckPrimary.gens.size ≥ pp.shapePrimary.minGenerators
  ckPrimary_lt : pp.ckPrimary.gens.size < UInt64.size
  ckSecondary_min : pp.ckSecondary.gens.size ≥ pp.shapeSecondary.minGenerators
  ckSecondary_lt : pp.ckSecondary.gens.size < UInt64.size
  ckPrimary_packed : pp.ckPrimary.isValidPackedBases = true
  ckSecondary_packed : pp.ckSecondary.isValidPackedBases = true
  digest_eq : pp.digest = computePPDigest arity pp.shapePrimary pp.shapeSecondary
    pp.ckPrimary pp.ckSecondary

/-- Named specification structure for `PublicParams.isValidForCompression`. -/
structure PublicParams.ValidForCompression {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) : Prop where
  isValid : pp.isValid = true
  arity_lt : arity < UInt32.size
  ckPrimary_ipa : pp.ckPrimary.gens.size ≥ pp.shapePrimary.ipaKeySize
  ckSecondary_ipa : pp.ckSecondary.gens.size ≥ pp.shapeSecondary.ipaKeySize

namespace PublicParams

/-- Named-structure iff characterization of `PublicParams.isValid`. -/
theorem isValid_iff {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH) :
    pp.isValid = true ↔ pp.Valid := by
  unfold PublicParams.isValid
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩,
    fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j⟩⟩

/-- Named-structure iff characterization of `PublicParams.isValidForCompression`. -/
theorem isValidForCompression_iff {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH) :
    pp.isValidForCompression = true ↔ pp.ValidForCompression := by
  unfold PublicParams.isValidForCompression
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

/-- Exact iff characterization of `PublicParams.isValid`. -/
theorem isValid_eq_true_iff {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH) :
    pp.isValid = true ↔
      arity < UInt64.size ∧
      pp.shapePrimary.isWellFormed = true ∧
      pp.shapeSecondary.isWellFormed = true ∧
      pp.ckPrimary.gens.size ≥ pp.shapePrimary.minGenerators ∧
      pp.ckPrimary.gens.size < UInt64.size ∧
      pp.ckSecondary.gens.size ≥ pp.shapeSecondary.minGenerators ∧
      pp.ckSecondary.gens.size < UInt64.size ∧
      pp.ckPrimary.isValidPackedBases = true ∧
      pp.ckSecondary.isValidPackedBases = true ∧
      pp.digest = computePPDigest arity pp.shapePrimary pp.shapeSecondary
        pp.ckPrimary pp.ckSecondary := by
  rw [isValid_iff]
  exact ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩,
    fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩

/-- Exact iff characterization of `PublicParams.isValidForCompression`. -/
theorem isValidForCompression_eq_true_iff {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) :
    pp.isValidForCompression = true ↔
      pp.isValid = true ∧
      arity < UInt32.size ∧
      pp.ckPrimary.gens.size ≥ pp.shapePrimary.ipaKeySize ∧
      pp.ckSecondary.gens.size ≥ pp.shapeSecondary.ipaKeySize := by
  rw [isValidForCompression_iff]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

private theorem fromComponents_spec_full {arity : Nat} {UserH : Type}
    {compiledPrimary : Compiled VestaFp (PrimaryAdvice arity UserH)}
    {compiledSecondary : Compiled PallasFp SecondaryAdvice}
    {compiledStep : Compiled VestaFp UserH}
    {stepOutWires : Vector (Lin VestaFp) arity}
    {ckPrimary : Lurk.Pallas.GeneratorParams}
    {ckSecondary : Lurk.Vesta.GeneratorParams}
    {pp : PublicParams arity UserH}
    (h : fromComponents compiledPrimary compiledSecondary compiledStep stepOutWires
      ckPrimary ckSecondary = .ok pp) :
    pp.isValid = true ∧
    pp.compiledPrimary = compiledPrimary ∧ pp.compiledSecondary = compiledSecondary ∧
    pp.compiledStep = compiledStep ∧ pp.stepOutWires = stepOutWires ∧
    pp.shapePrimary = R1CSShape.ofCompiled compiledPrimary ∧
    pp.shapeSecondary = R1CSShape.ofCompiled compiledSecondary ∧
    pp.ckPrimary = ckPrimary ∧ pp.ckSecondary = ckSecondary := by
  have hT : Std.WP.Triple (fromComponents compiledPrimary compiledSecondary compiledStep stepOutWires
      ckPrimary ckSecondary) True (fun r => r.isValid = true ∧
      r.compiledPrimary = compiledPrimary ∧ r.compiledSecondary = compiledSecondary ∧
      r.compiledStep = compiledStep ∧ r.stepOutWires = stepOutWires ∧
      r.shapePrimary = R1CSShape.ofCompiled compiledPrimary ∧
      r.shapeSecondary = R1CSShape.ofCompiled compiledSecondary ∧
      r.ckPrimary = ckPrimary ∧ r.ckSecondary = ckSecondary) ⊤ := by
    unfold fromComponents
    vcgen
    all_goals try trivial
    simp +zetaDelta only [Bool.not_eq_true', not_le, not_lt, Bool.not_eq_false] at *
    exact (isValid_eq_true_iff _).mpr ⟨by omega, ‹_›, ‹_›, by omega, by omega, by omega, by omega,
      ‹_›, ‹_›, rfl⟩
  have hwp := hT.1 trivial
  rw [h] at hwp
  exact hwp

/-- Every `PublicParams` returned by `PublicParams.fromComponents` satisfies `pp.isValid = true`
and binds `shapePrimary`, `shapeSecondary`, `compiledPrimary`, `compiledSecondary`, `compiledStep`,
and `stepOutWires` directly to its inputs. -/
theorem fromComponents_spec {arity : Nat} {UserH : Type}
    {compiledPrimary : Compiled VestaFp (PrimaryAdvice arity UserH)}
    {compiledSecondary : Compiled PallasFp SecondaryAdvice}
    {compiledStep : Compiled VestaFp UserH}
    {stepOutWires : Vector (Lin VestaFp) arity}
    {ckPrimary : Lurk.Pallas.GeneratorParams}
    {ckSecondary : Lurk.Vesta.GeneratorParams}
    {pp : PublicParams arity UserH}
    (h : fromComponents compiledPrimary compiledSecondary compiledStep stepOutWires
      ckPrimary ckSecondary = .ok pp) :
    pp.isValid = true ∧
    pp.compiledPrimary = compiledPrimary ∧
    pp.compiledSecondary = compiledSecondary ∧
    pp.compiledStep = compiledStep ∧
    pp.stepOutWires = stepOutWires ∧
    pp.shapePrimary = R1CSShape.ofCompiled compiledPrimary ∧
    pp.shapeSecondary = R1CSShape.ofCompiled compiledSecondary :=
  let ⟨a, b, c, d, e, f, g, _, _⟩ := fromComponents_spec_full h
  ⟨a, b, c, d, e, f, g⟩

private theorem setupWithAdvice_unpack {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec)
    {pp : PublicParams arity UserH}
    (hsetup : setupWithAdvice step = .ok pp) :
    CompiledPublicParams step pp ∧
      pp.ckPrimary.gens.size ≥ pp.shapePrimary.ipaKeySize ∧
      pp.ckSecondary.gens.size ≥ pp.shapeSecondary.ipaKeySize := by
  unfold setupWithAdvice at hsetup
  by_cases ha : arity ≥ UInt64.size
  · simp [ha, throw, throwThe, MonadExceptOf.throw, except_error_bind] at hsetup
  · simp only [ha, ↓reduceIte, hStep.validateNoPub_ok] at hsetup
    dsimp only [bind, Except.bind] at hsetup
    obtain ⟨cPrim, hprim, hsetup⟩ := except_bind_ok _ _ hsetup
    obtain ⟨cSec, hsec, hsetup⟩ := except_bind_ok _ _ hsetup
    have hsec' : compileSecondaryAugmented = .ok cSec := hsec
    have hstep1 : (Task.spawn fun _ =>
        (((step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).build 0).1,
          compileOps arity ((step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).build 0).2)).1.1 =
        (step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).output 0 := Circuit.fst_build _ _
    have hstep2 : (Task.spawn fun _ =>
        (((step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).build 0).1,
          compileOps arity ((step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).build 0).2)).1.2 =
        compileOps arity ((step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).ops 0) :=
      congrArg (compileOps arity) (Circuit.snd_build _ _)
    rw [hstep1, hstep2] at hsetup
    obtain ⟨cStep, hst, hsetup⟩ := except_bind_ok _ _ hsetup
    obtain ⟨ck2, hck2, hsetup⟩ := except_bind_ok _ _ hsetup
    obtain ⟨ck1, hck1, hsetup⟩ := except_bind_ok _ _ hsetup
    obtain ⟨hval, hp1, hp2, hp3, hp4, hp5, hp6, hpp_ck1, hpp_ck2⟩ := fromComponents_spec_full hsetup
    have hprim' : compilePrimaryAugmented step = .ok cPrim := by
      rw [compilePrimaryAugmented_eq_compileWithPubShape hStep]; exact hprim
    have hstep' : compileWithPubShape (In := Vec arity) (step.synthesize id) = .ok cStep := by
      unfold compileWithPubShape Circuit.compile; simpa [pubWidth_vec] using hst
    refine ⟨⟨hval, hp1 ▸ hprim', hp2 ▸ hsec', hp3 ▸ hstep', hp4, hp1 ▸ hp5, hp2 ▸ hp6⟩, ?_, ?_⟩
    · rw [hpp_ck1, hp5, pallas_generateChecked_gens_size hck1]
    · rw [hpp_ck2, hp6, vesta_generateChecked_gens_size hck2]

/-- Any `PublicParams` returned by `PublicParams.setupWithAdvice step` on a `LawfulStepCircuit`
satisfies `CompiledPublicParams step pp`. -/
theorem setupWithAdvice_compiled {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec)
    {pp : PublicParams arity UserH} (hsetup : setupWithAdvice step = .ok pp) :
    CompiledPublicParams step pp :=
  (setupWithAdvice_unpack hStep hsetup).1

/-- Any `PublicParams` returned by `PublicParams.setupWithAdvice step` on a `LawfulStepCircuit`
with `arity < UInt32.size` has power-of-two commitment keys satisfying
`pp.isValidForCompression = true`. -/
theorem setupWithAdvice_isValidForCompression {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec) (hArity : arity < UInt32.size)
    {pp : PublicParams arity UserH} (hsetup : setupWithAdvice step = .ok pp) :
    pp.isValidForCompression = true := by
  obtain ⟨hcomp, h1, h2⟩ := setupWithAdvice_unpack hStep hsetup
  exact (isValidForCompression_eq_true_iff pp).mpr ⟨hcomp.valid, hArity, h1, h2⟩

private theorem stepComp_ops {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH} {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) :
    compileOps arity ((step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).ops 0) = .ok pp.compiledStep := by
  have h := hComp.stepComp; unfold compileWithPubShape Circuit.compile at h
  simpa [pubWidth_vec] using h

/-- `PublicParams.evalStep` respects `stepSpec.post` for any `LawfulStepCircuit` whenever
`stepSpec.pre z` and `stepSpec.advice adv z` hold. -/
theorem evalStep_post {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    {adv : UserH} {z : Vector VestaFp arity}
    (hpre : stepSpec.pre z) (hadv : stepSpec.advice adv z) :
    stepSpec.post z (pp.evalStep adv z) := by
  have hsatC := hStep.compileStep_complete_isSat hComp.stepComp hpre hadv
  have haux := compileOps_witgen_size (stepComp_ops hComp) adv (PubShape.encodePub (T := Vec arity) z)
  have hsat : pp.compiledStep.shape.isSat
      (R1CS.assemble (pp.compiledStep.witgen adv (PubShape.encodePub (T := Vec arity) z))
        (PubShape.encodePub (T := Vec arity) z)) = true := by
    simpa [Compiled.isSat, Compiled.assignment] using hsatC
  have hpost := hStep.compileStep_sound_isSat hComp.stepComp haux hpre hsat
  unfold evalStep; rw [hComp.stepOut]; rwa [evalShape_vec, encodePub_vec_eq] at hpost

/-- Under `CompiledPublicParams step pp` and `LawfulStepCircuit step stepSpec`, any
`ExactHonestStep step adv z zNext` implies `pp.evalStep adv z = zNext` (and `stepSpec.post z zNext`
when `stepSpec.pre z` holds). -/
theorem evalStep_exact {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    {adv : UserH} {z zNext : Vector VestaFp arity}
    (hExact : ExactHonestStep step adv z zNext) :
    pp.evalStep adv z = zNext ∧ (stepSpec.pre z → stepSpec.post z zNext) := by
  obtain ⟨_, _, hwit, _, _, _, _, _⟩ := compileOps_spec (stepComp_ops hComp)
  let wires : Vector (Lin VestaFp) arity := PubShape.pubWires (T := Vec arity) 0
  let ops := (step.synthesize id wires).ops 0
  let pub := PubShape.encodePub (T := Vec arity) z
  let aux := pp.compiledStep.witgen adv pub
  let env := Env.ofArrays pub aux
  have hauxEq : aux = (extractWitness ops).foldl (runWitStep adv pub) #[] := by
    change pp.compiledStep.witness.foldl (runWitStep adv pub) #[] = _
    rw [← Array.foldl_toList, hwit]
  have hcausal : OpsCausal 0 ops :=
    (hStep.verified_standalone.2 0 wires (by intro i hi; simp [wires, PubShape.pubWires, allWires_single])).1
  have hh : Honest adv env 0 ops := (honest_iff_stepsHonest adv env 0 ops).mpr <| by
    simpa [env, hauxEq] using foldl_runWitStep_stepsHonest adv pub (extractWitness ops) #[]
      ((opsCausal_iff_witStepsCausal 0 ops).mp hcausal)
  have heval : evalShape (In := Vec arity) env wires = z :=
    LawfulPubShape.evalShape_pubWires_encodePub (T := Vec arity) z aux
  obtain ⟨hc, hout⟩ := hExact id 0 adv env wires rfl heval hh
  refine ⟨by unfold PublicParams.evalStep; rw [hComp.stepOut, ← encodePub_vec_eq z]
             simpa [evalShape_vec, env, pub, aux, wires] using hout,
    fun hpre => by
      have hpost := hStep.verified_standalone.1.1 0 env wires (heval.symm ▸ hpre) hc
      rwa [heval, hout] at hpost⟩

end PublicParams

/-! ## Section 2: `RecursiveSNARK.verify` and `verifyChecked` Specifications -/

/-- Named specification structure checked by `RecursiveSNARK.verify pp snark numSteps z0`. -/
structure IVCVerifyProp {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (snark : RecursiveSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) : Prop where
  step_pos : 0 < numSteps
  noWrap : numSteps * 2 ^ nifsChallBits < min Pasta.p Pasta.q
  step_eq : snark.i = numSteps
  z0_eq : snark.z0 = z0
  l_u2_x_size : snark.l_u2.x.size = 2
  rU1_x_size : snark.rU1.x.size = 2
  rU2_x_size : snark.rU2.x.size = 2
  rU1_u_lt : snark.rU1.u.toNat < Pasta.p
  rU1_commW_onCurve : snark.rU1.commW.isOnCurve = true
  rU1_commE_onCurve : snark.rU1.commE.isOnCurve = true
  rU2_commW_onCurve : snark.rU2.commW.isOnCurve = true
  rU2_commE_onCurve : snark.rU2.commE.isOnCurve = true
  l_u2_commW_onCurve : snark.l_u2.commW.isOnCurve = true
  hash_primary : (snark.l_u2.x.getD 0 0).toNat =
    (ivcHashPrimary pp.digest.primary numSteps z0 snark.zi snark.rU2.toCycleInstance snark.ri1).toNat
  hash_secondary : snark.l_u2.x.getD 1 0 =
    ivcHashSecondary pp.digest.secondary numSteps snark.rU1.toCycleInstance snark.ri2
  sat_rU1 : Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary snark.rU1 snark.rW1 = true
  sat_rU2 : Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2 = true
  sat_l_u2 : Vesta.isSat pp.shapeSecondary pp.ckSecondary snark.l_u2 snark.l_w2 = true

namespace RecursiveSNARK

/-- Exact iff characterization of `RecursiveSNARK.verify` (via `Std.WP` `vcgen`). -/
theorem verify_eq_ok_iff {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (snark : RecursiveSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) (out : Vector VestaFp arity) :
    verify pp snark numSteps z0 = .ok out ↔
      IVCVerifyProp pp snark numSteps z0 ∧ out = snark.zi := by
  have hbang0 : snark.l_u2.x[0]! = snark.l_u2.x.getD 0 0 :=
    getElemBang_eq_getD_zero (F := PallasFp) rfl snark.l_u2.x 0
  have hbang1 : snark.l_u2.x[1]! = snark.l_u2.x.getD 1 0 :=
    getElemBang_eq_getD_zero (F := PallasFp) rfl snark.l_u2.x 1
  have ht1 : (Task.spawn fun _ =>
      Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary snark.rU1 snark.rW1).get =
      Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary snark.rU1 snark.rW1 := rfl
  have ht2 : (Task.spawn fun _ =>
      Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2).get =
      Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2 := rfl
  refine except_eq_ok_iff_of_triples (prog := verify pp snark numSteps z0)
    (Q := fun v => IVCVerifyProp pp snark numSteps z0 ∧ v = snark.zi) ?_ ?_ out
  · unfold verify; vcgen; all_goals try trivial
    simp +zetaDelta only [Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
      not_or, Classical.not_not, not_le, Bool.not_eq_false, hbang0, hbang1, ht1, ht2] at *
    exact ⟨by omega, by omega, ‹_›, ‹_›, ‹_›,
      ‹snark.rU1.x.size = 2 ∧ snark.rU2.x.size = 2›.1, ‹snark.rU1.x.size = 2 ∧ snark.rU2.x.size = 2›.2,
      by omega, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
  · rintro _ ⟨⟨hpos, hnw, hi, hz0, hlx, hr1x, hr2x, hru1, hcW1, hcE1, hcW2, hcE2, hcL2,
        hh1, hh2, hs1, hs2, hs3⟩, rfl⟩
    unfold verify; vcgen
    all_goals simp +zetaDelta only [Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
      not_le, hbang0, hbang1, hi, hz0, hlx, hr1x, hr2x, hcW1, hcE1, hcW2, hcE2, hcL2, hs1, hs2, hs3,
      ne_eq, not_true_eq_false, or_false, Bool.true_eq_false, not_false_eq_true] at *
    all_goals first | trivial | omega

/-- Exact iff characterization of `RecursiveSNARK.verifyChecked` (via `Std.WP` `vcgen`). -/
theorem verifyChecked_eq_ok_iff {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (snark : RecursiveSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) (out : Vector VestaFp arity) :
    verifyChecked pp snark numSteps z0 = .ok out ↔
      pp.isValid = true ∧ IVCVerifyProp pp snark numSteps z0 ∧ out = snark.zi := by
  unfold verifyChecked
  cases hv : pp.isValid
  · simp [throw, throwThe, MonadExceptOf.throw, except_error_bind]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    exact verify_eq_ok_iff pp snark numSteps z0 out

end RecursiveSNARK

/-! ## Section 3: End-to-End Multi-Step `RecursiveSNARK` Completeness -/

/-- Inductive invariant maintained by `RecursiveSNARK.init` and `RecursiveSNARK.step` across
`k ≥ 1` steps: carries `CycleRunningValid` (via `isOnCurve`), `isSatRelaxed` / `isSat` for all
three R1CS pairs, tight `D39` scalar-`u` bounds, D62 salted hash bindings, and the `k`-step
functional trace `StepChain stepSpec.post k z0 snark.zi`. -/
structure IVCInvariant {arity : Nat} {UserH : Type}
    (stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity))
    (pp : PublicParams arity UserH)
    (z0 : Vector VestaFp arity) (k : Nat) (snark : RecursiveSNARK arity) : Prop where
  step_pos : 0 < k
  step_eq : snark.i = k
  z0_eq : snark.z0 = z0
  noWrap_k : k * 2 ^ nifsChallBits < min Pasta.p Pasta.q
  rU1_u_lt : snark.rU1.u.toNat < k * 2 ^ nifsChallBits
  rU2_u_le : snark.rU2.u.toNat ≤ (k - 1) * 2 ^ nifsChallBits
  rU1_x_size : snark.rU1.x.size = 2
  rU2_x_size : snark.rU2.x.size = 2
  l_u2_x_size : snark.l_u2.x.size = 2
  rU1_commW_onCurve : snark.rU1.commW.isOnCurve = true
  rU1_commE_onCurve : snark.rU1.commE.isOnCurve = true
  rU2_commW_onCurve : snark.rU2.commW.isOnCurve = true
  rU2_commE_onCurve : snark.rU2.commE.isOnCurve = true
  l_u2_commW_onCurve : snark.l_u2.commW.isOnCurve = true
  hash_primary : snark.l_u2.x.getD 0 0 =
    PallasFp.ofNat (ivcHashPrimary pp.digest.primary k z0 snark.zi
      snark.rU2.toCycleInstance snark.ri1).toNat
  hash_secondary : snark.l_u2.x.getD 1 0 =
    ivcHashSecondary pp.digest.secondary k snark.rU1.toCycleInstance snark.ri2
  sat_rU1 : Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary snark.rU1 snark.rW1 = true
  sat_rU2 : Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2 = true
  sat_l_u2 : Vesta.isSat pp.shapeSecondary pp.ckSecondary snark.l_u2 snark.l_w2 = true
  chain : StepChain stepSpec.post k z0 snark.zi

/-- Any `RecursiveSNARK` satisfying `IVCInvariant` satisfies `CycleRunningValid` on both curves,
and passes both `RecursiveSNARK.verify` and `RecursiveSNARK.verifyChecked`. -/
theorem IVCInvariant.verify_ok {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH} {z0 : Vector VestaFp arity} {k : Nat}
    {snark : RecursiveSNARK arity}
    (hvalid : pp.isValid = true) (hinv : IVCInvariant stepSpec pp z0 k snark) :
    CycleRunningValid Lurk.Pallas.b 64 snark.rU1.toCycleInstance ∧
    CycleRunningValid Lurk.Vesta.b 64 snark.rU2.toCycleInstance ∧
    RecursiveSNARK.verify pp snark k z0 = .ok snark.zi ∧
    RecursiveSNARK.verifyChecked pp snark k z0 = .ok snark.zi := by
  have hru1_lt : snark.rU1.u.toNat < Pasta.p := by
    have := hinv.rU1_u_lt; have := hinv.noWrap_k; have := Nat.min_le_left Pasta.p Pasta.q; omega
  have hh1_nat : (snark.l_u2.x.getD 0 0).toNat =
      (ivcHashPrimary pp.digest.primary k z0 snark.zi snark.rU2.toCycleInstance snark.ri1).toNat := by
    rw [hinv.hash_primary, PallasFp.toNat_natCast]
    exact Nat.mod_eq_of_lt (lt_trans (primaryIVCHashOut_props ..).2.2 two_pow_250_lt_p)
  have hvp : IVCVerifyProp pp snark k z0 :=
    ⟨hinv.step_pos, hinv.noWrap_k, hinv.step_eq, hinv.z0_eq,
      hinv.l_u2_x_size, hinv.rU1_x_size, hinv.rU2_x_size, hru1_lt,
      hinv.rU1_commW_onCurve, hinv.rU1_commE_onCurve, hinv.rU2_commW_onCurve,
      hinv.rU2_commE_onCurve, hinv.l_u2_commW_onCurve, hh1_nat, hinv.hash_secondary,
      hinv.sat_rU1, hinv.sat_rU2, hinv.sat_l_u2⟩
  exact ⟨Pallas.cycleRunningValid_toCycleInstanceWith hinv.rU1_commW_onCurve hinv.rU1_commE_onCurve,
    Vesta.cycleRunningValid_toCycleInstanceWith hinv.rU2_commW_onCurve hinv.rU2_commE_onCurve,
    (RecursiveSNARK.verify_eq_ok_iff ..).mpr ⟨hvp, rfl⟩,
    (RecursiveSNARK.verifyChecked_eq_ok_iff ..).mpr ⟨hvalid, hvp, rfl⟩⟩

namespace RecursiveSNARK

private theorem pp_shapes_aux {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec) :
    pp.shapePrimary.isWellFormed = true ∧ pp.shapeSecondary.isWellFormed = true ∧
    pp.ckPrimary.gens.size ≥ pp.shapePrimary.minGenerators ∧
    pp.ckSecondary.gens.size ≥ pp.shapeSecondary.minGenerators ∧
    pp.shapePrimary.numPub = 2 ∧ pp.shapeSecondary.numPub = 2 ∧
    pp.shapePrimary.numAux ≤ pp.ckPrimary.gens.size ∧
    pp.shapePrimary.numCons ≤ pp.ckPrimary.gens.size ∧
    pp.shapeSecondary.numAux ≤ pp.ckSecondary.gens.size ∧
    pp.shapeSecondary.numCons ≤ pp.ckSecondary.gens.size := by
  obtain ⟨_, hwf1, hwf2, hck1, _, hck2, _, _, _, _⟩ := (PublicParams.isValid_eq_true_iff pp).mp hComp.valid
  have h1 := hComp.primComp; rw [compilePrimaryAugmented_eq_compileWithPubShape hStep] at h1
  unfold compileWithPubShape Circuit.compile at h1
  have h2 := hComp.secComp; unfold compileSecondaryAugmented compileWithPubShape Circuit.compile at h2
  exact ⟨hwf1, hwf2, hck1, hck2,
    by rw [hComp.shapePrim]; simpa [R1CSShape.ofCompiled, R1CSShape.numPub, pubWidth_vec] using (compileOps_spec h1).1,
    by rw [hComp.shapeSec]; simpa [R1CSShape.ofCompiled, R1CSShape.numPub, pubWidth_vec] using (compileOps_spec h2).1,
    le_trans (Nat.le_max_left _ _) hck1, le_trans (Nat.le_max_right _ _) hck1,
    le_trans (Nat.le_max_left _ _) hck2, le_trans (Nat.le_max_right _ _) hck2⟩

/-- Shared Primary witness synthesis, satisfaction, and commitment package used by both
`init_complete_exact` and `step_complete_exact`. -/
private theorem primary_witness_complete {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hPed1 : Pallas.PedersenHomomorphic pp.ckPrimary)
    (hwf1 : pp.shapePrimary.isWellFormed = true) (hnumPub1 : pp.shapePrimary.numPub = 2)
    (hAux1 : pp.shapePrimary.numAux ≤ pp.ckPrimary.gens.size)
    (adv1 : PrimaryAdvice arity UserH) (zNext : Vector VestaFp arity) (p0 p1 : VestaFp) (rW1 : VestaFp)
    (hadv1 : exactPrimaryAdvice step adv1 zNext #v[p0, p1]) :
    let pub1 := PubShape.encodePub (T := Vec 2) #v[p0, p1]
    let W1 := pp.compiledPrimary.witgen adv1 pub1
    let w1 : R1CSWitness VestaFp := ⟨W1, rW1⟩
    let u1 := Pallas.commitWitness pp.ckPrimary w1 pub1
    W1.size = pp.shapePrimary.numAux ∧ pub1.size = pp.shapePrimary.numPub ∧
    pp.shapePrimary.SatConstraints W1 pub1 ∧
    Pallas.isSatConstraintsFast pp.shapePrimary W1 pub1 = true ∧
    Pallas.commitWitnessChecked pp.ckPrimary w1 pub1 = .ok u1 ∧
    Pallas.isSat pp.shapePrimary pp.ckPrimary u1 w1 = true ∧
    u1.commW.isOnCurve = true := by
  intro pub1 W1 w1 u1
  have hsatC := compilePrimaryAugmented_complete_exact hStep hComp.primComp hadv1
  have hW1_sz : W1.size = pp.shapePrimary.numAux := by
    have h := hComp.primComp; rw [compilePrimaryAugmented_eq_compileWithPubShape hStep] at h
    unfold compileWithPubShape Circuit.compile at h
    rw [hComp.shapePrim]; exact compileOps_witgen_size h adv1 pub1
  have hpub1_sz : pub1.size = pp.shapePrimary.numPub := by rw [hnumPub1]; exact encodePub_vec2_size _ _
  have hok1 : Pallas.isSatConstraintsFast pp.shapePrimary W1 pub1 = true := by
    rw [Pallas.isSatConstraintsFast_eq, isSatConstraints_iff_r1cs_isSat _ _ _ hwf1 hW1_sz hpub1_sz, hComp.shapePrim]
    simpa [R1CSShape.ofCompiled, Compiled.isSat, Compiled.assignment] using hsatC
  have hsat1 : pp.shapePrimary.SatConstraints W1 pub1 :=
    (isSatConstraints_eq_true_iff ..).mp (by rwa [← Pallas.isSatConstraintsFast_eq])
  exact ⟨hW1_sz, hpub1_sz, hsat1, hok1,
    (Pallas.commitWitnessChecked_eq_ok_iff ..).mpr ⟨hW1_sz ▸ hAux1, rfl⟩,
    (Pallas.isSat_eq_true_iff ..).mpr ⟨hAux1, hsat1, rfl⟩,
    hPed1.commitBlindedAffine_isOnCurve W1 rW1 (hW1_sz ▸ hAux1)⟩

/-- Shared Secondary witness synthesis, satisfaction, and commitment package used by both
`init_complete_exact` and `step_complete_exact`. -/
private theorem secondary_witness_complete {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH} {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    (hwf2 : pp.shapeSecondary.isWellFormed = true) (hnumPub2 : pp.shapeSecondary.numPub = 2)
    (hAux2 : pp.shapeSecondary.numAux ≤ pp.ckSecondary.gens.size)
    (adv2 : SecondaryAdvice) (p0 p1 : PallasFp) (rW2 : PallasFp)
    (hadv2 : secondaryAugmentedAdvice adv2 #v[p0, p1]) :
    let pub2 := PubShape.encodePub (T := Vec 2) #v[p0, p1]
    let W2 := pp.compiledSecondary.witgen adv2 pub2
    let l_w2 : R1CSWitness PallasFp := ⟨W2, rW2⟩
    let l_u2 := Vesta.commitWitness pp.ckSecondary l_w2 pub2
    Vesta.isSatConstraintsFast pp.shapeSecondary W2 pub2 = true ∧
    Vesta.commitWitnessChecked pp.ckSecondary l_w2 pub2 = .ok l_u2 ∧
    Vesta.isSat pp.shapeSecondary pp.ckSecondary l_u2 l_w2 = true ∧
    l_u2.commW.isOnCurve = true := by
  intro pub2 W2 l_w2 l_u2
  have hsatC := compileSecondaryAugmented_complete hComp.secComp hadv2
  have hW2_sz : W2.size = pp.shapeSecondary.numAux := by
    have h := hComp.secComp; unfold compileSecondaryAugmented compileWithPubShape Circuit.compile at h
    rw [hComp.shapeSec]; exact compileOps_witgen_size h adv2 pub2
  have hpub2_sz : pub2.size = pp.shapeSecondary.numPub := by rw [hnumPub2]; exact encodePub_vec2_size _ _
  have hok2 : Vesta.isSatConstraintsFast pp.shapeSecondary W2 pub2 = true := by
    rw [Vesta.isSatConstraintsFast_eq, isSatConstraints_iff_r1cs_isSat _ _ _ hwf2 hW2_sz hpub2_sz, hComp.shapeSec]
    simpa [R1CSShape.ofCompiled, Compiled.isSat, Compiled.assignment] using hsatC
  exact ⟨hok2,
    (Vesta.commitWitnessChecked_eq_ok_iff ..).mpr ⟨hW2_sz ▸ hAux2, rfl⟩,
    (Vesta.isSat_eq_true_iff ..).mpr ⟨hAux2, (isSatConstraints_eq_true_iff ..).mp (by rwa [← Vesta.isSatConstraintsFast_eq]), rfl⟩,
    hPed2.commitBlindedAffine_isOnCurve W2 rW2 (hW2_sz ▸ hAux2)⟩

private theorem pallas_commitT_onCurve {ck : Lurk.Pallas.GeneratorParams}
    (hPed : Pallas.PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (rU : Pallas.RelaxedR1CSInstance) (rW : RelaxedR1CSWitness VestaFp)
    (u : Pallas.R1CSInstance) (w : R1CSWitness VestaFp) (rT : VestaFp)
    (hCons : shape.numCons ≤ ck.gens.size) :
    (Pallas.commitT shape ck rU rW u w rT).2.isOnCurve = true := by
  have h := Pallas.commitT_eq_spec hPed shape rU rW u w rT hCons
  rw [h.2]
  exact hPed.commitBlindedAffine_isOnCurve _ rT (by rw [h.1, computeCrossTerm_size]; exact hCons)

private theorem vesta_commitT_onCurve {ck : Lurk.Vesta.GeneratorParams}
    (hPed : Vesta.PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (rU : Vesta.RelaxedR1CSInstance) (rW : RelaxedR1CSWitness PallasFp)
    (u : Vesta.R1CSInstance) (w : R1CSWitness PallasFp) (rT : PallasFp)
    (hCons : shape.numCons ≤ ck.gens.size) :
    (Vesta.commitT shape ck rU rW u w rT).2.isOnCurve = true := by
  have h := Vesta.commitT_eq_spec hPed shape rU rW u w rT hCons
  rw [h.2]
  exact hPed.commitBlindedAffine_isOnCurve _ rT (by rw [h.1, computeCrossTerm_size]; exact hCons)

/-- **Base-step (`0 → 1`) completeness of `RecursiveSNARK.init` / `proveStep` under `ExactHonestStep`**
(`D78`, without requiring `StepDeterministic`): under `CompiledPublicParams`, `LawfulStepCircuit`,
`PedersenHomomorphic` on both keys, `stepSpec.pre z0`, and `ExactHonestStep step userAdvice z0 z1`,
`RecursiveSNARK.init` succeeds and produces a `RecursiveSNARK` with `snark.zi = z1` satisfying
`IVCInvariant` at step `1` (hence passing both `verify` and `verifyChecked`). -/
theorem init_complete_exact {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hPed1 : Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    (z0 z1 : Vector VestaFp arity) (userAdvice : UserH)
    (hPre : stepSpec.pre z0)
    (hExact : ExactHonestStep step userAdvice z0 z1)
    (blinding : BlindingSchedule := {}) :
    ∃ snark : RecursiveSNARK arity,
      init pp z0 userAdvice blinding = .ok snark ∧
      snark.zi = z1 ∧
      IVCInvariant stepSpec pp z0 1 snark := by
  obtain ⟨hwf1, hwf2, hck1Ge, hck2Ge, hnumPub1, hnumPub2, hAux1, hCons1, hAux2, _⟩ := pp_shapes_aux hComp hStep
  obtain ⟨rfl, hPostFn⟩ := PublicParams.evalStep_exact hComp hStep hExact
  have hPost : stepSpec.post z0 (pp.evalStep userAdvice z0) := hPostFn hPre
  set zNext := pp.evalStep userAdvice z0
  set rU1 := Pallas.RelaxedR1CSInstance.default 2
  set rW1 := RelaxedR1CSWitness.default (F := VestaFp) pp.shapePrimary
  set rU2 := Vesta.RelaxedR1CSInstance.default 2
  set rW2 := RelaxedR1CSWitness.default (F := PallasFp) pp.shapeSecondary
  have hrU1_sat : Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary rU1 rW1 = true := by
    simpa [rU1, rW1, hnumPub1] using Pallas.isSatRelaxed_default hPed1 pp.shapePrimary hwf1 hck1Ge
  have hrU2_sat : Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary rU2 rW2 = true := by
    simpa [rU2, rW2, hnumPub2] using Vesta.isSatRelaxed_default hPed2 pp.shapeSecondary hwf2 hck2Ge
  -- Primary circuit completeness at i = 0
  set h1Out := ivcHashPrimary pp.digest.primary 1 z0 zNext rU2.toCycleInstance blinding.rNext1
  set pub1 : Array VestaFp := PubShape.encodePub (T := Vec 2) #v[h1Out, VestaFp.zero]
  set adv1 : PrimaryAdvice arity UserH := PrimaryAdvice.mkBase userAdvice pp.digest.primary z0 blinding.rNext1
  have hadv1 : exactPrimaryAdvice step adv1 zNext #v[h1Out, VestaFp.zero] := by
    refine exactPrimaryAdvice_mkBase userAdvice pp.digest.primary z0 zNext blinding.rNext1 h1Out hExact ?_
    have hdef2 : rU2.toCycleInstance = defaultCycleRelaxedInstance (F := VestaFp) 2 4 :=
      Vesta.toCycleInstanceWith_default 2
    rw [← hdef2]
  obtain ⟨_, _, _, hok1, hu1_chk, hu1_sat, hu1_onW⟩ :=
    primary_witness_complete hComp hStep hPed1 hwf1 hnumPub1 hAux1 adv1 zNext h1Out VestaFp.zero blinding.rW1 hadv1
  set W1 := pp.compiledPrimary.witgen adv1 pub1
  set w1 : R1CSWitness VestaFp := ⟨W1, blinding.rW1⟩
  set u1 := Pallas.commitWitness pp.ckPrimary w1 pub1
  -- Primary NIFS fold at base step
  have hnoWrap0 : rU1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
    rw [show rU1.u.toNat = 0 from FieldModel.toNat_zero (F := VestaFp), zero_add]; exact two_pow_128_lt_min_pasta
  have hnifs1 := Pallas.NIFS.prove_verify_complete hPed1 pp.digest.secondary pp.shapePrimary
    hrU1_sat hu1_sat hnoWrap0 blinding.rT1
  set T1 := (Pallas.commitT pp.shapePrimary pp.ckPrimary rU1 rW1 u1 w1 blinding.rT1).1
  set commT1 := (Pallas.commitT pp.shapePrimary pp.ckPrimary rU1 rW1 u1 w1 blinding.rT1).2
  set r1 := Pallas.NIFS.challenge pp.digest.secondary rU1 u1 commT1
  set rU1' := rU1.fold u1 commT1 r1
  set rW1' := rW1.fold w1 T1 blinding.rT1 r1
  have hfold1 := Pallas.isSatRelaxed_fold hPed1 pp.shapePrimary hrU1_sat hu1_sat blinding.rT1 r1
  have hrU1'_cyc : rU1'.toCycleInstance =
      secondaryNIFSFold pp.digest.secondary (defaultCycleRelaxedInstance 2 4)
        u1.toCycleInstance commT1.toCurvePoint := by
    have hc := hnifs1.2.2.2.2.2.2.2; rw [hnumPub1] at hc
    rwa [← Pallas.toCycleInstanceWith_default 2]
  -- Secondary circuit completeness at i = 0
  set h2Out := ivcHashSecondary pp.digest.secondary 1 rU1'.toCycleInstance blinding.rNext2
  set pub2 : Array PallasFp := PubShape.encodePub (T := Vec 2) #v[PallasFp.ofNat h1Out.toNat, h2Out]
  set adv2 : SecondaryAdvice :=
    SecondaryAdvice.mkBase pp.digest.secondary u1.toCycleInstance commT1.toCurvePoint blinding.rNext2
  have hh1Out_lt : h1Out.toNat < 2 ^ novaHashBits := (primaryIVCHashOut_props ..).2.2
  have hpub2_0_toNat : (PallasFp.ofNat h1Out.toNat).toNat = h1Out.toNat := by
    rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt (lt_trans hh1Out_lt two_pow_250_lt_p)]
  have hu1_x0 : u1.toCycleInstance.x[0] = natToLimbs (F := PallasFp) 4 64 h1Out.toNat := by
    rw [pallas_commitWitness_toCycleInstance_x _ _ _ 0 (by omega), encodePub_vec2_getD0]
  have hu1_x1 : u1.toCycleInstance.x[1] = defaultZeroLimbs (F := PallasFp) 4 := by
    rw [pallas_commitWitness_toCycleInstance_x _ _ _ 1 (by omega), encodePub_vec2_getD1,
      show VestaFp.zero.toNat = 0 from FieldModel.toNat_zero (F := VestaFp)]
    exact natToLimbs_zero_eq_default_pallas
  have hcommT1_on : commT1.isOnCurve = true :=
    pallas_commitT_onCurve hPed1 pp.shapePrimary rU1 rW1 u1 w1 blinding.rT1 hCons1
  have hadv2 : secondaryAugmentedAdvice adv2 #v[PallasFp.ofNat h1Out.toNat, h2Out] := by
    have hbase := secondaryAugmentedAdvice_mkBase pp.digest.secondary u1.toCycleInstance
      commT1.toCurvePoint blinding.rNext2 (PallasFp.ofNat h1Out.toNat) hu1_x1
      ⟨Pallas.onCurve_toCurvePoint hu1_onW, Pallas.onCurve_toCurvePoint hcommT1_on⟩
      (by rw [hu1_x0]; exact limbsBounded_natToLimbs pallas_two_pow_64_le _)
      (by rw [hpub2_0_toNat]; exact hh1Out_lt)
      (by rw [hu1_x0, hpub2_0_toNat]
          exact limbsToNat_natToLimbs pallas_two_pow_64_le
            (lt_trans hh1Out_lt (lt_trans two_pow_250_lt_q (by decide : Pasta.q < (2 ^ 64) ^ 4))))
    rwa [← hrU1'_cyc] at hbase
  obtain ⟨hok2, hl_u2_chk, hl_u2_sat, hl_u2_on⟩ :=
    secondary_witness_complete hComp hPed2 hwf2 hnumPub2 hAux2 adv2 (PallasFp.ofNat h1Out.toNat) h2Out blinding.rW2 hadv2
  set W2 := pp.compiledSecondary.witgen adv2 pub2
  set l_w2 : R1CSWitness PallasFp := ⟨W2, blinding.rW2⟩
  set l_u2 := Vesta.commitWitness pp.ckSecondary l_w2 pub2
  refine ⟨{ rU1 := rU1', rW1 := rW1', rU2, rW2, l_u2, l_w2, z0, zi := zNext, i := 1,
            ri1 := blinding.rNext1, ri2 := blinding.rNext2 }, ?_, rfl, ?_⟩
  · unfold init proveStep
    have h1ge : ¬ 1 * 2 ^ nifsChallBits ≥ min Pasta.p Pasta.q := by have := two_pow_128_lt_min_pasta; omega
    simp only [h1ge, ↓reduceIte]
    have hTaskOk1 : (Task.spawn fun _ => Pallas.isSatConstraintsFast pp.shapePrimary W1 pub1).get =
        Pallas.isSatConstraintsFast pp.shapePrimary W1 pub1 := rfl
    have hTaskW1 : (Task.spawn fun _ => rW1.foldChecked w1 T1 blinding.rT1 r1).get =
        rW1.foldChecked w1 T1 blinding.rT1 r1 := rfl
    have hTaskOk2 : (Task.spawn fun _ => Vesta.isSatConstraintsFast pp.shapeSecondary W2 pub2).get =
        Vesta.isSatConstraintsFast pp.shapeSecondary W2 pub2 := rfl
    have hCT1_chk : Pallas.commitTChecked pp.shapePrimary pp.ckPrimary rU1 rW1 u1 w1 blinding.rT1 = .ok (T1, commT1) := hfold1.1
    have hFoldU1_chk : rU1.foldChecked u1 commT1 r1 = .ok rU1' := hfold1.2.1
    have hFoldW1_chk : rW1.foldChecked w1 T1 blinding.rT1 r1 = .ok rW1' := hfold1.2.2.1
    dsimp only [bind, Except.bind, pure, Except.pure]
    rw [hu1_chk]; dsimp only; rw [hTaskOk1, hok1]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hCT1_chk]; dsimp only; rw [hFoldU1_chk]; dsimp only; rw [hl_u2_chk]; dsimp only
    rw [hTaskOk2, hok2]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hTaskW1, hFoldW1_chk]
  · refine ⟨by omega, rfl, rfl, by simpa using two_pow_128_lt_min_pasta, ?_, ?_,
      hnumPub1 ▸ hnifs1.2.2.2.2.2.2.1, Array.size_replicate, encodePub_vec2_size _ _,
      hnifs1.2.2.2.1, hnifs1.2.2.2.2.1, Vesta.isOnCurve_inf, Vesta.isOnCurve_inf, hl_u2_on,
      encodePub_vec2_getD0 _ _, encodePub_vec2_getD1 _ _,
      hfold1.2.2.2, hrU2_sat, hl_u2_sat, StepChain.succ (StepChain.zero z0) hPost⟩
    · dsimp only
      have hrU1'_u : rU1'.u.toNat = rU1.u.toNat + r1.toNat := hnifs1.2.2.2.2.2.1
      have : rU1.u.toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
      have : r1.toNat < 2 ^ nifsChallBits := Pallas.NIFS.challenge_lt ..; omega
    · dsimp only; have : rU2.u.toNat = 0 := FieldModel.toNat_zero (F := PallasFp); omega

/-- **Base-step (`0 → 1`) completeness of `RecursiveSNARK.init` / `proveStep`**:
under `CompiledPublicParams`, `LawfulStepCircuit` (deterministic), and `PedersenHomomorphic` on
both keys, `RecursiveSNARK.init` succeeds and produces a `RecursiveSNARK` satisfying `IVCInvariant`
at step `1` (hence passing both `verify` and `verifyChecked`). -/
theorem init_complete {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hDet : StepDeterministic stepSpec)
    (hPed1 : Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    (z0 : Vector VestaFp arity) (userAdvice : UserH)
    (hPre : stepSpec.pre z0) (hAdv : stepSpec.advice userAdvice z0)
    (blinding : BlindingSchedule := {}) :
    ∃ snark : RecursiveSNARK arity,
      init pp z0 userAdvice blinding = .ok snark ∧
      IVCInvariant stepSpec pp z0 1 snark := by
  have hExact : ExactHonestStep step userAdvice z0 (pp.evalStep userAdvice z0) :=
    hStep.exactHonestStep_of_det hDet hPre hAdv (PublicParams.evalStep_post hComp hStep hPre hAdv)
  obtain ⟨snark, hok, _, hinv⟩ := init_complete_exact hComp hStep hPed1 hPed2 z0 _ userAdvice hPre hExact blinding
  exact ⟨snark, hok, hinv⟩

private theorem except_bind_ok_step {ε α β : Type} {x : Except ε α} {a : α}
    {f : α → Except ε β} {r : Except ε β} (hx : x = .ok a) (hf : f a = r) : (x >>= f) = r := by
  rw [hx]; exact hf

private theorem ite_false_step {α : Type} {p : Prop} [Decidable p] {a b c : α}
    (hp : ¬ p) (hb : b = c) : (if p then a else b) = c := by simp [hp, hb]

/-- Opaque evaluation helper for the recursive branch of `RecursiveSNARK.step`: factors out
`witgen`/`encodePub` once and peels each `if`/`Except.bind` linearly so the kernel proof term stays O(n). -/
private theorem proveStep_recursive_eval {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (snark : RecursiveSNARK arity) (userAdvice : UserH) (blinding : BlindingSchedule)
    (hi_pos : 0 < snark.i) (hNoWrapNext : (snark.i + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (T2 : Array PallasFp) (commT2 : Lurk.Vesta.Affine)
    (hCT2 : Vesta.commitTChecked pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2 snark.l_u2 snark.l_w2 blinding.rT2 = .ok (T2, commT2))
    (rU2' : Vesta.RelaxedR1CSInstance)
    (hFoldU2 : snark.rU2.foldChecked snark.l_u2 commT2 (Vesta.NIFS.challenge pp.digest.primary snark.rU2 snark.l_u2 commT2) = .ok rU2')
    (rW2' : RelaxedR1CSWitness PallasFp)
    (hFoldW2 : snark.rW2.foldChecked snark.l_w2 T2 blinding.rT2 (Vesta.NIFS.challenge pp.digest.primary snark.rU2 snark.l_u2 commT2) = .ok rW2')
    (hwf1 : pp.shapePrimary.isWellFormed = true) (pub1 W1 : Array VestaFp)
    (hpub1_eq : pub1 = PubShape.encodePub (T := Vec 2)
      #v[ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0 (pp.evalStep userAdvice snark.zi) rU2'.toCycleInstance blinding.rNext1,
         VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat])
    (hW1_eq : W1 = pp.compiledPrimary.witgen {
        userAdvice, ppDigest := pp.digest.primary, i := VestaFp.ofNat snark.i, z0 := snark.z0, zi := snark.zi,
        U2 := snark.rU2.toCycleInstance, u2 := snark.l_u2.toCycleInstance, commT2 := commT2.toCurvePoint,
        ri := snark.ri1, rNext := blinding.rNext1 } pub1)
    (hW1_sz : W1.size = pp.shapePrimary.numAux) (hpub1_sz : pub1.size = pp.shapePrimary.numPub)
    (hrW1_sz : snark.rW1.W.size = pp.shapePrimary.numAux) (hrE1_sz : snark.rW1.E.size = pp.shapePrimary.numCons)
    (hrX1_sz : snark.rU1.x.size = pp.shapePrimary.numPub) (T1 : Array VestaFp)
    (hT1 : Pallas.computeCrossTermAndSatFast pp.shapePrimary snark.rU1.u
      (R1CSShape.assembleRelaxed snark.rW1.W snark.rU1.u snark.rU1.x) (R1CSShape.assemble W1 pub1) = (T1, true))
    (commT1 : Lurk.Pallas.Affine) (hcommT1 : Lurk.Pallas.commitBlindedAffineChecked pp.ckPrimary T1 blinding.rT1 = .ok commT1)
    (u1 : Pallas.R1CSInstance) (hu1 : Pallas.commitWitnessChecked pp.ckPrimary ⟨W1, blinding.rW1⟩ pub1 = .ok u1)
    (rU1' : Pallas.RelaxedR1CSInstance)
    (hFoldU1 : snark.rU1.foldChecked u1 commT1 (Pallas.NIFS.challenge pp.digest.secondary snark.rU1 u1 commT1) = .ok rU1')
    (rW1' : RelaxedR1CSWitness VestaFp)
    (hFoldW1 : snark.rW1.foldChecked ⟨W1, blinding.rW1⟩ T1 blinding.rT1 (Pallas.NIFS.challenge pp.digest.secondary snark.rU1 u1 commT1) = .ok rW1')
    (pub2 W2 : Array PallasFp)
    (hpub2_eq : pub2 = PubShape.encodePub (T := Vec 2)
      #v[PallasFp.ofNat (ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0 (pp.evalStep userAdvice snark.zi) rU2'.toCycleInstance blinding.rNext1).toNat,
         ivcHashSecondary pp.digest.secondary (snark.i + 1) rU1'.toCycleInstance blinding.rNext2])
    (hW2_eq : W2 = pp.compiledSecondary.witgen {
        ppDigest := pp.digest.secondary, i := PallasFp.ofNat snark.i, U1 := snark.rU1.toCycleInstance,
        u1 := u1.toCycleInstance, commT1 := commT1.toCurvePoint, ri := snark.ri2, rNext := blinding.rNext2 } pub2)
    (hok2 : Vesta.isSatConstraintsFast pp.shapeSecondary W2 pub2 = true)
    (l_u2 : Vesta.R1CSInstance) (hl_u2 : Vesta.commitWitnessChecked pp.ckSecondary ⟨W2, blinding.rW2⟩ pub2 = .ok l_u2) :
    RecursiveSNARK.step pp snark userAdvice blinding = .ok {
      rU1 := rU1', rW1 := rW1', rU2 := rU2', rW2 := rW2', l_u2, l_w2 := ⟨W2, blinding.rW2⟩,
      z0 := snark.z0, zi := pp.evalStep userAdvice snark.zi, i := snark.i + 1,
      ri1 := blinding.rNext1, ri2 := blinding.rNext2 } := by
  subst hW1_eq; subst hpub1_eq; subst hW2_eq; subst hpub2_eq; unfold RecursiveSNARK.step proveStep
  refine ite_false_step (by simp [Nat.ne_of_gt hi_pos]) <| ite_false_step (by omega) <|
    ite_false_step (by simp) <| except_bind_ok_step hCT2 <| except_bind_ok_step hFoldU2 <|
    ite_false_step (by simp only [hwf1, Bool.not_true, Bool.false_or, Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not]; exact ⟨hW1_sz, hpub1_sz⟩) <|
    ite_false_step (by simp [hrW1_sz, hrE1_sz, hrX1_sz]) ?_
  have hT1_1 : (Pallas.computeCrossTermAndSatFast pp.shapePrimary snark.rU1.u _ _).1 = T1 := congrArg Prod.fst hT1
  have hT1_2 : (Pallas.computeCrossTermAndSatFast pp.shapePrimary snark.rU1.u _ _).2 = true := congrArg Prod.snd hT1
  refine ite_false_step (by intro h; rw [Bool.not_eq_true'] at h; exact Bool.false_ne_true (h.symm.trans hT1_2)) <|
    except_bind_ok_step (hT1_1.symm ▸ hcommT1) <| except_bind_ok_step hu1 <| except_bind_ok_step hFoldU1 <|
    except_bind_ok_step hl_u2 <|
    ite_false_step (by intro h; rw [Bool.not_eq_true'] at h; exact Bool.false_ne_true (h.symm.trans hok2)) <|
    except_bind_ok_step (hT1_1.symm ▸ hFoldW1) <| except_bind_ok_step hFoldW2 rfl

/-- **Recursive-step (`k → k + 1`) completeness of `RecursiveSNARK.step` / `proveStep` under
`ExactHonestStep`** (`D78`, without requiring `StepDeterministic`): given `IVCInvariant` at step
`k ≥ 1`, `(k + 1) * 2 ^ 128 < min(Pasta.p, Pasta.q)`, `stepSpec.pre snark.zi`, and
`ExactHonestStep step userAdvice snark.zi zNext`, `RecursiveSNARK.step` succeeds and produces
`snark'` with `snark'.zi = zNext` satisfying `IVCInvariant` at step `k + 1`. -/
theorem step_complete_exact {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hPed1 : Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    {z0 zNext : Vector VestaFp arity} {k : Nat} {snark : RecursiveSNARK arity}
    (hinv : IVCInvariant stepSpec pp z0 k snark)
    (hNoWrapNext : (k + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (userAdvice : UserH) (hPre : stepSpec.pre snark.zi)
    (hExact : ExactHonestStep step userAdvice snark.zi zNext)
    (blinding : BlindingSchedule := {}) :
    ∃ snark' : RecursiveSNARK arity,
      RecursiveSNARK.step pp snark userAdvice blinding = .ok snark' ∧
      snark'.zi = zNext ∧
      IVCInvariant stepSpec pp z0 (k + 1) snark' := by
  obtain ⟨hwf1, hwf2, _, _, hnumPub1, hnumPub2, hAux1, hCons1, hAux2, hCons2⟩ := pp_shapes_aux hComp hStep
  have hk_pos : 0 < k := hinv.step_pos
  have hk_lt_p : k < Pasta.p :=
    lt_of_lt_of_le (lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left k Nat.one_le_two_pow) hinv.noWrap_k)
      (Nat.min_le_left _ _)
  have hk_lt_q : k < Pasta.q := lt_trans hk_lt_p pasta_p_lt_vesta_modulus
  -- 1. Secondary NIFS fold on Vesta
  have hsubK : (k - 1) * 2 ^ nifsChallBits + 2 ^ nifsChallBits = k * 2 ^ nifsChallBits := by
    cases k with | zero => omega | succ m => simp [Nat.succ_mul]
  have hnoWrap2 : snark.rU2.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
    have := hinv.rU2_u_le; have := hinv.noWrap_k; omega
  have hnifs2 := Vesta.NIFS.prove_verify_complete hPed2 pp.digest.primary pp.shapeSecondary
    hinv.sat_rU2 hinv.sat_l_u2 hnoWrap2 blinding.rT2
  set T2 := (Vesta.commitT pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2 snark.l_u2 snark.l_w2 blinding.rT2).1
  set commT2 := (Vesta.commitT pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2 snark.l_u2 snark.l_w2 blinding.rT2).2
  set r2 := Vesta.NIFS.challenge pp.digest.primary snark.rU2 snark.l_u2 commT2
  set rU2' := snark.rU2.fold snark.l_u2 commT2 r2
  set rW2' := snark.rW2.fold snark.l_w2 T2 blinding.rT2 r2
  have hfold2 := Vesta.isSatRelaxed_fold hPed2 pp.shapeSecondary hinv.sat_rU2 hinv.sat_l_u2 blinding.rT2 r2
  have hrU2'_cyc : rU2'.toCycleInstance =
      primaryNIFSFold pp.digest.primary snark.rU2.toCycleInstance snark.l_u2.toCycleInstance commT2.toCurvePoint := by
    have hc := hnifs2.2.2.2.2.2.2.2; rwa [hnumPub2] at hc
  have hcommT2_on : commT2.isOnCurve = true :=
    vesta_commitT_onCurve hPed2 pp.shapeSecondary snark.rU2 snark.rW2 snark.l_u2 snark.l_w2 blinding.rT2 hCons2
  -- 2. User step evaluation & Primary augmented circuit completeness at i = k ≥ 1
  obtain ⟨hzNextEq, hPostFn⟩ := PublicParams.evalStep_exact hComp hStep hExact
  have hPost : stepSpec.post snark.zi zNext := hPostFn hPre
  set zNextEval := pp.evalStep userAdvice snark.zi
  set h1Out := ivcHashPrimary pp.digest.primary (k + 1) snark.z0 zNextEval rU2'.toCycleInstance blinding.rNext1
  set secFwd : VestaFp := VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat
  set pub1 : Array VestaFp := PubShape.encodePub (T := Vec 2) #v[h1Out, secFwd]
  set adv1 : PrimaryAdvice arity UserH := {
    userAdvice, ppDigest := pp.digest.primary, i := VestaFp.ofNat k, z0 := snark.z0, zi := snark.zi,
    U2 := snark.rU2.toCycleInstance, u2 := snark.l_u2.toCycleInstance,
    commT2 := commT2.toCurvePoint, ri := snark.ri1, rNext := blinding.rNext1 }
  have hikV_ne : VestaFp.ofNat k ≠ (0 : VestaFp) := fp_ofNat_ne_zero (F := VestaFp) hk_pos hk_lt_q
  have hadv1 : exactPrimaryAdvice step adv1 zNextEval #v[h1Out, secFwd] := by
    refine ⟨fun h0 => absurd h0 hikV_ne, fun _ => ?_,
      Vesta.cycleRunningValid_toCycleInstanceWith hinv.rU2_commW_onCurve hinv.rU2_commE_onCurve,
      fun j hj => (Vesta.toCycleInstanceWith_relaxed_x_canonical snark.rU2 j hj).2,
      ⟨Vesta.onCurve_toCurvePoint hinv.l_u2_commW_onCurve, Vesta.onCurve_toCurvePoint hcommT2_on⟩,
      fun j hj => Vesta.toCycleInstanceWith_r1cs_x_canonical snark.l_u2 j hj,
      hzNextEq.symm ▸ hExact, ?_, ?_⟩
    · simp only [adv1, Vesta.R1CSInstance.toCycleInstance, Vesta.R1CSInstance.toCycleInstanceWith,
        Vector.getElem_ofFn, hinv.z0_eq]
      have h0eq : snark.l_u2.x.getD 0 PallasFp.zero =
          PallasFp.ofNat (ivcHashPrimary pp.digest.primary k z0 snark.zi snark.rU2.toCycleInstance snark.ri1).toNat :=
        hinv.hash_primary
      have hlt250 : (ivcHashPrimary pp.digest.primary k z0 snark.zi snark.rU2.toCycleInstance snark.ri1).toNat < 2 ^ novaHashBits :=
        (primaryIVCHashOut_props pp.digest.primary (VestaFp.ofNat k) z0 snark.zi snark.rU2.toCycleInstance snark.ri1).2.2
      rw [h0eq, PallasFp.toNat_natCast, Nat.mod_eq_of_lt (lt_trans hlt250 two_pow_250_lt_p)]
      exact (ivcStateHash_hLimbs_eq (F := VestaFp) (by omega) Vesta.poseidonT3Params two_pow_250_lt_q _).symm
    · simp only [adv1, primaryNextU2, hikV_ne, ↓reduceIte,
        show VestaFp.ofNat k + 1 = VestaFp.ofNat (k + 1) from fp_ofNat_add_one (F := VestaFp) k,
        primaryIVCHashOut_ofNat, ← hrU2'_cyc]; rfl
    · simp only [adv1, hikV_ne, ↓reduceIte, Vesta.R1CSInstance.toCycleInstance,
        Vesta.R1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn, secFwd]
      have hltP : (snark.l_u2.x.getD 1 PallasFp.zero).toNat < Pasta.p := FieldModel.toNat_lt (F := PallasFp) _
      rw [limbsToNat_natToLimbs vesta_two_pow_64_le (lt_trans hltP (by decide : Pasta.p < (2 ^ 64) ^ 4))]; rfl
  obtain ⟨hW1_sz, hpub1_sz, hsat1_cons, _, hu1_chk, hu1_sat, hu1_onW⟩ :=
    primary_witness_complete hComp hStep hPed1 hwf1 hnumPub1 hAux1 adv1 zNextEval h1Out secFwd blinding.rW1 hadv1
  set W1 := pp.compiledPrimary.witgen adv1 pub1
  set w1 : R1CSWitness VestaFp := ⟨W1, blinding.rW1⟩
  set u1 := Pallas.commitWitness pp.ckPrimary w1 pub1
  obtain ⟨_, ⟨_, hrW1_sz, hrE1_sz, hrX1_sz, _⟩, _, _⟩ :=
    (Pallas.isSatRelaxed_eq_true_iff hPed1 pp.shapePrimary snark.rU1 snark.rW1).mp hinv.sat_rU1
  -- 3. Fused Primary sat + cross-term + commitment + NIFS fold on Pallas
  set z1 := R1CSShape.assembleRelaxed snark.rW1.W snark.rU1.u snark.rU1.x
  set z2 := R1CSShape.assemble W1 pub1
  have hCTSat := Pallas.computeCrossTermAndSatFast_spec pp.shapePrimary snark.rU1.u z1 z2
  set T1 := (Pallas.computeCrossTermAndSatFast pp.shapePrimary snark.rU1.u z1 z2).1
  have hok1 : (Pallas.computeCrossTermAndSatFast pp.shapePrimary snark.rU1.u z1 z2).2 = true :=
    hCTSat.2.mpr hsat1_cons.2.2.2
  have hT1_sz : T1.size = pp.shapePrimary.numCons := by rw [hCTSat.1, computeCrossTerm_size]
  have hcommT1_chk : Lurk.Pallas.commitBlindedAffineChecked pp.ckPrimary T1 blinding.rT1 =
      .ok (Lurk.Pallas.commitBlindedAffine pp.ckPrimary T1 blinding.rT1) :=
    (Pallas.commitBlindedAffineChecked_eq_ok_iff ..).mpr ⟨hT1_sz ▸ hCons1, rfl⟩
  set commT1 := Lurk.Pallas.commitBlindedAffine pp.ckPrimary T1 blinding.rT1
  have hCT1_eq : Pallas.commitT pp.shapePrimary pp.ckPrimary snark.rU1 snark.rW1 u1 w1 blinding.rT1 = (T1, commT1) := by
    have hspec := Pallas.commitT_eq_spec hPed1 pp.shapePrimary snark.rU1 snark.rW1 u1 w1 blinding.rT1 hCons1
    exact Prod.ext (hspec.1.trans hCTSat.1.symm) (by rw [hspec.2, hspec.1.trans hCTSat.1.symm])
  have haddK : k * 2 ^ nifsChallBits + 2 ^ nifsChallBits = (k + 1) * 2 ^ nifsChallBits := by simp [Nat.succ_mul]
  have hnoWrap1 : snark.rU1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q := by have := hinv.rU1_u_lt; omega
  have hnifs1 := Pallas.NIFS.prove_verify_complete hPed1 pp.digest.secondary pp.shapePrimary
    hinv.sat_rU1 hu1_sat hnoWrap1 blinding.rT1
  set r1 := Pallas.NIFS.challenge pp.digest.secondary snark.rU1 u1 commT1
  set rU1' := snark.rU1.fold u1 commT1 r1
  set rW1' := snark.rW1.fold w1 T1 blinding.rT1 r1
  rw [show Pallas.NIFS.prove pp.digest.secondary pp.shapePrimary pp.ckPrimary snark.rU1 snark.rW1 u1 w1 blinding.rT1 =
    (⟨commT1⟩, rU1', rW1') from by unfold Pallas.NIFS.prove; rw [hCT1_eq]; rfl] at hnifs1
  have hFoldU1_chk : snark.rU1.foldChecked u1 commT1 r1 = .ok rU1' :=
    (Pallas.RelaxedR1CSInstance.foldChecked_eq_ok_iff ..).mpr ⟨hrX1_sz.trans hpub1_sz.symm, rfl⟩
  have hFoldW1_chk : snark.rW1.foldChecked w1 T1 blinding.rT1 r1 = .ok rW1' :=
    (RelaxedR1CSWitness.foldChecked_eq_ok_iff ..).mpr ⟨hrW1_sz.trans hW1_sz.symm, hrE1_sz.trans hT1_sz.symm, rfl⟩
  have hrU1'_cyc : rU1'.toCycleInstance =
      secondaryNIFSFold pp.digest.secondary snark.rU1.toCycleInstance u1.toCycleInstance commT1.toCurvePoint := by
    have hc := hnifs1.2.2.2.2.2.2.2; rwa [hnumPub1] at hc
  -- 4. Secondary augmented circuit completeness at i = k ≥ 1
  set h2Out := ivcHashSecondary pp.digest.secondary (k + 1) rU1'.toCycleInstance blinding.rNext2
  set pub2 : Array PallasFp := PubShape.encodePub (T := Vec 2) #v[PallasFp.ofNat h1Out.toNat, h2Out]
  set adv2 : SecondaryAdvice := {
    ppDigest := pp.digest.secondary, i := PallasFp.ofNat k, U1 := snark.rU1.toCycleInstance,
    u1 := u1.toCycleInstance, commT1 := commT1.toCurvePoint, ri := snark.ri2, rNext := blinding.rNext2 }
  have hikP_ne : PallasFp.ofNat k ≠ (0 : PallasFp) := fp_ofNat_ne_zero (F := PallasFp) hk_pos hk_lt_p
  have hh1Out_lt : h1Out.toNat < 2 ^ novaHashBits := (primaryIVCHashOut_props ..).2.2
  have hpub2_0_toNat : (PallasFp.ofNat h1Out.toNat).toNat = h1Out.toNat := by
    rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt (lt_trans hh1Out_lt two_pow_250_lt_p)]
  have hcommT1_on : commT1.isOnCurve = true := hPed1.commitBlindedAffine_isOnCurve T1 blinding.rT1 (hT1_sz ▸ hCons1)
  have hadv2 : secondaryAugmentedAdvice adv2 #v[PallasFp.ofNat h1Out.toNat, h2Out] := by
    refine ⟨fun h0 => absurd h0 hikP_ne, fun _ => ?_,
      Pallas.cycleRunningValid_toCycleInstanceWith hinv.rU1_commW_onCurve hinv.rU1_commE_onCurve,
      fun j hj => (Pallas.toCycleInstanceWith_relaxed_x_canonical snark.rU1 j hj).2,
      ⟨Pallas.onCurve_toCurvePoint hu1_onW, Pallas.onCurve_toCurvePoint hcommT1_on⟩,
      fun j hj => Pallas.toCycleInstanceWith_r1cs_x_canonical u1 j hj,
      ⟨by change (PallasFp.ofNat h1Out.toNat).toNat < 2 ^ novaHashBits; rw [hpub2_0_toNat]; exact hh1Out_lt, ?_⟩, ?_⟩
    · change u1.toCycleInstance.x[1] = _
      rw [pallas_commitWitness_toCycleInstance_x _ _ _ 1 (by omega), encodePub_vec2_getD1]
      change natToLimbs (F := PallasFp) 4 64 (VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat).toNat = _
      have hsecEq : snark.l_u2.x.getD 1 PallasFp.zero =
          ivcHashSecondary pp.digest.secondary k snark.rU1.toCycleInstance snark.ri2 := hinv.hash_secondary
      have hltP : (ivcHashSecondary pp.digest.secondary k snark.rU1.toCycleInstance snark.ri2).toNat < Pasta.q :=
        lt_trans (FieldModel.toNat_lt (F := PallasFp) _) pasta_p_lt_vesta_modulus
      rw [hsecEq, VestaFp.toNat_natCast, Nat.mod_eq_of_lt hltP]
      exact (ivcStateHash_hLimbs_eq (F := PallasFp) (by omega) Pallas.poseidonT3Params two_pow_250_lt_p _).symm
    · change limbsToNat 64 u1.toCycleInstance.x[0] = (PallasFp.ofNat h1Out.toNat).toNat
      rw [pallas_commitWitness_toCycleInstance_x _ _ _ 0 (by omega), encodePub_vec2_getD0, hpub2_0_toNat]
      exact limbsToNat_natToLimbs pallas_two_pow_64_le
        (lt_trans hh1Out_lt (lt_trans two_pow_250_lt_q (by decide : Pasta.q < (2 ^ 64) ^ 4)))
    · change ivcHashSecondary pp.digest.secondary (k + 1) rU1'.toCycleInstance blinding.rNext2 =
        (secondaryIVCHashOut pp.digest.secondary (PallasFp.ofNat k + 1) _ blinding.rNext2).hNative
      rw [show PallasFp.ofNat k + 1 = PallasFp.ofNat (k + 1) from fp_ofNat_add_one (F := PallasFp) k, ← hrU1'_cyc]; rfl
  obtain ⟨hok2, hl_u2_chk, hl_u2_sat, hl_u2_on⟩ :=
    secondary_witness_complete hComp hPed2 hwf2 hnumPub2 hAux2 adv2 (PallasFp.ofNat h1Out.toNat) h2Out blinding.rW2 hadv2
  set W2 := pp.compiledSecondary.witgen adv2 pub2
  set l_w2 : R1CSWitness PallasFp := ⟨W2, blinding.rW2⟩
  set l_u2 := Vesta.commitWitness pp.ckSecondary l_w2 pub2
  refine ⟨{ rU1 := rU1', rW1 := rW1', rU2 := rU2', rW2 := rW2', l_u2, l_w2,
            z0 := snark.z0, zi := zNextEval, i := k + 1, ri1 := blinding.rNext1, ri2 := blinding.rNext2 },
    ?_, hzNextEq, ?_⟩
  · have hsi := hinv.step_eq
    have hev := proveStep_recursive_eval pp snark userAdvice blinding (hsi ▸ hk_pos) (hsi ▸ hNoWrapNext)
      T2 commT2 hfold2.1 rU2' hfold2.2.1 rW2' hfold2.2.2.1
      hwf1 pub1 W1 (by rw [hsi]) (by rw [hsi]) hW1_sz hpub1_sz hrW1_sz hrE1_sz hrX1_sz
      T1 (Prod.ext rfl hok1) commT1 hcommT1_chk u1 hu1_chk rU1' hFoldU1_chk rW1' hFoldW1_chk
      pub2 W2 (by rw [hsi]) (by rw [hsi]) hok2 l_u2 hl_u2_chk
    rwa [hsi] at hev
  · refine ⟨by omega, rfl, hinv.z0_eq, hNoWrapNext, ?_, ?_,
      hnumPub1 ▸ hnifs1.2.2.2.2.2.2.1, hnumPub2 ▸ hnifs2.2.2.2.2.2.2.1, encodePub_vec2_size _ _,
      hnifs1.2.2.2.1, hnifs1.2.2.2.2.1, hnifs2.2.2.2.1, hnifs2.2.2.2.2.1, hl_u2_on,
      by rw [← hinv.z0_eq]; exact encodePub_vec2_getD0 _ _, encodePub_vec2_getD1 _ _,
      hnifs1.2.2.1, hfold2.2.2.2, hl_u2_sat,
      StepChain.succ hinv.chain (show stepSpec.post snark.zi zNextEval from hzNextEq.symm ▸ hPost)⟩
    · dsimp only
      have hrU1'_u : rU1'.u.toNat = snark.rU1.u.toNat + r1.toNat := hnifs1.2.2.2.2.2.1
      have : r1.toNat < 2 ^ nifsChallBits := Pallas.NIFS.challenge_lt ..
      have := hinv.rU1_u_lt; omega
    · dsimp only
      have hrU2'_u : rU2'.u.toNat = snark.rU2.u.toNat + r2.toNat := hnifs2.2.2.2.2.2.1
      have : r2.toNat < 2 ^ nifsChallBits := Vesta.NIFS.challenge_lt ..
      have := hinv.rU2_u_le; simp only [Nat.add_sub_cancel]; omega

/-- **Recursive-step (`k → k + 1`) completeness of `RecursiveSNARK.step` / `proveStep`**:
given `IVCInvariant` at step `k ≥ 1`, `(k + 1) * 2 ^ 128 < min(Pasta.p, Pasta.q)`, and valid step
precondition/advice at `snark.zi`, `RecursiveSNARK.step` succeeds and produces `snark'` satisfying
`IVCInvariant` at step `k + 1`. -/
theorem step_complete {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hDet : StepDeterministic stepSpec)
    (hPed1 : Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    {z0 : Vector VestaFp arity} {k : Nat} {snark : RecursiveSNARK arity}
    (hinv : IVCInvariant stepSpec pp z0 k snark)
    (hNoWrapNext : (k + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (userAdvice : UserH)
    (hPre : stepSpec.pre snark.zi) (hAdv : stepSpec.advice userAdvice snark.zi)
    (blinding : BlindingSchedule := {}) :
    ∃ snark' : RecursiveSNARK arity,
      RecursiveSNARK.step pp snark userAdvice blinding = .ok snark' ∧
      IVCInvariant stepSpec pp z0 (k + 1) snark' := by
  have hExact : ExactHonestStep step userAdvice snark.zi (pp.evalStep userAdvice snark.zi) :=
    hStep.exactHonestStep_of_det hDet hPre hAdv (PublicParams.evalStep_post hComp hStep hPre hAdv)
  obtain ⟨snark', hok, _, hinv'⟩ :=
    step_complete_exact hComp hStep hPed1 hPed2 hinv hNoWrapNext userAdvice hPre hExact blinding
  exact ⟨snark', hok, hinv'⟩

/-- Iterate `RecursiveSNARK.init` followed by `extraSteps` calls to `RecursiveSNARK.step`
using per-step user advice `advs` and blinding schedules `blinds` (total `extraSteps + 1` steps). -/
def proveSteps {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (z0 : Vector VestaFp arity)
    (advs : Nat → UserH) (blinds : Nat → BlindingSchedule) :
    Nat → Except String (RecursiveSNARK arity)
  | 0 => init pp z0 (advs 0) (blinds 0)
  | m + 1 => do
      let prev ← proveSteps pp z0 advs blinds m
      step pp prev (advs (m + 1)) (blinds (m + 1))

/-- **End-to-end multi-step `RecursiveSNARK` completeness under `ExactHonestStep`** (`D78`,
without requiring `StepDeterministic`): along any trajectory `traj : Nat → Vector VestaFp arity`
satisfying `stepSpec.pre (traj j)` and `ExactHonestStep step (advs j) (traj j) (traj (j + 1))`
for each `j ≤ extraSteps`, and `AUD-20` (`(extraSteps + 1) * 2 ^ 128 < min(p, q)`), `proveSteps`
succeeds and produces `snark` with `snark.zi = traj (extraSteps + 1)`, `IVCInvariant`, and
acceptance under both `verify` and `verifyChecked`. -/
theorem proveSteps_complete_exact {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hPed1 : Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    (traj : Nat → Vector VestaFp arity)
    (advs : Nat → UserH) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hPre : ∀ j, j ≤ extraSteps → stepSpec.pre (traj j))
    (hExact : ∀ j, j ≤ extraSteps → ExactHonestStep step (advs j) (traj j) (traj (j + 1)))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ snark : RecursiveSNARK arity,
      proveSteps pp (traj 0) advs blinds extraSteps = .ok snark ∧
      snark.zi = traj (extraSteps + 1) ∧
      IVCInvariant stepSpec pp (traj 0) (extraSteps + 1) snark ∧
      verify pp snark (extraSteps + 1) (traj 0) = .ok (traj (extraSteps + 1)) ∧
      verifyChecked pp snark (extraSteps + 1) (traj 0) = .ok (traj (extraSteps + 1)) := by
  have hmain : ∀ m, m ≤ extraSteps →
      ∃ snark : RecursiveSNARK arity,
        proveSteps pp (traj 0) advs blinds m = .ok snark ∧
        snark.zi = traj (m + 1) ∧ IVCInvariant stepSpec pp (traj 0) (m + 1) snark := by
    intro m; induction m with
    | zero =>
      intro h0
      exact init_complete_exact hComp hStep hPed1 hPed2 (traj 0) (traj 1) (advs 0) (hPre 0 h0) (hExact 0 h0) (blinds 0)
    | succ m ih =>
      intro hm
      obtain ⟨prev, hprevOk, hprevZi, hprevInv⟩ := ih (Nat.le_of_succ_le hm)
      have hnw' : (m + 1 + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hNoWrap
      obtain ⟨snark', hstepOk, hzi', hinv'⟩ := step_complete_exact hComp hStep hPed1 hPed2
        hprevInv hnw' (advs (m + 1)) (hprevZi.symm ▸ hPre (m + 1) hm) (hprevZi.symm ▸ hExact (m + 1) hm) (blinds (m + 1))
      exact ⟨snark', by simp only [proveSteps, bind, Except.bind, hprevOk]; exact hstepOk, hzi', hinv'⟩
  obtain ⟨snark, hok, hzi, hinv⟩ := hmain extraSteps (Nat.le_refl _)
  have ⟨_, _, hver, hverChk⟩ := hinv.verify_ok hComp.valid
  exact ⟨snark, hok, hzi, hinv, hzi ▸ hver, hzi ▸ hverChk⟩

/-- **End-to-end multi-step `RecursiveSNARK` completeness (`numSteps = extraSteps + 1 ≥ 1`)**:
under `CompiledPublicParams step pp`, `LawfulStepCircuit step stepSpec` (deterministic and
precondition-preserving), `PedersenHomomorphic` on both commitment keys, valid initial precondition
`stepSpec.pre z0`, valid advice along the trajectory, and `AUD-20` (`numSteps * 2 ^ 128 < min(p, q)`),
`proveSteps` succeeds and produces `snark` satisfying `IVCInvariant`, `verify`, and `verifyChecked`. -/
theorem proveSteps_complete {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hDet : StepDeterministic stepSpec)
    (hPed1 : Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Vesta.PedersenHomomorphic pp.ckSecondary)
    (z0 : Vector VestaFp arity)
    (advs : Nat → UserH) (blinds : Nat → BlindingSchedule)
    (hPre0 : stepSpec.pre z0)
    (hPrePres : ∀ z z', stepSpec.pre z → stepSpec.post z z' → stepSpec.pre z')
    (hAdvs : ∀ t z, StepChain stepSpec.post t z0 z → stepSpec.pre z → stepSpec.advice (advs t) z)
    (extraSteps : Nat)
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ snark : RecursiveSNARK arity,
      proveSteps pp z0 advs blinds extraSteps = .ok snark ∧
      IVCInvariant stepSpec pp z0 (extraSteps + 1) snark ∧
      verify pp snark (extraSteps + 1) z0 = .ok snark.zi ∧
      verifyChecked pp snark (extraSteps + 1) z0 = .ok snark.zi := by
  let traj : Nat → Vector VestaFp arity := Nat.rec z0 (fun j prev => pp.evalStep (advs j) prev)
  have htraj : ∀ j, StepChain stepSpec.post j z0 (traj j) ∧ stepSpec.pre (traj j) := by
    intro j; induction j with
    | zero => exact ⟨StepChain.zero z0, hPre0⟩
    | succ j ih =>
      have hpost := PublicParams.evalStep_post hComp hStep ih.2 (hAdvs j (traj j) ih.1 ih.2)
      exact ⟨StepChain.succ ih.1 hpost, hPrePres _ _ ih.2 hpost⟩
  obtain ⟨snark, hok, hzi, hinv, hver, hverChk⟩ := proveSteps_complete_exact hComp hStep hPed1 hPed2
    traj advs blinds extraSteps (fun j _ => (htraj j).2)
    (fun j _ => hStep.exactHonestStep_of_det hDet (htraj j).2 (hAdvs j _ (htraj j).1 (htraj j).2)
      (PublicParams.evalStep_post hComp hStep (htraj j).2 (hAdvs j _ (htraj j).1 (htraj j).2)))
    hNoWrap
  exact ⟨snark, hok, hinv, hzi ▸ hver, hzi ▸ hverChk⟩

end RecursiveSNARK

/-! ## Section 4: Inductive Algebraic Soundness (Concrete Hash-Collision Disjunct + NIFS Extraction) -/

/-- Native Primary IVC state hash digest function (`VestaFp`). -/
def primaryIVCHashVal {arity : Nat} (inp : IVCStateHashInput arity 2 4 VestaFp) : VestaFp :=
  (ivcStateHash (F := VestaFp) (stateArity := arity) (rate := 2) (by omega)
    Vesta.poseidonT3Params inp).hNative

/-- Native Secondary IVC state hash digest function (`PallasFp`). -/
def secondaryIVCHashVal (inp : IVCStateHashInput 0 2 4 PallasFp) : PallasFp :=
  (ivcStateHash (F := PallasFp) (stateArity := 0) (rate := 2) (by omega)
    Pallas.poseidonT3Params inp).hNative

/-- A concrete Primary IVC hash collision between two specific distinct preimages `a ≠ b`. -/
def PrimaryHashCollision {arity : Nat} (a b : IVCStateHashInput arity 2 4 VestaFp) : Prop :=
  a ≠ b ∧ primaryIVCHashVal a = primaryIVCHashVal b

/-- A concrete Secondary IVC hash collision between two specific distinct preimages `a ≠ b`. -/
def SecondaryHashCollision (a b : IVCStateHashInput 0 2 4 PallasFp) : Prop :=
  a ≠ b ∧ secondaryIVCHashVal a = secondaryIVCHashVal b

/-- Abstract single-step NIFS witness extractor for `PublicParams` (modeling Fiat-Shamir
3-challenge rewinding whose algebraic extraction core is proved in
`Lurk.Nova.{Pallas,Vesta}.extract_of_three_challenges`). -/
structure NIFSExtractor {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH) where
  extractPrimary :
    ∀ (rU1 : Pallas.RelaxedR1CSInstance) (rW1 : RelaxedR1CSWitness VestaFp)
      (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp) (u1 : CycleR1CSInstance 2 4 PallasFp)
      (commT1 : CurvePoint PallasFp),
      Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary rU1 rW1 = true →
      onCurve Lurk.Pallas.b u1.commW → onCurve Lurk.Pallas.b commT1 →
      (∀ j (hj : j < 2), limbsBounded 64 u1.x[j] ∧ limbsToNat 64 u1.x[j] < Pasta.q) →
      (CycleRunningValid Lurk.Pallas.b 64 U1 →
        rU1.toCycleInstance = secondaryNIFSFold pp.digest.secondary U1 u1 commT1) →
      { res : Pallas.RelaxedR1CSInstance × RelaxedR1CSWitness VestaFp × R1CSWitness VestaFp //
        res.1.toCycleInstance = U1 ∧ res.1.commW.isOnCurve = true ∧ res.1.commE.isOnCurve = true ∧
        res.1.x.size = 2 ∧ res.1.u.toNat < Pasta.p ∧
        Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary res.1 res.2.1 = true ∧
        Pallas.isSat pp.shapePrimary pp.ckPrimary (Pallas.R1CSInstance.ofCycleInstance u1) res.2.2 = true }
  extractSecondary :
    ∀ (rU2 : Vesta.RelaxedR1CSInstance) (rW2 : RelaxedR1CSWitness PallasFp)
      (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp) (u2 : CycleR1CSInstance 2 4 VestaFp)
      (commT2 : CurvePoint VestaFp),
      Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary rU2 rW2 = true →
      onCurve Lurk.Vesta.b u2.commW → onCurve Lurk.Vesta.b commT2 →
      (∀ j (hj : j < 2), limbsBounded 64 u2.x[j] ∧ limbsToNat 64 u2.x[j] < Pasta.p) →
      (CycleRunningValid Lurk.Vesta.b 64 U2 →
        rU2.toCycleInstance = primaryNIFSFold pp.digest.primary U2 u2 commT2) →
      { res : Vesta.RelaxedR1CSInstance × RelaxedR1CSWitness PallasFp × R1CSWitness PallasFp //
        res.1.toCycleInstance = U2 ∧ res.1.commW.isOnCurve = true ∧ res.1.commE.isOnCurve = true ∧
        res.1.x.size = 2 ∧
        Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary res.1 res.2.1 = true ∧
        Vesta.isSat pp.shapeSecondary pp.ckSecondary (Vesta.R1CSInstance.ofCycleInstance u2) res.2.2 = true }

/-- Scoped single-step padded NIFS witness extractor for `PublicParams` (`AUD-40`):
exact padded analogue of `NIFSExtractor pp` using length-`shape.ipaKeySize` commitment openings. -/
structure CompressedNIFSExtractor {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH) where
  extractPrimary :
    ∀ (rU1 : Pallas.RelaxedR1CSInstance) (rW1 : RelaxedR1CSWitness VestaFp)
      (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp) (u1 : CycleR1CSInstance 2 4 PallasFp)
      (commT1 : CurvePoint PallasFp),
      Pallas.isSatRelaxedPadded pp.shapePrimary pp.ckPrimary rU1 rW1 →
      onCurve Lurk.Pallas.b u1.commW → onCurve Lurk.Pallas.b commT1 →
      (∀ j (hj : j < 2), limbsBounded 64 u1.x[j] ∧ limbsToNat 64 u1.x[j] < Pasta.q) →
      (CycleRunningValid Lurk.Pallas.b 64 U1 →
        rU1.toCycleInstance = secondaryNIFSFold pp.digest.secondary U1 u1 commT1) →
      { res : Pallas.RelaxedR1CSInstance × RelaxedR1CSWitness VestaFp × R1CSWitness VestaFp //
        res.1.toCycleInstance = U1 ∧ res.1.commW.isOnCurve = true ∧ res.1.commE.isOnCurve = true ∧
        res.1.x.size = 2 ∧ res.1.u.toNat < Pasta.p ∧
        Pallas.isSatRelaxedPadded pp.shapePrimary pp.ckPrimary res.1 res.2.1 ∧
        Pallas.isSatPadded pp.shapePrimary pp.ckPrimary (Pallas.R1CSInstance.ofCycleInstance u1) res.2.2 }
  extractSecondary :
    ∀ (rU2 : Vesta.RelaxedR1CSInstance) (rW2 : RelaxedR1CSWitness PallasFp)
      (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp) (u2 : CycleR1CSInstance 2 4 VestaFp)
      (commT2 : CurvePoint VestaFp),
      Vesta.isSatRelaxedPadded pp.shapeSecondary pp.ckSecondary rU2 rW2 →
      onCurve Lurk.Vesta.b u2.commW → onCurve Lurk.Vesta.b commT2 →
      (∀ j (hj : j < 2), limbsBounded 64 u2.x[j] ∧ limbsToNat 64 u2.x[j] < Pasta.p) →
      (CycleRunningValid Lurk.Vesta.b 64 U2 →
        rU2.toCycleInstance = primaryNIFSFold pp.digest.primary U2 u2 commT2) →
      { res : Vesta.RelaxedR1CSInstance × RelaxedR1CSWitness PallasFp × R1CSWitness PallasFp //
        res.1.toCycleInstance = U2 ∧ res.1.commW.isOnCurve = true ∧ res.1.commE.isOnCurve = true ∧
        res.1.x.size = 2 ∧
        Vesta.isSatRelaxedPadded pp.shapeSecondary pp.ckSecondary res.1 res.2.1 ∧
        Vesta.isSatPadded pp.shapeSecondary pp.ckSecondary (Vesta.R1CSInstance.ofCycleInstance u2) res.2.2 }

/-- Constructive outcome of unwinding an accepting `numSteps`-step `RecursiveSNARK`. -/
inductive SoundnessOutcome {arity : Nat}
    (post : Vector VestaFp arity → Vector VestaFp arity → Prop)
    (numSteps : Nat) (z0 zi : Vector VestaFp arity) : Type where
  | valid (chain : StepChain post numSteps z0 zi)
  | primaryCollision (stepIdx : Nat) (hstep : 1 ≤ stepIdx ∧ stepIdx ≤ numSteps)
      (expected extracted : IVCStateHashInput arity 2 4 VestaFp)
      (hcoll : PrimaryHashCollision expected extracted)
  | secondaryCollision (stepIdx : Nat) (hstep : 1 ≤ stepIdx ∧ stepIdx ≤ numSteps)
      (expected extracted : IVCStateHashInput 0 2 4 PallasFp)
      (hcoll : SecondaryHashCollision expected extracted)

/-- Intermediate unwinding outcome producing `ImpliesStepChain` before applying `hPre0` / `hPrePres`. -/
inductive UnwindOutcome {arity : Nat}
    (pre : Vector VestaFp arity → Prop) (post : Vector VestaFp arity → Vector VestaFp arity → Prop)
    (k : Nat) (z0 zi : Vector VestaFp arity) : Type where
  | valid (chain : ImpliesStepChain pre post k z0 zi)
  | primaryCollision (stepIdx : Nat) (hstep : 1 ≤ stepIdx ∧ stepIdx ≤ k)
      (expected extracted : IVCStateHashInput arity 2 4 VestaFp)
      (hcoll : PrimaryHashCollision expected extracted)
  | secondaryCollision (stepIdx : Nat) (hstep : 1 ≤ stepIdx ∧ stepIdx ≤ k)
      (expected extracted : IVCStateHashInput 0 2 4 PallasFp)
      (hcoll : SecondaryHashCollision expected extracted)

/-- Generic state carried across each backward unwinding step `k → k - 1` (`D87`). -/
private structure UnwindStateGeneric {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH)
    (Sat1 : Pallas.RelaxedR1CSInstance → RelaxedR1CSWitness VestaFp → Prop)
    (Sat2 : Vesta.RelaxedR1CSInstance → RelaxedR1CSWitness PallasFp → Prop)
    (SatStd2 : Vesta.R1CSInstance → R1CSWitness PallasFp → Prop)
    (k : Nat) (z0 zi : Vector VestaFp arity) : Type where
  rU1 : Pallas.RelaxedR1CSInstance
  rW1 : RelaxedR1CSWitness VestaFp
  rU2 : Vesta.RelaxedR1CSInstance
  rW2 : RelaxedR1CSWitness PallasFp
  l_u2 : Vesta.R1CSInstance
  l_w2 : R1CSWitness PallasFp
  ri1 : VestaFp
  ri2 : PallasFp
  rU1_x_size : rU1.x.size = 2
  rU2_x_size : rU2.x.size = 2
  l_u2_x_size : l_u2.x.size = 2
  rU1_u_lt : rU1.u.toNat < Pasta.p
  rU1_onW : rU1.commW.isOnCurve = true
  rU1_onE : rU1.commE.isOnCurve = true
  rU2_onW : rU2.commW.isOnCurve = true
  rU2_onE : rU2.commE.isOnCurve = true
  l_u2_onW : l_u2.commW.isOnCurve = true
  hash_primary : (l_u2.x.getD 0 0).toNat =
    (ivcHashPrimary pp.digest.primary k z0 zi rU2.toCycleInstance ri1).toNat
  hash_secondary : l_u2.x.getD 1 0 =
    ivcHashSecondary pp.digest.secondary k rU1.toCycleInstance ri2
  sat_rU1 : Sat1 rU1 rW1
  sat_rU2 : Sat2 rU2 rW2
  sat_l_u2 : SatStd2 l_u2 l_w2

private theorem pallas_ofCycleInstance_r1cs_x_size (u : CycleR1CSInstance 2 4 PallasFp) :
    (Pallas.R1CSInstance.ofCycleInstance u).x.size = 2 := by simp [Pallas.R1CSInstance.ofCycleInstance]

private theorem pallas_ofCycleInstance_r1cs_x_getD {u : CycleR1CSInstance 2 4 PallasFp}
    {j : Nat} (hj : j < 2) :
    (Pallas.R1CSInstance.ofCycleInstance u).x.getD j 0 = VestaFp.ofNat (limbsToNat 64 u.x[j]) := by
  rw [getD_of_lt_ivc _ _ (by simpa [pallas_ofCycleInstance_r1cs_x_size] using hj)]
  simp [Pallas.R1CSInstance.ofCycleInstance]

private theorem vesta_ofCycleInstance_r1cs_x_size (u : CycleR1CSInstance 2 4 VestaFp) :
    (Vesta.R1CSInstance.ofCycleInstance u).x.size = 2 := by simp [Vesta.R1CSInstance.ofCycleInstance]

private theorem vesta_ofCycleInstance_r1cs_x_getD {u : CycleR1CSInstance 2 4 VestaFp}
    {j : Nat} (hj : j < 2) :
    (Vesta.R1CSInstance.ofCycleInstance u).x.getD j 0 = PallasFp.ofNat (limbsToNat 64 u.x[j]) := by
  rw [getD_of_lt_ivc _ _ (by simpa [vesta_ofCycleInstance_r1cs_x_size] using hj)]
  simp [Vesta.R1CSInstance.ofCycleInstance]

private theorem r1cs_isSat_of_satConstraints {F : Type} [FieldModel F] {H : Type}
    {shape : R1CSShape F} {c : Compiled F H} (hsh : shape = R1CSShape.ofCompiled c)
    {w x : Array F} (hsat : shape.SatConstraints w x) :
    w.size = c.shape.numAux ∧ c.shape.isSat (R1CS.assemble w x) = true := by
  have ⟨hwf, hW, hX, _⟩ := hsat
  have hr := (isSatConstraints_iff_r1cs_isSat _ _ _ hwf hW hX).mp ((isSatConstraints_eq_true_iff ..).mpr hsat)
  rw [hsh] at hW hr; exact ⟨hW, hr⟩

private noncomputable def unex {α : Type} {P : α → Prop} (h : ∃ x, P x) : { x : α // P x } :=
  Classical.indefiniteDescription P h

private structure GenericNIFSExtractor {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH)
    (Sat1 : Pallas.RelaxedR1CSInstance → RelaxedR1CSWitness VestaFp → Prop)
    (SatStd1 : Pallas.R1CSInstance → R1CSWitness VestaFp → Prop)
    (Sat2 : Vesta.RelaxedR1CSInstance → RelaxedR1CSWitness PallasFp → Prop)
    (SatStd2 : Vesta.R1CSInstance → R1CSWitness PallasFp → Prop) where
  primSat : ∀ u w, SatStd1 u w → pp.shapePrimary.SatConstraints (w.W.extract 0 pp.shapePrimary.numAux) u.x
  secSat : ∀ u w, SatStd2 u w → pp.shapeSecondary.SatConstraints (w.W.extract 0 pp.shapeSecondary.numAux) u.x
  extractPrim :
    ∀ (rU1 : Pallas.RelaxedR1CSInstance) (rW1 : RelaxedR1CSWitness VestaFp)
      (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp) (u1 : CycleR1CSInstance 2 4 PallasFp) (commT1 : CurvePoint PallasFp),
      Sat1 rU1 rW1 → onCurve Lurk.Pallas.b u1.commW → onCurve Lurk.Pallas.b commT1 →
      (∀ j (hj : j < 2), limbsBounded 64 u1.x[j] ∧ limbsToNat 64 u1.x[j] < Pasta.q) →
      (CycleRunningValid Lurk.Pallas.b 64 U1 → rU1.toCycleInstance = secondaryNIFSFold pp.digest.secondary U1 u1 commT1) →
      { res : Pallas.RelaxedR1CSInstance × RelaxedR1CSWitness VestaFp × R1CSWitness VestaFp //
        res.1.toCycleInstance = U1 ∧ res.1.commW.isOnCurve = true ∧ res.1.commE.isOnCurve = true ∧
        res.1.x.size = 2 ∧ res.1.u.toNat < Pasta.p ∧
        Sat1 res.1 res.2.1 ∧ SatStd1 (Pallas.R1CSInstance.ofCycleInstance u1) res.2.2 }
  extractSec :
    ∀ (rU2 : Vesta.RelaxedR1CSInstance) (rW2 : RelaxedR1CSWitness PallasFp)
      (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp) (u2 : CycleR1CSInstance 2 4 VestaFp) (commT2 : CurvePoint VestaFp),
      Sat2 rU2 rW2 → onCurve Lurk.Vesta.b u2.commW → onCurve Lurk.Vesta.b commT2 →
      (∀ j (hj : j < 2), limbsBounded 64 u2.x[j] ∧ limbsToNat 64 u2.x[j] < Pasta.p) →
      (CycleRunningValid Lurk.Vesta.b 64 U2 → rU2.toCycleInstance = primaryNIFSFold pp.digest.primary U2 u2 commT2) →
      { res : Vesta.RelaxedR1CSInstance × RelaxedR1CSWitness PallasFp × R1CSWitness PallasFp //
        res.1.toCycleInstance = U2 ∧ res.1.commW.isOnCurve = true ∧ res.1.commE.isOnCurve = true ∧
        res.1.x.size = 2 ∧ Sat2 res.1 res.2.1 ∧ SatStd2 (Vesta.R1CSInstance.ofCycleInstance u2) res.2.2 }

/-- Unified backward unwinding of a verified `UnwindStateGeneric` at step `m + 1` (`1 ≤ m + 1 < Pasta.p`) down to step `0` (`D87`). -/
private noncomputable def unwindIVCGeneric {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH} {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH} (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    {Sat1 : Pallas.RelaxedR1CSInstance → RelaxedR1CSWitness VestaFp → Prop}
    {SatStd1 : Pallas.R1CSInstance → R1CSWitness VestaFp → Prop}
    {Sat2 : Vesta.RelaxedR1CSInstance → RelaxedR1CSWitness PallasFp → Prop}
    {SatStd2 : Vesta.R1CSInstance → R1CSWitness PallasFp → Prop}
    (gext : GenericNIFSExtractor pp Sat1 SatStd1 Sat2 SatStd2) :
    ∀ (m : Nat) (_hltP : m + 1 < Pasta.p) {z0 zi : Vector VestaFp arity},
      UnwindStateGeneric pp Sat1 Sat2 SatStd2 (m + 1) z0 zi →
      UnwindOutcome stepSpec.pre stepSpec.post (m + 1) z0 zi
  | m, _hltP, z0, zi, st => by
    obtain ⟨hsecAux, hsecR1CS⟩ := r1cs_isSat_of_satConstraints hComp.shapeSec (gext.secSat st.l_u2 st.l_w2 st.sat_l_u2)
    have hsecProp := compileSecondaryAugmented_sound_raw hComp.secComp hsecAux st.l_u2_x_size hsecR1CS
    let ⟨ppDigS, hS⟩ := unex hsecProp; let ⟨iS, hS⟩ := unex hS; let ⟨U1_cyc, hS⟩ := unex hS
    let ⟨u1_cyc, hS⟩ := unex hS; let ⟨commT1_cyc, hS⟩ := unex hS; let ⟨riS, hS⟩ := unex hS
    let ⟨rNextS, hS⟩ := unex hS; let ⟨U1Next_cyc, hS⟩ := unex hS
    let secExp : IVCStateHashInput 0 2 4 PallasFp := ⟨pp.digest.secondary, PallasFp.ofNat (m + 1), #v[], #v[], st.rU1.toCycleInstance, st.ri2⟩
    let secExt : IVCStateHashInput 0 2 4 PallasFp := ⟨ppDigS, iS + 1, #v[], #v[], U1Next_cyc, rNextS⟩
    have hsecHashEq : secondaryIVCHashVal secExp = secondaryIVCHashVal secExt := by
      have h1 : (PubShape.decodePub (T := Vec 2) st.l_u2.x 0)[1] = st.l_u2.x.getD 1 0 := by rw [decodePub_vec2_eq]; rfl
      exact st.hash_secondary.symm.trans (by rw [← h1]; exact hS.2.2.2.2.2.2)
    by_cases hsecEq : secExp = secExt
    · have hppS : ppDigS = pp.digest.secondary := (congrArg IVCStateHashInput.ppDigest hsecEq).symm
      have hiS_eq : iS = PallasFp.ofNat m :=
        add_right_cancel ((congrArg IVCStateHashInput.i hsecEq).symm.trans (fp_ofNat_add_one (F := PallasFp) m).symm)
      have hU1Next : U1Next_cyc = st.rU1.toCycleInstance := (congrArg IVCStateHashInput.U hsecEq).symm
      rcases gext.extractPrim st.rU1 st.rW1 U1_cyc u1_cyc commT1_cyc st.sat_rU1 hS.2.2.1.1 hS.2.2.1.2 hS.2.2.2.1
          (fun hv => by rw [← hU1Next, ← hppS]; exact (hS.2.2.2.2.1 hv).1) with
        ⟨⟨U1_prev, W1_prev, w1_fresh⟩, hExtP⟩
      let u1_nat := Pallas.R1CSInstance.ofCycleInstance u1_cyc
      obtain ⟨hprimAux, hprimR1CS⟩ :=
        r1cs_isSat_of_satConstraints hComp.shapePrim (gext.primSat u1_nat w1_fresh hExtP.2.2.2.2.2.2)
      have hprimProp := compilePrimaryAugmented_sound_raw hStep hComp.primComp hprimAux
        (pallas_ofCycleInstance_r1cs_x_size u1_cyc) hprimR1CS
      let ⟨ppDigP, hP⟩ := unex hprimProp; let ⟨iP, hP⟩ := unex hP; let ⟨z0P, hP⟩ := unex hP
      let ⟨ziP, hP⟩ := unex hP; let ⟨U2_cyc, hP⟩ := unex hP; let ⟨u2_cyc, hP⟩ := unex hP
      let ⟨commT2_cyc, hP⟩ := unex hP; let ⟨riP, hP⟩ := unex hP; let ⟨rNextP, hP⟩ := unex hP
      let ⟨U2Next_cyc, hP⟩ := unex hP; let ⟨zNextP, hP⟩ := unex hP
      let primExp : IVCStateHashInput arity 2 4 VestaFp := ⟨pp.digest.primary, VestaFp.ofNat (m + 1), z0, zi, st.rU2.toCycleInstance, st.ri1⟩
      let primExt : IVCStateHashInput arity 2 4 VestaFp := ⟨ppDigP, iP + 1, z0P, zNextP, U2Next_cyc, rNextP⟩
      have hprimHashEq : primaryIVCHashVal primExp = primaryIVCHashVal primExt := by
        have hS0 : (PubShape.decodePub (T := Vec 2) st.l_u2.x 0)[0] = st.l_u2.x.getD 0 0 := by rw [decodePub_vec2_eq]; rfl
        have hP0 : (PubShape.decodePub (T := Vec 2) u1_nat.x 0)[0] = u1_nat.x.getD 0 0 := by rw [decodePub_vec2_eq]; rfl
        have hu1x0_nat : (u1_nat.x.getD 0 0).toNat = (st.l_u2.x.getD 0 0).toNat := by
          rw [pallas_ofCycleInstance_r1cs_x_getD (j := 0) (by omega), VestaFp.toNat_natCast,
            Nat.mod_eq_of_lt (hS.2.2.2.1 0 (by omega)).2, hS.2.2.2.2.2.1.2.2, hS0]
        exact (FieldModel.toNat_injective (F := VestaFp) (hu1x0_nat.trans st.hash_primary)).symm.trans
          (by rw [← hP0]; exact hP.2.2.2.2.2.2)
      by_cases hprimEq : primExp = primExt
      · have hppP : ppDigP = pp.digest.primary := (congrArg IVCStateHashInput.ppDigest hprimEq).symm
        have hiP_eq : iP = VestaFp.ofNat m :=
          add_right_cancel ((congrArg IVCStateHashInput.i hprimEq).symm.trans (fp_ofNat_add_one (F := VestaFp) m).symm)
        have hz0P : z0P = z0 := (congrArg IVCStateHashInput.z0 hprimEq).symm
        have hzNextP : zNextP = zi := (congrArg IVCStateHashInput.zi hprimEq).symm
        have hU2Next : U2Next_cyc = st.rU2.toCycleInstance := (congrArg IVCStateHashInput.U hprimEq).symm
        have hstepPost : stepSpec.pre ziP → stepSpec.post ziP zi := hzNextP ▸ hP.2.2.2.2.2.1
        match m with
        | 0 =>
          have hzi_eq_z0 : ziP = z0 := (hP.1 (by rw [hiP_eq]; exact Nat.cast_zero)).1.trans hz0P
          exact .valid (ImpliesStepChain.succ (ImpliesStepChain.zero z0) (hzi_eq_z0 ▸ hstepPost))
        | m' + 1 =>
          have hltP' : m' + 1 < Pasta.p := by omega
          have hiP_ne : iP ≠ 0 := by rw [hiP_eq]; exact fp_ofNat_ne_zero (F := VestaFp) (by omega) (lt_trans hltP' pasta_p_lt_vesta_modulus)
          have hiS_ne : iS ≠ 0 := by rw [hiS_eq]; exact fp_ofNat_ne_zero (F := PallasFp) (by omega) hltP'
          rcases gext.extractSec st.rU2 st.rW2 U2_cyc u2_cyc commT2_cyc st.sat_rU2 hP.2.2.1.1 hP.2.2.1.2 hP.2.2.2.1
              (fun hv => by rw [← hU2Next, ← hppP]; exact (hP.2.2.2.2.1 hiP_ne hv).1) with
            ⟨⟨U2_prev, W2_prev, w2_prev⟩, hExtS⟩
          let u2_nat := Vesta.R1CSInstance.ofCycleInstance u2_cyc
          have hhash1_prev : (u2_nat.x.getD 0 0).toNat =
              (ivcHashPrimary pp.digest.primary (m' + 1) z0 ziP U2_prev.toCycleInstance riP).toNat := by
            rw [vesta_ofCycleInstance_r1cs_x_getD (j := 0) (by omega), PallasFp.toNat_natCast,
              Nat.mod_eq_of_lt (hP.2.2.2.1 0 (by omega)).2, (hP.2.1 hiP_ne).1, hppP, hiP_eq, hz0P, hExtS.1]
            exact (primaryIVCHashOut_props ..).2.1
          have hhash2_prev : u2_nat.x.getD 1 0 = ivcHashSecondary pp.digest.secondary (m' + 1) U1_prev.toCycleInstance riS := by
            apply FieldModel.toNat_injective (F := PallasFp); change (u2_nat.x.getD 1 0).toNat = _
            have hP1 : (PubShape.decodePub (T := Vec 2) u1_nat.x 0)[1] = u1_nat.x.getD 1 0 := by rw [decodePub_vec2_eq]; rfl
            rw [vesta_ofCycleInstance_r1cs_x_getD (j := 1) (by omega), PallasFp.toNat_natCast,
              Nat.mod_eq_of_lt (hP.2.2.2.1 1 (by omega)).2, ← (hP.2.1 hiP_ne).2.2, hP1,
              pallas_ofCycleInstance_r1cs_x_getD (j := 1) (by omega), VestaFp.toNat_natCast,
              Nat.mod_eq_of_lt (hS.2.2.2.1 1 (by omega)).2, hS.2.1 hiS_ne, hppS, hiS_eq, hExtP.1]
            exact (secondaryIVCHashOut_props ..).2.1
          match unwindIVCGeneric hComp hStep gext m' hltP' {
              rU1 := U1_prev, rW1 := W1_prev, rU2 := U2_prev, rW2 := W2_prev, l_u2 := u2_nat, l_w2 := w2_prev,
              ri1 := riP, ri2 := riS, rU1_x_size := hExtP.2.2.2.1, rU2_x_size := hExtS.2.2.2.1,
              l_u2_x_size := vesta_ofCycleInstance_r1cs_x_size u2_cyc, rU1_u_lt := hExtP.2.2.2.2.1,
              rU1_onW := hExtP.2.1, rU1_onE := hExtP.2.2.1, rU2_onW := hExtS.2.1, rU2_onE := hExtS.2.2.1,
              l_u2_onW := Lurk.Vesta.Affine.isOnCurve_ofCurvePoint hP.2.2.1.1,
              hash_primary := hhash1_prev, hash_secondary := hhash2_prev,
              sat_rU1 := hExtP.2.2.2.2.2.1, sat_rU2 := hExtS.2.2.2.2.1, sat_l_u2 := hExtS.2.2.2.2.2 } with
          | .valid hPrevChain => exact .valid (ImpliesStepChain.succ hPrevChain hstepPost)
          | .primaryCollision idx hidx a b hcoll => exact .primaryCollision idx ⟨hidx.1, Nat.le_succ_of_le hidx.2⟩ a b hcoll
          | .secondaryCollision idx hidx a b hcoll => exact .secondaryCollision idx ⟨hidx.1, Nat.le_succ_of_le hidx.2⟩ a b hcoll
      · exact .primaryCollision (m + 1) ⟨by omega, le_refl _⟩ primExp primExt ⟨hprimEq, hprimHashEq⟩
    · exact .secondaryCollision (m + 1) ⟨by omega, le_refl _⟩ secExp secExt ⟨hsecEq, hsecHashEq⟩

private noncomputable def unwind_to_soundness {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    {Sat1 : Pallas.RelaxedR1CSInstance → RelaxedR1CSWitness VestaFp → Prop}
    {SatStd1 : Pallas.R1CSInstance → R1CSWitness VestaFp → Prop}
    {Sat2 : Vesta.RelaxedR1CSInstance → RelaxedR1CSWitness PallasFp → Prop}
    {SatStd2 : Vesta.R1CSInstance → R1CSWitness PallasFp → Prop}
    (gext : GenericNIFSExtractor pp Sat1 SatStd1 Sat2 SatStd2)
    {numSteps : Nat} {z0 zi : Vector VestaFp arity}
    (hpos : 0 < numSteps) (hnw : numSteps * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (initSt : UnwindStateGeneric pp Sat1 Sat2 SatStd2 numSteps z0 zi)
    (hPre0 : stepSpec.pre z0)
    (hPrePres : ∀ z z', stepSpec.pre z → stepSpec.post z z' → stepSpec.pre z') :
    SoundnessOutcome stepSpec.post numSteps z0 zi := by
  cases hnum : numSteps with
  | zero => exact absurd hnum (Nat.ne_of_gt hpos)
  | succ m =>
    subst hnum
    have hltP : m + 1 < Pasta.p :=
      lt_of_lt_of_le (lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left (m + 1) Nat.one_le_two_pow) hnw)
        (Nat.min_le_left _ _)
    match unwindIVCGeneric hComp hStep gext m hltP initSt with
    | .valid hChain => exact .valid (hChain.toStepChain hPre0 hPrePres).1
    | .primaryCollision idx hidx a b hcoll => exact .primaryCollision idx hidx a b hcoll
    | .secondaryCollision idx hidx a b hcoll => exact .secondaryCollision idx hidx a b hcoll

end Lurk.Nova

end

public section

namespace Lurk.Nova.RecursiveSNARK

open Lurk

/-- **Constructive inductive algebraic soundness of `RecursiveSNARK.verify`** (thin specialization
of `unwindIVCGeneric` to unpadded IVC satisfaction). -/
noncomputable def verify_sound {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (ext : NIFSExtractor pp)
    {snark : RecursiveSNARK arity} {numSteps : Nat} {z0 zi : Vector VestaFp arity}
    (hver : verify pp snark numSteps z0 = .ok zi)
    (hPre0 : stepSpec.pre z0)
    (hPrePres : ∀ z z', stepSpec.pre z → stepSpec.post z z' → stepSpec.pre z') :
    SoundnessOutcome stepSpec.post numSteps z0 zi := by
  have ⟨hvp, hzi⟩ := (verify_eq_ok_iff pp snark numSteps z0 zi).mp hver
  subst hzi
  exact unwind_to_soundness hComp hStep
    ({ primSat := fun u w hs => by have h := ((Pallas.isSat_eq_true_iff ..).mp hs).2.1; rwa [extract_zero_of_size_eq w.W h.2.1],
       secSat := fun u w hs => by have h := ((Vesta.isSat_eq_true_iff ..).mp hs).2.1; rwa [extract_zero_of_size_eq w.W h.2.1],
       extractPrim := ext.extractPrimary, extractSec := ext.extractSecondary } :
      GenericNIFSExtractor pp
        (fun U W => Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary U W = true)
        (fun u w => Pallas.isSat pp.shapePrimary pp.ckPrimary u w = true)
        (fun U W => Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary U W = true)
        (fun u w => Vesta.isSat pp.shapeSecondary pp.ckSecondary u w = true))
    hvp.step_pos hvp.noWrap
    { rU1 := snark.rU1, rW1 := snark.rW1, rU2 := snark.rU2, rW2 := snark.rW2,
      l_u2 := snark.l_u2, l_w2 := snark.l_w2, ri1 := snark.ri1, ri2 := snark.ri2,
      rU1_x_size := hvp.rU1_x_size, rU2_x_size := hvp.rU2_x_size, l_u2_x_size := hvp.l_u2_x_size,
      rU1_u_lt := hvp.rU1_u_lt, rU1_onW := hvp.rU1_commW_onCurve, rU1_onE := hvp.rU1_commE_onCurve,
      rU2_onW := hvp.rU2_commW_onCurve, rU2_onE := hvp.rU2_commE_onCurve, l_u2_onW := hvp.l_u2_commW_onCurve,
      hash_primary := hvp.hash_primary, hash_secondary := hvp.hash_secondary,
      sat_rU1 := hvp.sat_rU1, sat_rU2 := hvp.sat_rU2, sat_l_u2 := hvp.sat_l_u2 }
    hPre0 hPrePres

/-- **Constructive inductive algebraic soundness of `RecursiveSNARK.verifyChecked`**. -/
noncomputable def verifyChecked_sound {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (ext : NIFSExtractor pp)
    {snark : RecursiveSNARK arity} {numSteps : Nat} {z0 zi : Vector VestaFp arity}
    (hver : verifyChecked pp snark numSteps z0 = .ok zi)
    (hPre0 : stepSpec.pre z0)
    (hPrePres : ∀ z z', stepSpec.pre z → stepSpec.post z z' → stepSpec.pre z') :
    SoundnessOutcome stepSpec.post numSteps z0 zi := by
  have ⟨_, hvp, hzi⟩ := (verifyChecked_eq_ok_iff pp snark numSteps z0 zi).mp hver
  exact verify_sound hComp hStep ext ((verify_eq_ok_iff ..).mpr ⟨hvp, hzi⟩) hPre0 hPrePres

end Lurk.Nova.RecursiveSNARK

namespace Lurk.Nova

/-- **Constructive padded IVC soundness unwinding (`AUD-40`)** (thin specialization of
`unwindIVCGeneric` to length-`ipaKeySize` padded openings `isSatRelaxedPadded` / `isSatPadded`). -/
noncomputable def unwindIVCPadded_sound {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (ext : CompressedNIFSExtractor pp)
    {numSteps : Nat} {z0 zi : Vector VestaFp arity}
    {rU1 : Pallas.RelaxedR1CSInstance} {rW1 : RelaxedR1CSWitness VestaFp}
    {rU2 : Vesta.RelaxedR1CSInstance} {rW2 : RelaxedR1CSWitness PallasFp}
    {l_u2 : Vesta.R1CSInstance} {l_w2 : R1CSWitness PallasFp}
    {ri1 : VestaFp} {ri2 : PallasFp}
    (hpos : 0 < numSteps)
    (hnw : numSteps * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (hlx : l_u2.x.size = 2) (hr1x : rU1.x.size = 2) (hr2x : rU2.x.size = 2)
    (hr1u : rU1.u.toNat < Pasta.p)
    (hcW1 : rU1.commW.isOnCurve = true) (hcE1 : rU1.commE.isOnCurve = true)
    (hcW2 : rU2.commW.isOnCurve = true) (hcE2 : rU2.commE.isOnCurve = true)
    (hcL2 : l_u2.commW.isOnCurve = true)
    (hh1 : (l_u2.x.getD 0 0).toNat =
      (ivcHashPrimary pp.digest.primary numSteps z0 zi rU2.toCycleInstance ri1).toNat)
    (hh2 : l_u2.x.getD 1 0 =
      ivcHashSecondary pp.digest.secondary numSteps rU1.toCycleInstance ri2)
    (hs1 : Pallas.isSatRelaxedPadded pp.shapePrimary pp.ckPrimary rU1 rW1)
    (hs2 : Vesta.isSatRelaxedPadded pp.shapeSecondary pp.ckSecondary rU2 rW2)
    (hs3 : Vesta.isSatPadded pp.shapeSecondary pp.ckSecondary l_u2 l_w2)
    (hPre0 : stepSpec.pre z0)
    (hPrePres : ∀ z z', stepSpec.pre z → stepSpec.post z z' → stepSpec.pre z') :
    SoundnessOutcome stepSpec.post numSteps z0 zi :=
  unwind_to_soundness hComp hStep
    ({ primSat := fun _ _ hs => hs.2.2.2.1, secSat := fun _ _ hs => hs.2.2.2.1,
       extractPrim := ext.extractPrimary, extractSec := ext.extractSecondary } :
      GenericNIFSExtractor pp
        (Pallas.isSatRelaxedPadded pp.shapePrimary pp.ckPrimary)
        (Pallas.isSatPadded pp.shapePrimary pp.ckPrimary)
        (Vesta.isSatRelaxedPadded pp.shapeSecondary pp.ckSecondary)
        (Vesta.isSatPadded pp.shapeSecondary pp.ckSecondary))
    hpos hnw
    { rU1, rW1, rU2, rW2, l_u2, l_w2, ri1, ri2,
      rU1_x_size := hr1x, rU2_x_size := hr2x, l_u2_x_size := hlx,
      rU1_u_lt := hr1u, rU1_onW := hcW1, rU1_onE := hcE1,
      rU2_onW := hcW2, rU2_onE := hcE2, l_u2_onW := hcL2,
      hash_primary := hh1, hash_secondary := hh2,
      sat_rU1 := hs1, sat_rU2 := hs2, sat_l_u2 := hs3 }
    hPre0 hPrePres

end Lurk.Nova

end
