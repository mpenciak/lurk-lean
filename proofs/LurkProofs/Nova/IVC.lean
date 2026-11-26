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

1. **`PublicParams` specifications**:
   - `PublicParams.isValid_eq_true_iff`, `PublicParams.fromComponents_spec`,
     `PublicParams.setupWithAdvice_compiled` (certifying that `setupWithAdvice` on any
     `LawfulStepCircuit` produces `CompiledPublicParams step pp`), and `PublicParams.evalStep_post`.
2. **`RecursiveSNARK.verify` and `verifyChecked` exact specifications**:
   - `IVCVerifyProp`, `RecursiveSNARK.verify_eq_ok_iff`, and `RecursiveSNARK.verifyChecked_eq_ok_iff`.
3. **End-to-end multi-step `RecursiveSNARK` completeness**:
   - Under `CompiledPublicParams step pp`, `LawfulStepCircuit step stepSpec`,
     `Pallas.PedersenHomomorphic pp.ckPrimary`, `Vesta.PedersenHomomorphic pp.ckSecondary`, and
     the `AUD-20` / `D39` step-count bound `numSteps * 2 ^ 128 < min(Pasta.p, Pasta.q)`, proves
     the shared `ExactHonestStep` completeness core (`D78`, without requiring `StepDeterministic`):
     - `RecursiveSNARK.init_complete_exact` (base step `0 → 1`),
     - `RecursiveSNARK.step_complete_exact` (recursive step `k → k + 1`),
     - `RecursiveSNARK.proveSteps_complete_exact` (arbitrary `numSteps ≥ 1` multi-step induction),
     and derives the `StepDeterministic` corollaries `RecursiveSNARK.init_complete`,
     `RecursiveSNARK.step_complete`, and `RecursiveSNARK.proveSteps_complete`,
     establishing `IVCInvariant` (`CycleRunningValid`, `isSatRelaxed`, D62 `ri1`/`ri2` hash chain,
     `StepChain stepSpec.post numSteps z0 snark.zi`) and both
     `RecursiveSNARK.verify pp snark numSteps z0 = .ok snark.zi` and
     `RecursiveSNARK.verifyChecked pp snark numSteps z0 = .ok snark.zi`.
4. **Inductive algebraic soundness**:
   - Defines concrete hash-collision predicates `PrimaryHashCollision` and `SecondaryHashCollision`
     over the exact `IVCStateHashInput` preimages hashed by Primary and Secondary, and a
     constructive unwinding extractor `unwindIVC` parameterized by `NIFSExtractor pp` (capturing
     the 3-challenge Fiat-Shamir rewinding extractor whose algebraic core is proved in
     `Lurk.Nova.{Pallas,Vesta}.extract_of_three_challenges`).
   - Proves `RecursiveSNARK.verify_sound` and `RecursiveSNARK.verifyChecked_sound`: any accepting
     `RecursiveSNARK` for `numSteps` steps constructively yields EITHER a full `numSteps`-step
     chain `StepChain stepSpec.post numSteps z0 zi` OR a concrete colliding `(expected, extracted)`
     preimage pair at a specific step `1 ≤ stepIdx ≤ numSteps` (avoiding vacuous Pigeonhole
     existentials).
-/

@[expose] public section

namespace Lurk.Nova

open Lurk

/-! ## Section 1: Helpers, Step Chains, and `PublicParams` Specifications -/

section Helpers

private theorem except_error_bind_ivc {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

private theorem getD_of_lt_ivc {α : Type} (a : Array α) (d : α) {i : Nat} (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, h]

private theorem two_pow_250_lt_p : 2 ^ novaHashBits < Pasta.p := by
  change 2 ^ 250 < Pasta.p; decide

private theorem two_pow_250_lt_q : 2 ^ novaHashBits < Pasta.q := by
  change 2 ^ 250 < Pasta.q; decide

private theorem two_pow_128_lt_min_pasta : 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
  change 2 ^ 128 < min Pasta.p Pasta.q; decide

private theorem min_pasta_eq_p : min Pasta.p Pasta.q = Pasta.p := by decide

private theorem encodePub_vec_eq {F : Type} {k : Nat} (v : Vector F k) :
    PubShape.encodePub (T := Vec k) v = v.toArray := by
  have hfold : ∀ (l : List F) (acc : Array F),
      l.foldl (fun a e => a.push e) acc = acc ++ l.toArray := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp [ih]
  change v.toArray.foldl (init := Array.emptyWithCapacity (k * 1))
    (fun acc elem => acc ++ #[elem]) = v.toArray
  simp only [Array.emptyWithCapacity_eq, Array.append_singleton]
  rw [← Array.foldl_toList, hfold]
  simp

private theorem encodePub_vec2_size {F : Type} (a b : F) :
    (PubShape.encodePub (T := Vec 2) #v[a, b]).size = 2 := by
  simp [PubShape.encodePub]

private theorem encodePub_vec2_getD0 {F : Type} [Zero F] (a b : F) :
    (PubShape.encodePub (T := Vec 2) #v[a, b]).getD 0 0 = a := by
  simp [PubShape.encodePub, Array.getD]

private theorem encodePub_vec2_getD1 {F : Type} [Zero F] (a b : F) :
    (PubShape.encodePub (T := Vec 2) #v[a, b]).getD 1 0 = b := by
  simp [PubShape.encodePub, Array.getD]

private theorem decodePub_vec2_eq {F : Type} [Zero F] (pub : Array F) :
    PubShape.decodePub (T := Vec 2) pub 0 = #v[pub.getD 0 0, pub.getD 1 0] := by
  refine Vector.ext fun i hi => ?_
  match i with
  | 0 => simp [PubShape.decodePub]
  | 1 => simp [PubShape.decodePub]
  | i + 2 => omega

private theorem primaryIVCHashOut_hLimbs_eq {arity : Nat} (ppDigest i : VestaFp)
    (z0 zi : Vector VestaFp arity) (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp) (r : VestaFp) :
    (primaryIVCHashOut ppDigest i z0 zi U2 r).hLimbs =
      natToLimbs (F := VestaFp) 4 64 (primaryIVCHashOut ppDigest i z0 zi U2 r).hNative.toNat := by
  unfold primaryIVCHashOut ivcStateHash ivcStateHashWith
  dsimp only
  have hlt : PrimeField.toNat
      (ivcStateHashFullWith (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params)
        ⟨ppDigest, i, z0, zi, U2, r⟩) % 2 ^ novaHashBits < Pasta.q :=
    lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) two_pow_250_lt_q
  have hnat : ((PrimeField.toNat
      (ivcStateHashFullWith (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params)
        ⟨ppDigest, i, z0, zi, U2, r⟩) % 2 ^ novaHashBits : Nat) : VestaFp).toNat =
      PrimeField.toNat
        (ivcStateHashFullWith (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params)
          ⟨ppDigest, i, z0, zi, U2, r⟩) % 2 ^ novaHashBits := by
    change (VestaFp.ofNat _).toNat = _
    rw [VestaFp.toNat_natCast, Nat.mod_eq_of_lt hlt]
  rw [hnat]

private theorem secondaryIVCHashOut_hLimbs_eq (ppDigest i : PallasFp)
    (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp) (r : PallasFp) :
    (secondaryIVCHashOut ppDigest i U1 r).hLimbs =
      natToLimbs (F := PallasFp) 4 64 (secondaryIVCHashOut ppDigest i U1 r).hNative.toNat := by
  unfold secondaryIVCHashOut ivcStateHash ivcStateHashWith
  dsimp only
  have hlt : PrimeField.toNat
      (ivcStateHashFullWith (rate := 2) (by omega) (poseidonPerm Pallas.poseidonT3Params)
        ⟨ppDigest, i, #v[], #v[], U1, r⟩) % 2 ^ novaHashBits < Pasta.p :=
    lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) two_pow_250_lt_p
  have hnat : ((PrimeField.toNat
      (ivcStateHashFullWith (rate := 2) (by omega) (poseidonPerm Pallas.poseidonT3Params)
        ⟨ppDigest, i, #v[], #v[], U1, r⟩) % 2 ^ novaHashBits : Nat) : PallasFp).toNat =
      PrimeField.toNat
        (ivcStateHashFullWith (rate := 2) (by omega) (poseidonPerm Pallas.poseidonT3Params)
          ⟨ppDigest, i, #v[], #v[], U1, r⟩) % 2 ^ novaHashBits := by
    change (PallasFp.ofNat _).toNat = _
    rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt hlt]
  rw [hnat]

private theorem vestaFp_ofNat_add_one (k : Nat) :
    VestaFp.ofNat k + (1 : VestaFp) = VestaFp.ofNat (k + 1) := by
  change ((k : Nat) : VestaFp) + ((1 : Nat) : VestaFp) = ((k + 1 : Nat) : VestaFp)
  exact (Nat.cast_add (R := VestaFp) k 1).symm

private theorem pallasFp_ofNat_add_one (k : Nat) :
    PallasFp.ofNat k + (1 : PallasFp) = PallasFp.ofNat (k + 1) := by
  change ((k : Nat) : PallasFp) + ((1 : Nat) : PallasFp) = ((k + 1 : Nat) : PallasFp)
  exact (Nat.cast_add (R := PallasFp) k 1).symm

private theorem vestaFp_ofNat_ne_zero {k : Nat} (hpos : 0 < k) (hlt : k < Pasta.q) :
    VestaFp.ofNat k ≠ (0 : VestaFp) := by
  intro h
  have hnat := congrArg VestaFp.toNat h
  have hz : (0 : VestaFp).toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
  rw [VestaFp.toNat_natCast, Nat.mod_eq_of_lt hlt, hz] at hnat
  omega

private theorem pallasFp_ofNat_ne_zero {k : Nat} (hpos : 0 < k) (hlt : k < Pasta.p) :
    PallasFp.ofNat k ≠ (0 : PallasFp) := by
  intro h
  have hnat := congrArg PallasFp.toNat h
  have hz : (0 : PallasFp).toNat = 0 := FieldModel.toNat_zero (F := PallasFp)
  rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt hlt, hz] at hnat
  omega

private theorem pallas_toCycleInstance_of_verify_eq
    {ppDigest : PallasFp} {U U' : Pallas.RelaxedR1CSInstance}
    {u : Pallas.R1CSInstance} {commT : Lurk.Pallas.Affine}
    (h : Pallas.RelaxedR1CSInstance.toCycleInstanceWith 2 U' =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Pallas.poseidonT3Params) nifsLimbWidth qLimbsPallas nifsChallBits
        (Pallas.toCycleNIFSInputWith 2 ppDigest U u commT)) :
    U'.toCycleInstance =
      secondaryNIFSFold ppDigest U.toCycleInstance u.toCycleInstance commT.toCurvePoint :=
  h

private theorem vesta_toCycleInstance_of_verify_eq
    {ppDigest : VestaFp} {U U' : Vesta.RelaxedR1CSInstance}
    {u : Vesta.R1CSInstance} {commT : Lurk.Vesta.Affine}
    (h : Vesta.RelaxedR1CSInstance.toCycleInstanceWith 2 U' =
      cycleNovaNIFSVerifyWith (rate := nifsRate) (by decide)
        (poseidonPerm Vesta.poseidonT3Params) nifsLimbWidth pLimbsVesta nifsChallBits
        (Vesta.toCycleNIFSInputWith 2 ppDigest U u commT)) :
    U'.toCycleInstance =
      primaryNIFSFold ppDigest U.toCycleInstance u.toCycleInstance commT.toCurvePoint :=
  h

private theorem pallas_commitWitness_toCycleInstance_x
    (ck : Lurk.Pallas.GeneratorParams) (w : R1CSWitness VestaFp) (x : Array VestaFp)
    (j : Nat) (hj : j < 2) :
    (Pallas.commitWitness ck w x).toCycleInstance.x[j] =
      natToLimbs (F := PallasFp) 4 64 (x.getD j 0).toNat := by
  simp [Pallas.commitWitness, Pallas.R1CSInstance.toCycleInstance,
    Pallas.R1CSInstance.toCycleInstanceWith]

private theorem natToLimbs_zero_eq_default_pallas :
    natToLimbs (F := PallasFp) 4 64 0 = defaultZeroLimbs (F := PallasFp) 4 := by
  unfold natToLimbs defaultZeroLimbs
  congr 1

private theorem ivcHashPrimary_eq_hNative {arity : Nat} (ppDigest : VestaFp) (i : Nat)
    (z0 zi : Vector VestaFp arity) (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp) (r : VestaFp) :
    ivcHashPrimary ppDigest i z0 zi U2 r =
      (primaryIVCHashOut ppDigest (VestaFp.ofNat i) z0 zi U2 r).hNative := rfl

private theorem ivcHashSecondary_eq_hNative (ppDigest : PallasFp) (i : Nat)
    (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp) (r : PallasFp) :
    ivcHashSecondary ppDigest i U1 r =
      (secondaryIVCHashOut ppDigest (PallasFp.ofNat i) U1 r).hNative := rfl

private theorem le_nextPow2 (n : Nat) : n ≤ nextPow2 n := by
  unfold nextPow2
  split_ifs with h
  · exact h
  · have hlt : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by decide) (n - 1)
    omega

private theorem except_bind_ok {ε α β : Type} (x : Except ε α) (f : α → Except ε β) {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem except_forIn_list_step_size {α : Type}
    (xs : List Nat) (init : Array α)
    (step : Nat → Array α → Except String (ForInStep (Array α)))
    (hstep : ∀ i acc s, step i acc = .ok s →
      ∃ acc', s = .yield acc' ∧ acc'.size = acc.size + 1)
    {res : Array α}
    (h : forIn (m := Except String) xs init step = .ok res) :
    res.size = init.size + xs.length := by
  induction xs generalizing init with
  | nil =>
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp
  | cons x xs ih =>
      rw [List.forIn_cons] at h
      cases hx : step x init with
      | error e =>
          simp [hx, bind, Except.bind] at h
      | ok s =>
          obtain ⟨acc', rfl, hsz⟩ := hstep x init s hx
          simp only [hx, bind, Except.bind] at h
          have hrest := ih acc' h
          simp only [hsz, List.length_cons] at hrest ⊢
          omega

private theorem forIn_list_yield_foldl {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (xs : List α) (init : β) (f : α → β → β)
    (step : α → β → m (ForInStep β))
    (hstep : ∀ a b, step a b = pure (ForInStep.yield (f a b))) :
    forIn (m := m) xs init step = pure (xs.foldl (fun b a => f a b) init) := by
  have hfun : step = fun a b => pure (ForInStep.yield (f a b)) := by
    funext a b
    exact hstep a b
  rw [hfun, List.forIn_pure_yield_eq_foldl]

private theorem except_forIn_tasks_step_sum {α : Type}
    (tasks : List (Task (Except String (Array α × ByteArray))))
    (sizes : List Nat)
    (hmatch : tasks.length = sizes.length)
    (hget : ∀ i (hi : i < tasks.length),
      ∀ p, tasks[i].get = .ok p → p.1.size = sizes[i]'(hmatch ▸ hi))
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
      | nil =>
          simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
          subst h
          simp
      | cons _ _ => simp at hmatch
  | cons t ts ih =>
      cases sizes with
      | nil => simp at hmatch
      | cons s ss =>
          rw [List.forIn_cons] at h
          cases ht : step t init with
          | error e =>
              simp [ht, bind, Except.bind] at h
          | ok st =>
              obtain ⟨p, hpget, rfl⟩ := hstep t init st ht
              simp only [ht, bind, Except.bind] at h
              have hs : p.1.size = s := hget 0 (by simp) p hpget
              have hts : ts.length = ss.length := by simpa using hmatch
              have hrest := ih ss hts (fun i hi q hq => by
                simpa using hget (i + 1) (Nat.succ_lt_succ hi) q hq)
                (init.1 ++ p.1, init.2 ++ p.2) h
              simp only [Array.size_append, hs, List.sum_cons] at hrest ⊢
              omega

private theorem generateChecked_tasks_sizes {α : Type}
    (n numChunks chunkSize : Nat)
    (mkTask : Nat → Nat → Task (Except String (Array α × ByteArray)))
    (hbody : ∀ lo hi p, lo < hi → hi ≤ n → (mkTask lo hi).get = .ok p → p.1.size = hi - lo)
    (k : Nat) :
      let tasks := (List.range' 0 k).foldl
        (fun (tasks : Array (Task (Except String (Array α × ByteArray)))) t =>
          let lo := t * chunkSize
          let hi := min n (lo + chunkSize)
          if lo < hi then tasks.push (mkTask lo hi) else tasks)
        (Array.emptyWithCapacity numChunks)
      ∃ sizes : List Nat,
        ∃ hlen : tasks.toList.length = sizes.length,
          (∀ i (hi : i < tasks.toList.length),
            ∀ p, tasks.toList[i].get = .ok p → p.1.size = sizes[i]'(hlen ▸ hi)) ∧
          sizes.sum = min n (k * chunkSize) := by
  induction k with
  | zero =>
      refine ⟨[], by simp, fun i hi => by simp at hi, by simp⟩
  | succ k ih =>
      obtain ⟨sizes, hlen, hget, hsum⟩ := ih
      rw [show List.range' 0 (k + 1) = List.range' 0 k ++ [k] from by
        rw [← List.range'_append]; simp]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only at hlen hget ⊢
      set lo := k * chunkSize
      set hi := min n (lo + chunkSize)
      have hsucc : (k + 1) * chunkSize = lo + chunkSize := by
        simp only [lo, Nat.add_mul, Nat.one_mul]
      by_cases hlt : lo < hi
      · simp only [hlt, ↓reduceIte, Array.toList_push]
        refine ⟨sizes ++ [hi - lo], by simp only [List.length_append, List.length_singleton, hlen], ?_, ?_⟩
        · intro i hi_lt p hp
          by_cases hi_old : i < sizes.length
          · have hi_t : i < _ := hlen.symm ▸ hi_old
            rw [List.getElem_append_left hi_t] at hp
            rw [List.getElem_append_left hi_old]
            exact hget i hi_t p hp
          · simp only [List.length_append, List.length_singleton] at hi_lt
            have hi_eq : i = sizes.length := by omega
            subst hi_eq
            have hi_ge : (List.foldl
                (fun (tasks : Array (Task (Except String (Array α × ByteArray)))) t =>
                  if t * chunkSize < min n (t * chunkSize + chunkSize) then
                    tasks.push (mkTask (t * chunkSize) (min n (t * chunkSize + chunkSize)))
                  else tasks)
                (Array.emptyWithCapacity numChunks) (List.range' 0 k)).toList.length ≤ sizes.length := by
              omega
            rw [List.getElem_append_right hi_ge] at hp
            have hsub : sizes.length - (List.foldl
                (fun (tasks : Array (Task (Except String (Array α × ByteArray)))) t =>
                  if t * chunkSize < min n (t * chunkSize + chunkSize) then
                    tasks.push (mkTask (t * chunkSize) (min n (t * chunkSize + chunkSize)))
                  else tasks)
                (Array.emptyWithCapacity numChunks) (List.range' 0 k)).toList.length = 0 := by
              omega
            simp only [hsub, List.getElem_singleton] at hp
            simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_singleton]
            exact hbody lo hi p hlt (Nat.min_le_left _ _) hp
        · rw [List.sum_append, List.sum_singleton, hsum, hsucc]
          have hmin : min n lo = lo := by omega
          rw [hmin]
          omega
      · simp only [hlt, ↓reduceIte]
        refine ⟨sizes, hlen, hget, ?_⟩
        rw [hsum, hsucc]
        omega

private theorem generateChecked_dispatch {α GP : Type}
    (n : Nat) (if0 : GP)
    (step : Nat → Array α → Except String (ForInStep (Array α)))
    (pack : Array α → ByteArray)
    (wrapSmall : Array α → GP)
    (taskStep : Task (Except String (Array α × ByteArray)) → Array α × ByteArray →
      Except String (ForInStep (Array α × ByteArray)))
    (wrapLarge : Array α × ByteArray → GP)
    (getGens : GP → Array α)
    (h0 : getGens if0 = #[])
    (hwrapSmall : ∀ a, getGens (wrapSmall a) = a)
    (hwrapLarge : ∀ p, getGens (wrapLarge p) = p.1)
    (hstep : ∀ i acc s, step i acc = .ok s →
      ∃ acc', s = .yield acc' ∧ acc'.size = acc.size + 1)
    (htaskStep : ∀ t acc s, taskStep t acc = .ok s →
      ∃ p, t.get = .ok p ∧ s = .yield (acc.1 ++ p.1, acc.2 ++ p.2))
    {ck : GP}
    (h : ((if n == 0 then pure if0
      else if n < 64 then do
        let __s ← forIn (m := Except String) [:n] (Array.mkEmpty n) step
        pure (wrapSmall __s)
      else
        let numChunks := min 16 ((n + 15) / 16)
        let chunkSize := (n + numChunks - 1) / numChunks
        do
          let __s ← forIn (m := Except String) [:numChunks] (Array.mkEmpty numChunks) (fun t __s =>
            if t * chunkSize < min n (t * chunkSize + chunkSize) then
              pure (ForInStep.yield (__s.push (Task.spawn fun _ => do
                let __s ← forIn (m := Except String)
                  [t * chunkSize : min n (t * chunkSize + chunkSize)]
                  (Array.mkEmpty (min n (t * chunkSize + chunkSize) - t * chunkSize))
                  step
                pure (__s, pack __s))))
            else
              pure (ForInStep.yield __s))
          let __s ← forIn (m := Except String) __s
            (Array.mkEmpty n, ByteArray.emptyWithCapacity (n * 64)) taskStep
          pure (wrapLarge __s)) : Except String GP) = .ok ck) :
    (getGens ck).size = n := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp [h0]
  · have hn0b : (n == 0) = false := beq_false_of_ne hn0
    simp only [hn0b, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hn64 : n < 64
    · simp only [hn64, ↓reduceIte] at h
      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
      simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h
      obtain ⟨gens, hloop, hmk⟩ := except_bind_ok _ _ h
      simp only [pure, Except.pure, Except.ok.injEq] at hmk
      subst hmk
      rw [hwrapSmall]
      have hsz := except_forIn_list_step_size (List.range' 0 n) (Array.mkEmpty n)
        step hstep hloop
      simpa using hsz
    · simp only [hn64, ↓reduceIte] at h
      set numChunks := min 16 ((n + 15) / 16)
      set chunkSize := (n + numChunks - 1) / numChunks
      have hnt : 1 ≤ numChunks := by dsimp [numChunks]; omega
      have hcover : n ≤ numChunks * chunkSize := by
        dsimp [chunkSize]
        have hdiv := (Nat.div_add_mod (n + numChunks - 1) numChunks).symm
        have hmod := Nat.mod_lt (n + numChunks - 1) (by omega : 0 < numChunks)
        omega
      let mkTask : Nat → Nat → Task (Except String (Array α × ByteArray)) :=
        fun lo hi => Task.spawn fun _ => do
          let __s ← forIn (m := Except String) [lo:hi] (Array.mkEmpty (hi - lo)) step
          pure (__s, pack __s)
      have hbody : ∀ lo hi p, lo < hi → hi ≤ n →
          (mkTask lo hi).get = .ok p → p.1.size = hi - lo := by
        intro lo hi p _ _ hb
        have hsp : (mkTask lo hi).get = (do
            let __s ← forIn (m := Except String) [lo:hi] (Array.mkEmpty (hi - lo)) step
            pure (__s, pack __s)) := rfl
        rw [hsp] at hb
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hb
        simp only [Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one] at hb
        obtain ⟨ch, hloop, hmk⟩ := except_bind_ok _ _ hb
        simp only [pure, Except.pure, Except.ok.injEq] at hmk
        subst hmk
        have hsz := except_forIn_list_step_size (List.range' lo (hi - lo))
          (Array.mkEmpty (hi - lo)) step hstep hloop
        simpa using hsz
      obtain ⟨sizes, hlen, hget, hsum⟩ :=
        generateChecked_tasks_sizes n numChunks chunkSize mkTask hbody numChunks
      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
      simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h
      have hfold : forIn (m := Except String) (List.range' 0 numChunks)
          (Array.mkEmpty numChunks)
          (fun t __s =>
            if t * chunkSize < min n (t * chunkSize + chunkSize) then
              pure (ForInStep.yield (__s.push (mkTask (t * chunkSize) (min n (t * chunkSize + chunkSize)))))
            else pure (ForInStep.yield __s)) =
          pure ((List.range' 0 numChunks).foldl
            (fun (tasks : Array (Task (Except String (Array α × ByteArray)))) t =>
              let lo := t * chunkSize
              let hi := min n (lo + chunkSize)
              if lo < hi then tasks.push (mkTask lo hi) else tasks)
            (Array.mkEmpty numChunks)) := by
        apply forIn_list_yield_foldl
        intro a b
        dsimp only
        split_ifs <;> rfl
      change (forIn (m := Except String) (List.range' 0 numChunks)
          (Array.mkEmpty numChunks) _ >>= _) = .ok ck at h
      rw [hfold] at h
      simp only [pure_bind] at h
      rw [← Array.forIn_toList] at h
      obtain ⟨res, hloop, hmk⟩ := except_bind_ok _ _ h
      simp only [pure, Except.pure, Except.ok.injEq] at hmk
      subst hmk
      rw [hwrapLarge]
      have hres := except_forIn_tasks_step_sum _ sizes hlen hget taskStep htaskStep
        (Array.mkEmpty n, ByteArray.emptyWithCapacity (n * 64)) hloop
      have hmin : min n (numChunks * chunkSize) = n := Nat.min_eq_left hcover
      simpa [hsum, hmin] using hres

private theorem pallas_generateChecked_gens_size {n : Nat} {ck : Lurk.Pallas.GeneratorParams}
    (h : Lurk.Pallas.GeneratorParams.generateChecked n = .ok ck) :
    ck.gens.size = n := by
  unfold Lurk.Pallas.GeneratorParams.generateChecked at h
  dsimp only at h
  split at h
  · refine generateChecked_dispatch n _ _ Lurk.Pallas.packBases _ _ _
      Lurk.Pallas.GeneratorParams.gens rfl (fun _ => rfl) (fun _ => rfl) ?_ ?_ h
    · intro i acc s hs
      split at hs
      · simp only [pure, Except.pure, Except.ok.injEq] at hs
        subst hs
        exact ⟨acc.push _, rfl, by simp⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at hs
    · intro t acc s hs
      cases ht : t.get with
      | error e => simp [ht, bind, Except.bind] at hs
      | ok p =>
          simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hs
          subst hs
          exact ⟨p, rfl, rfl⟩
  · cases h

private theorem vesta_generateChecked_gens_size {n : Nat} {ck : Lurk.Vesta.GeneratorParams}
    (h : Lurk.Vesta.GeneratorParams.generateChecked n = .ok ck) :
    ck.gens.size = n := by
  unfold Lurk.Vesta.GeneratorParams.generateChecked at h
  dsimp only at h
  split at h
  · refine generateChecked_dispatch n _ _ Lurk.Vesta.packBases _ _ _
      Lurk.Vesta.GeneratorParams.gens rfl (fun _ => rfl) (fun _ => rfl) ?_ ?_ h
    · intro i acc s hs
      split at hs
      · simp only [pure, Except.pure, Except.ok.injEq] at hs
        subst hs
        exact ⟨acc.push _, rfl, by simp⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at hs
    · intro t acc s hs
      cases ht : t.get with
      | error e => simp [ht, bind, Except.bind] at hs
      | ok p =>
          simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hs
          subst hs
          exact ⟨p, rfl, rfl⟩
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
    (hchain : ImpliesStepChain pre post n z0 zi)
    (hpre0 : pre z0)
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

namespace PublicParams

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
  unfold PublicParams.isValid
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  tauto

/-- Exact iff characterization of `PublicParams.isValidForCompression`. -/
theorem isValidForCompression_eq_true_iff {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) :
    pp.isValidForCompression = true ↔
      pp.isValid = true ∧
      arity < UInt32.size ∧
      pp.ckPrimary.gens.size ≥ pp.shapePrimary.ipaKeySize ∧
      pp.ckSecondary.gens.size ≥ pp.shapeSecondary.ipaKeySize := by
  unfold PublicParams.isValidForCompression
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  tauto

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
    pp.shapeSecondary = R1CSShape.ofCompiled compiledSecondary := by
  unfold fromComponents at h
  by_cases ha : arity ≥ UInt64.size
  · simp [ha, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at h
  · simp only [ha, ↓reduceIte] at h
    cases hwf1 : (R1CSShape.ofCompiled compiledPrimary).isWellFormed
    · simp [hwf1, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at h
    · simp only [hwf1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hwf2 : (R1CSShape.ofCompiled compiledSecondary).isWellFormed
      · simp [hwf2, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at h
      · simp only [hwf2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hck1 : ckPrimary.gens.size < (R1CSShape.ofCompiled compiledPrimary).minGenerators
        · simp [hck1, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at h
        · simp only [hck1, ↓reduceIte] at h
          by_cases hck1u : ckPrimary.gens.size ≥ UInt64.size
          · simp [hck1u, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at h
          · simp only [hck1u, ↓reduceIte] at h
            by_cases hck2 : ckSecondary.gens.size < (R1CSShape.ofCompiled compiledSecondary).minGenerators
            · simp [hck2, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at h
            · simp only [hck2, ↓reduceIte] at h
              by_cases hck2u : ckSecondary.gens.size ≥ UInt64.size
              · simp [hck2u, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at h
              · simp only [hck2u, ↓reduceIte] at h
                cases hpb1 : ckPrimary.isValidPackedBases
                · simp [hpb1, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at h
                · simp only [hpb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases hpb2 : ckSecondary.isValidPackedBases
                  · simp [hpb2, throw, throwThe, MonadExceptOf.throw] at h
                  · simp only [hpb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      pure, Except.pure, Except.ok.injEq] at h
                    subst h
                    refine ⟨(isValid_eq_true_iff _).mpr ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
                    dsimp only
                    exact ⟨by omega, hwf1, hwf2, by omega, by omega, by omega, by omega,
                      hpb1, hpb2, rfl⟩

private theorem fromComponents_ck {arity : Nat} {UserH : Type}
    {compiledPrimary : Compiled VestaFp (PrimaryAdvice arity UserH)}
    {compiledSecondary : Compiled PallasFp SecondaryAdvice}
    {compiledStep : Compiled VestaFp UserH}
    {stepOutWires : Vector (Lin VestaFp) arity}
    {ckPrimary : Lurk.Pallas.GeneratorParams}
    {ckSecondary : Lurk.Vesta.GeneratorParams}
    {pp : PublicParams arity UserH}
    (h : fromComponents compiledPrimary compiledSecondary compiledStep stepOutWires
      ckPrimary ckSecondary = .ok pp) :
    pp.ckPrimary = ckPrimary ∧ pp.ckSecondary = ckSecondary := by
  unfold fromComponents at h
  by_cases ha : arity ≥ UInt64.size
  · simp [ha, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at h
  · simp only [ha, ↓reduceIte] at h
    cases hwf1 : (R1CSShape.ofCompiled compiledPrimary).isWellFormed
    · simp [hwf1, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at h
    · simp only [hwf1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hwf2 : (R1CSShape.ofCompiled compiledSecondary).isWellFormed
      · simp [hwf2, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at h
      · simp only [hwf2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hck1 : ckPrimary.gens.size < (R1CSShape.ofCompiled compiledPrimary).minGenerators
        · simp [hck1, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at h
        · simp only [hck1, ↓reduceIte] at h
          by_cases hck1u : ckPrimary.gens.size ≥ UInt64.size
          · simp [hck1u, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at h
          · simp only [hck1u, ↓reduceIte] at h
            by_cases hck2 : ckSecondary.gens.size < (R1CSShape.ofCompiled compiledSecondary).minGenerators
            · simp [hck2, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at h
            · simp only [hck2, ↓reduceIte] at h
              by_cases hck2u : ckSecondary.gens.size ≥ UInt64.size
              · simp [hck2u, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at h
              · simp only [hck2u, ↓reduceIte] at h
                cases hpb1 : ckPrimary.isValidPackedBases
                · simp [hpb1, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at h
                · simp only [hpb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases hpb2 : ckSecondary.isValidPackedBases
                  · simp [hpb2, throw, throwThe, MonadExceptOf.throw] at h
                  · simp only [hpb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      pure, Except.pure, Except.ok.injEq] at h
                    subst h
                    exact ⟨rfl, rfl⟩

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
  · simp [ha, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc] at hsetup
  · simp only [ha, ↓reduceIte, hStep.validateNoPub_ok] at hsetup
    have hsecTask : (Task.spawn fun _ => compileWithPubShape (In := Vec 2) secondaryAugmentedBody).get =
        compileWithPubShape (In := Vec 2) secondaryAugmentedBody := rfl
    have hstep1 :
        (Task.spawn fun _ =>
          (((step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).build 0).1,
            compileOps arity ((step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).build 0).2)).1.1 =
        (step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).output 0 :=
      Circuit.fst_build _ _
    have hstep2 :
        (Task.spawn fun _ =>
          (((step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).build 0).1,
            compileOps arity ((step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).build 0).2)).1.2 =
        compileOps arity ((step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).ops 0) :=
      congrArg (compileOps arity) (Circuit.snd_build _ _)
    dsimp only [bind, Except.bind] at hsetup
    cases hprim : compileWithPubShape (In := Vec 2) (primaryAugmentedBody step) with
    | error e => simp [hprim] at hsetup
    | ok cPrim =>
      rw [hprim] at hsetup
      dsimp only at hsetup
      rw [hsecTask] at hsetup
      cases hsec : compileWithPubShape (In := Vec 2) secondaryAugmentedBody with
      | error e => simp [hsec] at hsetup
      | ok cSec =>
        rw [hsec] at hsetup
        dsimp only at hsetup
        rw [hstep1, hstep2] at hsetup
        cases hst : compileOps arity ((step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).ops 0) with
        | error e => rw [hst] at hsetup; cases hsetup
        | ok cStep =>
          rw [hst] at hsetup
          dsimp only at hsetup
          cases hck2 : Lurk.Vesta.GeneratorParams.generateChecked (R1CSShape.ofCompiled cSec).ipaKeySize with
          | error e => simp [hck2] at hsetup
          | ok ck2 =>
            rw [hck2] at hsetup
            dsimp only at hsetup
            have hck1Task :
                (Task.spawn fun _ => Lurk.Pallas.GeneratorParams.generateChecked
                  (R1CSShape.ofCompiled cPrim).ipaKeySize).get =
                Lurk.Pallas.GeneratorParams.generateChecked
                  (R1CSShape.ofCompiled cPrim).ipaKeySize := rfl
            rw [hck1Task] at hsetup
            cases hck1 : Lurk.Pallas.GeneratorParams.generateChecked (R1CSShape.ofCompiled cPrim).ipaKeySize with
            | error e => simp [hck1] at hsetup
            | ok ck1 =>
              rw [hck1] at hsetup
              dsimp only at hsetup
              have hck1Sz := pallas_generateChecked_gens_size hck1
              have hck2Sz := vesta_generateChecked_gens_size hck2
              obtain ⟨hval, hp1, hp2, hp3, hp4, hp5, hp6⟩ := fromComponents_spec hsetup
              obtain ⟨hpp_ck1, hpp_ck2⟩ := fromComponents_ck hsetup
              have hprim' : compilePrimaryAugmented step = .ok cPrim := by
                rw [compilePrimaryAugmented_eq_compileWithPubShape hStep]; exact hprim
              have hstep' : compileWithPubShape (In := Vec arity) (step.synthesize id) = .ok cStep := by
                unfold compileWithPubShape Circuit.compile
                simpa [pubWidth_vec] using hst
              refine ⟨⟨hval, hp1 ▸ hprim', hp2 ▸ hsec, hp3 ▸ hstep', hp4, hp1 ▸ hp5, hp2 ▸ hp6⟩, ?_, ?_⟩
              · rw [hpp_ck1, hp5, hck1Sz]
              · rw [hpp_ck2, hp6, hck2Sz]

/-- Any `PublicParams` returned by `PublicParams.setupWithAdvice step` on a `LawfulStepCircuit`
satisfies `CompiledPublicParams step pp`. -/
theorem setupWithAdvice_compiled {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec)
    {pp : PublicParams arity UserH}
    (hsetup : setupWithAdvice step = .ok pp) :
    CompiledPublicParams step pp :=
  (setupWithAdvice_unpack hStep hsetup).1

/-- Any `PublicParams` returned by `PublicParams.setupWithAdvice step` on a `LawfulStepCircuit`
with `arity < UInt32.size` has power-of-two commitment keys satisfying
`pp.isValidForCompression = true`. -/
theorem setupWithAdvice_isValidForCompression {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec)
    (hArity : arity < UInt32.size)
    {pp : PublicParams arity UserH}
    (hsetup : setupWithAdvice step = .ok pp) :
    pp.isValidForCompression = true := by
  obtain ⟨hcomp, h1, h2⟩ := setupWithAdvice_unpack hStep hsetup
  exact (isValidForCompression_eq_true_iff pp).mpr ⟨hcomp.valid, hArity, h1, h2⟩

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
  have hcompOps : compileOps arity
      ((step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).ops 0) = .ok pp.compiledStep := by
    have h := hComp.stepComp
    unfold compileWithPubShape Circuit.compile at h
    simpa [pubWidth_vec] using h
  have haux : (pp.compiledStep.witgen adv (PubShape.encodePub (T := Vec arity) z)).size =
      pp.compiledStep.shape.numAux :=
    compileOps_witgen_size hcompOps adv (PubShape.encodePub (T := Vec arity) z)
  have hsat : pp.compiledStep.shape.isSat
      (R1CS.assemble (pp.compiledStep.witgen adv (PubShape.encodePub (T := Vec arity) z))
        (PubShape.encodePub (T := Vec arity) z)) = true := by
    simpa [Compiled.isSat, Compiled.assignment] using hsatC
  have hpost := hStep.compileStep_sound_isSat hComp.stepComp haux hpre hsat
  unfold evalStep
  rw [hComp.stepOut]
  rw [evalShape_vec, encodePub_vec_eq] at hpost
  exact hpost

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
  have hcompOps : compileOps arity
      ((step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).ops 0) = .ok pp.compiledStep := by
    have h := hComp.stepComp
    unfold compileWithPubShape Circuit.compile at h
    simpa [pubWidth_vec] using h
  obtain ⟨_, _, hwit, _, _, _, _, _⟩ := compileOps_spec hcompOps
  let wires : Vector (Lin VestaFp) arity := PubShape.pubWires (T := Vec arity) 0
  let ops := (step.synthesize id wires).ops 0
  let pub := PubShape.encodePub (T := Vec arity) z
  let aux := pp.compiledStep.witgen adv pub
  let env := Env.ofArrays pub aux
  have hauxEq : aux = (extractWitness ops).foldl (runWitStep adv pub) #[] := by
    change pp.compiledStep.witness.foldl (runWitStep adv pub) #[] = _
    rw [← Array.foldl_toList, hwit]
  have hcausal : OpsCausal 0 ops :=
    (hStep.verified_standalone.2 0 wires
      (by intro i hi; simp [wires, PubShape.pubWires, allWires_single])).1
  have hsteps : StepsHonest adv env 0 (extractWitness ops) := by
    have h1 := foldl_runWitStep_stepsHonest adv pub (extractWitness ops) #[]
      ((opsCausal_iff_witStepsCausal 0 ops).mp hcausal)
    simpa [env, hauxEq] using h1
  have hh : Honest adv env 0 ops := (honest_iff_stepsHonest adv env 0 ops).mpr hsteps
  have heval : evalShape (In := Vec arity) env wires = z :=
    LawfulPubShape.evalShape_pubWires_encodePub (T := Vec arity) z aux
  obtain ⟨hc, hout⟩ := hExact id 0 adv env wires rfl heval hh
  have hev : pp.evalStep adv z = zNext := by
    unfold PublicParams.evalStep
    rw [hComp.stepOut, ← encodePub_vec_eq z]
    simpa [evalShape_vec, env, pub, aux, wires] using hout
  refine ⟨hev, fun hpre => ?_⟩
  have hpost := hStep.verified_standalone.1.1 0 env wires (heval.symm ▸ hpre) hc
  rwa [heval, hout] at hpost

end PublicParams

/-! ## Section 2: `RecursiveSNARK.verify` and `verifyChecked` Specifications -/

/-- Exact proposition checked by `RecursiveSNARK.verify pp snark numSteps z0`. -/
def IVCVerifyProp {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (snark : RecursiveSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) : Prop :=
  0 < numSteps ∧
  numSteps * 2 ^ nifsChallBits < min Pasta.p Pasta.q ∧
  snark.i = numSteps ∧
  snark.z0 = z0 ∧
  snark.l_u2.x.size = 2 ∧
  snark.rU1.x.size = 2 ∧
  snark.rU2.x.size = 2 ∧
  snark.rU1.u.toNat < Pasta.p ∧
  snark.rU1.commW.isOnCurve = true ∧
  snark.rU1.commE.isOnCurve = true ∧
  snark.rU2.commW.isOnCurve = true ∧
  snark.rU2.commE.isOnCurve = true ∧
  snark.l_u2.commW.isOnCurve = true ∧
  (snark.l_u2.x.getD 0 0).toNat =
    (ivcHashPrimary pp.digest.primary numSteps z0 snark.zi snark.rU2.toCycleInstance snark.ri1).toNat ∧
  snark.l_u2.x.getD 1 0 =
    ivcHashSecondary pp.digest.secondary numSteps snark.rU1.toCycleInstance snark.ri2 ∧
  Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary snark.rU1 snark.rW1 = true ∧
  Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2 = true ∧
  Vesta.isSat pp.shapeSecondary pp.ckSecondary snark.l_u2 snark.l_w2 = true

namespace RecursiveSNARK

private theorem getElemBang_eq_getD {F : Type} [Inhabited F] [Zero F]
    (hdef : (default : F) = 0) (a : Array F) (i : Nat) :
    a[i]! = a.getD i 0 := by
  by_cases hi : i < a.size
  · simp [Array.getD, hi]
  · simp [Array.getD, hi, getElem!_neg, hdef]

/-- Exact iff characterization of `RecursiveSNARK.verify`. -/
theorem verify_eq_ok_iff {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (snark : RecursiveSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) (out : Vector VestaFp arity) :
    verify pp snark numSteps z0 = .ok out ↔
      IVCVerifyProp pp snark numSteps z0 ∧ out = snark.zi := by
  unfold verify IVCVerifyProp
  by_cases h0 : numSteps = 0
  · simp [h0, throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc]
  · have hpos : 0 < numSteps := Nat.pos_of_ne_zero h0
    have h0b : (numSteps == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte, hpos, true_and]
    by_cases hnw : numSteps * 2 ^ nifsChallBits < min Pasta.p Pasta.q
    · have hnwF : ¬ numSteps * 2 ^ nifsChallBits ≥ min Pasta.p Pasta.q := by omega
      simp only [hnwF, ↓reduceIte, hnw, true_and]
      by_cases hi : snark.i = numSteps
      · simp only [hi, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
        by_cases hz0 : snark.z0 = z0
        · simp only [hz0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
          by_cases hlx : snark.l_u2.x.size = 2
          · simp only [hlx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
            by_cases hrx : snark.rU1.x.size = 2 ∧ snark.rU2.x.size = 2
            · simp only [hrx.1, hrx.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
                ↓reduceIte, true_and]
              by_cases hru1 : snark.rU1.u.toNat < Pasta.p
              · have hru1F : ¬ snark.rU1.u.toNat ≥ Pasta.p := by omega
                simp only [hru1F, ↓reduceIte, hru1, true_and]
                cases hcW1 : snark.rU1.commW.isOnCurve
                · simp [throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc]
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
                  cases hcE1 : snark.rU1.commE.isOnCurve
                  · simp [throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc]
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
                    cases hcW2 : snark.rU2.commW.isOnCurve
                    · simp [throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc]
                    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
                      cases hcE2 : snark.rU2.commE.isOnCurve
                      · simp [throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc]
                      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
                        cases hcL2 : snark.l_u2.commW.isOnCurve
                        · simp [throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc]
                        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
                          have hbang0 : snark.l_u2.x[0]! = snark.l_u2.x.getD 0 0 :=
                            getElemBang_eq_getD (F := PallasFp) rfl snark.l_u2.x 0
                          have hbang1 : snark.l_u2.x[1]! = snark.l_u2.x.getD 1 0 :=
                            getElemBang_eq_getD (F := PallasFp) rfl snark.l_u2.x 1
                          rw [hbang0, hbang1]
                          by_cases hh1 : (snark.l_u2.x.getD 0 0).toNat =
                              (ivcHashPrimary pp.digest.primary numSteps z0 snark.zi
                                snark.rU2.toCycleInstance snark.ri1).toNat
                          · simp only [hh1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
                            by_cases hh2 : snark.l_u2.x.getD 1 0 =
                                ivcHashSecondary pp.digest.secondary numSteps
                                  snark.rU1.toCycleInstance snark.ri2
                            · simp only [hh2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
                              have ht1 : (Task.spawn fun _ =>
                                  Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary snark.rU1 snark.rW1).get =
                                  Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary snark.rU1 snark.rW1 := rfl
                              have ht2 : (Task.spawn fun _ =>
                                  Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2).get =
                                  Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2 := rfl
                              rw [ht1, ht2]
                              cases hs1 : Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary snark.rU1 snark.rW1
                              · simp [throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc]
                              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
                                cases hs2 : Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2
                                · simp [throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc]
                                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
                                  cases hs3 : Vesta.isSat pp.shapeSecondary pp.ckSecondary snark.l_u2 snark.l_w2
                                  · simp [throw, throwThe, MonadExceptOf.throw]
                                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and,
                                      pure, Except.pure, Except.ok.injEq]
                                    exact eq_comm
                            · simp only [bne_iff_ne.mpr hh2, ↓reduceIte, hh2, false_and,
                                throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc, reduceCtorEq]
                          · simp only [bne_iff_ne.mpr hh1, ↓reduceIte, hh1, false_and,
                              throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc, reduceCtorEq]
              · have hru1T : snark.rU1.u.toNat ≥ Pasta.p := by omega
                simp only [hru1T, ↓reduceIte, hru1, false_and,
                  throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc, reduceCtorEq]
            · have hrxb : (snark.rU1.x.size != 2 || snark.rU2.x.size != 2) = true := by
                by_cases h1 : snark.rU1.x.size = 2
                · have h2 : snark.rU2.x.size ≠ 2 := fun h => hrx ⟨h1, h⟩
                  simp [h1, bne_iff_ne.mpr h2]
                · simp [bne_iff_ne.mpr h1]
              simp only [hrxb, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                except_error_bind_ivc, reduceCtorEq, false_iff]
              rintro ⟨⟨h1, h2, _⟩, _⟩
              exact hrx ⟨h1, h2⟩
          · simp only [bne_iff_ne.mpr hlx, ↓reduceIte, hlx, false_and,
              throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc, reduceCtorEq]
        · simp only [bne_iff_ne.mpr hz0, ↓reduceIte, hz0, false_and,
            throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc, reduceCtorEq]
      · simp only [bne_iff_ne.mpr hi, ↓reduceIte, hi, false_and,
          throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc, reduceCtorEq]
    · have hnwT : numSteps * 2 ^ nifsChallBits ≥ min Pasta.p Pasta.q := by omega
      simp only [hnwT, ↓reduceIte, hnw, false_and,
        throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc, reduceCtorEq]

/-- Exact iff characterization of `RecursiveSNARK.verifyChecked`. -/
theorem verifyChecked_eq_ok_iff {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (snark : RecursiveSNARK arity)
    (numSteps : Nat) (z0 : Vector VestaFp arity) (out : Vector VestaFp arity) :
    verifyChecked pp snark numSteps z0 = .ok out ↔
      pp.isValid = true ∧ IVCVerifyProp pp snark numSteps z0 ∧ out = snark.zi := by
  unfold verifyChecked
  cases hv : pp.isValid
  · simp [throw, throwThe, MonadExceptOf.throw, except_error_bind_ivc]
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
    (hvalid : pp.isValid = true)
    (hinv : IVCInvariant stepSpec pp z0 k snark) :
    CycleRunningValid Lurk.Pallas.b 64 snark.rU1.toCycleInstance ∧
    CycleRunningValid Lurk.Vesta.b 64 snark.rU2.toCycleInstance ∧
    RecursiveSNARK.verify pp snark k z0 = .ok snark.zi ∧
    RecursiveSNARK.verifyChecked pp snark k z0 = .ok snark.zi := by
  have hcyc1 : CycleRunningValid Lurk.Pallas.b 64 snark.rU1.toCycleInstance :=
    Pallas.cycleRunningValid_toCycleInstanceWith hinv.rU1_commW_onCurve hinv.rU1_commE_onCurve
  have hcyc2 : CycleRunningValid Lurk.Vesta.b 64 snark.rU2.toCycleInstance :=
    Vesta.cycleRunningValid_toCycleInstanceWith hinv.rU2_commW_onCurve hinv.rU2_commE_onCurve
  have hru1_lt : snark.rU1.u.toNat < Pasta.p := by
    have h1 := hinv.rU1_u_lt
    have h2 := hinv.noWrap_k
    have hmin : min Pasta.p Pasta.q ≤ Pasta.p := Nat.min_le_left _ _
    omega
  have hh1_nat : (snark.l_u2.x.getD 0 0).toNat =
      (ivcHashPrimary pp.digest.primary k z0 snark.zi snark.rU2.toCycleInstance snark.ri1).toNat := by
    rw [hinv.hash_primary, PallasFp.toNat_natCast]
    have hlt250 : (ivcHashPrimary pp.digest.primary k z0 snark.zi
        snark.rU2.toCycleInstance snark.ri1).toNat < 2 ^ novaHashBits :=
      (primaryIVCHashOut_props pp.digest.primary (VestaFp.ofNat k) z0 snark.zi
        snark.rU2.toCycleInstance snark.ri1).2.2
    exact Nat.mod_eq_of_lt (lt_trans hlt250 two_pow_250_lt_p)
  have hvp : IVCVerifyProp pp snark k z0 :=
    ⟨hinv.step_pos, hinv.noWrap_k, hinv.step_eq, hinv.z0_eq,
      hinv.l_u2_x_size, hinv.rU1_x_size, hinv.rU2_x_size, hru1_lt,
      hinv.rU1_commW_onCurve, hinv.rU1_commE_onCurve, hinv.rU2_commW_onCurve,
      hinv.rU2_commE_onCurve, hinv.l_u2_commW_onCurve, hh1_nat, hinv.hash_secondary,
      hinv.sat_rU1, hinv.sat_rU2, hinv.sat_l_u2⟩
  exact ⟨hcyc1, hcyc2,
    (RecursiveSNARK.verify_eq_ok_iff pp snark k z0 snark.zi).mpr ⟨hvp, rfl⟩,
    (RecursiveSNARK.verifyChecked_eq_ok_iff pp snark k z0 snark.zi).mpr ⟨hvalid, hvp, rfl⟩⟩

namespace RecursiveSNARK

private theorem compiledPrimary_numPub {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec)
    {c : Compiled VestaFp (PrimaryAdvice arity UserH)}
    (hcomp : compilePrimaryAugmented step = .ok c) :
    (R1CSShape.ofCompiled c).numPub = 2 := by
  rw [compilePrimaryAugmented_eq_compileWithPubShape hStep] at hcomp
  unfold compileWithPubShape Circuit.compile at hcomp
  obtain ⟨hpub, _, _, _, _, _, _, _⟩ := compileOps_spec hcomp
  simpa [R1CSShape.ofCompiled, R1CSShape.numPub, pubWidth_vec] using hpub

private theorem compiledSecondary_numPub
    {c : Compiled PallasFp SecondaryAdvice}
    (hcomp : compileSecondaryAugmented = .ok c) :
    (R1CSShape.ofCompiled c).numPub = 2 := by
  unfold compileSecondaryAugmented compileWithPubShape Circuit.compile at hcomp
  obtain ⟨hpub, _, _, _, _, _, _, _⟩ := compileOps_spec hcomp
  simpa [R1CSShape.ofCompiled, R1CSShape.numPub, pubWidth_vec] using hpub

private theorem compiledPrimary_witgen_size {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec)
    {c : Compiled VestaFp (PrimaryAdvice arity UserH)}
    (hcomp : compilePrimaryAugmented step = .ok c)
    (adv : PrimaryAdvice arity UserH) (pub : Array VestaFp) :
    (c.witgen adv pub).size = (R1CSShape.ofCompiled c).numAux := by
  rw [compilePrimaryAugmented_eq_compileWithPubShape hStep] at hcomp
  unfold compileWithPubShape Circuit.compile at hcomp
  exact compileOps_witgen_size hcomp adv pub

private theorem compiledSecondary_witgen_size
    {c : Compiled PallasFp SecondaryAdvice}
    (hcomp : compileSecondaryAugmented = .ok c)
    (adv : SecondaryAdvice) (pub : Array PallasFp) :
    (c.witgen adv pub).size = (R1CSShape.ofCompiled c).numAux := by
  unfold compileSecondaryAugmented compileWithPubShape Circuit.compile at hcomp
  exact compileOps_witgen_size hcomp adv pub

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
  have hval := (PublicParams.isValid_eq_true_iff pp).mp hComp.valid
  obtain ⟨_, hwf1, hwf2, hck1Ge, _, hck2Ge, _, _, _, _⟩ := hval
  have hnumPub1 : pp.shapePrimary.numPub = 2 := by
    rw [hComp.shapePrim]; exact compiledPrimary_numPub hStep hComp.primComp
  have hnumPub2 : pp.shapeSecondary.numPub = 2 := by
    rw [hComp.shapeSec]; exact compiledSecondary_numPub hComp.secComp
  have hAux1 : pp.shapePrimary.numAux ≤ pp.ckPrimary.gens.size :=
    le_trans (Nat.le_max_left _ _) hck1Ge
  have hAux2 : pp.shapeSecondary.numAux ≤ pp.ckSecondary.gens.size :=
    le_trans (Nat.le_max_left _ _) hck2Ge
  -- Step evaluation zNext = evalStep = z1
  obtain ⟨rfl, hPostFn⟩ := PublicParams.evalStep_exact hComp hStep hExact
  have hPost : stepSpec.post z0 (pp.evalStep userAdvice z0) := hPostFn hPre
  set zNext := pp.evalStep userAdvice z0
  -- Base default running instances & witnesses
  set rU1 := Pallas.RelaxedR1CSInstance.default 2
  set rW1 := RelaxedR1CSWitness.default (F := VestaFp) pp.shapePrimary
  set rU2 := Vesta.RelaxedR1CSInstance.default 2
  set rW2 := RelaxedR1CSWitness.default (F := PallasFp) pp.shapeSecondary
  have hrU1_sat : Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary rU1 rW1 = true := by
    have hdef := Pallas.isSatRelaxed_default hPed1 pp.shapePrimary hwf1 hck1Ge
    simpa [rU1, rW1, hnumPub1] using hdef
  have hrU2_sat : Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary rU2 rW2 = true := by
    have hdef := Vesta.isSatRelaxed_default hPed2 pp.shapeSecondary hwf2 hck2Ge
    simpa [rU2, rW2, hnumPub2] using hdef
  -- Primary circuit completeness at i = 0
  set h1Out := ivcHashPrimary pp.digest.primary 1 z0 zNext rU2.toCycleInstance blinding.rNext1
  set pub1 : Array VestaFp := PubShape.encodePub (T := Vec 2) #v[h1Out, VestaFp.zero]
  set adv1 : PrimaryAdvice arity UserH :=
    PrimaryAdvice.mkBase userAdvice pp.digest.primary z0 blinding.rNext1
  have hadv1 : exactPrimaryAdvice step adv1 zNext #v[h1Out, 0] := by
    refine exactPrimaryAdvice_mkBase userAdvice pp.digest.primary z0 zNext blinding.rNext1 h1Out
      hExact ?_
    have hdef2 : rU2.toCycleInstance = defaultCycleRelaxedInstance (F := VestaFp) 2 4 :=
      Vesta.toCycleInstanceWith_default 2
    rw [← hdef2]
  have hprimSatC : pp.compiledPrimary.isSat adv1 pub1 = true :=
    compilePrimaryAugmented_complete_exact hStep hComp.primComp hadv1
  set W1 := pp.compiledPrimary.witgen adv1 pub1
  have hW1_sz : W1.size = pp.shapePrimary.numAux := by
    rw [hComp.shapePrim]; exact compiledPrimary_witgen_size hStep hComp.primComp adv1 pub1
  have hpub1_sz : pub1.size = pp.shapePrimary.numPub := by
    rw [hnumPub1]; exact encodePub_vec2_size _ _
  have hok1 : Pallas.isSatConstraintsFast pp.shapePrimary W1 pub1 = true := by
    rw [Pallas.isSatConstraintsFast_eq, isSatConstraints_iff_r1cs_isSat _ _ _ hwf1 hW1_sz hpub1_sz]
    rw [hComp.shapePrim]
    simpa [R1CSShape.ofCompiled, Compiled.isSat, Compiled.assignment] using hprimSatC
  set w1 : R1CSWitness VestaFp := ⟨W1, blinding.rW1⟩
  have hu1_chk : Pallas.commitWitnessChecked pp.ckPrimary w1 pub1 =
      .ok (Pallas.commitWitness pp.ckPrimary w1 pub1) :=
    (Pallas.commitWitnessChecked_eq_ok_iff ..).mpr ⟨hW1_sz ▸ hAux1, rfl⟩
  set u1 := Pallas.commitWitness pp.ckPrimary w1 pub1
  have hu1_sat : Pallas.isSat pp.shapePrimary pp.ckPrimary u1 w1 = true := by
    rw [Pallas.isSat_eq_true_iff]
    refine ⟨hAux1, (isSatConstraints_eq_true_iff ..).mp (by rwa [← Pallas.isSatConstraintsFast_eq]), rfl⟩
  -- Primary NIFS fold at base step
  have hnoWrap0 : rU1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
    have hu0 : rU1.u.toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
    rw [hu0, zero_add]; exact two_pow_128_lt_min_pasta
  have hnifs1 := Pallas.NIFS.prove_verify_complete hPed1 pp.digest.secondary pp.shapePrimary
    hrU1_sat hu1_sat hnoWrap0 blinding.rT1
  set T1 := (Pallas.commitT pp.shapePrimary pp.ckPrimary rU1 rW1 u1 w1 blinding.rT1).1
  set commT1 := (Pallas.commitT pp.shapePrimary pp.ckPrimary rU1 rW1 u1 w1 blinding.rT1).2
  set r1 := Pallas.NIFS.challenge pp.digest.secondary rU1 u1 commT1
  set rU1' := rU1.fold u1 commT1 r1
  set rW1' := rW1.fold w1 T1 blinding.rT1 r1
  have hfold1 := Pallas.isSatRelaxed_fold hPed1 pp.shapePrimary hrU1_sat hu1_sat blinding.rT1 r1
  have hCT1_chk : Pallas.commitTChecked pp.shapePrimary pp.ckPrimary rU1 rW1 u1 w1 blinding.rT1 =
      .ok (T1, commT1) := hfold1.1
  have hFoldU1_chk : rU1.foldChecked u1 commT1 r1 = .ok rU1' := hfold1.2.1
  have hFoldW1_chk : rW1.foldChecked w1 T1 blinding.rT1 r1 = .ok rW1' := hfold1.2.2.1
  have hrU1'_sat : Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary rU1' rW1' = true :=
    hfold1.2.2.2
  have hrU1'_onW : rU1'.commW.isOnCurve = true := hnifs1.2.2.2.1
  have hrU1'_onE : rU1'.commE.isOnCurve = true := hnifs1.2.2.2.2.1
  have hrU1'_u : rU1'.u.toNat = rU1.u.toNat + r1.toNat := hnifs1.2.2.2.2.2.1
  have hrU1'_xsz : rU1'.x.size = 2 := hnumPub1 ▸ hnifs1.2.2.2.2.2.2.1
  have hrU1'_cyc : rU1'.toCycleInstance =
      secondaryNIFSFold pp.digest.secondary (defaultCycleRelaxedInstance 2 4)
        u1.toCycleInstance commT1.toCurvePoint := by
    have hc := hnifs1.2.2.2.2.2.2.2
    rw [hnumPub1] at hc
    have hcyc := pallas_toCycleInstance_of_verify_eq hc
    have hdef1 : rU1.toCycleInstance = defaultCycleRelaxedInstance (F := PallasFp) 2 4 :=
      Pallas.toCycleInstanceWith_default 2
    rw [← hdef1]
    exact hcyc
  -- Secondary circuit completeness at i = 0
  set h2Out := ivcHashSecondary pp.digest.secondary 1 rU1'.toCycleInstance blinding.rNext2
  set pub2 : Array PallasFp := PubShape.encodePub (T := Vec 2) #v[PallasFp.ofNat h1Out.toNat, h2Out]
  set adv2 : SecondaryAdvice :=
    SecondaryAdvice.mkBase pp.digest.secondary u1.toCycleInstance commT1.toCurvePoint blinding.rNext2
  have hh1Out_lt : h1Out.toNat < 2 ^ novaHashBits :=
    (primaryIVCHashOut_props pp.digest.primary (VestaFp.ofNat 1) z0 zNext
      rU2.toCycleInstance blinding.rNext1).2.2
  have hpub2_0_toNat : (PallasFp.ofNat h1Out.toNat).toNat = h1Out.toNat := by
    rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt (lt_trans hh1Out_lt two_pow_250_lt_p)]
  have hu1_x0 : u1.toCycleInstance.x[0] = natToLimbs (F := PallasFp) 4 64 h1Out.toNat := by
    rw [pallas_commitWitness_toCycleInstance_x _ _ _ 0 (by omega), encodePub_vec2_getD0]
  have hu1_x1 : u1.toCycleInstance.x[1] = defaultZeroLimbs (F := PallasFp) 4 := by
    have h0 : VestaFp.zero.toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
    rw [pallas_commitWitness_toCycleInstance_x _ _ _ 1 (by omega), encodePub_vec2_getD1, h0]
    exact natToLimbs_zero_eq_default_pallas
  have hu1_onW : u1.commW.isOnCurve = true :=
    hPed1.commitBlindedAffine_isOnCurve W1 blinding.rW1 (hW1_sz ▸ hAux1)
  have hT1_sz : T1.size = pp.shapePrimary.numCons := by
    have hTspec := Pallas.commitT_eq_spec hPed1 pp.shapePrimary rU1 rW1 u1 w1 blinding.rT1
      (le_trans (Nat.le_max_right _ _) hck1Ge)
    have hTeq : T1 = computeCrossTerm pp.shapePrimary rU1.u
        (R1CSShape.assembleRelaxed rW1.W rU1.u rU1.x) (R1CSShape.assemble w1.W u1.x) := hTspec.1
    rw [hTeq, computeCrossTerm_size]
  have hcommT1_on : commT1.isOnCurve = true := by
    have hTspec := Pallas.commitT_eq_spec hPed1 pp.shapePrimary rU1 rW1 u1 w1 blinding.rT1
      (le_trans (Nat.le_max_right _ _) hck1Ge)
    have hceq : commT1 = Lurk.Pallas.commitBlindedAffine pp.ckPrimary T1 blinding.rT1 := hTspec.2
    rw [hceq]
    exact hPed1.commitBlindedAffine_isOnCurve T1 blinding.rT1
      (hT1_sz ▸ le_trans (Nat.le_max_right _ _) hck1Ge)
  have hadv2 : secondaryAugmentedAdvice adv2 #v[PallasFp.ofNat h1Out.toNat, h2Out] := by
    have hbase := secondaryAugmentedAdvice_mkBase pp.digest.secondary u1.toCycleInstance
      commT1.toCurvePoint blinding.rNext2 (PallasFp.ofNat h1Out.toNat)
      hu1_x1
      ⟨Pallas.onCurve_toCurvePoint hu1_onW, Pallas.onCurve_toCurvePoint hcommT1_on⟩
      (by rw [hu1_x0]; exact limbsBounded_natToLimbs pallas_two_pow_64_le _)
      (by rw [hpub2_0_toNat]; exact hh1Out_lt)
      (by
        rw [hu1_x0, hpub2_0_toNat]
        exact limbsToNat_natToLimbs pallas_two_pow_64_le
          (lt_trans hh1Out_lt (lt_trans two_pow_250_lt_q (by decide : Pasta.q < (2 ^ 64) ^ 4))))
    rw [← hrU1'_cyc] at hbase
    exact hbase
  have hsecSatC : pp.compiledSecondary.isSat adv2 pub2 = true :=
    compileSecondaryAugmented_complete hComp.secComp hadv2
  set W2 := pp.compiledSecondary.witgen adv2 pub2
  have hW2_sz : W2.size = pp.shapeSecondary.numAux := by
    rw [hComp.shapeSec]; exact compiledSecondary_witgen_size hComp.secComp adv2 pub2
  have hpub2_sz : pub2.size = pp.shapeSecondary.numPub := by
    rw [hnumPub2]; exact encodePub_vec2_size _ _
  have hok2 : Vesta.isSatConstraintsFast pp.shapeSecondary W2 pub2 = true := by
    rw [Vesta.isSatConstraintsFast_eq, isSatConstraints_iff_r1cs_isSat _ _ _ hwf2 hW2_sz hpub2_sz]
    rw [hComp.shapeSec]
    simpa [R1CSShape.ofCompiled, Compiled.isSat, Compiled.assignment] using hsecSatC
  set l_w2 : R1CSWitness PallasFp := ⟨W2, blinding.rW2⟩
  have hl_u2_chk : Vesta.commitWitnessChecked pp.ckSecondary l_w2 pub2 =
      .ok (Vesta.commitWitness pp.ckSecondary l_w2 pub2) :=
    (Vesta.commitWitnessChecked_eq_ok_iff ..).mpr ⟨hW2_sz ▸ hAux2, rfl⟩
  set l_u2 := Vesta.commitWitness pp.ckSecondary l_w2 pub2
  have hl_u2_sat : Vesta.isSat pp.shapeSecondary pp.ckSecondary l_u2 l_w2 = true := by
    rw [Vesta.isSat_eq_true_iff]
    refine ⟨hAux2, (isSatConstraints_eq_true_iff ..).mp (by rwa [← Vesta.isSatConstraintsFast_eq]), rfl⟩
  have hl_u2_on : l_u2.commW.isOnCurve = true :=
    hPed2.commitBlindedAffine_isOnCurve W2 blinding.rW2 (hW2_sz ▸ hAux2)
  -- Assemble the resulting RecursiveSNARK
  let snark : RecursiveSNARK arity := {
    rU1 := rU1', rW1 := rW1', rU2, rW2, l_u2, l_w2,
    z0, zi := zNext, i := 1, ri1 := blinding.rNext1, ri2 := blinding.rNext2
  }
  refine ⟨snark, ?_, rfl, ?_⟩
  · unfold init proveStep
    have h1ge : ¬ 1 * 2 ^ nifsChallBits ≥ min Pasta.p Pasta.q := by
      have h := two_pow_128_lt_min_pasta; omega
    simp only [h1ge, ↓reduceIte]
    have hTaskOk1 : (Task.spawn fun _ => Pallas.isSatConstraintsFast pp.shapePrimary W1 pub1).get =
        Pallas.isSatConstraintsFast pp.shapePrimary W1 pub1 := rfl
    have hTaskW1 : (Task.spawn fun _ => rW1.foldChecked w1 T1 blinding.rT1 r1).get =
        rW1.foldChecked w1 T1 blinding.rT1 r1 := rfl
    have hTaskOk2 : (Task.spawn fun _ => Vesta.isSatConstraintsFast pp.shapeSecondary W2 pub2).get =
        Vesta.isSatConstraintsFast pp.shapeSecondary W2 pub2 := rfl
    dsimp only [bind, Except.bind, pure, Except.pure]
    rw [hu1_chk]
    dsimp only
    rw [hTaskOk1, hok1]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hCT1_chk]
    dsimp only
    rw [hFoldU1_chk]
    dsimp only
    rw [hl_u2_chk]
    dsimp only
    rw [hTaskOk2, hok2]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hTaskW1, hFoldW1_chk]
  · refine ⟨by omega, rfl, rfl, by simpa using two_pow_128_lt_min_pasta, ?_, ?_,
      hrU1'_xsz, Array.size_replicate,
      encodePub_vec2_size _ _, hrU1'_onW, hrU1'_onE,
      Vesta.isOnCurve_inf, Vesta.isOnCurve_inf, hl_u2_on,
      encodePub_vec2_getD0 _ _, encodePub_vec2_getD1 _ _,
      hrU1'_sat, hrU2_sat, hl_u2_sat,
      StepChain.succ (StepChain.zero z0) hPost⟩
    · dsimp only [snark]
      have hu0 : rU1.u.toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
      have hr1lt : r1.toNat < 2 ^ nifsChallBits := Pallas.NIFS.challenge_lt ..
      omega
    · dsimp only [snark]
      have hu0 : rU2.u.toNat = 0 := FieldModel.toNat_zero (F := PallasFp)
      omega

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
  obtain ⟨snark, hok, _, hinv⟩ :=
    init_complete_exact hComp hStep hPed1 hPed2 z0 (pp.evalStep userAdvice z0) userAdvice
      hPre hExact blinding
  exact ⟨snark, hok, hinv⟩

private theorem except_bind_ok_step {ε α β : Type} {x : Except ε α} {a : α}
    {f : α → Except ε β} {r : Except ε β} (hx : x = .ok a) (hf : f a = r) :
    (x >>= f) = r := by
  rw [hx]; exact hf

private theorem ite_false_step {α : Type} {p : Prop} [Decidable p] {a b c : α}
    (hp : ¬ p) (hb : b = c) : (if p then a else b) = c := by
  simp [hp, hb]

/-- Opaque evaluation helper for the recursive branch of `RecursiveSNARK.step`: peels each `if` and
`Except.bind` linearly via `ite_false_step` / `except_bind_ok_step` so the kernel proof term stays
O(n) with zero `Eq.ndrec` duplication over cryptographic terms. -/
private theorem proveStep_recursive_eval {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (snark : RecursiveSNARK arity)
    (userAdvice : UserH) (blinding : BlindingSchedule)
    (hi_pos : 0 < snark.i)
    (hNoWrapNext : (snark.i + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (T2 : Array PallasFp) (commT2 : Lurk.Vesta.Affine)
    (hCT2 : Vesta.commitTChecked pp.shapeSecondary pp.ckSecondary
      snark.rU2 snark.rW2 snark.l_u2 snark.l_w2 blinding.rT2 = .ok (T2, commT2))
    (rU2' : Vesta.RelaxedR1CSInstance)
    (hFoldU2 : snark.rU2.foldChecked snark.l_u2 commT2
      (Vesta.NIFS.challenge pp.digest.primary snark.rU2 snark.l_u2 commT2) = .ok rU2')
    (rW2' : RelaxedR1CSWitness PallasFp)
    (hFoldW2 : snark.rW2.foldChecked snark.l_w2 T2 blinding.rT2
      (Vesta.NIFS.challenge pp.digest.primary snark.rU2 snark.l_u2 commT2) = .ok rW2')
    (hwf1 : pp.shapePrimary.isWellFormed = true)
    (hW1_sz : (pp.compiledPrimary.witgen {
        userAdvice, ppDigest := pp.digest.primary, i := VestaFp.ofNat snark.i,
        z0 := snark.z0, zi := snark.zi,
        U2 := snark.rU2.toCycleInstance, u2 := snark.l_u2.toCycleInstance,
        commT2 := commT2.toCurvePoint, ri := snark.ri1, rNext := blinding.rNext1
      } (PubShape.encodePub (T := Vec 2)
        #v[ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0 (pp.evalStep userAdvice snark.zi)
            rU2'.toCycleInstance blinding.rNext1,
          VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat])).size = pp.shapePrimary.numAux)
    (hpub1_sz : (PubShape.encodePub (T := Vec 2)
        #v[ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0 (pp.evalStep userAdvice snark.zi)
            rU2'.toCycleInstance blinding.rNext1,
          VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat]).size = pp.shapePrimary.numPub)
    (hrW1_sz : snark.rW1.W.size = pp.shapePrimary.numAux)
    (hrE1_sz : snark.rW1.E.size = pp.shapePrimary.numCons)
    (hrX1_sz : snark.rU1.x.size = pp.shapePrimary.numPub)
    (T1 : Array VestaFp)
    (hT1 : Pallas.computeCrossTermAndSatFast pp.shapePrimary snark.rU1.u
      (R1CSShape.assembleRelaxed snark.rW1.W snark.rU1.u snark.rU1.x)
      (R1CSShape.assemble (pp.compiledPrimary.witgen {
        userAdvice, ppDigest := pp.digest.primary, i := VestaFp.ofNat snark.i,
        z0 := snark.z0, zi := snark.zi,
        U2 := snark.rU2.toCycleInstance, u2 := snark.l_u2.toCycleInstance,
        commT2 := commT2.toCurvePoint, ri := snark.ri1, rNext := blinding.rNext1
      } (PubShape.encodePub (T := Vec 2)
        #v[ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0 (pp.evalStep userAdvice snark.zi)
            rU2'.toCycleInstance blinding.rNext1,
          VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat]))
        (PubShape.encodePub (T := Vec 2)
          #v[ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0 (pp.evalStep userAdvice snark.zi)
              rU2'.toCycleInstance blinding.rNext1,
            VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat])) = (T1, true))
    (commT1 : Lurk.Pallas.Affine)
    (hcommT1 : Lurk.Pallas.commitBlindedAffineChecked pp.ckPrimary T1 blinding.rT1 = .ok commT1)
    (u1 : Pallas.R1CSInstance)
    (hu1 : Pallas.commitWitnessChecked pp.ckPrimary ⟨pp.compiledPrimary.witgen {
        userAdvice, ppDigest := pp.digest.primary, i := VestaFp.ofNat snark.i,
        z0 := snark.z0, zi := snark.zi,
        U2 := snark.rU2.toCycleInstance, u2 := snark.l_u2.toCycleInstance,
        commT2 := commT2.toCurvePoint, ri := snark.ri1, rNext := blinding.rNext1
      } (PubShape.encodePub (T := Vec 2)
        #v[ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0 (pp.evalStep userAdvice snark.zi)
            rU2'.toCycleInstance blinding.rNext1,
          VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat]), blinding.rW1⟩
      (PubShape.encodePub (T := Vec 2)
        #v[ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0 (pp.evalStep userAdvice snark.zi)
            rU2'.toCycleInstance blinding.rNext1,
          VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat]) = .ok u1)
    (rU1' : Pallas.RelaxedR1CSInstance)
    (hFoldU1 : snark.rU1.foldChecked u1 commT1
      (Pallas.NIFS.challenge pp.digest.secondary snark.rU1 u1 commT1) = .ok rU1')
    (rW1' : RelaxedR1CSWitness VestaFp)
    (hFoldW1 : snark.rW1.foldChecked ⟨pp.compiledPrimary.witgen {
        userAdvice, ppDigest := pp.digest.primary, i := VestaFp.ofNat snark.i,
        z0 := snark.z0, zi := snark.zi,
        U2 := snark.rU2.toCycleInstance, u2 := snark.l_u2.toCycleInstance,
        commT2 := commT2.toCurvePoint, ri := snark.ri1, rNext := blinding.rNext1
      } (PubShape.encodePub (T := Vec 2)
        #v[ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0 (pp.evalStep userAdvice snark.zi)
            rU2'.toCycleInstance blinding.rNext1,
          VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat]), blinding.rW1⟩ T1 blinding.rT1
      (Pallas.NIFS.challenge pp.digest.secondary snark.rU1 u1 commT1) = .ok rW1')
    (hok2 : Vesta.isSatConstraintsFast pp.shapeSecondary (pp.compiledSecondary.witgen {
        ppDigest := pp.digest.secondary, i := PallasFp.ofNat snark.i,
        U1 := snark.rU1.toCycleInstance, u1 := u1.toCycleInstance,
        commT1 := commT1.toCurvePoint, ri := snark.ri2, rNext := blinding.rNext2
      } (PubShape.encodePub (T := Vec 2)
        #v[PallasFp.ofNat (ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0
            (pp.evalStep userAdvice snark.zi) rU2'.toCycleInstance blinding.rNext1).toNat,
          ivcHashSecondary pp.digest.secondary (snark.i + 1)
            rU1'.toCycleInstance blinding.rNext2]))
      (PubShape.encodePub (T := Vec 2)
        #v[PallasFp.ofNat (ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0
            (pp.evalStep userAdvice snark.zi) rU2'.toCycleInstance blinding.rNext1).toNat,
          ivcHashSecondary pp.digest.secondary (snark.i + 1)
            rU1'.toCycleInstance blinding.rNext2]) = true)
    (l_u2 : Vesta.R1CSInstance)
    (hl_u2 : Vesta.commitWitnessChecked pp.ckSecondary ⟨pp.compiledSecondary.witgen {
        ppDigest := pp.digest.secondary, i := PallasFp.ofNat snark.i,
        U1 := snark.rU1.toCycleInstance, u1 := u1.toCycleInstance,
        commT1 := commT1.toCurvePoint, ri := snark.ri2, rNext := blinding.rNext2
      } (PubShape.encodePub (T := Vec 2)
        #v[PallasFp.ofNat (ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0
            (pp.evalStep userAdvice snark.zi) rU2'.toCycleInstance blinding.rNext1).toNat,
          ivcHashSecondary pp.digest.secondary (snark.i + 1)
            rU1'.toCycleInstance blinding.rNext2]), blinding.rW2⟩
      (PubShape.encodePub (T := Vec 2)
        #v[PallasFp.ofNat (ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0
            (pp.evalStep userAdvice snark.zi) rU2'.toCycleInstance blinding.rNext1).toNat,
          ivcHashSecondary pp.digest.secondary (snark.i + 1)
            rU1'.toCycleInstance blinding.rNext2]) = .ok l_u2) :
    RecursiveSNARK.step pp snark userAdvice blinding = .ok {
      rU1 := rU1', rW1 := rW1', rU2 := rU2', rW2 := rW2',
      l_u2,
      l_w2 := ⟨pp.compiledSecondary.witgen {
        ppDigest := pp.digest.secondary, i := PallasFp.ofNat snark.i,
        U1 := snark.rU1.toCycleInstance, u1 := u1.toCycleInstance,
        commT1 := commT1.toCurvePoint, ri := snark.ri2, rNext := blinding.rNext2
      } (PubShape.encodePub (T := Vec 2)
        #v[PallasFp.ofNat (ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0
            (pp.evalStep userAdvice snark.zi) rU2'.toCycleInstance blinding.rNext1).toNat,
          ivcHashSecondary pp.digest.secondary (snark.i + 1)
            rU1'.toCycleInstance blinding.rNext2]), blinding.rW2⟩,
      z0 := snark.z0, zi := pp.evalStep userAdvice snark.zi, i := snark.i + 1,
      ri1 := blinding.rNext1, ri2 := blinding.rNext2
    } := by
  unfold RecursiveSNARK.step proveStep
  refine ite_false_step (by simp [Nat.ne_of_gt hi_pos]) ?_
  refine ite_false_step (by omega) ?_
  refine ite_false_step (by simp) ?_
  refine except_bind_ok_step hCT2 ?_
  refine except_bind_ok_step hFoldU2 ?_
  refine ite_false_step (by
    simp only [hwf1, Bool.not_true, Bool.false_or, Bool.or_eq_true, bne_iff_ne, ne_eq,
      not_or, Classical.not_not]
    exact ⟨hW1_sz, hpub1_sz⟩) ?_
  refine ite_false_step (by simp [hrW1_sz, hrE1_sz, hrX1_sz]) ?_
  have hT1_1 : (Pallas.computeCrossTermAndSatFast pp.shapePrimary snark.rU1.u _ _).1 = T1 :=
    congrArg Prod.fst hT1
  have hT1_2 : (Pallas.computeCrossTermAndSatFast pp.shapePrimary snark.rU1.u _ _).2 = true :=
    congrArg Prod.snd hT1
  refine ite_false_step (by
    intro h; rw [Bool.not_eq_true'] at h; exact Bool.false_ne_true (h.symm.trans hT1_2)) ?_
  refine except_bind_ok_step (hT1_1.symm ▸ hcommT1) ?_
  refine except_bind_ok_step hu1 ?_
  refine except_bind_ok_step hFoldU1 ?_
  refine except_bind_ok_step hl_u2 ?_
  refine ite_false_step (by
    intro h; rw [Bool.not_eq_true'] at h; exact Bool.false_ne_true (h.symm.trans hok2)) ?_
  refine except_bind_ok_step (hT1_1.symm ▸ hFoldW1) ?_
  refine except_bind_ok_step hFoldW2 ?_
  rfl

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
    (userAdvice : UserH)
    (hPre : stepSpec.pre snark.zi)
    (hExact : ExactHonestStep step userAdvice snark.zi zNext)
    (blinding : BlindingSchedule := {}) :
    ∃ snark' : RecursiveSNARK arity,
      RecursiveSNARK.step pp snark userAdvice blinding = .ok snark' ∧
      snark'.zi = zNext ∧
      IVCInvariant stepSpec pp z0 (k + 1) snark' := by
  have hval := (PublicParams.isValid_eq_true_iff pp).mp hComp.valid
  obtain ⟨_, hwf1, hwf2, hck1Ge, _, hck2Ge, _, _, _, _⟩ := hval
  have hnumPub1 : pp.shapePrimary.numPub = 2 := by
    rw [hComp.shapePrim]; exact compiledPrimary_numPub hStep hComp.primComp
  have hnumPub2 : pp.shapeSecondary.numPub = 2 := by
    rw [hComp.shapeSec]; exact compiledSecondary_numPub hComp.secComp
  have hAux1 : pp.shapePrimary.numAux ≤ pp.ckPrimary.gens.size :=
    le_trans (Nat.le_max_left _ _) hck1Ge
  have hCons1 : pp.shapePrimary.numCons ≤ pp.ckPrimary.gens.size :=
    le_trans (Nat.le_max_right _ _) hck1Ge
  have hAux2 : pp.shapeSecondary.numAux ≤ pp.ckSecondary.gens.size :=
    le_trans (Nat.le_max_left _ _) hck2Ge
  have hCons2 : pp.shapeSecondary.numCons ≤ pp.ckSecondary.gens.size :=
    le_trans (Nat.le_max_right _ _) hck2Ge
  have hk_pos : 0 < k := hinv.step_pos
  have hk_lt_p : k < Pasta.p := by
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * 2 ^ nifsChallBits := Nat.mul_le_mul_left k Nat.one_le_two_pow
      _ < min Pasta.p Pasta.q := hinv.noWrap_k
      _ ≤ Pasta.p := Nat.min_le_left _ _
  have hk_lt_q : k < Pasta.q := lt_trans hk_lt_p pasta_p_lt_vesta_modulus
  -- 1. Secondary NIFS fold: fold snark.l_u2 into snark.rU2 on Vesta
  have hnoWrap2 : snark.rU2.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
    have hle := hinv.rU2_u_le
    have hnw := hinv.noWrap_k
    have hsub : (k - 1) * 2 ^ nifsChallBits + 2 ^ nifsChallBits = k * 2 ^ nifsChallBits := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    omega
  have hnifs2 := Vesta.NIFS.prove_verify_complete hPed2 pp.digest.primary pp.shapeSecondary
    hinv.sat_rU2 hinv.sat_l_u2 hnoWrap2 blinding.rT2
  set T2 := (Vesta.commitT pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2
    snark.l_u2 snark.l_w2 blinding.rT2).1
  set commT2 := (Vesta.commitT pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2
    snark.l_u2 snark.l_w2 blinding.rT2).2
  set r2 := Vesta.NIFS.challenge pp.digest.primary snark.rU2 snark.l_u2 commT2
  set rU2' := snark.rU2.fold snark.l_u2 commT2 r2
  set rW2' := snark.rW2.fold snark.l_w2 T2 blinding.rT2 r2
  have hfold2 := Vesta.isSatRelaxed_fold hPed2 pp.shapeSecondary
    hinv.sat_rU2 hinv.sat_l_u2 blinding.rT2 r2
  have hCT2_chk : Vesta.commitTChecked pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2
      snark.l_u2 snark.l_w2 blinding.rT2 = .ok (T2, commT2) := hfold2.1
  have hFoldU2_chk : snark.rU2.foldChecked snark.l_u2 commT2 r2 = .ok rU2' := hfold2.2.1
  have hFoldW2_chk : snark.rW2.foldChecked snark.l_w2 T2 blinding.rT2 r2 = .ok rW2' := hfold2.2.2.1
  have hrU2'_sat : Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary rU2' rW2' = true :=
    hfold2.2.2.2
  have hrU2'_onW : rU2'.commW.isOnCurve = true := hnifs2.2.2.2.1
  have hrU2'_onE : rU2'.commE.isOnCurve = true := hnifs2.2.2.2.2.1
  have hrU2'_u : rU2'.u.toNat = snark.rU2.u.toNat + r2.toNat := hnifs2.2.2.2.2.2.1
  have hrU2'_xsz : rU2'.x.size = 2 := hnumPub2 ▸ hnifs2.2.2.2.2.2.2.1
  have hrU2'_cyc : rU2'.toCycleInstance =
      primaryNIFSFold pp.digest.primary snark.rU2.toCycleInstance
        snark.l_u2.toCycleInstance commT2.toCurvePoint := by
    have hc := hnifs2.2.2.2.2.2.2.2
    rw [hnumPub2] at hc
    exact vesta_toCycleInstance_of_verify_eq hc
  have hT2_sz : T2.size = pp.shapeSecondary.numCons := by
    have hTspec := Vesta.commitT_eq_spec hPed2 pp.shapeSecondary snark.rU2 snark.rW2
      snark.l_u2 snark.l_w2 blinding.rT2 hCons2
    have hTeq : T2 = computeCrossTerm pp.shapeSecondary snark.rU2.u
        (R1CSShape.assembleRelaxed snark.rW2.W snark.rU2.u snark.rU2.x)
        (R1CSShape.assemble snark.l_w2.W snark.l_u2.x) := hTspec.1
    rw [hTeq, computeCrossTerm_size]
  have hcommT2_on : commT2.isOnCurve = true := by
    have hTspec := Vesta.commitT_eq_spec hPed2 pp.shapeSecondary snark.rU2 snark.rW2
      snark.l_u2 snark.l_w2 blinding.rT2 hCons2
    have hceq : commT2 = Lurk.Vesta.commitBlindedAffine pp.ckSecondary T2 blinding.rT2 := hTspec.2
    rw [hceq]
    exact hPed2.commitBlindedAffine_isOnCurve T2 blinding.rT2 (hT2_sz ▸ hCons2)
  -- 2. User step evaluation & Primary augmented circuit completeness at i = k ≥ 1
  obtain ⟨hevalEq, hPostFn⟩ := PublicParams.evalStep_exact hComp hStep hExact
  have hPost : stepSpec.post snark.zi zNext := hPostFn hPre
  set zNextEval := pp.evalStep userAdvice snark.zi
  have hzNextEq : zNextEval = zNext := hevalEq
  set h1Out := ivcHashPrimary pp.digest.primary (k + 1) snark.z0 zNextEval
    rU2'.toCycleInstance blinding.rNext1
  set secFwd : VestaFp := VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat
  set pub1 : Array VestaFp := PubShape.encodePub (T := Vec 2) #v[h1Out, secFwd]
  set adv1 : PrimaryAdvice arity UserH := {
    userAdvice, ppDigest := pp.digest.primary, i := VestaFp.ofNat k,
    z0 := snark.z0, zi := snark.zi,
    U2 := snark.rU2.toCycleInstance, u2 := snark.l_u2.toCycleInstance,
    commT2 := commT2.toCurvePoint, ri := snark.ri1, rNext := blinding.rNext1
  }
  have hikV_ne : VestaFp.ofNat k ≠ (0 : VestaFp) := vestaFp_ofNat_ne_zero hk_pos hk_lt_q
  have hadv1 : exactPrimaryAdvice step adv1 zNextEval #v[h1Out, secFwd] := by
    refine ⟨fun h0 => absurd h0 hikV_ne, fun _ => ?_,
      Vesta.cycleRunningValid_toCycleInstanceWith hinv.rU2_commW_onCurve hinv.rU2_commE_onCurve,
      fun j hj => (Vesta.toCycleInstanceWith_relaxed_x_canonical snark.rU2 j hj).2,
      ⟨Vesta.onCurve_toCurvePoint hinv.l_u2_commW_onCurve, Vesta.onCurve_toCurvePoint hcommT2_on⟩,
      fun j hj => Vesta.toCycleInstanceWith_r1cs_x_canonical snark.l_u2 j hj,
      hzNextEq.symm ▸ hExact, ?_, ?_⟩
    · -- adv1.u2.x[0] = (primaryIVCHashOut ...).hLimbs
      simp only [adv1, Vesta.R1CSInstance.toCycleInstance, Vesta.R1CSInstance.toCycleInstanceWith,
        Vector.getElem_ofFn, hinv.z0_eq]
      have h0eq : snark.l_u2.x.getD 0 PallasFp.zero =
          PallasFp.ofNat (ivcHashPrimary pp.digest.primary k z0 snark.zi
            snark.rU2.toCycleInstance snark.ri1).toNat := hinv.hash_primary
      rw [h0eq, PallasFp.toNat_natCast]
      have hlt250 : (ivcHashPrimary pp.digest.primary k z0 snark.zi
          snark.rU2.toCycleInstance snark.ri1).toNat < 2 ^ novaHashBits :=
        (primaryIVCHashOut_props pp.digest.primary (VestaFp.ofNat k) z0 snark.zi
          snark.rU2.toCycleInstance snark.ri1).2.2
      rw [Nat.mod_eq_of_lt (lt_trans hlt250 two_pow_250_lt_p)]
      exact (primaryIVCHashOut_hLimbs_eq pp.digest.primary (VestaFp.ofNat k) z0 snark.zi
        snark.rU2.toCycleInstance snark.ri1).symm
    · -- pubIO[0] = (primaryIVCHashOut ppDigest (k + 1) ...).hNative
      simp only [adv1, primaryNextU2, hikV_ne, ↓reduceIte, vestaFp_ofNat_add_one,
        primaryIVCHashOut_ofNat, ← hrU2'_cyc]
      rfl
    · -- pubIO[1] = limbsToNat 64 adv1.u2.x[1]
      simp only [adv1, hikV_ne, ↓reduceIte, Vesta.R1CSInstance.toCycleInstance,
        Vesta.R1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn, secFwd]
      have hltP : (snark.l_u2.x.getD 1 PallasFp.zero).toNat < Pasta.p :=
        FieldModel.toNat_lt (F := PallasFp) _
      rw [limbsToNat_natToLimbs vesta_two_pow_64_le
        (lt_trans hltP (by decide : Pasta.p < (2 ^ 64) ^ 4))]
      rfl
  have hprimSatC : pp.compiledPrimary.isSat adv1 pub1 = true :=
    compilePrimaryAugmented_complete_exact hStep hComp.primComp hadv1
  set W1 := pp.compiledPrimary.witgen adv1 pub1
  have hW1_sz : W1.size = pp.shapePrimary.numAux := by
    rw [hComp.shapePrim]; exact compiledPrimary_witgen_size hStep hComp.primComp adv1 pub1
  have hpub1_sz : pub1.size = pp.shapePrimary.numPub := by
    rw [hnumPub1]; exact encodePub_vec2_size _ _
  have hsat1_raw : pp.shapePrimary.r1cs.isSat (R1CS.assemble W1 pub1) = true := by
    rw [hComp.shapePrim]
    simpa [R1CSShape.ofCompiled, Compiled.isSat, Compiled.assignment] using hprimSatC
  have hsat1_cons : pp.shapePrimary.SatConstraints W1 pub1 :=
    (isSatConstraints_eq_true_iff ..).mp
      ((isSatConstraints_iff_r1cs_isSat _ _ _ hwf1 hW1_sz hpub1_sz).mpr hsat1_raw)
  -- Running Primary witness sizes from hinv.sat_rU1
  have hr1_unp := (Pallas.isSatRelaxed_eq_true_iff hPed1 pp.shapePrimary snark.rU1 snark.rW1).mp hinv.sat_rU1
  obtain ⟨_, ⟨_, hrW1_sz, hrE1_sz, hrX1_sz, _⟩, _, _⟩ := hr1_unp
  -- 3. Fused Primary sat + cross-term + commitment + NIFS fold on Pallas
  set w1 : R1CSWitness VestaFp := ⟨W1, blinding.rW1⟩
  have hu1_chk : Pallas.commitWitnessChecked pp.ckPrimary w1 pub1 =
      .ok (Pallas.commitWitness pp.ckPrimary w1 pub1) :=
    (Pallas.commitWitnessChecked_eq_ok_iff ..).mpr ⟨hW1_sz ▸ hAux1, rfl⟩
  set u1 := Pallas.commitWitness pp.ckPrimary w1 pub1
  have hu1_sat : Pallas.isSat pp.shapePrimary pp.ckPrimary u1 w1 = true :=
    (Pallas.isSat_eq_true_iff ..).mpr ⟨hAux1, hsat1_cons, rfl⟩
  set z1 := R1CSShape.assembleRelaxed snark.rW1.W snark.rU1.u snark.rU1.x
  set z2 := R1CSShape.assemble W1 pub1
  have hCTSat := Pallas.computeCrossTermAndSatFast_spec pp.shapePrimary snark.rU1.u z1 z2
  set T1 := (Pallas.computeCrossTermAndSatFast pp.shapePrimary snark.rU1.u z1 z2).1
  set ok1 := (Pallas.computeCrossTermAndSatFast pp.shapePrimary snark.rU1.u z1 z2).2
  have hok1 : ok1 = true := hCTSat.2.mpr hsat1_cons.2.2.2
  have hT1_eq : T1 = computeCrossTerm pp.shapePrimary snark.rU1.u z1 z2 := hCTSat.1
  have hT1_sz : T1.size = pp.shapePrimary.numCons := by rw [hT1_eq, computeCrossTerm_size]
  have hcommT1_chk : Lurk.Pallas.commitBlindedAffineChecked pp.ckPrimary T1 blinding.rT1 =
      .ok (Lurk.Pallas.commitBlindedAffine pp.ckPrimary T1 blinding.rT1) :=
    (Pallas.commitBlindedAffineChecked_eq_ok_iff ..).mpr ⟨hT1_sz ▸ hCons1, rfl⟩
  set commT1 := Lurk.Pallas.commitBlindedAffine pp.ckPrimary T1 blinding.rT1
  -- Show (T1, commT1) agrees with Pallas.commitT so we can apply NIFS.prove_verify_complete!
  have hCT1_eq : Pallas.commitT pp.shapePrimary pp.ckPrimary snark.rU1 snark.rW1 u1 w1 blinding.rT1 =
      (T1, commT1) := by
    have hspec := Pallas.commitT_eq_spec hPed1 pp.shapePrimary snark.rU1 snark.rW1 u1 w1
      blinding.rT1 hCons1
    refine Prod.ext (hspec.1.trans hT1_eq.symm) ?_
    rw [hspec.2, hspec.1.trans hT1_eq.symm]
  have hnoWrap1 : snark.rU1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
    have hlt := hinv.rU1_u_lt
    have hadd : k * 2 ^ nifsChallBits + 2 ^ nifsChallBits = (k + 1) * 2 ^ nifsChallBits := by
      simp [Nat.succ_mul]
    omega
  have hnifs1 := Pallas.NIFS.prove_verify_complete hPed1 pp.digest.secondary pp.shapePrimary
    hinv.sat_rU1 hu1_sat hnoWrap1 blinding.rT1
  set r1 := Pallas.NIFS.challenge pp.digest.secondary snark.rU1 u1 commT1
  set rU1' := snark.rU1.fold u1 commT1 r1
  set rW1' := snark.rW1.fold w1 T1 blinding.rT1 r1
  have hprove1_eq : Pallas.NIFS.prove pp.digest.secondary pp.shapePrimary pp.ckPrimary
      snark.rU1 snark.rW1 u1 w1 blinding.rT1 = (⟨commT1⟩, rU1', rW1') := by
    unfold Pallas.NIFS.prove
    rw [hCT1_eq]
    rfl
  rw [hprove1_eq] at hnifs1
  have hFoldU1_chk : snark.rU1.foldChecked u1 commT1 r1 = .ok rU1' :=
    (Pallas.RelaxedR1CSInstance.foldChecked_eq_ok_iff ..).mpr ⟨hrX1_sz.trans hpub1_sz.symm, rfl⟩
  have hFoldW1_chk : snark.rW1.foldChecked w1 T1 blinding.rT1 r1 = .ok rW1' :=
    (RelaxedR1CSWitness.foldChecked_eq_ok_iff ..).mpr
      ⟨hrW1_sz.trans hW1_sz.symm, hrE1_sz.trans hT1_sz.symm, rfl⟩
  have hrU1'_sat : Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary rU1' rW1' = true :=
    hnifs1.2.2.1
  have hrU1'_onW : rU1'.commW.isOnCurve = true := hnifs1.2.2.2.1
  have hrU1'_onE : rU1'.commE.isOnCurve = true := hnifs1.2.2.2.2.1
  have hrU1'_u : rU1'.u.toNat = snark.rU1.u.toNat + r1.toNat := hnifs1.2.2.2.2.2.1
  have hrU1'_xsz : rU1'.x.size = 2 := hnumPub1 ▸ hnifs1.2.2.2.2.2.2.1
  have hrU1'_cyc : rU1'.toCycleInstance =
      secondaryNIFSFold pp.digest.secondary snark.rU1.toCycleInstance
        u1.toCycleInstance commT1.toCurvePoint := by
    have hc := hnifs1.2.2.2.2.2.2.2
    rw [hnumPub1] at hc
    exact pallas_toCycleInstance_of_verify_eq hc
  -- 4. Secondary augmented circuit completeness at i = k ≥ 1
  set h2Out := ivcHashSecondary pp.digest.secondary (k + 1) rU1'.toCycleInstance blinding.rNext2
  set pub2 : Array PallasFp := PubShape.encodePub (T := Vec 2) #v[PallasFp.ofNat h1Out.toNat, h2Out]
  set adv2 : SecondaryAdvice := {
    ppDigest := pp.digest.secondary, i := PallasFp.ofNat k,
    U1 := snark.rU1.toCycleInstance, u1 := u1.toCycleInstance,
    commT1 := commT1.toCurvePoint, ri := snark.ri2, rNext := blinding.rNext2
  }
  have hikP_ne : PallasFp.ofNat k ≠ (0 : PallasFp) := pallasFp_ofNat_ne_zero hk_pos hk_lt_p
  have hh1Out_lt : h1Out.toNat < 2 ^ novaHashBits :=
    (primaryIVCHashOut_props pp.digest.primary (VestaFp.ofNat (k + 1)) snark.z0 zNextEval
      rU2'.toCycleInstance blinding.rNext1).2.2
  have hpub2_0_toNat : (PallasFp.ofNat h1Out.toNat).toNat = h1Out.toNat := by
    rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt (lt_trans hh1Out_lt two_pow_250_lt_p)]
  have hu1_onW : u1.commW.isOnCurve = true :=
    hPed1.commitBlindedAffine_isOnCurve W1 blinding.rW1 (hW1_sz ▸ hAux1)
  have hcommT1_on : commT1.isOnCurve = true :=
    hPed1.commitBlindedAffine_isOnCurve T1 blinding.rT1 (hT1_sz ▸ hCons1)
  have hadv2 : secondaryAugmentedAdvice adv2 #v[PallasFp.ofNat h1Out.toNat, h2Out] := by
    refine ⟨fun h0 => absurd h0 hikP_ne, fun _ => ?_,
      Pallas.cycleRunningValid_toCycleInstanceWith hinv.rU1_commW_onCurve hinv.rU1_commE_onCurve,
      fun j hj => (Pallas.toCycleInstanceWith_relaxed_x_canonical snark.rU1 j hj).2,
      ⟨Pallas.onCurve_toCurvePoint hu1_onW, Pallas.onCurve_toCurvePoint hcommT1_on⟩,
      fun j hj => Pallas.toCycleInstanceWith_r1cs_x_canonical u1 j hj,
      ⟨by change (PallasFp.ofNat h1Out.toNat).toNat < 2 ^ novaHashBits
          rw [hpub2_0_toNat]; exact hh1Out_lt, ?_⟩, ?_⟩
    · -- adv2.u1.x[1] = (secondaryIVCHashOut pp.digest.secondary k snark.rU1 ri2).hLimbs
      change u1.toCycleInstance.x[1] =
        (secondaryIVCHashOut pp.digest.secondary (PallasFp.ofNat k)
          snark.rU1.toCycleInstance snark.ri2).hLimbs
      rw [pallas_commitWitness_toCycleInstance_x _ _ _ 1 (by omega), encodePub_vec2_getD1]
      have hsecEq : snark.l_u2.x.getD 1 PallasFp.zero =
          ivcHashSecondary pp.digest.secondary k snark.rU1.toCycleInstance snark.ri2 :=
        hinv.hash_secondary
      change natToLimbs (F := PallasFp) 4 64
          (VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat).toNat = _
      rw [hsecEq, VestaFp.toNat_natCast]
      have hltP : (ivcHashSecondary pp.digest.secondary k snark.rU1.toCycleInstance snark.ri2).toNat < Pasta.q :=
        lt_trans (FieldModel.toNat_lt (F := PallasFp) _) pasta_p_lt_vesta_modulus
      rw [Nat.mod_eq_of_lt hltP]
      exact (secondaryIVCHashOut_hLimbs_eq pp.digest.secondary (PallasFp.ofNat k)
        snark.rU1.toCycleInstance snark.ri2).symm
    · -- limbsToNat 64 adv2.u1.x[0] = (PallasFp.ofNat h1Out.toNat).toNat
      change limbsToNat 64 u1.toCycleInstance.x[0] = (PallasFp.ofNat h1Out.toNat).toNat
      rw [pallas_commitWitness_toCycleInstance_x _ _ _ 0 (by omega), encodePub_vec2_getD0,
        hpub2_0_toNat]
      exact limbsToNat_natToLimbs pallas_two_pow_64_le
        (lt_trans hh1Out_lt (lt_trans two_pow_250_lt_q (by decide : Pasta.q < (2 ^ 64) ^ 4)))
    · -- h2Out = (secondaryIVCHashOut pp.digest.secondary (k + 1) ...).hNative
      change ivcHashSecondary pp.digest.secondary (k + 1) rU1'.toCycleInstance blinding.rNext2 =
        (secondaryIVCHashOut pp.digest.secondary (PallasFp.ofNat k + 1)
          (secondaryNIFSFold pp.digest.secondary snark.rU1.toCycleInstance
            u1.toCycleInstance commT1.toCurvePoint) blinding.rNext2).hNative
      rw [pallasFp_ofNat_add_one, ← hrU1'_cyc]
      rfl
  have hsecSatC : pp.compiledSecondary.isSat adv2 pub2 = true :=
    compileSecondaryAugmented_complete hComp.secComp hadv2
  set W2 := pp.compiledSecondary.witgen adv2 pub2
  have hW2_sz : W2.size = pp.shapeSecondary.numAux := by
    rw [hComp.shapeSec]; exact compiledSecondary_witgen_size hComp.secComp adv2 pub2
  have hpub2_sz : pub2.size = pp.shapeSecondary.numPub := by
    rw [hnumPub2]; exact encodePub_vec2_size _ _
  have hok2 : Vesta.isSatConstraintsFast pp.shapeSecondary W2 pub2 = true := by
    rw [Vesta.isSatConstraintsFast_eq, isSatConstraints_iff_r1cs_isSat _ _ _ hwf2 hW2_sz hpub2_sz]
    rw [hComp.shapeSec]
    simpa [R1CSShape.ofCompiled, Compiled.isSat, Compiled.assignment] using hsecSatC
  set l_w2 : R1CSWitness PallasFp := ⟨W2, blinding.rW2⟩
  have hl_u2_chk : Vesta.commitWitnessChecked pp.ckSecondary l_w2 pub2 =
      .ok (Vesta.commitWitness pp.ckSecondary l_w2 pub2) :=
    (Vesta.commitWitnessChecked_eq_ok_iff ..).mpr ⟨hW2_sz ▸ hAux2, rfl⟩
  set l_u2 := Vesta.commitWitness pp.ckSecondary l_w2 pub2
  have hl_u2_sat : Vesta.isSat pp.shapeSecondary pp.ckSecondary l_u2 l_w2 = true := by
    rw [Vesta.isSat_eq_true_iff]
    refine ⟨hAux2, (isSatConstraints_eq_true_iff ..).mp (by rwa [← Vesta.isSatConstraintsFast_eq]), rfl⟩
  have hl_u2_on : l_u2.commW.isOnCurve = true :=
    hPed2.commitBlindedAffine_isOnCurve W2 blinding.rW2 (hW2_sz ▸ hAux2)
  let snark' : RecursiveSNARK arity := {
    rU1 := rU1', rW1 := rW1', rU2 := rU2', rW2 := rW2', l_u2, l_w2,
    z0 := snark.z0, zi := zNextEval, i := k + 1, ri1 := blinding.rNext1, ri2 := blinding.rNext2
  }
  refine ⟨snark', ?_, hzNextEq, ?_⟩
  · have hsi := hinv.step_eq
    have hev := proveStep_recursive_eval pp snark userAdvice blinding
      (hsi ▸ hk_pos) (hsi ▸ hNoWrapNext)
      T2 commT2 hCT2_chk rU2' hFoldU2_chk rW2' hFoldW2_chk
      hwf1 (hsi ▸ hW1_sz) (hsi ▸ hpub1_sz) hrW1_sz hrE1_sz hrX1_sz
      T1 (hsi ▸ Prod.ext rfl hok1) commT1 hcommT1_chk u1 (hsi ▸ hu1_chk)
      rU1' hFoldU1_chk rW1' (hsi ▸ hFoldW1_chk)
      (hsi ▸ hok2) l_u2 (hsi ▸ hl_u2_chk)
    rw [hsi] at hev
    exact hev
  · refine ⟨by omega, rfl, hinv.z0_eq, hNoWrapNext, ?_, ?_,
      hrU1'_xsz, hrU2'_xsz, encodePub_vec2_size _ _,
      hrU1'_onW, hrU1'_onE, hrU2'_onW, hrU2'_onE, hl_u2_on,
      by rw [← hinv.z0_eq]; exact encodePub_vec2_getD0 _ _,
      encodePub_vec2_getD1 _ _,
      hrU1'_sat, hrU2'_sat, hl_u2_sat,
      StepChain.succ hinv.chain (show stepSpec.post snark.zi zNextEval from hzNextEq.symm ▸ hPost)⟩
    · dsimp only [snark']
      have hr1lt : r1.toNat < 2 ^ nifsChallBits := Pallas.NIFS.challenge_lt ..
      have hlt := hinv.rU1_u_lt
      have hadd : k * 2 ^ nifsChallBits + 2 ^ nifsChallBits = (k + 1) * 2 ^ nifsChallBits := by
        simp [Nat.succ_mul]
      omega
    · dsimp only [snark']
      have hr2lt : r2.toNat < 2 ^ nifsChallBits := Vesta.NIFS.challenge_lt ..
      have hle := hinv.rU2_u_le
      have hsub : (k - 1) * 2 ^ nifsChallBits + 2 ^ nifsChallBits = k * 2 ^ nifsChallBits := by
        cases k with
        | zero => omega
        | succ m => simp [Nat.succ_mul]
      simp only [Nat.add_sub_cancel]
      omega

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
        snark.zi = traj (m + 1) ∧
        IVCInvariant stepSpec pp (traj 0) (m + 1) snark := by
    intro m
    induction m with
    | zero =>
      intro h0
      obtain ⟨s, hs, hzi, hinv⟩ := init_complete_exact hComp hStep hPed1 hPed2
        (traj 0) (traj 1) (advs 0) (hPre 0 h0) (hExact 0 h0) (blinds 0)
      exact ⟨s, hs, hzi, hinv⟩
    | succ m ih =>
      intro hm
      obtain ⟨prev, hprevOk, hprevZi, hprevInv⟩ := ih (Nat.le_of_succ_le hm)
      have hnw' : (m + 1 + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
        have hle : (m + 1 + 1) * 2 ^ nifsChallBits ≤ (extraSteps + 1) * 2 ^ nifsChallBits :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨snark', hstepOk, hzi', hinv'⟩ := step_complete_exact hComp hStep hPed1 hPed2
        hprevInv hnw' (advs (m + 1)) (hprevZi.symm ▸ hPre (m + 1) hm)
        (hprevZi.symm ▸ hExact (m + 1) hm) (blinds (m + 1))
      refine ⟨snark', ?_, hzi', hinv'⟩
      simp only [proveSteps, bind, Except.bind, hprevOk]
      exact hstepOk
  obtain ⟨snark, hok, hzi, hinv⟩ := hmain extraSteps (Nat.le_refl _)
  have ⟨_, _, hver, hverChk⟩ := hinv.verify_ok hComp.valid
  exact ⟨snark, hok, hzi, hinv, hzi ▸ hver, hzi ▸ hverChk⟩

/-- **End-to-end multi-step `RecursiveSNARK` completeness (`numSteps = extraSteps + 1 ≥ 1`)**:
under `CompiledPublicParams step pp`, `LawfulStepCircuit step stepSpec` (deterministic and
precondition-preserving), `PedersenHomomorphic` on both commitment keys, valid initial precondition
`stepSpec.pre z0`, valid advice along the trajectory, and `AUD-20` (`numSteps * 2 ^ 128 < min(p, q)`),
`proveSteps` succeeds and produces `snark` satisfying:
1. `IVCInvariant stepSpec pp z0 numSteps snark` (including `CycleRunningValid`, `isSatRelaxed`,
   D62 hash chain, and `StepChain stepSpec.post numSteps z0 snark.zi`),
2. `RecursiveSNARK.verify pp snark numSteps z0 = .ok snark.zi`,
3. `RecursiveSNARK.verifyChecked pp snark numSteps z0 = .ok snark.zi`. -/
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
  have haux : ∀ m, (m + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q →
      ∃ snark : RecursiveSNARK arity,
        proveSteps pp z0 advs blinds m = .ok snark ∧
        IVCInvariant stepSpec pp z0 (m + 1) snark ∧
        stepSpec.pre snark.zi := by
    intro m
    induction m with
    | zero =>
      intro _
      have hadv0 : stepSpec.advice (advs 0) z0 := hAdvs 0 z0 (StepChain.zero z0) hPre0
      obtain ⟨s, hs, hinv⟩ := init_complete hComp hStep hDet hPed1 hPed2 z0 (advs 0)
        hPre0 hadv0 (blinds 0)
      have hpre1 : stepSpec.pre s.zi := by
        cases hinv.chain with
        | succ h0 hpost =>
            cases h0
            exact hPrePres z0 s.zi hPre0 hpost
      exact ⟨s, hs, hinv, hpre1⟩
    | succ m ih =>
      intro hnw
      have hnwPrev : (m + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) hnw
      obtain ⟨prev, hprev, hinvPrev, hprePrev⟩ := ih hnwPrev
      have hadvNext : stepSpec.advice (advs (m + 1)) prev.zi :=
        hAdvs (m + 1) prev.zi hinvPrev.chain hprePrev
      obtain ⟨snark', hstepOk, hinv'⟩ := step_complete hComp hStep hDet hPed1 hPed2
        hinvPrev hnw (advs (m + 1)) hprePrev hadvNext (blinds (m + 1))
      have hpreNext : stepSpec.pre snark'.zi := by
        cases hinv'.chain with
        | succ hprevC hpost =>
            have hdetChain : ∀ {n z1 z2}, StepChain stepSpec.post n z0 z1 →
                StepChain stepSpec.post n z0 z2 → z1 = z2 := by
              intro n
              induction n with
              | zero =>
                  intro z1 z2 h1 h2; cases h1; cases h2; rfl
              | succ n ihC =>
                  intro z1 z2 h1 h2
                  cases h1 with | succ h1p hp1 =>
                  cases h2 with | succ h2p hp2 =>
                  have heq := ihC h1p h2p
                  subst heq
                  exact hDet _ _ _ hp1 hp2
            have heq := hdetChain hprevC hinvPrev.chain
            subst heq
            exact hPrePres prev.zi snark'.zi hprePrev hpost
      refine ⟨snark', ?_, hinv', hpreNext⟩
      unfold proveSteps
      simp only [bind, Except.bind, hprev, hstepOk]
  obtain ⟨snark, hok, hinv, _⟩ := haux extraSteps hNoWrap
  have hver := hinv.verify_ok hComp.valid
  exact ⟨snark, hok, hinv, hver.2.2.1, hver.2.2.2⟩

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

private theorem primaryIVCHashVal_mk {arity : Nat} (ppDigest i : VestaFp)
    (z0 zi : Vector VestaFp arity) (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp) (r : VestaFp) :
    primaryIVCHashVal ⟨ppDigest, i, z0, zi, U2, r⟩ =
      (primaryIVCHashOut ppDigest i z0 zi U2 r).hNative := rfl

private theorem secondaryIVCHashVal_mk (ppDigest i : PallasFp)
    (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp) (r : PallasFp) :
    secondaryIVCHashVal ⟨ppDigest, i, #v[], #v[], U1, r⟩ =
      (secondaryIVCHashOut ppDigest i U1 r).hNative := rfl

/-- A concrete Primary IVC hash collision between two specific distinct preimages `a ≠ b`. -/
def PrimaryHashCollision {arity : Nat} (a b : IVCStateHashInput arity 2 4 VestaFp) : Prop :=
  a ≠ b ∧ primaryIVCHashVal a = primaryIVCHashVal b

/-- A concrete Secondary IVC hash collision between two specific distinct preimages `a ≠ b`. -/
def SecondaryHashCollision (a b : IVCStateHashInput 0 2 4 PallasFp) : Prop :=
  a ≠ b ∧ secondaryIVCHashVal a = secondaryIVCHashVal b

/-- Abstract single-step NIFS witness extractor for `PublicParams` (modeling Fiat-Shamir
3-challenge rewinding whose algebraic extraction core is proved in
`Lurk.Nova.{Pallas,Vesta}.extract_of_three_challenges`).

Given a satisfied folded relaxed instance `(rU, rW)` and an accepting in-circuit verifier witness
`(U_prev, u_fresh, commT)` whose fold matches `rU.toCycleInstance` under `CycleRunningValid`,
extracts canonical native pre-fold witnesses `(U_prev_nat, W_prev, w_fresh)`. -/
structure NIFSExtractor {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH) where
  extractPrimary :
    ∀ (rU1 : Pallas.RelaxedR1CSInstance) (rW1 : RelaxedR1CSWitness VestaFp)
      (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp)
      (u1 : CycleR1CSInstance 2 4 PallasFp)
      (commT1 : CurvePoint PallasFp),
      Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary rU1 rW1 = true →
      onCurve Lurk.Pallas.b u1.commW →
      onCurve Lurk.Pallas.b commT1 →
      (∀ j (hj : j < 2), limbsBounded 64 u1.x[j] ∧ limbsToNat 64 u1.x[j] < Pasta.q) →
      (CycleRunningValid Lurk.Pallas.b 64 U1 →
        rU1.toCycleInstance = secondaryNIFSFold pp.digest.secondary U1 u1 commT1) →
      { res : Pallas.RelaxedR1CSInstance × RelaxedR1CSWitness VestaFp × R1CSWitness VestaFp //
        res.1.toCycleInstance = U1 ∧
        res.1.commW.isOnCurve = true ∧
        res.1.commE.isOnCurve = true ∧
        res.1.x.size = 2 ∧
        res.1.u.toNat < Pasta.p ∧
        Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary res.1 res.2.1 = true ∧
        Pallas.isSat pp.shapePrimary pp.ckPrimary
          (Pallas.R1CSInstance.ofCycleInstance u1) res.2.2 = true }
  extractSecondary :
    ∀ (rU2 : Vesta.RelaxedR1CSInstance) (rW2 : RelaxedR1CSWitness PallasFp)
      (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp)
      (u2 : CycleR1CSInstance 2 4 VestaFp)
      (commT2 : CurvePoint VestaFp),
      Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary rU2 rW2 = true →
      onCurve Lurk.Vesta.b u2.commW →
      onCurve Lurk.Vesta.b commT2 →
      (∀ j (hj : j < 2), limbsBounded 64 u2.x[j] ∧ limbsToNat 64 u2.x[j] < Pasta.p) →
      (CycleRunningValid Lurk.Vesta.b 64 U2 →
        rU2.toCycleInstance = primaryNIFSFold pp.digest.primary U2 u2 commT2) →
      { res : Vesta.RelaxedR1CSInstance × RelaxedR1CSWitness PallasFp × R1CSWitness PallasFp //
        res.1.toCycleInstance = U2 ∧
        res.1.commW.isOnCurve = true ∧
        res.1.commE.isOnCurve = true ∧
        res.1.x.size = 2 ∧
        Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary res.1 res.2.1 = true ∧
        Vesta.isSat pp.shapeSecondary pp.ckSecondary
          (Vesta.R1CSInstance.ofCycleInstance u2) res.2.2 = true }

/-- Scoped single-step padded NIFS witness extractor for `PublicParams` (`AUD-40`):
exact padded analogue of `NIFSExtractor pp` using length-`shape.ipaKeySize` commitment openings
(`Pallas/Vesta.isSatRelaxedPadded` and `Pallas/Vesta.isSatPadded`, matching `microsoft/Nova`'s
`S.pad()`). Used by `CompressedSNARK.verify_sound` where Spartan + ZK-IPA opens length-`ipaKeySize`
vectors and leaves slack generators `[numAux..ipaKeySize)` unconstrained by R1CS constraints. -/
structure CompressedNIFSExtractor {arity : Nat} {UserH : Type} (pp : PublicParams arity UserH) where
  extractPrimary :
    ∀ (rU1 : Pallas.RelaxedR1CSInstance) (rW1 : RelaxedR1CSWitness VestaFp)
      (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp)
      (u1 : CycleR1CSInstance 2 4 PallasFp)
      (commT1 : CurvePoint PallasFp),
      Pallas.isSatRelaxedPadded pp.shapePrimary pp.ckPrimary rU1 rW1 →
      onCurve Lurk.Pallas.b u1.commW →
      onCurve Lurk.Pallas.b commT1 →
      (∀ j (hj : j < 2), limbsBounded 64 u1.x[j] ∧ limbsToNat 64 u1.x[j] < Pasta.q) →
      (CycleRunningValid Lurk.Pallas.b 64 U1 →
        rU1.toCycleInstance = secondaryNIFSFold pp.digest.secondary U1 u1 commT1) →
      { res : Pallas.RelaxedR1CSInstance × RelaxedR1CSWitness VestaFp × R1CSWitness VestaFp //
        res.1.toCycleInstance = U1 ∧
        res.1.commW.isOnCurve = true ∧
        res.1.commE.isOnCurve = true ∧
        res.1.x.size = 2 ∧
        res.1.u.toNat < Pasta.p ∧
        Pallas.isSatRelaxedPadded pp.shapePrimary pp.ckPrimary res.1 res.2.1 ∧
        Pallas.isSatPadded pp.shapePrimary pp.ckPrimary
          (Pallas.R1CSInstance.ofCycleInstance u1) res.2.2 }
  extractSecondary :
    ∀ (rU2 : Vesta.RelaxedR1CSInstance) (rW2 : RelaxedR1CSWitness PallasFp)
      (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp)
      (u2 : CycleR1CSInstance 2 4 VestaFp)
      (commT2 : CurvePoint VestaFp),
      Vesta.isSatRelaxedPadded pp.shapeSecondary pp.ckSecondary rU2 rW2 →
      onCurve Lurk.Vesta.b u2.commW →
      onCurve Lurk.Vesta.b commT2 →
      (∀ j (hj : j < 2), limbsBounded 64 u2.x[j] ∧ limbsToNat 64 u2.x[j] < Pasta.p) →
      (CycleRunningValid Lurk.Vesta.b 64 U2 →
        rU2.toCycleInstance = primaryNIFSFold pp.digest.primary U2 u2 commT2) →
      { res : Vesta.RelaxedR1CSInstance × RelaxedR1CSWitness PallasFp × R1CSWitness PallasFp //
        res.1.toCycleInstance = U2 ∧
        res.1.commW.isOnCurve = true ∧
        res.1.commE.isOnCurve = true ∧
        res.1.x.size = 2 ∧
        Vesta.isSatRelaxedPadded pp.shapeSecondary pp.ckSecondary res.1 res.2.1 ∧
        Vesta.isSatPadded pp.shapeSecondary pp.ckSecondary
          (Vesta.R1CSInstance.ofCycleInstance u2) res.2.2 }

/-- Constructive outcome of unwinding an accepting `numSteps`-step `RecursiveSNARK`:
either a full `numSteps`-step execution trace `StepChain post numSteps z0 zi`, or a concrete
colliding `(expected, extracted)` hash preimage pair witnessed at a specific step
`1 ≤ stepIdx ≤ numSteps` during unwinding (NOT a vacuous Pigeonhole existential). -/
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

/-- State carried across each backward unwinding step `k → k - 1`. -/
private structure UnwindState {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (k : Nat) (z0 zi : Vector VestaFp arity) : Type where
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
  sat_rU1 : Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary rU1 rW1 = true
  sat_rU2 : Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary rU2 rW2 = true
  sat_l_u2 : Vesta.isSat pp.shapeSecondary pp.ckSecondary l_u2 l_w2 = true

private theorem pallas_ofCycleInstance_r1cs_x_size (u : CycleR1CSInstance 2 4 PallasFp) :
    (Pallas.R1CSInstance.ofCycleInstance u).x.size = 2 := by
  simp [Pallas.R1CSInstance.ofCycleInstance]

private theorem pallas_ofCycleInstance_r1cs_x_getD {u : CycleR1CSInstance 2 4 PallasFp}
    {j : Nat} (hj : j < 2) :
    (Pallas.R1CSInstance.ofCycleInstance u).x.getD j 0 =
      VestaFp.ofNat (limbsToNat 64 u.x[j]) := by
  have hlt : j < (Pallas.R1CSInstance.ofCycleInstance u).x.size := by
    simpa [pallas_ofCycleInstance_r1cs_x_size] using hj
  rw [getD_of_lt_ivc _ _ hlt]
  simp [Pallas.R1CSInstance.ofCycleInstance]

private theorem vesta_ofCycleInstance_r1cs_x_size (u : CycleR1CSInstance 2 4 VestaFp) :
    (Vesta.R1CSInstance.ofCycleInstance u).x.size = 2 := by
  simp [Vesta.R1CSInstance.ofCycleInstance]

private theorem vesta_ofCycleInstance_r1cs_x_getD {u : CycleR1CSInstance 2 4 VestaFp}
    {j : Nat} (hj : j < 2) :
    (Vesta.R1CSInstance.ofCycleInstance u).x.getD j 0 =
      PallasFp.ofNat (limbsToNat 64 u.x[j]) := by
  have hlt : j < (Vesta.R1CSInstance.ofCycleInstance u).x.size := by
    simpa [vesta_ofCycleInstance_r1cs_x_size] using hj
  rw [getD_of_lt_ivc _ _ hlt]
  simp [Vesta.R1CSInstance.ofCycleInstance]

private structure SecWit where
  ppDigest : PallasFp
  i : PallasFp
  U1 : CycleRelaxedR1CSInstance 2 4 PallasFp
  u1 : CycleR1CSInstance 2 4 PallasFp
  commT1 : CurvePoint PallasFp
  ri : PallasFp
  rNext : PallasFp
  U1Next : CycleRelaxedR1CSInstance 2 4 PallasFp

private def SecWitProp (pubIO : Vector PallasFp 2) (w : SecWit) : Prop :=
  (w.i = 0 → w.U1 = defaultCycleRelaxedInstance 2 4 ∧ w.u1.x[1] = defaultZeroLimbs 4) ∧
  (w.i ≠ 0 → w.u1.x[1] = (secondaryIVCHashOut w.ppDigest w.i w.U1 w.ri).hLimbs) ∧
  (onCurve Lurk.Pallas.b w.u1.commW ∧ onCurve Lurk.Pallas.b w.commT1) ∧
  (∀ j (hj : j < 2), limbsBounded 64 w.u1.x[j] ∧ limbsToNat 64 w.u1.x[j] < Pasta.q) ∧
  (CycleRunningValid Lurk.Pallas.b 64 w.U1 →
    w.U1Next = secondaryNIFSFold w.ppDigest w.U1 w.u1 w.commT1 ∧
    CycleRunningValid Lurk.Pallas.b 64 w.U1Next ∧
    (∀ j (hj : j < 2), limbsToNat 64 w.U1Next.x[j] < Pasta.q) ∧
    (w.U1.u.toNat + 2 ^ 128 < Pasta.p →
      w.U1Next.u.toNat =
        w.U1.u.toNat + (secondaryNIFSChallenge w.ppDigest w.U1 w.u1 w.commT1).toNat % 2 ^ 128 ∧
      w.U1Next.u.toNat < Pasta.q)) ∧
  (pubIO[0].toNat < 2 ^ novaHashBits ∧
    limbsBounded 64 w.u1.x[0] ∧
    limbsToNat 64 w.u1.x[0] = pubIO[0].toNat) ∧
  pubIO[1] = (secondaryIVCHashOut w.ppDigest (w.i + 1) w.U1Next w.rNext).hNative

private noncomputable def chooseSecWit {pubIO : Vector PallasFp 2}
    (h : secondaryAugmentedProp pubIO) : { w : SecWit // SecWitProp pubIO w } :=
  Classical.indefiniteDescription (SecWitProp pubIO) <| by
    rcases h with ⟨ppDigest, i, U1, u1, commT1, ri, rNext, U1Next, hprop⟩
    exact ⟨⟨ppDigest, i, U1, u1, commT1, ri, rNext, U1Next⟩, hprop⟩

private structure PrimWit (arity : Nat) where
  ppDigest : VestaFp
  i : VestaFp
  z0 : Vector VestaFp arity
  zi : Vector VestaFp arity
  U2 : CycleRelaxedR1CSInstance 2 4 VestaFp
  u2 : CycleR1CSInstance 2 4 VestaFp
  commT2 : CurvePoint VestaFp
  ri : VestaFp
  rNext : VestaFp
  U2Next : CycleRelaxedR1CSInstance 2 4 VestaFp
  zNext : Vector VestaFp arity

private def PrimWitProp {arity : Nat} {UserH : Type}
    (stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity))
    (pubIO : Vector VestaFp 2) (w : PrimWit arity) : Prop :=
  (w.i = 0 → w.zi = w.z0 ∧ w.U2Next = defaultCycleRelaxedInstance 2 4 ∧ pubIO[1] = 0) ∧
  (w.i ≠ 0 →
    w.u2.x[0] = (primaryIVCHashOut w.ppDigest w.i w.z0 w.zi w.U2 w.ri).hLimbs ∧
    pubIO[1] = ((limbsToNat 64 w.u2.x[1] : Nat) : VestaFp) ∧
    pubIO[1].toNat = limbsToNat 64 w.u2.x[1]) ∧
  (onCurve Lurk.Vesta.b w.u2.commW ∧ onCurve Lurk.Vesta.b w.commT2) ∧
  (∀ j (hj : j < 2), limbsBounded 64 w.u2.x[j] ∧ limbsToNat 64 w.u2.x[j] < Pasta.p) ∧
  (w.i ≠ 0 → CycleRunningValid Lurk.Vesta.b 64 w.U2 →
    w.U2Next = primaryNIFSFold w.ppDigest w.U2 w.u2 w.commT2 ∧
    CycleRunningValid Lurk.Vesta.b 64 w.U2Next ∧
    (∀ j (hj : j < 2), limbsToNat 64 w.U2Next.x[j] < Pasta.p) ∧
    (w.U2.u.toNat + 2 ^ 128 < Pasta.p →
      w.U2Next.u.toNat =
        w.U2.u.toNat + (primaryNIFSChallenge w.ppDigest w.U2 w.u2 w.commT2).toNat % 2 ^ 128 ∧
      w.U2Next.u.toNat < Pasta.p)) ∧
  (stepSpec.pre w.zi → stepSpec.post w.zi w.zNext) ∧
  pubIO[0] = (primaryIVCHashOut w.ppDigest (w.i + 1) w.z0 w.zNext w.U2Next w.rNext).hNative

private noncomputable def choosePrimWit {arity : Nat} {UserH : Type}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pubIO : Vector VestaFp 2}
    (h : primaryAugmentedProp stepSpec pubIO) : { w : PrimWit arity // PrimWitProp stepSpec pubIO w } :=
  Classical.indefiniteDescription (PrimWitProp stepSpec pubIO) <| by
    rcases h with ⟨ppDigest, i, z0, zi, U2, u2, commT2, ri, rNext, U2Next, zNext, hprop⟩
    exact ⟨⟨ppDigest, i, z0, zi, U2, u2, commT2, ri, rNext, U2Next, zNext⟩, hprop⟩

/-- Concrete backward unwinding of a verified `UnwindState` at step `m + 1` (`1 ≤ m + 1 < Pasta.p`)
down to step `0`, comparing at most `2 * (m + 1)` explicit hash preimage pairs. -/
private noncomputable def unwindIVC {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (ext : NIFSExtractor pp) :
    ∀ (m : Nat) (_hltP : m + 1 < Pasta.p) {z0 zi : Vector VestaFp arity},
      UnwindState pp (m + 1) z0 zi →
      UnwindOutcome stepSpec.pre stepSpec.post (m + 1) z0 zi
  | m, _hltP, z0, zi, st => by
    -- Step 1: Extract Secondary circuit witness from (st.l_u2, st.l_w2)
    have hsecSat := (Vesta.isSat_eq_true_iff ..).mp st.sat_l_u2
    obtain ⟨hwfS, hWS, hXS, _⟩ := hsecSat.2.1
    have hsecR1CS' := (isSatConstraints_iff_r1cs_isSat _ _ _ hwfS hWS hXS).mp
      ((isSatConstraints_eq_true_iff ..).mpr hsecSat.2.1)
    have hsecAux : st.l_w2.W.size = pp.compiledSecondary.shape.numAux := by
      rw [hComp.shapeSec] at hWS; exact hWS
    have hsecR1CS : pp.compiledSecondary.shape.isSat (R1CS.assemble st.l_w2.W st.l_u2.x) = true := by
      rw [hComp.shapeSec] at hsecR1CS'; exact hsecR1CS'
    have hsecProp : secondaryAugmentedProp (PubShape.decodePub (T := Vec 2) st.l_u2.x 0) :=
      compileSecondaryAugmented_sound_raw hComp.secComp hsecAux st.l_u2_x_size hsecR1CS
    rcases chooseSecWit hsecProp with ⟨⟨ppDigS, iS, U1_cyc, u1_cyc, commT1_cyc, riS, rNextS, U1Next_cyc⟩, hS⟩
    -- Compare the concrete Secondary IVC hash preimages
    let secExp : IVCStateHashInput 0 2 4 PallasFp :=
      ⟨pp.digest.secondary, PallasFp.ofNat (m + 1), #v[], #v[], st.rU1.toCycleInstance, st.ri2⟩
    let secExt : IVCStateHashInput 0 2 4 PallasFp :=
      ⟨ppDigS, iS + 1, #v[], #v[], U1Next_cyc, rNextS⟩
    have hsecHashEq : secondaryIVCHashVal secExp = secondaryIVCHashVal secExt := by
      have hdec := decodePub_vec2_eq st.l_u2.x
      have h1 : (PubShape.decodePub (T := Vec 2) st.l_u2.x 0)[1] = st.l_u2.x.getD 1 0 := by
        rw [hdec]; rfl
      have h1' : st.l_u2.x.getD 1 0 = secondaryIVCHashVal secExt := by
        rw [← h1, secondaryIVCHashVal_mk]; exact hS.2.2.2.2.2.2
      exact st.hash_secondary.symm.trans h1'
    by_cases hsecEq : secExp = secExt
    · -- No Secondary collision at step m + 1
      have hppS : ppDigS = pp.digest.secondary := (congrArg IVCStateHashInput.ppDigest hsecEq).symm
      have hiS_succ : iS + 1 = PallasFp.ofNat (m + 1) := (congrArg IVCStateHashInput.i hsecEq).symm
      have hiS_eq : iS = PallasFp.ofNat m := by
        have hadd : PallasFp.ofNat m + 1 = PallasFp.ofNat (m + 1) := pallasFp_ofNat_add_one m
        exact add_right_cancel (hiS_succ.trans hadd.symm)
      have hU1Next : U1Next_cyc = st.rU1.toCycleInstance := (congrArg IVCStateHashInput.U hsecEq).symm
      -- Step 2: Extract Primary witnesses (U1_prev, W1_prev, w1_fresh) via NIFSExtractor
      have hfoldS : CycleRunningValid Lurk.Pallas.b 64 U1_cyc →
          st.rU1.toCycleInstance = secondaryNIFSFold pp.digest.secondary U1_cyc u1_cyc commT1_cyc := by
        intro hv
        rw [← hU1Next, ← hppS]
        exact (hS.2.2.2.2.1 hv).1
      rcases ext.extractPrimary st.rU1 st.rW1 U1_cyc u1_cyc commT1_cyc
        st.sat_rU1 hS.2.2.1.1 hS.2.2.1.2 hS.2.2.2.1 hfoldS with ⟨⟨U1_prev, W1_prev, w1_fresh⟩, hExtP⟩
      let u1_nat := Pallas.R1CSInstance.ofCycleInstance u1_cyc
      -- Step 3: Extract Primary circuit witness from (u1_nat, w1_fresh)
      have hprimSat := (Pallas.isSat_eq_true_iff ..).mp hExtP.2.2.2.2.2.2
      obtain ⟨hwfP, hWP, hXP, _⟩ := hprimSat.2.1
      have hprimR1CS' := (isSatConstraints_iff_r1cs_isSat _ _ _ hwfP hWP hXP).mp
        ((isSatConstraints_eq_true_iff ..).mpr hprimSat.2.1)
      have hprimAux : w1_fresh.W.size = pp.compiledPrimary.shape.numAux := by
        rw [hComp.shapePrim] at hWP; exact hWP
      have hprimR1CS : pp.compiledPrimary.shape.isSat (R1CS.assemble w1_fresh.W u1_nat.x) = true := by
        rw [hComp.shapePrim] at hprimR1CS'; exact hprimR1CS'
      have hprimProp : primaryAugmentedProp stepSpec (PubShape.decodePub (T := Vec 2) u1_nat.x 0) :=
        compilePrimaryAugmented_sound_raw hStep hComp.primComp hprimAux
          (pallas_ofCycleInstance_r1cs_x_size u1_cyc) hprimR1CS
      rcases choosePrimWit hprimProp with
        ⟨⟨ppDigP, iP, z0P, ziP, U2_cyc, u2_cyc, commT2_cyc, riP, rNextP, U2Next_cyc, zNextP⟩, hP⟩
      -- Compare the concrete Primary IVC hash preimages
      let primExp : IVCStateHashInput arity 2 4 VestaFp :=
        ⟨pp.digest.primary, VestaFp.ofNat (m + 1), z0, zi, st.rU2.toCycleInstance, st.ri1⟩
      let primExt : IVCStateHashInput arity 2 4 VestaFp :=
        ⟨ppDigP, iP + 1, z0P, zNextP, U2Next_cyc, rNextP⟩
      have hprimHashEq : primaryIVCHashVal primExp = primaryIVCHashVal primExt := by
        have hdecS := decodePub_vec2_eq st.l_u2.x
        have hdecP := decodePub_vec2_eq u1_nat.x
        have hS0 : (PubShape.decodePub (T := Vec 2) st.l_u2.x 0)[0] = st.l_u2.x.getD 0 0 := by
          rw [hdecS]; rfl
        have hP0 : (PubShape.decodePub (T := Vec 2) u1_nat.x 0)[0] = u1_nat.x.getD 0 0 := by
          rw [hdecP]; rfl
        have hu1x0_nat : (u1_nat.x.getD 0 0).toNat = (st.l_u2.x.getD 0 0).toNat := by
          rw [pallas_ofCycleInstance_r1cs_x_getD (j := 0) (by omega), VestaFp.toNat_natCast]
          have hltQ : limbsToNat 64 u1_cyc.x[0] < Pasta.q := (hS.2.2.2.1 0 (by omega)).2
          rw [Nat.mod_eq_of_lt hltQ, hS.2.2.2.2.2.1.2.2, hS0]
        have hu1x0_eq : u1_nat.x.getD 0 0 = primaryIVCHashVal primExp := by
          apply FieldModel.toNat_injective (F := VestaFp)
          exact hu1x0_nat.trans st.hash_primary
        have hP0_eq : u1_nat.x.getD 0 0 = primaryIVCHashVal primExt := by
          rw [← hP0, primaryIVCHashVal_mk]; exact hP.2.2.2.2.2.2
        exact hu1x0_eq.symm.trans hP0_eq
      by_cases hprimEq : primExp = primExt
      · -- No Primary collision at step m + 1
        have hppP : ppDigP = pp.digest.primary := (congrArg IVCStateHashInput.ppDigest hprimEq).symm
        have hiP_succ : iP + 1 = VestaFp.ofNat (m + 1) := (congrArg IVCStateHashInput.i hprimEq).symm
        have hiP_eq : iP = VestaFp.ofNat m := by
          have hadd : VestaFp.ofNat m + 1 = VestaFp.ofNat (m + 1) := vestaFp_ofNat_add_one m
          exact add_right_cancel (hiP_succ.trans hadd.symm)
        have hz0P : z0P = z0 := (congrArg IVCStateHashInput.z0 hprimEq).symm
        have hzNextP : zNextP = zi := (congrArg IVCStateHashInput.zi hprimEq).symm
        have hU2Next : U2Next_cyc = st.rU2.toCycleInstance :=
          (congrArg IVCStateHashInput.U hprimEq).symm
        have hstepPost : stepSpec.pre ziP → stepSpec.post ziP zi := hzNextP ▸ hP.2.2.2.2.2.1
        -- Step 4: Base case m = 0 vs Recursive case m = m' + 1
        match m with
        | 0 =>
          have hiP0 : iP = 0 := by rw [hiP_eq]; exact Nat.cast_zero
          have hzi_eq_z0 : ziP = z0 := (hP.1 hiP0).1.trans hz0P
          exact .valid (ImpliesStepChain.succ (ImpliesStepChain.zero z0) (hzi_eq_z0 ▸ hstepPost))
        | m' + 1 =>
          have hltP' : m' + 1 < Pasta.p := by omega
          have hltQ' : m' + 1 < Pasta.q := lt_trans hltP' pasta_p_lt_vesta_modulus
          have hiP_ne : iP ≠ 0 := by
            rw [hiP_eq]; exact vestaFp_ofNat_ne_zero (by omega) hltQ'
          have hiS_ne : iS ≠ 0 := by
            rw [hiS_eq]; exact pallasFp_ofNat_ne_zero (by omega) hltP'
          have hfoldP : CycleRunningValid Lurk.Vesta.b 64 U2_cyc →
              st.rU2.toCycleInstance = primaryNIFSFold pp.digest.primary U2_cyc u2_cyc commT2_cyc := by
            intro hv
            rw [← hU2Next, ← hppP]
            exact (hP.2.2.2.2.1 hiP_ne hv).1
          rcases ext.extractSecondary st.rU2 st.rW2 U2_cyc u2_cyc commT2_cyc
            st.sat_rU2 hP.2.2.1.1 hP.2.2.1.2 hP.2.2.2.1 hfoldP with ⟨⟨U2_prev, W2_prev, w2_prev⟩, hExtS⟩
          let u2_nat := Vesta.R1CSInstance.ofCycleInstance u2_cyc
          have hu2_onW : u2_nat.commW.isOnCurve = true :=
            Lurk.Vesta.Affine.isOnCurve_ofCurvePoint hP.2.2.1.1
          -- Primary hash binding for step m' + 1
          have hhash1_prev : (u2_nat.x.getD 0 0).toNat =
              (ivcHashPrimary pp.digest.primary (m' + 1) z0 ziP
                U2_prev.toCycleInstance riP).toNat := by
            rw [vesta_ofCycleInstance_r1cs_x_getD (j := 0) (by omega), PallasFp.toNat_natCast]
            have hltP0 : limbsToNat 64 u2_cyc.x[0] < Pasta.p := (hP.2.2.2.1 0 (by omega)).2
            rw [Nat.mod_eq_of_lt hltP0, (hP.2.1 hiP_ne).1, hppP, hiP_eq, hz0P, hExtS.1,
              ivcHashPrimary_eq_hNative]
            exact (primaryIVCHashOut_props pp.digest.primary (VestaFp.ofNat (m' + 1)) z0 ziP
              U2_cyc riP).2.1
          -- Secondary hash binding for step m' + 1 (cross-field forwarding via u1_cyc.x[1])
          have hhash2_prev : u2_nat.x.getD 1 0 =
              ivcHashSecondary pp.digest.secondary (m' + 1) U1_prev.toCycleInstance riS := by
            apply FieldModel.toNat_injective (F := PallasFp)
            change (u2_nat.x.getD 1 0).toNat = _
            rw [vesta_ofCycleInstance_r1cs_x_getD (j := 1) (by omega), PallasFp.toNat_natCast]
            have hltP1 : limbsToNat 64 u2_cyc.x[1] < Pasta.p := (hP.2.2.2.1 1 (by omega)).2
            rw [Nat.mod_eq_of_lt hltP1, ← (hP.2.1 hiP_ne).2.2]
            have hdecP := decodePub_vec2_eq u1_nat.x
            have hP1 : (PubShape.decodePub (T := Vec 2) u1_nat.x 0)[1] = u1_nat.x.getD 1 0 := by
              rw [hdecP]; rfl
            rw [hP1, pallas_ofCycleInstance_r1cs_x_getD (j := 1) (by omega), VestaFp.toNat_natCast]
            have hltQ1 : limbsToNat 64 u1_cyc.x[1] < Pasta.q := (hS.2.2.2.1 1 (by omega)).2
            rw [Nat.mod_eq_of_lt hltQ1, hS.2.1 hiS_ne, hppS, hiS_eq, hExtP.1,
              ivcHashSecondary_eq_hNative]
            exact (secondaryIVCHashOut_props pp.digest.secondary (PallasFp.ofNat (m' + 1))
              U1_cyc riS).2.1
          let prevSt : UnwindState pp (m' + 1) z0 ziP := {
            rU1 := U1_prev, rW1 := W1_prev, rU2 := U2_prev, rW2 := W2_prev,
            l_u2 := u2_nat, l_w2 := w2_prev, ri1 := riP, ri2 := riS,
            rU1_x_size := hExtP.2.2.2.1,
            rU2_x_size := hExtS.2.2.2.1,
            l_u2_x_size := vesta_ofCycleInstance_r1cs_x_size u2_cyc,
            rU1_u_lt := hExtP.2.2.2.2.1,
            rU1_onW := hExtP.2.1,
            rU1_onE := hExtP.2.2.1,
            rU2_onW := hExtS.2.1,
            rU2_onE := hExtS.2.2.1,
            l_u2_onW := hu2_onW,
            hash_primary := hhash1_prev,
            hash_secondary := hhash2_prev,
            sat_rU1 := hExtP.2.2.2.2.2.1,
            sat_rU2 := hExtS.2.2.2.2.1,
            sat_l_u2 := hExtS.2.2.2.2.2
          }
          match unwindIVC hComp hStep ext m' hltP' prevSt with
          | .valid hPrevChain =>
            exact .valid (ImpliesStepChain.succ hPrevChain hstepPost)
          | .primaryCollision idx hidx a b hcoll =>
            exact .primaryCollision idx ⟨hidx.1, Nat.le_succ_of_le hidx.2⟩ a b hcoll
          | .secondaryCollision idx hidx a b hcoll =>
            exact .secondaryCollision idx ⟨hidx.1, Nat.le_succ_of_le hidx.2⟩ a b hcoll
      · exact .primaryCollision (m + 1) ⟨by omega, le_refl _⟩ primExp primExt ⟨hprimEq, hprimHashEq⟩
    · exact .secondaryCollision (m + 1) ⟨by omega, le_refl _⟩ secExp secExt ⟨hsecEq, hsecHashEq⟩

/-- Padded backward unwinding state at step `k` (`AUD-40`): identical to `UnwindState`, except
witness satisfaction uses length-`shape.ipaKeySize` padded openings (`isSatRelaxedPadded` /
`isSatPadded`). Only `SatConstraints` on the `extract 0 shape.numAux` prefix is ever needed for
circuit soundness extraction. -/
private structure UnwindStatePadded {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (k : Nat) (z0 zi : Vector VestaFp arity) : Type where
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
  sat_rU1 : Pallas.isSatRelaxedPadded pp.shapePrimary pp.ckPrimary rU1 rW1
  sat_rU2 : Vesta.isSatRelaxedPadded pp.shapeSecondary pp.ckSecondary rU2 rW2
  sat_l_u2 : Vesta.isSatPadded pp.shapeSecondary pp.ckSecondary l_u2 l_w2

/-- Concrete backward unwinding of a padded `UnwindStatePadded` at step `m + 1`
(`1 ≤ m + 1 < Pasta.p`) down to step `0` (`AUD-40`). -/
private noncomputable def unwindIVCPadded {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (ext : CompressedNIFSExtractor pp) :
    ∀ (m : Nat) (_hltP : m + 1 < Pasta.p) {z0 zi : Vector VestaFp arity},
      UnwindStatePadded pp (m + 1) z0 zi →
      UnwindOutcome stepSpec.pre stepSpec.post (m + 1) z0 zi
  | m, _hltP, z0, zi, st => by
    -- Step 1: Extract Secondary circuit witness from prefix of (st.l_u2, st.l_w2)
    let wSec := st.l_w2.W.extract 0 pp.shapeSecondary.numAux
    have hsecSatC : pp.shapeSecondary.SatConstraints wSec st.l_u2.x := st.sat_l_u2.2.2.1
    have hwfS := hsecSatC.1
    have hWS := hsecSatC.2.1
    have hXS := hsecSatC.2.2.1
    have hsecR1CS' := (isSatConstraints_iff_r1cs_isSat _ _ _ hwfS hWS hXS).mp
      ((isSatConstraints_eq_true_iff ..).mpr hsecSatC)
    have hsecAux : wSec.size = pp.compiledSecondary.shape.numAux := by
      have h := hWS
      rw [hComp.shapeSec] at h
      exact h
    have hsecR1CS : pp.compiledSecondary.shape.isSat (R1CS.assemble wSec st.l_u2.x) = true := by
      have h := hsecR1CS'
      rw [hComp.shapeSec] at h
      exact h
    have hsecProp : secondaryAugmentedProp (PubShape.decodePub (T := Vec 2) st.l_u2.x 0) :=
      compileSecondaryAugmented_sound_raw hComp.secComp hsecAux st.l_u2_x_size hsecR1CS
    rcases chooseSecWit hsecProp with ⟨⟨ppDigS, iS, U1_cyc, u1_cyc, commT1_cyc, riS, rNextS, U1Next_cyc⟩, hS⟩
    -- Compare the concrete Secondary IVC hash preimages
    let secExp : IVCStateHashInput 0 2 4 PallasFp :=
      ⟨pp.digest.secondary, PallasFp.ofNat (m + 1), #v[], #v[], st.rU1.toCycleInstance, st.ri2⟩
    let secExt : IVCStateHashInput 0 2 4 PallasFp :=
      ⟨ppDigS, iS + 1, #v[], #v[], U1Next_cyc, rNextS⟩
    have hsecHashEq : secondaryIVCHashVal secExp = secondaryIVCHashVal secExt := by
      have hdec := decodePub_vec2_eq st.l_u2.x
      have h1 : (PubShape.decodePub (T := Vec 2) st.l_u2.x 0)[1] = st.l_u2.x.getD 1 0 := by
        rw [hdec]; rfl
      have h1' : st.l_u2.x.getD 1 0 = secondaryIVCHashVal secExt := by
        rw [← h1, secondaryIVCHashVal_mk]; exact hS.2.2.2.2.2.2
      exact st.hash_secondary.symm.trans h1'
    by_cases hsecEq : secExp = secExt
    · -- No Secondary collision at step m + 1
      have hppS : ppDigS = pp.digest.secondary := (congrArg IVCStateHashInput.ppDigest hsecEq).symm
      have hiS_succ : iS + 1 = PallasFp.ofNat (m + 1) := (congrArg IVCStateHashInput.i hsecEq).symm
      have hiS_eq : iS = PallasFp.ofNat m := by
        have hadd : PallasFp.ofNat m + 1 = PallasFp.ofNat (m + 1) := pallasFp_ofNat_add_one m
        exact add_right_cancel (hiS_succ.trans hadd.symm)
      have hU1Next : U1Next_cyc = st.rU1.toCycleInstance := (congrArg IVCStateHashInput.U hsecEq).symm
      -- Step 2: Extract Primary padded witnesses (U1_prev, W1_prev, w1_fresh) via CompressedNIFSExtractor
      have hfoldS : CycleRunningValid Lurk.Pallas.b 64 U1_cyc →
          st.rU1.toCycleInstance = secondaryNIFSFold pp.digest.secondary U1_cyc u1_cyc commT1_cyc := by
        intro hv
        rw [← hU1Next, ← hppS]
        exact (hS.2.2.2.2.1 hv).1
      rcases ext.extractPrimary st.rU1 st.rW1 U1_cyc u1_cyc commT1_cyc
        st.sat_rU1 hS.2.2.1.1 hS.2.2.1.2 hS.2.2.2.1 hfoldS with ⟨⟨U1_prev, W1_prev, w1_fresh⟩, hExtP⟩
      let u1_nat := Pallas.R1CSInstance.ofCycleInstance u1_cyc
      -- Step 3: Extract Primary circuit witness from prefix of (u1_nat, w1_fresh)
      let wPrim := w1_fresh.W.extract 0 pp.shapePrimary.numAux
      have hprimSatC : pp.shapePrimary.SatConstraints wPrim u1_nat.x := hExtP.2.2.2.2.2.2.2.2.1
      have hwfP := hprimSatC.1
      have hWP := hprimSatC.2.1
      have hXP := hprimSatC.2.2.1
      have hprimR1CS' := (isSatConstraints_iff_r1cs_isSat _ _ _ hwfP hWP hXP).mp
        ((isSatConstraints_eq_true_iff ..).mpr hprimSatC)
      have hprimAux : wPrim.size = pp.compiledPrimary.shape.numAux := by
        have h := hWP
        rw [hComp.shapePrim] at h
        exact h
      have hprimR1CS : pp.compiledPrimary.shape.isSat (R1CS.assemble wPrim u1_nat.x) = true := by
        have h := hprimR1CS'
        rw [hComp.shapePrim] at h
        exact h
      have hprimProp : primaryAugmentedProp stepSpec (PubShape.decodePub (T := Vec 2) u1_nat.x 0) :=
        compilePrimaryAugmented_sound_raw hStep hComp.primComp hprimAux
          (pallas_ofCycleInstance_r1cs_x_size u1_cyc) hprimR1CS
      rcases choosePrimWit hprimProp with
        ⟨⟨ppDigP, iP, z0P, ziP, U2_cyc, u2_cyc, commT2_cyc, riP, rNextP, U2Next_cyc, zNextP⟩, hP⟩
      -- Compare the concrete Primary IVC hash preimages
      let primExp : IVCStateHashInput arity 2 4 VestaFp :=
        ⟨pp.digest.primary, VestaFp.ofNat (m + 1), z0, zi, st.rU2.toCycleInstance, st.ri1⟩
      let primExt : IVCStateHashInput arity 2 4 VestaFp :=
        ⟨ppDigP, iP + 1, z0P, zNextP, U2Next_cyc, rNextP⟩
      have hprimHashEq : primaryIVCHashVal primExp = primaryIVCHashVal primExt := by
        have hdecS := decodePub_vec2_eq st.l_u2.x
        have hdecP := decodePub_vec2_eq u1_nat.x
        have hS0 : (PubShape.decodePub (T := Vec 2) st.l_u2.x 0)[0] = st.l_u2.x.getD 0 0 := by
          rw [hdecS]; rfl
        have hP0 : (PubShape.decodePub (T := Vec 2) u1_nat.x 0)[0] = u1_nat.x.getD 0 0 := by
          rw [hdecP]; rfl
        have hu1x0_nat : (u1_nat.x.getD 0 0).toNat = (st.l_u2.x.getD 0 0).toNat := by
          rw [pallas_ofCycleInstance_r1cs_x_getD (j := 0) (by omega), VestaFp.toNat_natCast]
          have hltQ : limbsToNat 64 u1_cyc.x[0] < Pasta.q := (hS.2.2.2.1 0 (by omega)).2
          rw [Nat.mod_eq_of_lt hltQ, hS.2.2.2.2.2.1.2.2, hS0]
        have hu1x0_eq : u1_nat.x.getD 0 0 = primaryIVCHashVal primExp := by
          apply FieldModel.toNat_injective (F := VestaFp)
          exact hu1x0_nat.trans st.hash_primary
        have hP0_eq : u1_nat.x.getD 0 0 = primaryIVCHashVal primExt := by
          rw [← hP0, primaryIVCHashVal_mk]; exact hP.2.2.2.2.2.2
        exact hu1x0_eq.symm.trans hP0_eq
      by_cases hprimEq : primExp = primExt
      · -- No Primary collision at step m + 1
        have hppP : ppDigP = pp.digest.primary := (congrArg IVCStateHashInput.ppDigest hprimEq).symm
        have hiP_succ : iP + 1 = VestaFp.ofNat (m + 1) := (congrArg IVCStateHashInput.i hprimEq).symm
        have hiP_eq : iP = VestaFp.ofNat m := by
          have hadd : VestaFp.ofNat m + 1 = VestaFp.ofNat (m + 1) := vestaFp_ofNat_add_one m
          exact add_right_cancel (hiP_succ.trans hadd.symm)
        have hz0P : z0P = z0 := (congrArg IVCStateHashInput.z0 hprimEq).symm
        have hzNextP : zNextP = zi := (congrArg IVCStateHashInput.zi hprimEq).symm
        have hU2Next : U2Next_cyc = st.rU2.toCycleInstance :=
          (congrArg IVCStateHashInput.U hprimEq).symm
        have hstepPost : stepSpec.pre ziP → stepSpec.post ziP zi := hzNextP ▸ hP.2.2.2.2.2.1
        -- Step 4: Base case m = 0 vs Recursive case m = m' + 1
        match m with
        | 0 =>
          have hiP0 : iP = 0 := by rw [hiP_eq]; exact Nat.cast_zero
          have hzi_eq_z0 : ziP = z0 := (hP.1 hiP0).1.trans hz0P
          exact .valid (ImpliesStepChain.succ (ImpliesStepChain.zero z0) (hzi_eq_z0 ▸ hstepPost))
        | m' + 1 =>
          have hltP' : m' + 1 < Pasta.p := by omega
          have hltQ' : m' + 1 < Pasta.q := lt_trans hltP' pasta_p_lt_vesta_modulus
          have hiP_ne : iP ≠ 0 := by
            rw [hiP_eq]; exact vestaFp_ofNat_ne_zero (by omega) hltQ'
          have hiS_ne : iS ≠ 0 := by
            rw [hiS_eq]; exact pallasFp_ofNat_ne_zero (by omega) hltP'
          have hfoldP : CycleRunningValid Lurk.Vesta.b 64 U2_cyc →
              st.rU2.toCycleInstance = primaryNIFSFold pp.digest.primary U2_cyc u2_cyc commT2_cyc := by
            intro hv
            rw [← hU2Next, ← hppP]
            exact (hP.2.2.2.2.1 hiP_ne hv).1
          rcases ext.extractSecondary st.rU2 st.rW2 U2_cyc u2_cyc commT2_cyc
            st.sat_rU2 hP.2.2.1.1 hP.2.2.1.2 hP.2.2.2.1 hfoldP with ⟨⟨U2_prev, W2_prev, w2_prev⟩, hExtS⟩
          let u2_nat := Vesta.R1CSInstance.ofCycleInstance u2_cyc
          have hu2_onW : u2_nat.commW.isOnCurve = true :=
            Lurk.Vesta.Affine.isOnCurve_ofCurvePoint hP.2.2.1.1
          -- Primary hash binding for step m' + 1
          have hhash1_prev : (u2_nat.x.getD 0 0).toNat =
              (ivcHashPrimary pp.digest.primary (m' + 1) z0 ziP
                U2_prev.toCycleInstance riP).toNat := by
            rw [vesta_ofCycleInstance_r1cs_x_getD (j := 0) (by omega), PallasFp.toNat_natCast]
            have hltP0 : limbsToNat 64 u2_cyc.x[0] < Pasta.p := (hP.2.2.2.1 0 (by omega)).2
            rw [Nat.mod_eq_of_lt hltP0, (hP.2.1 hiP_ne).1, hppP, hiP_eq, hz0P, hExtS.1,
              ivcHashPrimary_eq_hNative]
            exact (primaryIVCHashOut_props pp.digest.primary (VestaFp.ofNat (m' + 1)) z0 ziP
              U2_cyc riP).2.1
          -- Secondary hash binding for step m' + 1 (cross-field forwarding via u1_cyc.x[1])
          have hhash2_prev : u2_nat.x.getD 1 0 =
              ivcHashSecondary pp.digest.secondary (m' + 1) U1_prev.toCycleInstance riS := by
            apply FieldModel.toNat_injective (F := PallasFp)
            change (u2_nat.x.getD 1 0).toNat = _
            rw [vesta_ofCycleInstance_r1cs_x_getD (j := 1) (by omega), PallasFp.toNat_natCast]
            have hltP1 : limbsToNat 64 u2_cyc.x[1] < Pasta.p := (hP.2.2.2.1 1 (by omega)).2
            rw [Nat.mod_eq_of_lt hltP1, ← (hP.2.1 hiP_ne).2.2]
            have hdecP := decodePub_vec2_eq u1_nat.x
            have hP1 : (PubShape.decodePub (T := Vec 2) u1_nat.x 0)[1] = u1_nat.x.getD 1 0 := by
              rw [hdecP]; rfl
            rw [hP1, pallas_ofCycleInstance_r1cs_x_getD (j := 1) (by omega), VestaFp.toNat_natCast]
            have hltQ1 : limbsToNat 64 u1_cyc.x[1] < Pasta.q := (hS.2.2.2.1 1 (by omega)).2
            rw [Nat.mod_eq_of_lt hltQ1, hS.2.1 hiS_ne, hppS, hiS_eq, hExtP.1,
              ivcHashSecondary_eq_hNative]
            exact (secondaryIVCHashOut_props pp.digest.secondary (PallasFp.ofNat (m' + 1))
              U1_cyc riS).2.1
          let prevSt : UnwindStatePadded pp (m' + 1) z0 ziP := {
            rU1 := U1_prev, rW1 := W1_prev, rU2 := U2_prev, rW2 := W2_prev,
            l_u2 := u2_nat, l_w2 := w2_prev, ri1 := riP, ri2 := riS,
            rU1_x_size := hExtP.2.2.2.1,
            rU2_x_size := hExtS.2.2.2.1,
            l_u2_x_size := vesta_ofCycleInstance_r1cs_x_size u2_cyc,
            rU1_u_lt := hExtP.2.2.2.2.1,
            rU1_onW := hExtP.2.1,
            rU1_onE := hExtP.2.2.1,
            rU2_onW := hExtS.2.1,
            rU2_onE := hExtS.2.2.1,
            l_u2_onW := hu2_onW,
            hash_primary := hhash1_prev,
            hash_secondary := hhash2_prev,
            sat_rU1 := hExtP.2.2.2.2.2.1,
            sat_rU2 := hExtS.2.2.2.2.1,
            sat_l_u2 := hExtS.2.2.2.2.2
          }
          match unwindIVCPadded hComp hStep ext m' hltP' prevSt with
          | .valid hPrevChain =>
            exact .valid (ImpliesStepChain.succ hPrevChain hstepPost)
          | .primaryCollision idx hidx a b hcoll =>
            exact .primaryCollision idx ⟨hidx.1, Nat.le_succ_of_le hidx.2⟩ a b hcoll
          | .secondaryCollision idx hidx a b hcoll =>
            exact .secondaryCollision idx ⟨hidx.1, Nat.le_succ_of_le hidx.2⟩ a b hcoll
      · exact .primaryCollision (m + 1) ⟨by omega, le_refl _⟩ primExp primExt ⟨hprimEq, hprimHashEq⟩
    · exact .secondaryCollision (m + 1) ⟨by omega, le_refl _⟩ secExp secExt ⟨hsecEq, hsecHashEq⟩

end Lurk.Nova

end

public section

namespace Lurk.Nova.RecursiveSNARK

open Lurk

/-- **Constructive inductive algebraic soundness of `RecursiveSNARK.verify`**:
given `CompiledPublicParams step pp`, `LawfulStepCircuit step stepSpec` (with initial precondition
`stepSpec.pre z0` preserved by `stepSpec.post`), a NIFS extractor `ext : NIFSExtractor pp`, and an
accepting verification `RecursiveSNARK.verify pp snark numSteps z0 = .ok zi`, constructively
produces EITHER:
- a full `numSteps`-step trace `StepChain stepSpec.post numSteps z0 zi`, OR
- a concrete colliding `(expected, extracted)` hash preimage pair (`PrimaryHashCollision` or
  `SecondaryHashCollision`) witnessed at a specific step `1 ≤ stepIdx ≤ numSteps`. -/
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
  obtain ⟨hpos, hnw, _, _, hlx, hr1x, hr2x, hr1u, hcW1, hcE1, hcW2, hcE2, hcL2,
    hh1, hh2, hs1, hs2, hs3⟩ := hvp
  cases hnum : numSteps with
  | zero => exact absurd hnum (Nat.ne_of_gt hpos)
  | succ m =>
    subst hnum
    have hltP : m + 1 < Pasta.p := by
      calc m + 1 = (m + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (m + 1) * 2 ^ nifsChallBits := Nat.mul_le_mul_left _ Nat.one_le_two_pow
        _ < min Pasta.p Pasta.q := hnw
        _ ≤ Pasta.p := Nat.min_le_left _ _
    let initSt : UnwindState pp (m + 1) z0 snark.zi := {
      rU1 := snark.rU1, rW1 := snark.rW1, rU2 := snark.rU2, rW2 := snark.rW2,
      l_u2 := snark.l_u2, l_w2 := snark.l_w2, ri1 := snark.ri1, ri2 := snark.ri2,
      rU1_x_size := hr1x, rU2_x_size := hr2x, l_u2_x_size := hlx,
      rU1_u_lt := hr1u, rU1_onW := hcW1, rU1_onE := hcE1,
      rU2_onW := hcW2, rU2_onE := hcE2, l_u2_onW := hcL2,
      hash_primary := hh1, hash_secondary := hh2,
      sat_rU1 := hs1, sat_rU2 := hs2, sat_l_u2 := hs3
    }
    match unwindIVC hComp hStep ext m hltP initSt with
    | .valid hChain =>
      exact .valid (hChain.toStepChain hPre0 hPrePres).1
    | .primaryCollision idx hidx a b hcoll =>
      exact .primaryCollision idx hidx a b hcoll
    | .secondaryCollision idx hidx a b hcoll =>
      exact .secondaryCollision idx hidx a b hcoll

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

/-- **Constructive padded IVC soundness unwinding (`AUD-40`)**:
given `CompiledPublicParams step pp`, `LawfulStepCircuit step stepSpec`, a padded NIFS extractor
`ext : CompressedNIFSExtractor pp`, a verified IVC boundary `(rU1, rU2, l_u2, ri1, ri2)` at
`numSteps > 0` (`numSteps * 2 ^ nifsChallBits < min Pasta.p Pasta.q`), and padded witnesses
`(rW1, rW2, l_w2)` satisfying `isSatRelaxedPadded` / `isSatPadded`, constructively produces EITHER
a full `numSteps`-step `StepChain stepSpec.post numSteps z0 zi` OR a concrete colliding hash
preimage pair witnessed at a specific step `1 ≤ stepIdx ≤ numSteps`. -/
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
    SoundnessOutcome stepSpec.post numSteps z0 zi := by
  cases hnum : numSteps with
  | zero => exact absurd hnum (Nat.ne_of_gt hpos)
  | succ m =>
    subst hnum
    have hltP : m + 1 < Pasta.p := by
      calc m + 1 = (m + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (m + 1) * 2 ^ nifsChallBits := Nat.mul_le_mul_left _ Nat.one_le_two_pow
        _ < min Pasta.p Pasta.q := hnw
        _ ≤ Pasta.p := Nat.min_le_left _ _
    let initSt : UnwindStatePadded pp (m + 1) z0 zi := {
      rU1, rW1, rU2, rW2, l_u2, l_w2, ri1, ri2,
      rU1_x_size := hr1x, rU2_x_size := hr2x, l_u2_x_size := hlx,
      rU1_u_lt := hr1u, rU1_onW := hcW1, rU1_onE := hcE1,
      rU2_onW := hcW2, rU2_onE := hcE2, l_u2_onW := hcL2,
      hash_primary := hh1, hash_secondary := hh2,
      sat_rU1 := hs1, sat_rU2 := hs2, sat_l_u2 := hs3
    }
    match unwindIVCPadded hComp hStep ext m hltP initSt with
    | .valid hChain =>
      exact .valid (hChain.toStepChain hPre0 hPrePres).1
    | .primaryCollision idx hidx a b hcoll =>
      exact .primaryCollision idx hidx a b hcoll
    | .secondaryCollision idx hidx a b hcoll =>
      exact .secondaryCollision idx hidx a b hcoll

end Lurk.Nova

end
