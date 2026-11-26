module

public import Lurk.Nova.RelaxedNIFS
public import LurkProofs.Nova.PedersenBridge

/-!
# Formal Verification of Zero-Knowledge General Relaxed+Relaxed NIFS (`Lurk/Nova/RelaxedNIFS.lean`)

Formally verifies `Lurk/Nova/RelaxedNIFS.lean` for both halves of the Pallas/Vesta cycle
(`Lurk.Nova.Pallas` over `VestaFp` and `Lurk.Nova.Vesta` over `PallasFp`), with zero `sorry`
and standard Lean axioms only:

1. **Parallel & unboxed fast-path equivalence (`computeCrossTermGeneralFast_eq`, `computeRandE_eq`)**:
   proves `parallelRows` and the unboxed register loops `computeCrossTermGeneralFast` and
   `computeRandE` agree identically with algebraic `Row.eval` specifications.
2. **Random instance sampling (`sampleRandomSatisfyingRelaxed_complete`, `_of_generators`, `_of_valid`)**:
   proves `sampleRandomSatisfyingRelaxed` succeeds and outputs `(U_rand, W_rand)` satisfying
   `isSatRelaxed` under `PedersenHomomorphic ck` (or concrete `GeneratorParams` validity via
   `PedersenBridge`).
3. **Relaxed+Relaxed NIFS completeness & verifier iff (`prove_complete`, `verify_eq_ok_iff`)**:
   proves `RelaxedNIFS.challenge` is always non-zero, characterizes `RelaxedNIFS.verify = .ok`
   exactly, and proves `RelaxedNIFS.prove` succeeds, passes `RelaxedNIFS.verify`, and preserves
   `isSatRelaxed` (with `_of_generators` and `_of_valid` corollaries).
4. **3-challenge Vandermonde extraction (`extract_of_three_challenges`)**:
   constructively extracts `(W1, W2, T, rT)` from 3 pairwise distinct non-zero challenges via
   2×2 and 3×3 Vandermonde inversion (either recovering valid witnesses or witnessing a concrete
   `PedersenCollision ck`), plus a direct corollary when folded witness openings agree linearly.
5. **One-time-pad witness-hiding bijection (`otp_bijection`)**:
   proves that for any fixed secret `(W1, U1)`, fixed `ρ ≠ 0`, and fixed `rE2`, the masking map
   `(W2, u2, x2, rW2, rT) ↦ (W1 + ρ·W2, U1.u + ρ·u2, U1.x + ρ·x2, rW1 + ρ·rW2, rE1 + ρ·rT + ρ²·rE2)`
   is a bijection (`Function.Bijective`), establishing uniform hiding of `(W*, u*, x*, rW*, rE*)`.
-/

@[expose] public section

namespace Lurk.Nova

open Lurk

/-! ## Section 1: Generic Helpers, `parallelRows`, Cross-Term, & Relaxed+Relaxed Folding Algebra -/

section Helpers

private theorem except_bind_ok_rnifs {ε α β : Type} (x : Except ε α) (f : α → Except ε β) {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem except_error_bind_rnifs {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

private theorem getD_of_lt_rnifs {α : Type} (a : Array α) (d : α) {i : Nat} (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, h]

private theorem getD_of_ge_rnifs {α : Type} (a : Array α) (d : α) {i : Nat} (h : a.size ≤ i) :
    a.getD i d = d := by
  simp [Array.getD, Nat.not_lt.mpr h]

private theorem array_all_beq_zero_iff_rnifs {α : Type} [Zero α] [BEq α] [LawfulBEq α]
    (a : Array α) :
    a.all (· == 0) = true ↔ ∀ i (hi : i < a.size), a[i] = 0 := by
  rw [Array.all_eq_true]
  simp only [beq_iff_eq]

private theorem assembleRelaxed_all_zero_of_rnifs {F : Type} [FieldModel F]
    {W X : Array F} {u : F}
    (hu : u = 0)
    (hX : ∀ j (hj : j < X.size), X[j] = 0)
    (hW : ∀ j (hj : j < W.size), W[j] = 0) :
    ∀ j (hj : j < (R1CSShape.assembleRelaxed W u X).size),
      (R1CSShape.assembleRelaxed W u X)[j] = 0 := by
  intro j hj
  unfold R1CSShape.assembleRelaxed at hj ⊢
  by_cases h1 : j < W.size
  · rw [Array.getElem_append_left (by simp only [Array.size_push]; omega), Array.getElem_push_lt h1]
    exact hW j h1
  · by_cases h2 : j = W.size
    · subst h2
      rw [Array.getElem_append_left (by simp only [Array.size_push]; omega)]
      simp only [Array.getElem_push, lt_irrefl, ↓reduceDIte, hu]
    · rw [Array.getElem_append_right (by simp only [Array.size_push]; omega)]
      simp only [Array.size_push]
      exact hX (j - (W.size + 1)) (by simp only [Array.size_append, Array.size_push] at hj; omega)

private theorem range_size_step_one_rnifs (lo hi : Nat) :
    ([lo:hi] : Std.Legacy.Range).size = hi - lo := by
  simp [Std.Legacy.Range.size]

private theorem foldl_push_toList_rnifs {α β : Type} (l : List α) (init : Array β) (f : α → β) :
    (l.foldl (fun acc x => acc.push (f x)) init).toList = init.toList ++ l.map f := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [ih (init.push (f x)), Array.toList_push, List.append_assoc, List.singleton_append]

private theorem ite_yield_rnifs {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (@ite (Id (ForInStep β)) c _ (ForInStep.yield a) (ForInStep.yield b)) =
      (ForInStep.yield (if c then a else b) : Id (ForInStep β)) := by
  split_ifs <;> rfl

private theorem list_forIn_id_yield_rnifs {α β : Type} (l : List α) (init : β) (f : α → β → β) :
    forIn (m := Id) l init (fun a b => ForInStep.yield (f a b)) =
      l.foldl (fun b a => f a b) init := by
  simpa [pure] using (List.forIn_pure_yield_eq_foldl (m := Id) (l := l) f init)

private theorem range_push_toList_rnifs {α : Type} (lo hi : Nat) (f : Nat → α) :
    (Id.run do
      let mut chunk := Array.emptyWithCapacity (hi - lo)
      for i in [lo:hi] do
        chunk := chunk.push (f i)
      return chunk).toList = (List.range' lo (hi - lo)).map f := by
  dsimp only [bind, pure, Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_id_yield_rnifs]
  simp only [range_size_step_one_rnifs]
  rw [foldl_push_toList_rnifs]
  simp

private theorem range'_append_min_rnifs (m a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    List.range' (min m a) (min m b - min m a) ++ List.range' (min m b) (min m c - min m b) =
      List.range' (min m a) (min m c - min m a) := by
  have h1 : min m a ≤ min m b := by omega
  have h2 : min m b ≤ min m c := by omega
  have h3 : min m a + 1 * (min m b - min m a) = min m b := by omega
  have h4 : (min m b - min m a) + (min m c - min m b) = min m c - min m a := by omega
  have h := List.range'_append (s := min m a) (m := min m b - min m a)
    (n := min m c - min m b) (step := 1)
  rw [h3, h4] at h
  exact h

private theorem ceil_div_mul_ge_rnifs (m k : Nat) (hk : 1 ≤ k) :
    m ≤ k * ((m + k - 1) / k) := by
  have hdiv : m + k - 1 = k * ((m + k - 1) / k) + (m + k - 1) % k :=
    (Nat.div_add_mod (m + k - 1) k).symm
  have hmod : (m + k - 1) % k < k := Nat.mod_lt _ (by omega)
  omega

private theorem not_lt_min_add_eq_rnifs (m lo cs : Nat) (h : ¬ lo < min m (lo + cs)) :
    min m lo = min m (lo + cs) := by
  omega

private theorem foldl_append_task_toList_rnifs {α : Type} (l : List (Task (Array α)))
    (init : Array α) :
    (l.foldl (fun out (task : Task (Array α)) => out ++ task.get) init).toList =
      init.toList ++ l.flatMap (fun task => task.get.toList) := by
  induction l generalizing init with
  | nil => simp
  | cons t ts ih =>
      simp only [List.foldl_cons, List.flatMap_cons]
      rw [ih (init ++ t.get), Array.toList_append, List.append_assoc]

private theorem parallelChunkMap_toList_rnifs {α : Type} (m numTasks : Nat) (hnt : 1 ≤ numTasks)
    (g : Nat → Nat → Array α) (f : Nat → α)
    (hg : ∀ lo hi, hi ≤ m → (g lo hi).toList = (List.range' lo (hi - lo)).map f) :
    (Id.run do
      let chunkSize := (m + numTasks - 1) / numTasks
      let mut tasks : Array (Task (Array α)) := Array.emptyWithCapacity (numTasks - 1)
      for t in [:numTasks - 1] do
        let lo := t * chunkSize
        let hi := min m (lo + chunkSize)
        if lo < hi then
          tasks := tasks.push (Task.spawn fun _ => g lo hi)
      let lastLo := (numTasks - 1) * chunkSize
      let lastHi := min m (lastLo + chunkSize)
      let lastChunk := g lastLo lastHi
      let mut out := Array.emptyWithCapacity m
      for task in tasks do
        out := out ++ task.get
      out := out ++ lastChunk
      return out).toList = (List.range' 0 m).map f := by
  set chunkSize := (m + numTasks - 1) / numTasks
  have htasks_flat : ∀ (k : Nat),
      ((List.range' 0 k).foldl
        (fun (tasks : Array (Task (Array α))) t =>
          if t * chunkSize < min m (t * chunkSize + chunkSize) then
            tasks.push (Task.spawn fun _ => g (t * chunkSize) (min m (t * chunkSize + chunkSize)))
          else tasks)
        (Array.emptyWithCapacity (numTasks - 1))).toList.flatMap (fun task => task.get.toList) =
        (List.range' 0 (min m (k * chunkSize))).map f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [show List.range' 0 (k + 1) = List.range' 0 k ++ [k] from by
          rw [← List.range'_append]; simp]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set lo := k * chunkSize
        set hi := min m (lo + chunkSize)
        have hmul_succ : (k + 1) * chunkSize = lo + chunkSize := by
          simp only [lo, Nat.add_mul, Nat.one_mul]
        by_cases hlt : lo < hi
        · simp only [hlt, ↓reduceIte, Array.toList_push, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil]
          rw [ih]
          have hget : (Task.spawn fun _ => g lo hi).get = g lo hi := rfl
          rw [hget, hg lo hi (Nat.min_le_left _ _)]
          have hmin_lo : min m lo = lo := by omega
          rw [← List.map_append, hmul_succ]
          congr 1
          have h1 := range'_append_min_rnifs m 0 lo (lo + chunkSize) (Nat.zero_le _)
            (Nat.le_add_right _ _)
          simpa [hmin_lo, hi] using h1
        · simp only [hlt, ↓reduceIte]
          rw [ih, hmul_succ, not_lt_min_add_eq_rnifs m lo chunkSize hlt]
  dsimp only [bind, pure, Id.run]
  simp_rw [ite_yield_rnifs]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_id_yield_rnifs]
  simp only [range_size_step_one_rnifs, Nat.sub_zero]
  rw [← Array.forIn_toList, list_forIn_id_yield_rnifs]
  simp only [Array.toList_append]
  rw [foldl_append_task_toList_rnifs]
  have hempty : (Array.emptyWithCapacity (α := α) m).toList = [] := by simp
  rw [hempty, List.nil_append]
  rw [htasks_flat (numTasks - 1)]
  set lastLo := (numTasks - 1) * chunkSize
  set lastHi := min m (lastLo + chunkSize)
  rw [hg lastLo lastHi (Nat.min_le_left _ _)]
  have hcover : m ≤ lastLo + chunkSize := by
    have hmul : lastLo + chunkSize = numTasks * chunkSize := by
      simp only [lastLo]
      have : numTasks = (numTasks - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
    rw [hmul]
    exact ceil_div_mul_ge_rnifs m numTasks hnt
  have hlastHi : lastHi = m := Nat.min_eq_left hcover
  rw [← List.map_append]
  congr 1
  by_cases hlt : lastLo < m
  · have hmin_lo : min m lastLo = lastLo := Nat.min_eq_right (Nat.le_of_lt hlt)
    rw [hmin_lo, hlastHi]
    have h := List.range'_append (s := 0) (m := lastLo) (n := m - lastLo) (step := 1)
    simp only [Nat.zero_add, Nat.one_mul] at h
    rw [h, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
  · have hmin_lo : min m lastLo = m := Nat.min_eq_left (Nat.le_of_not_lt hlt)
    have hsub : lastHi - lastLo = 0 := by omega
    rw [hmin_lo, hsub]
    simp

end Helpers

section ParallelRowsAndCrossTerm

/-- Exact list specification of `parallelRows m f`. -/
theorem parallelRows_toList {α : Type} (m : Nat) (f : Nat → α) :
    (parallelRows m f).toList = (List.range' 0 m).map f := by
  unfold parallelRows
  dsimp only [Id.run, pure]
  split_ifs with hlt
  · exact range_push_toList_rnifs 0 m f
  · have hm : 512 ≤ m := Nat.le_of_not_lt hlt
    have hnt : 1 ≤ min 16 ((m + 255) / 256) := by omega
    exact parallelChunkMap_toList_rnifs m (min 16 ((m + 255) / 256)) hnt
      (fun lo hi => Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo)
        for i in [lo:hi] do
          chunk := chunk.push (f i)
        return chunk)
      f (fun lo hi _ => range_push_toList_rnifs lo hi f)

@[simp] theorem parallelRows_size {α : Type} (m : Nat) (f : Nat → α) :
    (parallelRows m f).size = m := by
  have h := congrArg List.length (parallelRows_toList m f)
  simpa using h

theorem parallelRows_getElem {α : Type} (m : Nat) (f : Nat → α) {i : Nat}
    (hi : i < (parallelRows m f).size) :
    (parallelRows m f)[i] = f i := by
  have hi' : i < m := by simpa using hi
  have hlist := parallelRows_toList m f
  have hget : (parallelRows m f).toList[i]'(by simpa using hi) =
      ((List.range' 0 m).map f)[i]'(by simpa using hi') := by
    simp [hlist]
  simpa [Array.getElem_toList] using hget

theorem parallelRows_getD {α : Type} (m : Nat) (f : Nat → α) (d : α) {i : Nat} (hi : i < m) :
    (parallelRows m f).getD i d = f i := by
  have hi' : i < (parallelRows m f).size := by simpa using hi
  rw [getD_of_lt_rnifs _ _ hi']
  exact parallelRows_getElem m f hi'

section PolymorphicAlgebra

variable {F : Type} [FieldModel F]

/-- Row-`i` random relaxed error `E_rand[i] = (A z)[i] * (B z)[i] - u * (C z)[i]`. -/
def R1CSShape.RandEAt (shape : R1CSShape F) (u : F) (z : Array F) (i : Nat) : F :=
  (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z -
    u * (shape.r1cs.c.getD i #[]).eval z

@[simp] theorem computeCrossTermGeneral_size (shape : R1CSShape F) (u1 u2 : F) (z1 z2 : Array F) :
    (computeCrossTermGeneral shape u1 u2 z1 z2).size = shape.numCons := by
  have h := congrArg List.length (computeCrossTermGeneral_toList shape u1 u2 z1 z2)
  simpa using h

theorem computeCrossTermGeneral_getElem (shape : R1CSShape F) (u1 u2 : F) (z1 z2 : Array F)
    {i : Nat} (hi : i < (computeCrossTermGeneral shape u1 u2 z1 z2).size) :
    (computeCrossTermGeneral shape u1 u2 z1 z2)[i] = shape.CrossTermAt u1 u2 z1 z2 i := by
  have hi' : i < shape.numCons := by simpa using hi
  have hlist := computeCrossTermGeneral_toList shape u1 u2 z1 z2
  have hget : (computeCrossTermGeneral shape u1 u2 z1 z2).toList[i]'(by simpa using hi) =
      ((List.range' 0 shape.numCons).map (shape.CrossTermAt u1 u2 z1 z2))[i]'(by simpa using hi') := by
    simp [hlist]
  simpa [Array.getElem_toList] using hget

theorem computeCrossTermGeneral_getD (shape : R1CSShape F) (u1 u2 : F) (z1 z2 : Array F)
    {i : Nat} (hi : i < shape.numCons) :
    (computeCrossTermGeneral shape u1 u2 z1 z2).getD i 0 = shape.CrossTermAt u1 u2 z1 z2 i := by
  have hi' : i < (computeCrossTermGeneral shape u1 u2 z1 z2).size := by simpa using hi
  rw [getD_of_lt_rnifs _ _ hi']
  exact computeCrossTermGeneral_getElem shape u1 u2 z1 z2 hi'

/-- When `u1 = 0` and `z1` is all-zero, `computeCrossTermGeneral shape 0 u2 z1 z2` is identically
`Array.replicate shape.numCons 0`. -/
theorem computeCrossTermGeneral_zero_left (shape : R1CSShape F) (u2 : F) {z1 : Array F}
    (z2 : Array F) (hz1 : ∀ j (hj : j < z1.size), z1[j] = 0) :
    computeCrossTermGeneral shape 0 u2 z1 z2 = Array.replicate shape.numCons 0 := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    rw [computeCrossTermGeneral_getElem, Array.getElem_replicate]
    unfold R1CSShape.CrossTermAt
    rw [Row.eval_zero_of_forall _ hz1, Row.eval_zero_of_forall _ hz1, Row.eval_zero_of_forall _ hz1]
    ring

/-- When `u2 = 0` and `z2` is all-zero, `computeCrossTermGeneral shape u1 0 z1 z2` is identically
`Array.replicate shape.numCons 0`. -/
theorem computeCrossTermGeneral_zero_right (shape : R1CSShape F) (u1 : F) (z1 : Array F)
    {z2 : Array F} (hz2 : ∀ j (hj : j < z2.size), z2[j] = 0) :
    computeCrossTermGeneral shape u1 0 z1 z2 = Array.replicate shape.numCons 0 := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    rw [computeCrossTermGeneral_getElem, Array.getElem_replicate]
    unfold R1CSShape.CrossTermAt
    rw [Row.eval_zero_of_forall _ hz2, Row.eval_zero_of_forall _ hz2, Row.eval_zero_of_forall _ hz2]
    ring

/-- Any well-formed shape and well-sized `(W, u, X)` with `E[i] = (A z)[i]*(B z)[i] - u*(C z)[i]`
satisfies `SatRelaxedConstraints`. -/
theorem satRelaxedConstraints_of_randE (shape : R1CSShape F)
    {W E X : Array F} {u : F}
    (hwf : shape.isWellFormed = true)
    (hW : W.size = shape.numAux) (hE : E.size = shape.numCons) (hX : X.size = shape.numPub)
    (hrows : ∀ i (hi : i < shape.numCons),
      E[i]'(hE ▸ hi) = shape.RandEAt u (R1CSShape.assembleRelaxed W u X) i) :
    shape.SatRelaxedConstraints W E u X := by
  refine ⟨hwf, hW, hE, hX, fun i hi => ?_⟩
  unfold R1CSShape.RowSatRelaxed
  rw [getD_of_lt_rnifs E 0 (hE.symm ▸ hi), hrows i hi]
  unfold R1CSShape.RandEAt
  ring

/-- Fundamental quadratic polynomial identity for general Relaxed+Relaxed Nova folding at row `i`:
evaluating the relaxed R1CS residual on `(z1 + ρ·z2, E1 + ρ·T + ρ²·E2, u1 + ρ·u2)` decomposes
as `c₀ + ρ · c₁ + ρ² · c₂`, where:
- `c₀` is the relaxed R1CS residual for `(z1, E1, u1)`,
- `c₁ = CrossTermAt shape u1 u2 z1 z2 i - T[i]` is the general cross-term discrepancy,
- `c₂` is the relaxed R1CS residual for `(z2, E2, u2)`. -/
theorem row_fold_relaxed_quadratic_identity (shape : R1CSShape F)
    (z1 z2 E1 T E2 : Array F) (u1 u2 rho : F) (i : Nat) :
    let z' := vecAddScaled z1 z2 rho
    let E' := vecAddScaled (vecAddScaled E1 T rho) E2 (rho * rho)
    let u' := u1 + rho * u2
    (shape.r1cs.a.getD i #[]).eval z' * (shape.r1cs.b.getD i #[]).eval z' -
        (u' * (shape.r1cs.c.getD i #[]).eval z' + E'.getD i 0) =
      ((shape.r1cs.a.getD i #[]).eval z1 * (shape.r1cs.b.getD i #[]).eval z1 -
          (u1 * (shape.r1cs.c.getD i #[]).eval z1 + E1.getD i 0)) +
        rho * (shape.CrossTermAt u1 u2 z1 z2 i - T.getD i 0) +
        rho ^ 2 * ((shape.r1cs.a.getD i #[]).eval z2 * (shape.r1cs.b.getD i #[]).eval z2 -
          (u2 * (shape.r1cs.c.getD i #[]).eval z2 + E2.getD i 0)) := by
  dsimp only
  rw [Row.eval_vecAddScaled, Row.eval_vecAddScaled, Row.eval_vecAddScaled,
    vecAddScaled_getD, vecAddScaled_getD]
  unfold R1CSShape.CrossTermAt
  ring

/-- **General Relaxed+Relaxed folding completeness (algebraic, polymorphic over `[FieldModel F]`)**:
folding two satisfying relaxed pairs `(W1, E1, u1, X1)` and `(W2, E2, u2, X2)` using
`T = computeCrossTermGeneral shape u1 u2 z1 z2` yields a satisfying relaxed witness for any `rho`. -/
theorem satRelaxedConstraints_fold_relaxed (shape : R1CSShape F)
    {W1 E1 X1 W2 E2 X2 : Array F} {u1 u2 : F}
    (h1 : shape.SatRelaxedConstraints W1 E1 u1 X1)
    (h2 : shape.SatRelaxedConstraints W2 E2 u2 X2)
    (rho : F) :
    let z1 := R1CSShape.assembleRelaxed W1 u1 X1
    let z2 := R1CSShape.assembleRelaxed W2 u2 X2
    let T := computeCrossTermGeneral shape u1 u2 z1 z2
    shape.SatRelaxedConstraints
      (vecAddScaled W1 W2 rho)
      (vecAddScaled (vecAddScaled E1 T rho) E2 (rho * rho))
      (u1 + rho * u2)
      (vecAddScaled X1 X2 rho) := by
  obtain ⟨hwf, hW1, hE1, hX1, hrows1⟩ := h1
  obtain ⟨_, hW2, hE2, hX2, hrows2⟩ := h2
  have hW : W1.size = W2.size := hW1.trans hW2.symm
  have hX : X1.size = X2.size := hX1.trans hX2.symm
  dsimp only
  refine ⟨hwf, by simp [hW1, hW2], by simp [hE1, hE2], by simp [hX1, hX2], fun i hi => ?_⟩
  unfold R1CSShape.RowSatRelaxed
  rw [R1CSShape.assembleRelaxed_vecAddScaled u1 u2 rho hW hX]
  apply sub_eq_zero.mp
  rw [row_fold_relaxed_quadratic_identity]
  have hr1 : (shape.r1cs.a.getD i #[]).eval (R1CSShape.assembleRelaxed W1 u1 X1) *
      (shape.r1cs.b.getD i #[]).eval (R1CSShape.assembleRelaxed W1 u1 X1) -
      (u1 * (shape.r1cs.c.getD i #[]).eval (R1CSShape.assembleRelaxed W1 u1 X1) + E1.getD i 0) = 0 :=
    sub_eq_zero.mpr (hrows1 i hi)
  have hr2 : (shape.r1cs.a.getD i #[]).eval (R1CSShape.assembleRelaxed W2 u2 X2) *
      (shape.r1cs.b.getD i #[]).eval (R1CSShape.assembleRelaxed W2 u2 X2) -
      (u2 * (shape.r1cs.c.getD i #[]).eval (R1CSShape.assembleRelaxed W2 u2 X2) + E2.getD i 0) = 0 :=
    sub_eq_zero.mpr (hrows2 i hi)
  have hT : shape.CrossTermAt u1 u2 (R1CSShape.assembleRelaxed W1 u1 X1)
        (R1CSShape.assembleRelaxed W2 u2 X2) i -
      (computeCrossTermGeneral shape u1 u2 (R1CSShape.assembleRelaxed W1 u1 X1)
        (R1CSShape.assembleRelaxed W2 u2 X2)).getD i 0 = 0 := by
    rw [computeCrossTermGeneral_getD shape u1 u2 _ _ hi, sub_self]
  rw [hr1, hr2, hT]
  ring

private theorem quadratic_zero_of_three_roots_rnifs {F : Type} [FieldModel F]
    {c0 c1 c2 r0 r1 r2 : F}
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (hz0 : c0 + r0 * c1 + r0 ^ 2 * c2 = 0)
    (hz1 : c0 + r1 * c1 + r1 ^ 2 * c2 = 0)
    (hz2 : c0 + r2 * c1 + r2 ^ 2 * c2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have hd1 : (r1 - r0) * (c1 + (r1 + r0) * c2) = 0 := by
    calc (r1 - r0) * (c1 + (r1 + r0) * c2)
        = (c0 + r1 * c1 + r1 ^ 2 * c2) - (c0 + r0 * c1 + r0 ^ 2 * c2) := by ring
      _ = 0 := by rw [hz1, hz0, sub_self]
  have hd2 : (r2 - r0) * (c1 + (r2 + r0) * c2) = 0 := by
    calc (r2 - r0) * (c1 + (r2 + r0) * c2)
        = (c0 + r2 * c1 + r2 ^ 2 * c2) - (c0 + r0 * c1 + r0 ^ 2 * c2) := by ring
      _ = 0 := by rw [hz2, hz0, sub_self]
  have hL1 : c1 + (r1 + r0) * c2 = 0 :=
    (mul_eq_zero.mp hd1).resolve_left (sub_ne_zero.mpr h01.symm)
  have hL2 : c1 + (r2 + r0) * c2 = 0 :=
    (mul_eq_zero.mp hd2).resolve_left (sub_ne_zero.mpr h02.symm)
  have hd3 : (r2 - r1) * c2 = 0 := by
    calc (r2 - r1) * c2 = (c1 + (r2 + r0) * c2) - (c1 + (r1 + r0) * c2) := by ring
      _ = 0 := by rw [hL2, hL1, sub_self]
  have hc2 : c2 = 0 := (mul_eq_zero.mp hd3).resolve_left (sub_ne_zero.mpr h12.symm)
  have hc1 : c1 = 0 := by simpa [hc2] using hL1
  have hc0 : c0 = 0 := by simpa [hc1, hc2] using hz0
  exact ⟨hc0, hc1, hc2⟩

/-- **General Relaxed+Relaxed 3-challenge algebraic extraction (polymorphic over `[FieldModel F]`)**:
given well-formed `shape`, public inputs `(u1, X1)` and `(u2, X2)`, witnesses `(W1, E1)`, `(W2, E2)`,
and cross-term `T` matching three satisfying folded witnesses at pairwise distinct challenges `r0, r1, r2`,
both `(W1, E1, u1, X1)` and `(W2, E2, u2, X2)` satisfy `SatRelaxedConstraints`, and `T` equals
`computeCrossTermGeneral shape u1 u2 (assembleRelaxed W1 u1 X1) (assembleRelaxed W2 u2 X2)`. -/
theorem satRelaxedConstraints_extract_three_challenges (shape : R1CSShape F)
    {W1 E1 X1 W2 E2 X2 T : Array F} {u1 u2 r0 r1 r2 : F}
    (hW1 : W1.size = shape.numAux) (hW2 : W2.size = shape.numAux)
    (hE1 : E1.size = shape.numCons) (hT : T.size = shape.numCons) (hE2 : E2.size = shape.numCons)
    (hX1 : X1.size = shape.numPub) (hX2 : X2.size = shape.numPub)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (hsat0 : shape.SatRelaxedConstraints
      (vecAddScaled W1 W2 r0) (vecAddScaled (vecAddScaled E1 T r0) E2 (r0 * r0))
      (u1 + r0 * u2) (vecAddScaled X1 X2 r0))
    (hsat1 : shape.SatRelaxedConstraints
      (vecAddScaled W1 W2 r1) (vecAddScaled (vecAddScaled E1 T r1) E2 (r1 * r1))
      (u1 + r1 * u2) (vecAddScaled X1 X2 r1))
    (hsat2 : shape.SatRelaxedConstraints
      (vecAddScaled W1 W2 r2) (vecAddScaled (vecAddScaled E1 T r2) E2 (r2 * r2))
      (u1 + r2 * u2) (vecAddScaled X1 X2 r2)) :
    shape.SatRelaxedConstraints W1 E1 u1 X1 ∧
    shape.SatRelaxedConstraints W2 E2 u2 X2 ∧
    T = computeCrossTermGeneral shape u1 u2
      (R1CSShape.assembleRelaxed W1 u1 X1) (R1CSShape.assembleRelaxed W2 u2 X2) := by
  have hwf : shape.isWellFormed = true := hsat0.1
  have hW : W1.size = W2.size := hW1.trans hW2.symm
  have hX : X1.size = X2.size := hX1.trans hX2.symm
  set z1 := R1CSShape.assembleRelaxed W1 u1 X1
  set z2 := R1CSShape.assembleRelaxed W2 u2 X2
  have hrow : ∀ i < shape.numCons,
      shape.RowSatRelaxed z1 E1 u1 i ∧
      shape.RowSatRelaxed z2 E2 u2 i ∧
      T.getD i 0 = shape.CrossTermAt u1 u2 z1 z2 i := by
    intro i hi
    have hpoly : ∀ r,
        shape.SatRelaxedConstraints
          (vecAddScaled W1 W2 r) (vecAddScaled (vecAddScaled E1 T r) E2 (r * r))
          (u1 + r * u2) (vecAddScaled X1 X2 r) →
        ((shape.r1cs.a.getD i #[]).eval z1 * (shape.r1cs.b.getD i #[]).eval z1 -
            (u1 * (shape.r1cs.c.getD i #[]).eval z1 + E1.getD i 0)) +
          r * (shape.CrossTermAt u1 u2 z1 z2 i - T.getD i 0) +
          r ^ 2 * ((shape.r1cs.a.getD i #[]).eval z2 * (shape.r1cs.b.getD i #[]).eval z2 -
            (u2 * (shape.r1cs.c.getD i #[]).eval z2 + E2.getD i 0)) = 0 := by
      intro r hsat
      have hri := sub_eq_zero.mpr (hsat.2.2.2.2 i hi)
      rw [R1CSShape.assembleRelaxed_vecAddScaled u1 u2 r hW hX,
        row_fold_relaxed_quadratic_identity] at hri
      exact hri
    obtain ⟨hc0, hc1, hc2⟩ := quadratic_zero_of_three_roots_rnifs h01 h02 h12
      (hpoly r0 hsat0) (hpoly r1 hsat1) (hpoly r2 hsat2)
    exact ⟨sub_eq_zero.mp hc0, sub_eq_zero.mp hc2, (sub_eq_zero.mp hc1).symm⟩
  refine ⟨⟨hwf, hW1, hE1, hX1, fun i hi => (hrow i hi).1⟩,
    ⟨hwf, hW2, hE2, hX2, fun i hi => (hrow i hi).2.1⟩, ?_⟩
  apply Array.ext
  · rw [hT, computeCrossTermGeneral_size]
  · intro i hi1 hi2
    have hi : i < shape.numCons := hT ▸ hi1
    rw [← getD_of_lt_rnifs T 0 hi1, (hrow i hi).2.2,
      computeCrossTermGeneral_getElem shape u1 u2 z1 z2 hi2]

end PolymorphicAlgebra

end ParallelRowsAndCrossTerm

/-! ## Section 2: 2×2 and 3×3 Vandermonde Inversion & Group-Order Extraction -/

section Vandermonde

section FieldVandermonde

variable {F : Type} [FieldModel F]

/-- 2×2 Vandermonde interpolation weights for recovering `(c0, c1)` from `c0 + r_k * c1 = y_k`
at two distinct challenges `r0 ≠ r1`. -/
def vdm2Coeff (r0 r1 y0 y1 : F) : F × F :=
  let dInv := (r1 - r0)⁻¹
  ((r1 * y0 - r0 * y1) * dInv, (y1 - y0) * dInv)

theorem vdm2Coeff_eval0 {r0 r1 : F} (h01 : r0 ≠ r1) (y0 y1 : F) :
    let (c0, c1) := vdm2Coeff r0 r1 y0 y1
    c0 + r0 * c1 = y0 := by
  have hd : r1 - r0 ≠ 0 := sub_ne_zero.mpr h01.symm
  dsimp only [vdm2Coeff]
  field_simp [hd]
  ring

theorem vdm2Coeff_eval1 {r0 r1 : F} (h01 : r0 ≠ r1) (y0 y1 : F) :
    let (c0, c1) := vdm2Coeff r0 r1 y0 y1
    c0 + r1 * c1 = y1 := by
  have hd : r1 - r0 ≠ 0 := sub_ne_zero.mpr h01.symm
  dsimp only [vdm2Coeff]
  field_simp [hd]
  ring

/-- 3×3 Lagrange-basis constant coefficients `(α₀, α₁, α₂)` for `(1, X, X²)` interpolation at
`(r0, r1, r2)`. -/
def vdm3Alpha (r0 r1 r2 : F) : F × F × F :=
  let d0 := (r0 - r1) * (r0 - r2)
  let d1 := (r1 - r0) * (r1 - r2)
  let d2 := (r2 - r0) * (r2 - r1)
  (r1 * r2 * d0⁻¹, r0 * r2 * d1⁻¹, r0 * r1 * d2⁻¹)

/-- 3×3 Lagrange-basis linear coefficients `(β₀, β₁, β₂)` for `(1, X, X²)` interpolation at
`(r0, r1, r2)`. -/
def vdm3Beta (r0 r1 r2 : F) : F × F × F :=
  let d0 := (r0 - r1) * (r0 - r2)
  let d1 := (r1 - r0) * (r1 - r2)
  let d2 := (r2 - r0) * (r2 - r1)
  (-(r1 + r2) * d0⁻¹, -(r0 + r2) * d1⁻¹, -(r0 + r1) * d2⁻¹)

/-- 3×3 Lagrange-basis quadratic coefficients `(γ₀, γ₁, γ₂)` for `(1, X, X²)` interpolation at
`(r0, r1, r2)`. -/
def vdm3Gamma (r0 r1 r2 : F) : F × F × F :=
  let d0 := (r0 - r1) * (r0 - r2)
  let d1 := (r1 - r0) * (r1 - r2)
  let d2 := (r2 - r0) * (r2 - r1)
  (d0⁻¹, d1⁻¹, d2⁻¹)

/-- 3×3 Vandermonde inversion recovering `(c0, c1, c2)` from `c0 + r_k * c1 + r_k^2 * c2 = y_k`
at pairwise distinct challenges `(r0, r1, r2)`. -/
def vdm3Coeff (r0 r1 r2 y0 y1 y2 : F) : F × F × F :=
  let (a0, a1, a2) := vdm3Alpha r0 r1 r2
  let (b0, b1, b2) := vdm3Beta r0 r1 r2
  let (g0, g1, g2) := vdm3Gamma r0 r1 r2
  (a0 * y0 + a1 * y1 + a2 * y2, b0 * y0 + b1 * y1 + b2 * y2, g0 * y0 + g1 * y1 + g2 * y2)

theorem vdm3Alpha_id {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2) :
    let (a0, a1, a2) := vdm3Alpha r0 r1 r2
    a0 + a1 + a2 = 1 ∧
    a0 * r0 + a1 * r1 + a2 * r2 = 0 ∧
    a0 * (r0 * r0) + a1 * (r1 * r1) + a2 * (r2 * r2) = 0 := by
  have hd01 : r0 - r1 ≠ 0 := sub_ne_zero.mpr h01
  have hd02 : r0 - r2 ≠ 0 := sub_ne_zero.mpr h02
  have hd12 : r1 - r2 ≠ 0 := sub_ne_zero.mpr h12
  have hd10 : r1 - r0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have hd20 : r2 - r0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have hd21 : r2 - r1 ≠ 0 := sub_ne_zero.mpr h12.symm
  dsimp only [vdm3Alpha]
  refine ⟨?_, ?_, ?_⟩ <;> · field_simp [hd01, hd02, hd12, hd10, hd20, hd21]; ring

theorem vdm3Beta_id {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2) :
    let (b0, b1, b2) := vdm3Beta r0 r1 r2
    b0 + b1 + b2 = 0 ∧
    b0 * r0 + b1 * r1 + b2 * r2 = 1 ∧
    b0 * (r0 * r0) + b1 * (r1 * r1) + b2 * (r2 * r2) = 0 := by
  have hd01 : r0 - r1 ≠ 0 := sub_ne_zero.mpr h01
  have hd02 : r0 - r2 ≠ 0 := sub_ne_zero.mpr h02
  have hd12 : r1 - r2 ≠ 0 := sub_ne_zero.mpr h12
  have hd10 : r1 - r0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have hd20 : r2 - r0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have hd21 : r2 - r1 ≠ 0 := sub_ne_zero.mpr h12.symm
  dsimp only [vdm3Beta]
  refine ⟨?_, ?_, ?_⟩ <;> · field_simp [hd01, hd02, hd12, hd10, hd20, hd21]; ring

theorem vdm3Gamma_id {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2) :
    let (g0, g1, g2) := vdm3Gamma r0 r1 r2
    g0 + g1 + g2 = 0 ∧
    g0 * r0 + g1 * r1 + g2 * r2 = 0 ∧
    g0 * (r0 * r0) + g1 * (r1 * r1) + g2 * (r2 * r2) = 1 := by
  have hd01 : r0 - r1 ≠ 0 := sub_ne_zero.mpr h01
  have hd02 : r0 - r2 ≠ 0 := sub_ne_zero.mpr h02
  have hd12 : r1 - r2 ≠ 0 := sub_ne_zero.mpr h12
  have hd10 : r1 - r0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have hd20 : r2 - r0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have hd21 : r2 - r1 ≠ 0 := sub_ne_zero.mpr h12.symm
  dsimp only [vdm3Gamma]
  refine ⟨?_, ?_, ?_⟩ <;> · field_simp [hd01, hd02, hd12, hd10, hd20, hd21]; ring

theorem vdm3Coeff_eval0 {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (y0 y1 y2 : F) :
    let (c0, c1, c2) := vdm3Coeff r0 r1 r2 y0 y1 y2
    c0 + r0 * c1 + (r0 * r0) * c2 = y0 := by
  have hd01 : r0 - r1 ≠ 0 := sub_ne_zero.mpr h01
  have hd02 : r0 - r2 ≠ 0 := sub_ne_zero.mpr h02
  have hd12 : r1 - r2 ≠ 0 := sub_ne_zero.mpr h12
  have hd10 : r1 - r0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have hd20 : r2 - r0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have hd21 : r2 - r1 ≠ 0 := sub_ne_zero.mpr h12.symm
  dsimp only [vdm3Coeff, vdm3Alpha, vdm3Beta, vdm3Gamma]
  field_simp [hd01, hd02, hd12, hd10, hd20, hd21]
  ring

theorem vdm3Coeff_eval1 {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (y0 y1 y2 : F) :
    let (c0, c1, c2) := vdm3Coeff r0 r1 r2 y0 y1 y2
    c0 + r1 * c1 + (r1 * r1) * c2 = y1 := by
  have hd01 : r0 - r1 ≠ 0 := sub_ne_zero.mpr h01
  have hd02 : r0 - r2 ≠ 0 := sub_ne_zero.mpr h02
  have hd12 : r1 - r2 ≠ 0 := sub_ne_zero.mpr h12
  have hd10 : r1 - r0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have hd20 : r2 - r0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have hd21 : r2 - r1 ≠ 0 := sub_ne_zero.mpr h12.symm
  dsimp only [vdm3Coeff, vdm3Alpha, vdm3Beta, vdm3Gamma]
  field_simp [hd01, hd02, hd12, hd10, hd20, hd21]
  ring

theorem vdm3Coeff_eval2 {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (y0 y1 y2 : F) :
    let (c0, c1, c2) := vdm3Coeff r0 r1 r2 y0 y1 y2
    c0 + r2 * c1 + (r2 * r2) * c2 = y2 := by
  have hd01 : r0 - r1 ≠ 0 := sub_ne_zero.mpr h01
  have hd02 : r0 - r2 ≠ 0 := sub_ne_zero.mpr h02
  have hd12 : r1 - r2 ≠ 0 := sub_ne_zero.mpr h12
  have hd10 : r1 - r0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have hd20 : r2 - r0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have hd21 : r2 - r1 ≠ 0 := sub_ne_zero.mpr h12.symm
  dsimp only [vdm3Coeff, vdm3Alpha, vdm3Beta, vdm3Gamma]
  field_simp [hd01, hd02, hd12, hd10, hd20, hd21]
  ring

/-- Componentwise 2×2 Vandermonde extraction for length-`n` vectors. -/
def extractVec2 (n : Nat) (r0 r1 : F) (y0 y1 : Array F) : Array F × Array F :=
  (Array.ofFn fun i : Fin n => (vdm2Coeff r0 r1 (y0.getD i.val 0) (y1.getD i.val 0)).1,
   Array.ofFn fun i : Fin n => (vdm2Coeff r0 r1 (y0.getD i.val 0) (y1.getD i.val 0)).2)

@[simp] theorem extractVec2_fst_size (n : Nat) (r0 r1 : F) (y0 y1 : Array F) :
    (extractVec2 n r0 r1 y0 y1).1.size = n := by
  simp [extractVec2]

@[simp] theorem extractVec2_snd_size (n : Nat) (r0 r1 : F) (y0 y1 : Array F) :
    (extractVec2 n r0 r1 y0 y1).2.size = n := by
  simp [extractVec2]

theorem extractVec2_eval0 {n : Nat} {r0 r1 : F} (h01 : r0 ≠ r1) {y0 y1 : Array F}
    (hy0 : y0.size = n) :
    vecAddScaled (extractVec2 n r0 r1 y0 y1).1 (extractVec2 n r0 r1 y0 y1).2 r0 = y0 := by
  apply Array.ext
  · simp [hy0]
  · intro i hi1 hi2
    rw [vecAddScaled_getElem]
    have hi : i < n := hy0 ▸ hi2
    rw [getD_of_lt_rnifs _ _ (by simp [hi]), getD_of_lt_rnifs _ _ (by simp [hi])]
    simp only [extractVec2, Array.getElem_ofFn, getD_of_lt_rnifs _ _ hi2]
    exact vdm2Coeff_eval0 h01 y0[i] (y1.getD i 0)

theorem extractVec2_eval1 {n : Nat} {r0 r1 : F} (h01 : r0 ≠ r1) {y0 y1 : Array F}
    (hy1 : y1.size = n) :
    vecAddScaled (extractVec2 n r0 r1 y0 y1).1 (extractVec2 n r0 r1 y0 y1).2 r1 = y1 := by
  apply Array.ext
  · simp [hy1]
  · intro i hi1 hi2
    rw [vecAddScaled_getElem]
    have hi : i < n := hy1 ▸ hi2
    rw [getD_of_lt_rnifs _ _ (by simp [hi]), getD_of_lt_rnifs _ _ (by simp [hi])]
    simp only [extractVec2, Array.getElem_ofFn, getD_of_lt_rnifs _ _ hi2]
    exact vdm2Coeff_eval1 h01 (y0.getD i 0) y1[i]

/-- Componentwise 3×3 Vandermonde extraction for length-`n` vectors. -/
def extractVec3 (n : Nat) (r0 r1 r2 : F) (y0 y1 y2 : Array F) :
    Array F × Array F × Array F :=
  (Array.ofFn fun i : Fin n =>
      (vdm3Coeff r0 r1 r2 (y0.getD i.val 0) (y1.getD i.val 0) (y2.getD i.val 0)).1,
   Array.ofFn fun i : Fin n =>
      (vdm3Coeff r0 r1 r2 (y0.getD i.val 0) (y1.getD i.val 0) (y2.getD i.val 0)).2.1,
   Array.ofFn fun i : Fin n =>
      (vdm3Coeff r0 r1 r2 (y0.getD i.val 0) (y1.getD i.val 0) (y2.getD i.val 0)).2.2)

@[simp] theorem extractVec3_fst_size (n : Nat) (r0 r1 r2 : F) (y0 y1 y2 : Array F) :
    (extractVec3 n r0 r1 r2 y0 y1 y2).1.size = n := by
  simp [extractVec3]

@[simp] theorem extractVec3_snd_fst_size (n : Nat) (r0 r1 r2 : F) (y0 y1 y2 : Array F) :
    (extractVec3 n r0 r1 r2 y0 y1 y2).2.1.size = n := by
  simp [extractVec3]

@[simp] theorem extractVec3_snd_snd_size (n : Nat) (r0 r1 r2 : F) (y0 y1 y2 : Array F) :
    (extractVec3 n r0 r1 r2 y0 y1 y2).2.2.size = n := by
  simp [extractVec3]

theorem extractVec3_eval0 {n : Nat} {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2)
    (h12 : r1 ≠ r2) {y0 y1 y2 : Array F} (hy0 : y0.size = n) :
    let (c0, c1, c2) := extractVec3 n r0 r1 r2 y0 y1 y2
    vecAddScaled (vecAddScaled c0 c1 r0) c2 (r0 * r0) = y0 := by
  dsimp only
  apply Array.ext
  · simp [hy0]
  · intro i hi1 hi2
    have hi : i < n := hy0 ▸ hi2
    rw [vecAddScaled_getElem, vecAddScaled_getD,
      getD_of_lt_rnifs _ _ (by simp [hi]), getD_of_lt_rnifs _ _ (by simp [hi]),
      getD_of_lt_rnifs _ _ (by simp [hi])]
    simp only [extractVec3, Array.getElem_ofFn, getD_of_lt_rnifs _ _ hi2]
    exact vdm3Coeff_eval0 h01 h02 h12 y0[i] (y1.getD i 0) (y2.getD i 0)

theorem extractVec3_eval1 {n : Nat} {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2)
    (h12 : r1 ≠ r2) {y0 y1 y2 : Array F} (hy1 : y1.size = n) :
    let (c0, c1, c2) := extractVec3 n r0 r1 r2 y0 y1 y2
    vecAddScaled (vecAddScaled c0 c1 r1) c2 (r1 * r1) = y1 := by
  dsimp only
  apply Array.ext
  · simp [hy1]
  · intro i hi1 hi2
    have hi : i < n := hy1 ▸ hi2
    rw [vecAddScaled_getElem, vecAddScaled_getD,
      getD_of_lt_rnifs _ _ (by simp [hi]), getD_of_lt_rnifs _ _ (by simp [hi]),
      getD_of_lt_rnifs _ _ (by simp [hi])]
    simp only [extractVec3, Array.getElem_ofFn, getD_of_lt_rnifs _ _ hi2]
    exact vdm3Coeff_eval1 h01 h02 h12 (y0.getD i 0) y1[i] (y2.getD i 0)

theorem extractVec3_eval2 {n : Nat} {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2)
    (h12 : r1 ≠ r2) {y0 y1 y2 : Array F} (hy2 : y2.size = n) :
    let (c0, c1, c2) := extractVec3 n r0 r1 r2 y0 y1 y2
    vecAddScaled (vecAddScaled c0 c1 r2) c2 (r2 * r2) = y2 := by
  dsimp only
  apply Array.ext
  · simp [hy2]
  · intro i hi1 hi2
    have hi : i < n := hy2 ▸ hi2
    rw [vecAddScaled_getElem, vecAddScaled_getD,
      getD_of_lt_rnifs _ _ (by simp [hi]), getD_of_lt_rnifs _ _ (by simp [hi]),
      getD_of_lt_rnifs _ _ (by simp [hi])]
    simp only [extractVec3, Array.getElem_ofFn, getD_of_lt_rnifs _ _ hi2]
    exact vdm3Coeff_eval2 h01 h02 h12 (y0.getD i 0) (y1.getD i 0) y2[i]

end FieldVandermonde

section GroupVandermonde

variable {F G : Type} [FieldModel F] [AddCommGroup G]

private theorem smul_mod_eq_rnifs (hord : ∀ P : G, FieldModel.modulus F • P = 0)
    (P : G) (n : Nat) :
    (n % FieldModel.modulus F) • P = n • P := by
  have hdiv : FieldModel.modulus F * (n / FieldModel.modulus F) + n % FieldModel.modulus F = n :=
    Nat.div_add_mod n (FieldModel.modulus F)
  conv_rhs => rw [← hdiv]
  rw [add_nsmul, mul_nsmul, hord P, smul_zero, zero_add]

private theorem toNat_add_smul_rnifs (hord : ∀ P : G, FieldModel.modulus F • P = 0)
    (P : G) (a b : F) :
    (FieldModel.toNat (a + b)) • P = (FieldModel.toNat a) • P + (FieldModel.toNat b) • P := by
  rw [FieldModel.toNat_add, smul_mod_eq_rnifs hord, add_nsmul]

private theorem toNat_mul_smul_rnifs (hord : ∀ P : G, FieldModel.modulus F • P = 0)
    (P : G) (a b : F) :
    (FieldModel.toNat (a * b)) • P = (FieldModel.toNat a) • ((FieldModel.toNat b) • P) := by
  rw [FieldModel.toNat_mul, smul_mod_eq_rnifs hord, mul_comm, mul_nsmul]

private theorem toNat_sub_smul_rnifs (hord : ∀ P : G, FieldModel.modulus F • P = 0)
    (P : G) (a b : F) :
    (FieldModel.toNat (a - b)) • P = (FieldModel.toNat a) • P - (FieldModel.toNat b) • P := by
  have h : (FieldModel.toNat (a - b)) • P + (FieldModel.toNat b) • P = (FieldModel.toNat a) • P := by
    rw [← toNat_add_smul_rnifs hord, sub_add_cancel]
  exact eq_sub_of_add_eq h

private theorem toNat_smul_eq_zero_iff_rnifs (hord : ∀ P : G, FieldModel.modulus F • P = 0)
    {P : G} {s : F} (hs : s ≠ 0) :
    (FieldModel.toNat s) • P = 0 ↔ P = 0 := by
  constructor
  · intro h
    have h1 : (FieldModel.toNat (s⁻¹ * s)) • P = 0 := by
      rw [toNat_mul_smul_rnifs hord, h, smul_zero]
    rw [inv_mul_cancel₀ hs, FieldModel.toNat_one, one_nsmul] at h1
    exact h1
  · intro h
    rw [h, smul_zero]

/-- 2-point group extraction over any prime-order `AddCommGroup` (`PallasCurve` or `VestaCurve`). -/
theorem pedersen_extract_two_challenges_rnifs (hord : ∀ P : G, FieldModel.modulus F • P = 0)
    {P1 Q1 P2 Q2 : G} {r1 r2 : F} (h12 : r1 ≠ r2)
    (heq1 : P1 + (FieldModel.toNat r1) • Q1 = P2 + (FieldModel.toNat r1) • Q2)
    (heq2 : P1 + (FieldModel.toNat r2) • Q1 = P2 + (FieldModel.toNat r2) • Q2) :
    P1 = P2 ∧ Q1 = Q2 := by
  have hdiff : (FieldModel.toNat (r2 - r1)) • (Q1 - Q2) = 0 := by
    rw [toNat_sub_smul_rnifs hord, smul_sub, smul_sub]
    have hsub : (P1 + (FieldModel.toNat r2) • Q1) - (P1 + (FieldModel.toNat r1) • Q1) =
        (P2 + (FieldModel.toNat r2) • Q2) - (P2 + (FieldModel.toNat r1) • Q2) := by
      rw [heq1, heq2]
    have hsimp : (FieldModel.toNat r2) • Q1 - (FieldModel.toNat r1) • Q1 =
        (FieldModel.toNat r2) • Q2 - (FieldModel.toNat r1) • Q2 := by
      have hl : (P1 + (FieldModel.toNat r2) • Q1) - (P1 + (FieldModel.toNat r1) • Q1) =
          (FieldModel.toNat r2) • Q1 - (FieldModel.toNat r1) • Q1 := by abel
      have hr : (P2 + (FieldModel.toNat r2) • Q2) - (P2 + (FieldModel.toNat r1) • Q2) =
          (FieldModel.toNat r2) • Q2 - (FieldModel.toNat r1) • Q2 := by abel
      rw [← hl, ← hr, hsub]
    have hsub0 : ((FieldModel.toNat r2) • Q1 - (FieldModel.toNat r1) • Q1) -
        ((FieldModel.toNat r2) • Q2 - (FieldModel.toNat r1) • Q2) = 0 := sub_eq_zero.mpr hsimp
    have hrearr : (FieldModel.toNat r2) • Q1 - (FieldModel.toNat r2) • Q2 -
        ((FieldModel.toNat r1) • Q1 - (FieldModel.toNat r1) • Q2) =
        ((FieldModel.toNat r2) • Q1 - (FieldModel.toNat r1) • Q1) -
        ((FieldModel.toNat r2) • Q2 - (FieldModel.toNat r1) • Q2) := by abel
    rw [hrearr, hsub0]
  have hQ : Q1 = Q2 :=
    sub_eq_zero.mp ((toNat_smul_eq_zero_iff_rnifs hord (sub_ne_zero.mpr h12.symm)).mp hdiff)
  subst hQ
  have hP : P1 = P2 := add_right_cancel heq1
  exact ⟨hP, rfl⟩

/-- Linear combination of three quadratic group identities collapses via the field Vandermonde
matrix weights. -/
private theorem three_group_comb (hord : ∀ P : G, FieldModel.modulus F • P = 0)
    {D0 D1 D2 : G} {r0 r1 r2 : F}
    (h0 : D0 + (FieldModel.toNat r0) • D1 + (FieldModel.toNat (r0 * r0)) • D2 = 0)
    (h1 : D0 + (FieldModel.toNat r1) • D1 + (FieldModel.toNat (r1 * r1)) • D2 = 0)
    (h2 : D0 + (FieldModel.toNat r2) • D1 + (FieldModel.toNat (r2 * r2)) • D2 = 0)
    (w0 w1 w2 : F) :
    (FieldModel.toNat (w0 + w1 + w2)) • D0 +
      (FieldModel.toNat (w0 * r0 + w1 * r1 + w2 * r2)) • D1 +
      (FieldModel.toNat (w0 * (r0 * r0) + w1 * (r1 * r1) + w2 * (r2 * r2))) • D2 = 0 := by
  have hsum :
      (FieldModel.toNat w0) • (D0 + (FieldModel.toNat r0) • D1 + (FieldModel.toNat (r0 * r0)) • D2) +
      (FieldModel.toNat w1) • (D0 + (FieldModel.toNat r1) • D1 + (FieldModel.toNat (r1 * r1)) • D2) +
      (FieldModel.toNat w2) • (D0 + (FieldModel.toNat r2) • D1 + (FieldModel.toNat (r2 * r2)) • D2) = 0 := by
    rw [h0, h1, h2, smul_zero, smul_zero, smul_zero, add_zero, add_zero]
  simp only [smul_add, ← toNat_mul_smul_rnifs hord] at hsum
  simp only [toNat_add_smul_rnifs hord]
  rw [← hsum]
  abel

/-- 3-point Vandermonde group extraction over any prime-order `AddCommGroup` (`PallasCurve` or
`VestaCurve`): if `P + r_k • Q + r_k² • R = P' + r_k • Q' + r_k² • R'` at 3 pairwise distinct
`r0, r1, r2`, then `P = P'`, `Q = Q'`, and `R = R'`. -/
theorem pedersen_extract_three_challenges_rnifs (hord : ∀ P : G, FieldModel.modulus F • P = 0)
    {P0 Q0 R0 P0' Q0' R0' : G} {r0 r1 r2 : F}
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (heq0 : P0 + (FieldModel.toNat r0) • Q0 + (FieldModel.toNat (r0 * r0)) • R0 =
      P0' + (FieldModel.toNat r0) • Q0' + (FieldModel.toNat (r0 * r0)) • R0')
    (heq1 : P0 + (FieldModel.toNat r1) • Q0 + (FieldModel.toNat (r1 * r1)) • R0 =
      P0' + (FieldModel.toNat r1) • Q0' + (FieldModel.toNat (r1 * r1)) • R0')
    (heq2 : P0 + (FieldModel.toNat r2) • Q0 + (FieldModel.toNat (r2 * r2)) • R0 =
      P0' + (FieldModel.toNat r2) • Q0' + (FieldModel.toNat (r2 * r2)) • R0') :
    P0 = P0' ∧ Q0 = Q0' ∧ R0 = R0' := by
  have hd : ∀ (r : F),
      P0 + (FieldModel.toNat r) • Q0 + (FieldModel.toNat (r * r)) • R0 =
        P0' + (FieldModel.toNat r) • Q0' + (FieldModel.toNat (r * r)) • R0' →
      (P0 - P0') + (FieldModel.toNat r) • (Q0 - Q0') + (FieldModel.toNat (r * r)) • (R0 - R0') = 0 := by
    intro r heq
    simp only [smul_sub]
    have hrearr : (P0 - P0') + ((FieldModel.toNat r) • Q0 - (FieldModel.toNat r) • Q0') +
        ((FieldModel.toNat (r * r)) • R0 - (FieldModel.toNat (r * r)) • R0') =
        (P0 + (FieldModel.toNat r) • Q0 + (FieldModel.toNat (r * r)) • R0) -
        (P0' + (FieldModel.toNat r) • Q0' + (FieldModel.toNat (r * r)) • R0') := by abel
    rw [hrearr, heq, sub_self]
  have hz0 := hd r0 heq0
  have hz1 := hd r1 heq1
  have hz2 := hd r2 heq2
  obtain ⟨ha1, ha2, ha3⟩ := vdm3Alpha_id h01 h02 h12
  obtain ⟨hb1, hb2, hb3⟩ := vdm3Beta_id h01 h02 h12
  obtain ⟨hg1, hg2, hg3⟩ := vdm3Gamma_id h01 h02 h12
  have hP := three_group_comb hord hz0 hz1 hz2 (vdm3Alpha r0 r1 r2).1
    (vdm3Alpha r0 r1 r2).2.1 (vdm3Alpha r0 r1 r2).2.2
  dsimp only [vdm3Alpha] at hP
  simp only [ha1, ha2, ha3, FieldModel.toNat_one, FieldModel.toNat_zero, one_nsmul, zero_nsmul,
    add_zero] at hP
  have hQ := three_group_comb hord hz0 hz1 hz2 (vdm3Beta r0 r1 r2).1
    (vdm3Beta r0 r1 r2).2.1 (vdm3Beta r0 r1 r2).2.2
  dsimp only [vdm3Beta] at hQ
  simp only [hb1, hb2, hb3, FieldModel.toNat_one, FieldModel.toNat_zero, one_nsmul, zero_nsmul,
    zero_add, add_zero] at hQ
  have hR := three_group_comb hord hz0 hz1 hz2 (vdm3Gamma r0 r1 r2).1
    (vdm3Gamma r0 r1 r2).2.1 (vdm3Gamma r0 r1 r2).2.2
  dsimp only [vdm3Gamma] at hR
  simp only [hg1, hg2, hg3, FieldModel.toNat_one, FieldModel.toNat_zero, one_nsmul, zero_nsmul,
    zero_add, add_zero] at hR
  exact ⟨sub_eq_zero.mp hP, sub_eq_zero.mp hQ, sub_eq_zero.mp hR⟩

end GroupVandermonde

end Vandermonde

/-! ## Section 3: Non-Zero `ByteTranscript` Squeeze & Generic OTP Masking Bijection -/

section TranscriptAndOTP

private theorem limbs4_eq_zero_iff_rnifs (l : Limbs4) :
    limbs4IsZero l = true ↔ l = Limbs4.zero := by
  cases l with | mk l0 l1 l2 l3 =>
  unfold limbs4IsZero Limbs4.zero
  simp only [beq_iff_eq, Limbs4.mk.injEq]
  constructor
  · intro h
    have hz : ∀ (a b : UInt64), a ||| b = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have hbv : (a ||| b).toBitVec = 0 := congrArg UInt64.toBitVec hab
      rw [UInt64.toBitVec_or] at hbv
      have ha : a.toBitVec = 0 := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        have hi := congrArg (fun x => x.getLsbD i) hbv
        have hz0 : (0 : BitVec 64).getLsbD i = false := by simp
        rw [BitVec.getLsbD_or, hz0, Bool.or_eq_false_iff] at hi
        rw [hz0]; exact hi.1
      have hb : b.toBitVec = 0 := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        have hi := congrArg (fun x => x.getLsbD i) hbv
        have hz0 : (0 : BitVec 64).getLsbD i = false := by simp
        rw [BitVec.getLsbD_or, hz0, Bool.or_eq_false_iff] at hi
        rw [hz0]; exact hi.2
      exact ⟨UInt64.toBitVec_inj.mp ha, UInt64.toBitVec_inj.mp hb⟩
    have h1 := hz (l0 ||| l1 ||| l2) l3 h
    have h2 := hz (l0 ||| l1) l2 h1.1
    have h3 := hz l0 l1 h2.1
    exact ⟨h3.1, h3.2, h2.2, h1.2⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

private theorem vestaOfCanonicalLimbs4_ne_zero {l : Limbs4}
    (hlt : l.toNat < Pasta.q) (hnz : l ≠ Limbs4.zero) :
    vestaOfCanonicalLimbs4 l ≠ 0 := by
  intro h
  have hz : (vestaOfCanonicalLimbs4 l).toZMod = 0 := by rw [h]; exact VestaFp.toZMod_zero
  have hzm : (vestaOfCanonicalLimbs4 l).toZMod = (l.toNat : ZMod Pasta.q) := by
    rw [VestaFp.toZMod_eq]
    change (Limbs4.montMul Pasta.qLimbs Pasta.qNegInv l Pasta.qR2Mod).toNat *
      (2 ^ 256 : ZMod Pasta.q)⁻¹ = _
    have hneg : Pasta.qNegInv.toNat * Pasta.qLimbs.l0.toNat % 2 ^ 64 = 2 ^ 64 - 1 := by decide
    have hmul := Limbs4.montMul_toZMod Pasta.qLimbs_lt
      (Pasta.qLimbs_toNat ▸ Pasta.qR2Mod_lt) hneg (a := l)
    rw [Pasta.qLimbs_toNat] at hmul
    have hq2 : 2 < Pasta.q := Pasta.two_lt_q_fact.out
    have hR : (2 ^ 256 : ZMod Pasta.q) ≠ 0 := by
      apply pow_ne_zero
      intro h2
      have hdvd : Pasta.q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Pasta.q).mp (by simpa using h2)
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    have hr2 : (Pasta.qR2Mod.toNat : ZMod Pasta.q) =
        (2 ^ 256 : ZMod Pasta.q) * (2 ^ 256 : ZMod Pasta.q) := by
      rw [Pasta.qR2Mod_toNat, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      ((Limbs4.montMul Pasta.qLimbs Pasta.qNegInv l Pasta.qR2Mod).toNat : ZMod Pasta.q) *
        (2 ^ 256 : ZMod Pasta.q)⁻¹
          = (((Limbs4.montMul Pasta.qLimbs Pasta.qNegInv l Pasta.qR2Mod).toNat : ZMod Pasta.q) *
              (2 ^ 256 : ZMod Pasta.q)) *
              ((2 ^ 256 : ZMod Pasta.q)⁻¹ * (2 ^ 256 : ZMod Pasta.q)⁻¹) := by
            rw [mul_assoc, ← mul_assoc (2 ^ 256 : ZMod Pasta.q), mul_inv_cancel₀ hR, one_mul]
      _ = (l.toNat : ZMod Pasta.q) * (Pasta.qR2Mod.toNat : ZMod Pasta.q) *
            ((2 ^ 256 : ZMod Pasta.q)⁻¹ * (2 ^ 256 : ZMod Pasta.q)⁻¹) := by rw [hmul]
      _ = (l.toNat : ZMod Pasta.q) *
            (((2 ^ 256 : ZMod Pasta.q) * (2 ^ 256 : ZMod Pasta.q)⁻¹) *
              ((2 ^ 256 : ZMod Pasta.q) * (2 ^ 256 : ZMod Pasta.q)⁻¹)) := by rw [hr2]; ring
      _ = (l.toNat : ZMod Pasta.q) := by rw [mul_inv_cancel₀ hR, one_mul, mul_one]
  rw [hzm] at hz
  have hdvd : Pasta.q ∣ l.toNat := (ZMod.natCast_eq_zero_iff l.toNat Pasta.q).mp hz
  have hl0 : l.toNat = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  exact hnz (Limbs4.toNat_injective (by simpa [Limbs4.toNat_zero] using hl0))

private theorem pallasOfCanonicalLimbs4_ne_zero {l : Limbs4}
    (hlt : l.toNat < Pasta.p) (hnz : l ≠ Limbs4.zero) :
    pallasOfCanonicalLimbs4 l ≠ 0 := by
  intro h
  have hz : (pallasOfCanonicalLimbs4 l).toZMod = 0 := by rw [h]; exact PallasFp.toZMod_zero
  have hzm : (pallasOfCanonicalLimbs4 l).toZMod = (l.toNat : ZMod Pasta.p) := by
    rw [PallasFp.toZMod_eq]
    change (Limbs4.montMul Pasta.pLimbs Pasta.pNegInv l Pasta.pR2Mod).toNat *
      (2 ^ 256 : ZMod Pasta.p)⁻¹ = _
    have hneg : Pasta.pNegInv.toNat * Pasta.pLimbs.l0.toNat % 2 ^ 64 = 2 ^ 64 - 1 := by decide
    have hmul := Limbs4.montMul_toZMod Pasta.pLimbs_lt
      (Pasta.pLimbs_toNat ▸ Pasta.pR2Mod_lt) hneg (a := l)
    rw [Pasta.pLimbs_toNat] at hmul
    have hp2 : 2 < Pasta.p := Pasta.two_lt_p_fact.out
    have hR : (2 ^ 256 : ZMod Pasta.p) ≠ 0 := by
      apply pow_ne_zero
      intro h2
      have hdvd : Pasta.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Pasta.p).mp (by simpa using h2)
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    have hr2 : (Pasta.pR2Mod.toNat : ZMod Pasta.p) =
        (2 ^ 256 : ZMod Pasta.p) * (2 ^ 256 : ZMod Pasta.p) := by
      rw [Pasta.pR2Mod_toNat, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      ((Limbs4.montMul Pasta.pLimbs Pasta.pNegInv l Pasta.pR2Mod).toNat : ZMod Pasta.p) *
        (2 ^ 256 : ZMod Pasta.p)⁻¹
          = (((Limbs4.montMul Pasta.pLimbs Pasta.pNegInv l Pasta.pR2Mod).toNat : ZMod Pasta.p) *
              (2 ^ 256 : ZMod Pasta.p)) *
              ((2 ^ 256 : ZMod Pasta.p)⁻¹ * (2 ^ 256 : ZMod Pasta.p)⁻¹) := by
            rw [mul_assoc, ← mul_assoc (2 ^ 256 : ZMod Pasta.p), mul_inv_cancel₀ hR, one_mul]
      _ = (l.toNat : ZMod Pasta.p) * (Pasta.pR2Mod.toNat : ZMod Pasta.p) *
            ((2 ^ 256 : ZMod Pasta.p)⁻¹ * (2 ^ 256 : ZMod Pasta.p)⁻¹) := by rw [hmul]
      _ = (l.toNat : ZMod Pasta.p) *
            (((2 ^ 256 : ZMod Pasta.p) * (2 ^ 256 : ZMod Pasta.p)⁻¹) *
              ((2 ^ 256 : ZMod Pasta.p) * (2 ^ 256 : ZMod Pasta.p)⁻¹)) := by rw [hr2]; ring
      _ = (l.toNat : ZMod Pasta.p) := by rw [mul_inv_cancel₀ hR, one_mul, mul_one]
  rw [hzm] at hz
  have hdvd : Pasta.p ∣ l.toNat := (ZMod.natCast_eq_zero_iff l.toNat Pasta.p).mp hz
  have hl0 : l.toNat = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  exact hnz (Limbs4.toNat_injective (by simpa [Limbs4.toNat_zero] using hl0))

private theorem sampleFromBase_nonZero_ne_zero {F : Type} [Zero F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (hfb : fallback ≠ 0)
    (hof : ∀ l, Limbs4.lt l modLimbs = true → limbs4IsZero l = false → ofCanonical l ≠ 0)
    (baseSt : Sha256.State) (ctr : UInt64) (rem : Nat) :
    (sampleFromBase modLimbs ofCanonical fallback true baseSt ctr rem).1 ≠ 0 := by
  induction rem generalizing ctr with
  | zero => exact hfb
  | succ rem ih =>
      unfold sampleFromBase
      dsimp only
      split_ifs with h
      · simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h
        exact hof _ h.1 h.2
      · exact ih (ctr + 1)

theorem squeezeNonZeroVesta_ne_zero_rnifs (tr : ByteTranscript) (label : String) :
    (ByteTranscript.squeezeNonZeroVesta tr label).1 ≠ 0 := by
  unfold ByteTranscript.squeezeNonZeroVesta ByteTranscript.squeezeWith
  dsimp only
  refine sampleFromBase_nonZero_ne_zero Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one
    (by decide) (fun l hlt hnz => ?_) _ 0 transcriptSqueezeMaxAttempts
  have hltq : l.toNat < Pasta.q := Pasta.qLimbs_toNat ▸ (Limbs4.lt_iff l Pasta.qLimbs).mp hlt
  have hlne : l ≠ Limbs4.zero := fun h => by
    have : limbs4IsZero l = true := (limbs4_eq_zero_iff_rnifs l).mpr h
    rw [this] at hnz; cases hnz
  exact vestaOfCanonicalLimbs4_ne_zero hltq hlne

theorem squeezeNonZeroPallas_ne_zero_rnifs (tr : ByteTranscript) (label : String) :
    (ByteTranscript.squeezeNonZeroPallas tr label).1 ≠ 0 := by
  unfold ByteTranscript.squeezeNonZeroPallas ByteTranscript.squeezeWith
  dsimp only
  refine sampleFromBase_nonZero_ne_zero Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one
    (by decide) (fun l hlt hnz => ?_) _ 0 transcriptSqueezeMaxAttempts
  have hltp : l.toNat < Pasta.p := Pasta.pLimbs_toNat ▸ (Limbs4.lt_iff l Pasta.pLimbs).mp hlt
  have hlne : l ≠ Limbs4.zero := fun h => by
    have : limbs4IsZero l = true := (limbs4_eq_zero_iff_rnifs l).mpr h
    rw [this] at hnz; cases hnz
  exact pallasOfCanonicalLimbs4_ne_zero hltp hlne

section PolymorphicOTP

variable {F : Type} [FieldModel F]

/-- Sized array OTP masking map over `[FieldModel F]`:
`(W2, u2, x2, rW2, rT) ↦ (W1 + ρ·W2, u1 + ρ·u2, x1 + ρ·x2, rW1 + ρ·rW2, rE1 + ρ·rT + ρ²·rE2)`. -/
def otpMaskMap {nAux nPub : Nat}
    (W1 : Array F) (u1 : F) (x1 : Array F) (rW1 rE1 : F)
    (hW1 : W1.size = nAux) (hX1 : x1.size = nPub)
    (ρ rE2 : F)
    (s : {W : Array F // W.size = nAux} × F × {x : Array F // x.size = nPub} × F × F) :
    {W : Array F // W.size = nAux} × F × {x : Array F // x.size = nPub} × F × F :=
  let (W2, u2, x2, rW2, rT) := s
  (⟨vecAddScaled W1 W2.1 ρ, by rw [vecAddScaled_size, hW1, W2.2, max_self]⟩,
   u1 + ρ * u2,
   ⟨vecAddScaled x1 x2.1 ρ, by rw [vecAddScaled_size, hX1, x2.2, max_self]⟩,
   rW1 + ρ * rW2,
   rE1 + ρ * rT + (ρ * ρ) * rE2)

/-- Explicit inverse of `otpMaskMap` when `ρ ≠ 0`. -/
def otpUnmaskMap {nAux nPub : Nat}
    (W1 : Array F) (u1 : F) (x1 : Array F) (rW1 rE1 : F)
    (hW1 : W1.size = nAux) (hX1 : x1.size = nPub)
    (ρ rE2 : F)
    (t : {W : Array F // W.size = nAux} × F × {x : Array F // x.size = nPub} × F × F) :
    {W : Array F // W.size = nAux} × F × {x : Array F // x.size = nPub} × F × F :=
  let (WStar, uStar, xStar, rWStar, rEStar) := t
  let ρInv := ρ⁻¹
  (⟨Array.ofFn fun i : Fin nAux =>
      ρInv * (WStar.1[i.val]'(Nat.lt_of_lt_of_eq i.isLt WStar.2.symm) -
        W1[i.val]'(Nat.lt_of_lt_of_eq i.isLt hW1.symm)),
      by simp⟩,
   ρInv * (uStar - u1),
   ⟨Array.ofFn fun i : Fin nPub =>
      ρInv * (xStar.1[i.val]'(Nat.lt_of_lt_of_eq i.isLt xStar.2.symm) -
        x1[i.val]'(Nat.lt_of_lt_of_eq i.isLt hX1.symm)),
      by simp⟩,
   ρInv * (rWStar - rW1),
   ρInv * (rEStar - rE1 - (ρ * ρ) * rE2))

private theorem vecAddScaled_unmask_left {n : Nat} {a b : Array F}
    (ha : a.size = n) (hb : b.size = n) {ρ : F} (hρ : ρ ≠ 0) :
    (Array.ofFn fun i : Fin n =>
      ρ⁻¹ * ((vecAddScaled a b ρ)[i.val]'(by rw [vecAddScaled_size, ha, hb, max_self]; exact i.isLt) -
        a[i.val]'(Nat.lt_of_lt_of_eq i.isLt ha.symm))) = b := by
  apply Array.ext
  · simp [hb]
  · intro i hi1 hi2
    have hin : i < n := by simpa using hi1
    simp only [Array.getElem_ofFn]
    rw [vecAddScaled_getElem, getD_of_lt_rnifs _ _ (ha ▸ hin), getD_of_lt_rnifs _ _ (hb ▸ hin)]
    have hmul : (a[i]'(ha ▸ hin) + ρ * b[i]'(hb ▸ hin)) - a[i]'(ha ▸ hin) =
        ρ * b[i]'(hb ▸ hin) := by ring
    rw [hmul, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]

private theorem vecAddScaled_unmask_right {n : Nat} {a c : Array F}
    (ha : a.size = n) (hc : c.size = n) {ρ : F} (hρ : ρ ≠ 0) :
    vecAddScaled a
      (Array.ofFn fun i : Fin n =>
        ρ⁻¹ * (c[i.val]'(Nat.lt_of_lt_of_eq i.isLt hc.symm) -
          a[i.val]'(Nat.lt_of_lt_of_eq i.isLt ha.symm))) ρ = c := by
  apply Array.ext
  · simp [vecAddScaled_size, ha, hc]
  · intro i hi1 hi2
    have hin : i < n := hc ▸ hi2
    rw [vecAddScaled_getElem, getD_of_lt_rnifs _ _ (ha ▸ hin),
      getD_of_lt_rnifs _ _ (by simp [hin]), Array.getElem_ofFn]
    have hmul : ρ * (ρ⁻¹ * (c[i]'(hc ▸ hin) - a[i]'(ha ▸ hin))) =
        (ρ * ρ⁻¹) * (c[i]'(hc ▸ hin) - a[i]'(ha ▸ hin)) := by ring
    rw [hmul, mul_inv_cancel₀ hρ, one_mul]
    ring

/-- **Generic OTP witness-hiding bijection**: for any fixed `(W1, u1, x1, rW1, rE1)`, fixed `ρ ≠ 0`,
and fixed `rE2`, `otpMaskMap` is a bijection on
`{W : Array F // W.size = nAux} × F × {x : Array F // x.size = nPub} × F × F`. -/
theorem otpMaskMap_bijective {nAux nPub : Nat}
    (W1 : Array F) (u1 : F) (x1 : Array F) (rW1 rE1 : F)
    (hW1 : W1.size = nAux) (hX1 : x1.size = nPub)
    {ρ : F} (hρ : ρ ≠ 0) (rE2 : F) :
    Function.Bijective (otpMaskMap W1 u1 x1 rW1 rE1 hW1 hX1 ρ rE2) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨otpUnmaskMap W1 u1 x1 rW1 rE1 hW1 hX1 ρ rE2, ?_, ?_⟩
  · rintro ⟨⟨W2, hW2⟩, u2, ⟨x2, hX2⟩, rW2, rT⟩
    simp only [otpMaskMap, otpUnmaskMap, Prod.mk.injEq, Subtype.mk.injEq]
    refine ⟨vecAddScaled_unmask_left hW1 hW2 hρ, ?_, vecAddScaled_unmask_left hX1 hX2 hρ, ?_, ?_⟩
    · calc ρ⁻¹ * (u1 + ρ * u2 - u1) = (ρ⁻¹ * ρ) * u2 := by ring
        _ = u2 := by rw [inv_mul_cancel₀ hρ, one_mul]
    · calc ρ⁻¹ * (rW1 + ρ * rW2 - rW1) = (ρ⁻¹ * ρ) * rW2 := by ring
        _ = rW2 := by rw [inv_mul_cancel₀ hρ, one_mul]
    · calc ρ⁻¹ * (rE1 + ρ * rT + ρ * ρ * rE2 - rE1 - ρ * ρ * rE2) = (ρ⁻¹ * ρ) * rT := by ring
        _ = rT := by rw [inv_mul_cancel₀ hρ, one_mul]
  · rintro ⟨⟨WStar, hWStar⟩, uStar, ⟨xStar, hXStar⟩, rWStar, rEStar⟩
    simp only [otpMaskMap, otpUnmaskMap, Prod.mk.injEq, Subtype.mk.injEq]
    refine ⟨vecAddScaled_unmask_right hW1 hWStar hρ, ?_, vecAddScaled_unmask_right hX1 hXStar hρ, ?_, ?_⟩
    · calc u1 + ρ * (ρ⁻¹ * (uStar - u1)) = u1 + (ρ * ρ⁻¹) * (uStar - u1) := by ring
        _ = uStar := by rw [mul_inv_cancel₀ hρ, one_mul]; ring
    · calc rW1 + ρ * (ρ⁻¹ * (rWStar - rW1)) = rW1 + (ρ * ρ⁻¹) * (rWStar - rW1) := by ring
        _ = rWStar := by rw [mul_inv_cancel₀ hρ, one_mul]; ring
    · calc rE1 + ρ * (ρ⁻¹ * (rEStar - rE1 - ρ * ρ * rE2)) + ρ * ρ * rE2
          = rE1 + (ρ * ρ⁻¹) * (rEStar - rE1 - ρ * ρ * rE2) + ρ * ρ * rE2 := by ring
        _ = rEStar := by rw [mul_inv_cancel₀ hρ, one_mul]; ring

/-- `Vector`-typed variant of `otpMaskMap_bijective`. -/
theorem otpMaskVec_bijective {nAux nPub : Nat}
    (W1 : Vector F nAux) (u1 : F) (x1 : Vector F nPub) (rW1 rE1 : F)
    {ρ : F} (hρ : ρ ≠ 0) (rE2 : F) :
    Function.Bijective (fun (s : Vector F nAux × F × Vector F nPub × F × F) =>
      let (W2, u2, x2, rW2, rT) := s
      ((Vector.mk (vecAddScaled W1.toArray W2.toArray ρ)
          (by rw [vecAddScaled_size, W1.size_toArray, W2.size_toArray, max_self]) : Vector F nAux),
       u1 + ρ * u2,
       (Vector.mk (vecAddScaled x1.toArray x2.toArray ρ)
          (by rw [vecAddScaled_size, x1.size_toArray, x2.size_toArray, max_self]) : Vector F nPub),
       rW1 + ρ * rW2,
       rE1 + ρ * rT + (ρ * ρ) * rE2)) := by
  let toSub : Vector F nAux × F × Vector F nPub × F × F →
      {W : Array F // W.size = nAux} × F × {x : Array F // x.size = nPub} × F × F :=
    fun (W, u, x, rW, rT) => (⟨W.toArray, W.size_toArray⟩, u, ⟨x.toArray, x.size_toArray⟩, rW, rT)
  let ofSub : {W : Array F // W.size = nAux} × F × {x : Array F // x.size = nPub} × F × F →
      Vector F nAux × F × Vector F nPub × F × F :=
    fun (W, u, x, rW, rT) => (Vector.mk W.1 W.2, u, Vector.mk x.1 x.2, rW, rT)
  have hBijTo : Function.Bijective toSub := by
    refine Function.bijective_iff_has_inverse.mpr ⟨ofSub, ?_, ?_⟩
    · rintro ⟨⟨W, hW⟩, u, ⟨x, hX⟩, rW, rT⟩; rfl
    · rintro ⟨⟨W, hW⟩, u, ⟨x, hX⟩, rW, rT⟩; rfl
  have hBijOf : Function.Bijective ofSub := by
    refine Function.bijective_iff_has_inverse.mpr ⟨toSub, ?_, ?_⟩
    · rintro ⟨⟨W, hW⟩, u, ⟨x, hX⟩, rW, rT⟩; rfl
    · rintro ⟨⟨W, hW⟩, u, ⟨x, hX⟩, rW, rT⟩; rfl
  have hEq : (fun (s : Vector F nAux × F × Vector F nPub × F × F) =>
      let (W2, u2, x2, rW2, rT) := s
      ((Vector.mk (vecAddScaled W1.toArray W2.toArray ρ)
          (by rw [vecAddScaled_size, W1.size_toArray, W2.size_toArray, max_self]) : Vector F nAux),
       u1 + ρ * u2,
       (Vector.mk (vecAddScaled x1.toArray x2.toArray ρ)
          (by rw [vecAddScaled_size, x1.size_toArray, x2.size_toArray, max_self]) : Vector F nPub),
       rW1 + ρ * rW2,
       rE1 + ρ * rT + (ρ * ρ) * rE2)) =
      ofSub ∘ (otpMaskMap W1.toArray u1 x1.toArray rW1 rE1 W1.size_toArray x1.size_toArray ρ rE2) ∘ toSub := by
    funext ⟨W2, u2, x2, rW2, rT⟩
    rfl
  rw [hEq]
  exact hBijOf.comp ((otpMaskMap_bijective W1.toArray u1 x1.toArray rW1 rE1
    W1.size_toArray x1.size_toArray hρ rE2).comp hBijTo)

end PolymorphicOTP

end TranscriptAndOTP

/-! ## Section 3b: Shared Parallel-Loop Congruences & `CoreBridge` for `RelaxedNIFSCore` -/

section CoreBridge

private theorem parallelRows_crossTerm_congr {F : Type} [FieldModel F]
    (shape : R1CSShape F) (u1 u2 : F) (z1 z2 : Array F)
    (evalA evalB evalC : Nat → F × F)
    (hA : ∀ i, evalA i = ((shape.r1cs.a.getD i #[]).eval z1, (shape.r1cs.a.getD i #[]).eval z2))
    (hB : ∀ i, evalB i = ((shape.r1cs.b.getD i #[]).eval z1, (shape.r1cs.b.getD i #[]).eval z2))
    (hC : ∀ i, evalC i = ((shape.r1cs.c.getD i #[]).eval z1, (shape.r1cs.c.getD i #[]).eval z2)) :
    parallelRows shape.numCons (fun i =>
      let (az1, az2) := evalA i
      let (bz1, bz2) := evalB i
      let (cz1, cz2) := evalC i
      az1 * bz2 + az2 * bz1 - u1 * cz2 - u2 * cz1) =
    computeCrossTermGeneral shape u1 u2 z1 z2 := by
  apply Array.toList_inj.mp
  rw [parallelRows_toList, computeCrossTermGeneral_toList]
  refine List.map_congr_left fun i _ => ?_
  dsimp only
  rw [hA i, hB i, hC i]
  rfl

private theorem parallelRows_randE_congr {F : Type} [FieldModel F]
    (shape : R1CSShape F) (u : F) (z : Array F)
    (evalA evalB evalC : Nat → F)
    (hA : ∀ i, evalA i = (shape.r1cs.a.getD i #[]).eval z)
    (hB : ∀ i, evalB i = (shape.r1cs.b.getD i #[]).eval z)
    (hC : ∀ i, evalC i = (shape.r1cs.c.getD i #[]).eval z) :
    parallelRows shape.numCons (fun i => evalA i * evalB i - u * evalC i) =
    Array.ofFn fun i : Fin shape.numCons =>
      (shape.r1cs.a.getD i.val #[]).eval z * (shape.r1cs.b.getD i.val #[]).eval z -
        u * (shape.r1cs.c.getD i.val #[]).eval z := by
  apply Array.toList_inj.mp
  rw [parallelRows_toList, Array.toList_ofFn]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, List.getElem_ofFn]
    rw [hA i, hB i, hC i]

/-- Private adapter bundling the curve, Pedersen commitment, and `RelaxedNIFSOps` laws shared
between `Pallas` and `Vesta`. Zero details leak into public theorem statements. -/
private structure CoreBridge (F Point Jac Params Inst Curve : Type)
    [FieldModel F] [AddCommGroup Curve] where
  prefix_ : String
  ops : RelaxedNIFSOps F Point Jac Params Inst
  isSatRelaxed : R1CSShape F → Params → Inst → RelaxedR1CSWitness F → Bool
  commitBlindedAffine : Params → Array F → F → Point
  toMathlib : Point → Curve
  jacToMathlib : Jac → Curve
  jacOnCurve : Jac → Bool
  isPedersenHom : Params → Prop
  point_order : ∀ {ck : Params}, isPedersenHom ck → ∀ (P : Curve), FieldModel.modulus F • P = 0
  inst_ext : ∀ {a b : Inst},
    ops.instCommW a = ops.instCommW b → ops.instCommE a = ops.instCommE b →
    ops.instU a = ops.instU b → ops.instX a = ops.instX b → a = b
  instCommW_mk : ∀ cW cE u x, ops.instCommW (ops.mkInst cW cE u x) = cW
  instCommE_mk : ∀ cW cE u x, ops.instCommE (ops.mkInst cW cE u x) = cE
  instU_mk : ∀ cW cE u x, ops.instU (ops.mkInst cW cE u x) = u
  instX_mk : ∀ cW cE u x, ops.instX (ops.mkInst cW cE u x) = x
  toMathlib_injective : ∀ {p q : Point},
    ops.affineIsOnCurve p = true → ops.affineIsOnCurve q = true →
    toMathlib p = toMathlib q → p = q
  isOnCurve_ofAffine : ∀ {p : Point},
    ops.affineIsOnCurve p = true →
    jacOnCurve (ops.affineToJac p) = true ∧
    ops.jacToAffine (ops.affineToJac p) = p ∧
    jacToMathlib (ops.affineToJac p) = toMathlib p
  isOnCurve_scalarMul : ∀ {p : Point},
    ops.affineIsOnCurve p = true → ∀ (r : F),
    jacOnCurve (ops.affineScalarMul p r) = true ∧
    jacToMathlib (ops.affineScalarMul p r) = (FieldModel.toNat r) • toMathlib p
  isOnCurve_jacAdd : ∀ {j1 j2 : Jac},
    jacOnCurve j1 = true → jacOnCurve j2 = true →
    jacOnCurve (ops.jacAdd j1 j2) = true ∧
    jacToMathlib (ops.jacAdd j1 j2) = jacToMathlib j1 + jacToMathlib j2
  isOnCurve_toAffine : ∀ {j : Jac},
    jacOnCurve j = true →
    ops.affineIsOnCurve (ops.jacToAffine j) = true ∧
    toMathlib (ops.jacToAffine j) = jacToMathlib j
  batchToAffine_size : ∀ js, (ops.batchToAffine js).size = js.size
  batchToAffine_getElem : ∀ js i (hi : i < js.size),
    (ops.batchToAffine js)[i]'((batchToAffine_size js).symm ▸ hi) = ops.jacToAffine (js[i])
  commitChecked_iff : ∀ ck v r res,
    ops.commitBlindedAffineChecked ck v r = .ok res ↔
    v.size ≤ ops.ckGensSize ck ∧ res = commitBlindedAffine ck v r
  commit_isOnCurve : ∀ {ck : Params}, isPedersenHom ck → ∀ v r,
    v.size ≤ ops.ckGensSize ck → ops.affineIsOnCurve (commitBlindedAffine ck v r) = true
  commit_vecAddScaled : ∀ {ck : Params}, isPedersenHom ck → ∀ {v1 v2 : Array F} (r1 r2 s : F),
    v1.size = v2.size → v1.size ≤ ops.ckGensSize ck →
    toMathlib (commitBlindedAffine ck (vecAddScaled v1 v2 s) (r1 + s * r2)) =
      toMathlib (commitBlindedAffine ck v1 r1) +
        (FieldModel.toNat s) • toMathlib (commitBlindedAffine ck v2 r2)
  commit_all_zero : ∀ {ck : Params}, isPedersenHom ck → ∀ {v : Array F} (r : F),
    v.size ≤ ops.ckGensSize ck → v.all (· == 0) = true →
    (if r == 0 then ops.affineInf else ops.jacToAffine (ops.affineScalarMul (ops.ckH ck) r)) =
      commitBlindedAffine ck v r
  computeCrossTermFast_eq : ∀ shape u1 u2 z1 z2,
    ops.computeCrossTermFast shape u1 u2 z1 z2 = computeCrossTermGeneral shape u1 u2 z1 z2
  computeRandE_eq : ∀ shape u z,
    ops.computeRandE shape u z =
      Array.ofFn fun i : Fin shape.numCons =>
        (shape.r1cs.a.getD i.val #[]).eval z * (shape.r1cs.b.getD i.val #[]).eval z -
          u * (shape.r1cs.c.getD i.val #[]).eval z
  squeezeNonZero_ne_zero : ∀ tr label, (ops.squeezeNonZero tr label).1 ≠ 0
  isSatRelaxed_iff : ∀ {ck : Params}, isPedersenHom ck → ∀ shape U W,
    isSatRelaxed shape ck U W = true ↔
      shape.minGenerators ≤ ops.ckGensSize ck ∧
      shape.SatRelaxedConstraints W.W W.E (ops.instU U) (ops.instX U) ∧
      ops.instCommW U = commitBlindedAffine ck W.W W.rW ∧
      ops.instCommE U = commitBlindedAffine ck W.E W.rE
  isSatRelaxed_default : ∀ {ck : Params}, isPedersenHom ck → ∀ shape,
    shape.isWellFormed = true → shape.minGenerators ≤ ops.ckGensSize ck →
    isSatRelaxed shape ck (ops.defaultInst shape.numPub) (RelaxedR1CSWitness.default shape) = true

private theorem core_sampleRandomSatisfyingRelaxed_eq_ok_iff
    {F Point Jac Params Inst Curve : Type} [FieldModel F] [AddCommGroup Curve]
    (b : CoreBridge F Point Jac Params Inst Curve)
    (shape : R1CSShape F) (ck : Params) (rnd : RandomRelaxedSeed F)
    (res : Inst × RelaxedR1CSWitness F) :
    RelaxedNIFSCore.sampleRandomSatisfyingRelaxed b.prefix_ b.ops shape ck rnd = .ok res ↔
      shape.isWellFormed = true ∧
      shape.minGenerators ≤ b.ops.ckGensSize ck ∧
      ((rnd.W.isEmpty = true ∧ rnd.x.isEmpty = true ∧ rnd.u = 0 ∧ rnd.rW = 0 ∧
          rnd.rE = 0 ∧ rnd.rT = 0) ∨
       (rnd.W.size = shape.numAux ∧ rnd.x.size = shape.numPub)) ∧
      res =
        (if (rnd.W.isEmpty && rnd.x.isEmpty && rnd.u == 0 && rnd.rW == 0 && rnd.rE == 0 &&
              rnd.rT == 0) ||
            (rnd.W.size == shape.numAux && rnd.x.size == shape.numPub && rnd.u == 0 &&
              rnd.rW == 0 && rnd.rE == 0 && rnd.W.all (· == 0) && rnd.x.all (· == 0)) then
          (b.ops.defaultInst shape.numPub, RelaxedR1CSWitness.default shape)
        else
          let zRand := R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x
          let eRand := b.ops.computeRandE shape rnd.u zRand
          (b.ops.mkInst (b.commitBlindedAffine ck rnd.W rnd.rW)
              (b.commitBlindedAffine ck eRand rnd.rE) rnd.u rnd.x,
           { W := rnd.W, E := eRand, rW := rnd.rW, rE := rnd.rE })) := by
  unfold RelaxedNIFSCore.sampleRandomSatisfyingRelaxed
  by_cases hwf : shape.isWellFormed = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hck : shape.minGenerators ≤ b.ops.ckGensSize ck
    · have hckf : ¬ shape.minGenerators > b.ops.ckGensSize ck := Nat.not_lt.mpr hck
      simp only [hckf, ↓reduceIte, hck, true_and]
      by_cases hfast :
          ((rnd.W.isEmpty && rnd.x.isEmpty && rnd.u == 0 && rnd.rW == 0 && rnd.rE == 0 &&
              rnd.rT == 0) ||
           (rnd.W.size == shape.numAux && rnd.x.size == shape.numPub && rnd.u == 0 &&
              rnd.rW == 0 && rnd.rE == 0 && rnd.W.all (· == 0) && rnd.x.all (· == 0))) = true
      · simp only [hfast, ↓reduceIte]
        have hseed : (rnd.W.isEmpty = true ∧ rnd.x.isEmpty = true ∧ rnd.u = 0 ∧ rnd.rW = 0 ∧
            rnd.rE = 0 ∧ rnd.rT = 0) ∨
            (rnd.W.size = shape.numAux ∧ rnd.x.size = shape.numPub) := by
          rcases Bool.or_eq_true_iff.mp hfast with hE | hS
          · left; simp only [Bool.and_eq_true, beq_iff_eq] at hE; tauto
          · right; simp only [Bool.and_eq_true, beq_iff_eq] at hS; tauto
        change Except.ok _ = Except.ok res ↔ _
        rw [Except.ok.injEq]
        constructor
        · intro heq; exact ⟨hseed, heq.symm⟩
        · rintro ⟨_, heq⟩; exact heq.symm
      · have hfastf :
            ((rnd.W.isEmpty && rnd.x.isEmpty && rnd.u == 0 && rnd.rW == 0 && rnd.rE == 0 &&
                rnd.rT == 0) ||
             (rnd.W.size == shape.numAux && rnd.x.size == shape.numPub && rnd.u == 0 &&
                rnd.rW == 0 && rnd.rE == 0 && rnd.W.all (· == 0) && rnd.x.all (· == 0))) = false :=
          Bool.eq_false_iff.mpr hfast
        simp only [hfastf, Bool.false_eq_true, ↓reduceIte]
        have hnoEmpty : ¬ (rnd.W.isEmpty = true ∧ rnd.x.isEmpty = true ∧ rnd.u = 0 ∧
            rnd.rW = 0 ∧ rnd.rE = 0 ∧ rnd.rT = 0) := by
          intro h
          have he : (rnd.W.isEmpty && rnd.x.isEmpty && rnd.u == 0 && rnd.rW == 0 &&
              rnd.rE == 0 && rnd.rT == 0) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq]
            exact ⟨⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩
          simp [he] at hfastf
        by_cases hW : rnd.W.size = shape.numAux
        · have hneW : (rnd.W.size != shape.numAux) = false := by simp [hW]
          simp only [hneW, Bool.false_eq_true, ↓reduceIte]
          by_cases hX : rnd.x.size = shape.numPub
          · have hneX : (rnd.x.size != shape.numPub) = false := by simp [hX]
            simp only [hneX, Bool.false_eq_true, ↓reduceIte]
            have hAux : rnd.W.size ≤ b.ops.ckGensSize ck :=
              hW ▸ le_trans (Nat.le_max_left _ _) hck
            have heSz : (b.ops.computeRandE shape rnd.u
                (R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x)).size = shape.numCons := by
              rw [b.computeRandE_eq, Array.size_ofFn]
            have hCons : (b.ops.computeRandE shape rnd.u
                (R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x)).size ≤ b.ops.ckGensSize ck :=
              heSz ▸ le_trans (Nat.le_max_right _ _) hck
            have hcw := (b.commitChecked_iff ck rnd.W rnd.rW
              (b.commitBlindedAffine ck rnd.W rnd.rW)).mpr ⟨hAux, rfl⟩
            have hce := (b.commitChecked_iff ck
              (b.ops.computeRandE shape rnd.u (R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x))
              rnd.rE
              (b.commitBlindedAffine ck
                (b.ops.computeRandE shape rnd.u (R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x))
                rnd.rE)).mpr ⟨hCons, rfl⟩
            have hget : (Task.spawn fun _ => b.ops.commitBlindedAffineChecked ck rnd.W rnd.rW).get =
                b.ops.commitBlindedAffineChecked ck rnd.W rnd.rW := rfl
            rw [hce, hget, hcw]
            change Except.ok _ = Except.ok res ↔ _
            rw [Except.ok.injEq]
            constructor
            · intro heq; exact ⟨Or.inr ⟨hW, hX⟩, heq.symm⟩
            · rintro ⟨_, heq⟩; exact heq.symm
          · simp only [bne_iff_ne.mpr hX, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
              except_error_bind_rnifs, reduceCtorEq, false_iff]
            rintro ⟨h | h, _⟩
            · exact hnoEmpty h
            · exact hX h.2
        · simp only [bne_iff_ne.mpr hW, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
            except_error_bind_rnifs, reduceCtorEq, false_iff]
          rintro ⟨h | h, _⟩
          · exact hnoEmpty h
          · exact hW h.1
    · have hckt : shape.minGenerators > b.ops.ckGensSize ck := Nat.lt_of_not_le hck
      simp only [hckt, ↓reduceIte, hck, false_and,
        throw, throwThe, MonadExceptOf.throw, except_error_bind_rnifs, reduceCtorEq]
  · have hwfF : shape.isWellFormed = false := Bool.eq_false_iff.mpr hwf
    simp only [hwfF, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
      throw, throwThe, MonadExceptOf.throw, except_error_bind_rnifs, reduceCtorEq]

private theorem core_sampleRandomSatisfyingRelaxed_complete
    {F Point Jac Params Inst Curve : Type} [FieldModel F] [AddCommGroup Curve]
    (b : CoreBridge F Point Jac Params Inst Curve)
    {ck : Params} (hPed : b.isPedersenHom ck) (shape : R1CSShape F)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ b.ops.ckGensSize ck)
    (rnd : RandomRelaxedSeed F) (hW : rnd.W.size = shape.numAux) (hX : rnd.x.size = shape.numPub) :
    ∃ (uRand : Inst) (wRand : RelaxedR1CSWitness F),
      RelaxedNIFSCore.sampleRandomSatisfyingRelaxed b.prefix_ b.ops shape ck rnd = .ok (uRand, wRand) ∧
      b.isSatRelaxed shape ck uRand wRand = true := by
  by_cases hf :
      ((rnd.W.isEmpty && rnd.x.isEmpty && rnd.u == 0 && rnd.rW == 0 && rnd.rE == 0 &&
          rnd.rT == 0) ||
       (rnd.W.size == shape.numAux && rnd.x.size == shape.numPub && rnd.u == 0 &&
          rnd.rW == 0 && rnd.rE == 0 && rnd.W.all (· == 0) && rnd.x.all (· == 0))) = true
  · refine ⟨b.ops.defaultInst shape.numPub, RelaxedR1CSWitness.default shape, ?_,
      b.isSatRelaxed_default hPed shape hwf hck⟩
    refine (core_sampleRandomSatisfyingRelaxed_eq_ok_iff b shape ck rnd _).mpr
      ⟨hwf, hck, Or.inr ⟨hW, hX⟩, ?_⟩
    simp only [hf, ↓reduceIte]
  · have hff :
        ((rnd.W.isEmpty && rnd.x.isEmpty && rnd.u == 0 && rnd.rW == 0 && rnd.rE == 0 &&
            rnd.rT == 0) ||
         (rnd.W.size == shape.numAux && rnd.x.size == shape.numPub && rnd.u == 0 &&
            rnd.rW == 0 && rnd.rE == 0 && rnd.W.all (· == 0) && rnd.x.all (· == 0))) = false :=
      Bool.eq_false_iff.mpr hf
    set zRand := R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x
    set eRand := b.ops.computeRandE shape rnd.u zRand
    let uRand : Inst := b.ops.mkInst
      (b.commitBlindedAffine ck rnd.W rnd.rW)
      (b.commitBlindedAffine ck eRand rnd.rE) rnd.u rnd.x
    let wRand : RelaxedR1CSWitness F := { W := rnd.W, E := eRand, rW := rnd.rW, rE := rnd.rE }
    refine ⟨uRand, wRand, ?_, ?_⟩
    · refine (core_sampleRandomSatisfyingRelaxed_eq_ok_iff b shape ck rnd _).mpr
        ⟨hwf, hck, Or.inr ⟨hW, hX⟩, ?_⟩
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      rfl
    · rw [b.isSatRelaxed_iff hPed]
      have heEq := b.computeRandE_eq shape rnd.u zRand
      have heSz : eRand.size = shape.numCons := by dsimp only [eRand]; rw [heEq, Array.size_ofFn]
      have hrows : ∀ i (hi : i < shape.numCons),
          eRand[i]'(heSz.symm ▸ hi) = shape.RandEAt rnd.u zRand i := by
        intro i hi
        dsimp only [eRand]
        simp only [heEq, Array.getElem_ofFn]
        rfl
      refine ⟨hck, ?_, ?_, ?_⟩
      · change shape.SatRelaxedConstraints rnd.W eRand (b.ops.instU uRand) (b.ops.instX uRand)
        rw [b.instU_mk, b.instX_mk]
        exact satRelaxedConstraints_of_randE shape hwf hW heSz hX hrows
      · change b.ops.instCommW uRand = b.commitBlindedAffine ck rnd.W rnd.rW
        rw [b.instCommW_mk]
      · change b.ops.instCommE uRand = b.commitBlindedAffine ck eRand rnd.rE
        rw [b.instCommE_mk]

private theorem core_sampleRandomSatisfyingRelaxed_zero_complete
    {F Point Jac Params Inst Curve : Type} [FieldModel F] [AddCommGroup Curve]
    (b : CoreBridge F Point Jac Params Inst Curve)
    {ck : Params} (hPed : b.isPedersenHom ck) (shape : R1CSShape F)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ b.ops.ckGensSize ck) :
    RelaxedNIFSCore.sampleRandomSatisfyingRelaxed b.prefix_ b.ops shape ck RandomRelaxedSeed.zero =
      .ok (b.ops.defaultInst shape.numPub, RelaxedR1CSWitness.default shape) ∧
    b.isSatRelaxed shape ck (b.ops.defaultInst shape.numPub)
      (RelaxedR1CSWitness.default shape) = true := by
  have hok : RelaxedNIFSCore.sampleRandomSatisfyingRelaxed b.prefix_ b.ops shape ck RandomRelaxedSeed.zero =
      .ok (b.ops.defaultInst shape.numPub, RelaxedR1CSWitness.default shape) := by
    refine (core_sampleRandomSatisfyingRelaxed_eq_ok_iff b shape ck RandomRelaxedSeed.zero _).mpr
      ⟨hwf, hck, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    have hZ : (RandomRelaxedSeed.zero (F := F)).W.isEmpty = true := rfl
    have hZ2 : (RandomRelaxedSeed.zero (F := F)).x.isEmpty = true := rfl
    have hu : (RandomRelaxedSeed.zero (F := F)).u = 0 := rfl
    have hrW : (RandomRelaxedSeed.zero (F := F)).rW = 0 := rfl
    have hrE : (RandomRelaxedSeed.zero (F := F)).rE = 0 := rfl
    have hrT : (RandomRelaxedSeed.zero (F := F)).rT = 0 := rfl
    simp only [hZ, hZ2, hu, hrW, hrE, hrT, beq_self_eq_true, Bool.and_self, Bool.true_or, ↓reduceIte]
  exact ⟨hok, b.isSatRelaxed_default hPed shape hwf hck⟩

private theorem core_foldWitness_eq {F : Type} [FieldModel F]
    (W1 W2 : RelaxedR1CSWitness F) (T : Array F) (rT rho : F) :
    RelaxedNIFSCore.foldWitness W1 W2 T rT rho =
      { W := vecAddScaled W1.W W2.W rho
        E := vecAddScaled (vecAddScaled W1.E T rho) W2.E (rho * rho)
        rW := W1.rW + rho * W2.rW
        rE := W1.rE + rho * rT + (rho * rho) * W2.rE } := by
  unfold RelaxedNIFSCore.foldWitness
  split_ifs <;> rfl

private theorem core_foldInstance_spec
    {F Point Jac Params Inst Curve : Type} [FieldModel F] [AddCommGroup Curve]
    (b : CoreBridge F Point Jac Params Inst Curve)
    (U1 U2 : Inst) (commT : Point) (rho : F)
    (hW1 : b.ops.affineIsOnCurve (b.ops.instCommW U1) = true)
    (hE1 : b.ops.affineIsOnCurve (b.ops.instCommE U1) = true)
    (hW2 : b.ops.affineIsOnCurve (b.ops.instCommW U2) = true)
    (hE2 : b.ops.affineIsOnCurve (b.ops.instCommE U2) = true)
    (hT : b.ops.affineIsOnCurve commT = true) :
    let UStar := RelaxedNIFSCore.foldInstance b.ops U1 U2 commT rho
    b.ops.affineIsOnCurve (b.ops.instCommW UStar) = true ∧
    b.ops.affineIsOnCurve (b.ops.instCommE UStar) = true ∧
    b.ops.instU UStar = b.ops.instU U1 + rho * b.ops.instU U2 ∧
    b.ops.instX UStar = vecAddScaled (b.ops.instX U1) (b.ops.instX U2) rho ∧
    b.toMathlib (b.ops.instCommW UStar) =
      b.toMathlib (b.ops.instCommW U1) + (FieldModel.toNat rho) • b.toMathlib (b.ops.instCommW U2) ∧
    b.toMathlib (b.ops.instCommE UStar) =
      b.toMathlib (b.ops.instCommE U1) + (FieldModel.toNat rho) • b.toMathlib commT +
        (FieldModel.toNat (rho * rho)) • b.toMathlib (b.ops.instCommE U2) := by
  unfold RelaxedNIFSCore.foldInstance
  set rho2 := rho * rho
  set jW :=
    if rho == 0 then b.ops.affineToJac (b.ops.instCommW U1)
    else b.ops.jacAdd (b.ops.affineToJac (b.ops.instCommW U1))
      (b.ops.affineScalarMul (b.ops.instCommW U2) rho)
  set jBase :=
    if rho == 0 then b.ops.affineToJac (b.ops.instCommE U1)
    else b.ops.jacAdd (b.ops.affineToJac (b.ops.instCommE U1))
      (b.ops.affineScalarMul commT rho)
  set jE :=
    if rho2 == 0 then jBase
    else b.ops.jacAdd jBase (b.ops.affineScalarMul (b.ops.instCommE U2) rho2)
  have hjW : b.jacOnCurve jW = true ∧
      b.jacToMathlib jW =
        b.toMathlib (b.ops.instCommW U1) + (FieldModel.toNat rho) • b.toMathlib (b.ops.instCommW U2) := by
    by_cases hr : rho = 0
    · have hrb : (rho == 0) = true := beq_iff_eq.mpr hr
      have hr0 : FieldModel.toNat rho = 0 := by rw [hr]; exact FieldModel.toNat_zero
      simp only [jW, hrb, ↓reduceIte]
      have h1 := b.isOnCurve_ofAffine hW1
      refine ⟨h1.1, ?_⟩
      rw [h1.2.2, hr0, zero_nsmul, add_zero]
    · have hrb : (rho == 0) = false := beq_false_of_ne hr
      simp only [jW, hrb, Bool.false_eq_true, ↓reduceIte]
      have h1 := b.isOnCurve_ofAffine hW1
      have h2 := b.isOnCurve_scalarMul hW2 rho
      have hadd := b.isOnCurve_jacAdd h1.1 h2.1
      rw [h1.2.2, h2.2] at hadd
      exact hadd
  have hjBase : b.jacOnCurve jBase = true ∧
      b.jacToMathlib jBase =
        b.toMathlib (b.ops.instCommE U1) + (FieldModel.toNat rho) • b.toMathlib commT := by
    by_cases hr : rho = 0
    · have hrb : (rho == 0) = true := beq_iff_eq.mpr hr
      have hr0 : FieldModel.toNat rho = 0 := by rw [hr]; exact FieldModel.toNat_zero
      simp only [jBase, hrb, ↓reduceIte]
      have h1 := b.isOnCurve_ofAffine hE1
      refine ⟨h1.1, ?_⟩
      rw [h1.2.2, hr0, zero_nsmul, add_zero]
    · have hrb : (rho == 0) = false := beq_false_of_ne hr
      simp only [jBase, hrb, Bool.false_eq_true, ↓reduceIte]
      have h1 := b.isOnCurve_ofAffine hE1
      have h2 := b.isOnCurve_scalarMul hT rho
      have hadd := b.isOnCurve_jacAdd h1.1 h2.1
      rw [h1.2.2, h2.2] at hadd
      exact hadd
  have hjE : b.jacOnCurve jE = true ∧
      b.jacToMathlib jE =
        b.toMathlib (b.ops.instCommE U1) + (FieldModel.toNat rho) • b.toMathlib commT +
          (FieldModel.toNat rho2) • b.toMathlib (b.ops.instCommE U2) := by
    by_cases hr2 : rho2 = 0
    · have hrb : (rho2 == 0) = true := beq_iff_eq.mpr hr2
      have hr0 : FieldModel.toNat rho2 = 0 := by rw [hr2]; exact FieldModel.toNat_zero
      simp only [jE, hrb, ↓reduceIte]
      refine ⟨hjBase.1, ?_⟩
      rw [hjBase.2, hr0, zero_nsmul, add_zero]
    · have hrb : (rho2 == 0) = false := beq_false_of_ne hr2
      simp only [jE, hrb, Bool.false_eq_true, ↓reduceIte]
      have h2 := b.isOnCurve_scalarMul hE2 rho2
      have hadd := b.isOnCurve_jacAdd hjBase.1 h2.1
      rw [hjBase.2, h2.2] at hadd
      exact hadd
  set aff := b.ops.batchToAffine #[jW, jE]
  have hsz : aff.size = 2 := b.batchToAffine_size #[jW, jE]
  have ha0 : aff.getD 0 b.ops.affineInf = b.ops.jacToAffine jW := by
    rw [getD_of_lt_rnifs _ _ (by omega)]
    exact b.batchToAffine_getElem #[jW, jE] 0 (by simp)
  have ha1 : aff.getD 1 b.ops.affineInf = b.ops.jacToAffine jE := by
    rw [getD_of_lt_rnifs _ _ (by omega)]
    exact b.batchToAffine_getElem #[jW, jE] 1 (by simp)
  dsimp only
  rw [b.instCommW_mk, b.instCommE_mk, b.instU_mk, b.instX_mk, ha0, ha1]
  have haw := b.isOnCurve_toAffine hjW.1
  have hae := b.isOnCurve_toAffine hjE.1
  exact ⟨haw.1, hae.1, rfl, rfl, haw.2.trans hjW.2, hae.2.trans hjE.2⟩

private theorem core_verify_eq_ok_iff
    {F Point Jac Params Inst Curve : Type} [FieldModel F] [AddCommGroup Curve]
    (b : CoreBridge F Point Jac Params Inst Curve)
    (tr : ByteTranscript) (U1 : Inst) (proof : RelaxedNIFSProof Inst Point)
    (res : Inst × ByteTranscript) :
    RelaxedNIFSCore.verify b.prefix_ b.ops tr U1 proof = .ok res ↔
      b.ops.affineIsOnCurve (b.ops.instCommW U1) = true ∧
      b.ops.affineIsOnCurve (b.ops.instCommE U1) = true ∧
      b.ops.affineIsOnCurve (b.ops.instCommW proof.U2) = true ∧
      b.ops.affineIsOnCurve (b.ops.instCommE proof.U2) = true ∧
      b.ops.affineIsOnCurve proof.commT = true ∧
      (b.ops.instX U1).size = (b.ops.instX proof.U2).size ∧
      res =
        (RelaxedNIFSCore.foldInstance b.ops U1 proof.U2 proof.commT
            (RelaxedNIFSCore.challenge b.ops tr U1 proof.U2 proof.commT).1,
         (RelaxedNIFSCore.challenge b.ops tr U1 proof.U2 proof.commT).2) := by
  unfold RelaxedNIFSCore.verify
  by_cases hW1 : b.ops.affineIsOnCurve (b.ops.instCommW U1) = true
  · simp only [hW1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hE1 : b.ops.affineIsOnCurve (b.ops.instCommE U1) = true
    · simp only [hE1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      by_cases hW2 : b.ops.affineIsOnCurve (b.ops.instCommW proof.U2) = true
      · simp only [hW2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
        by_cases hE2 : b.ops.affineIsOnCurve (b.ops.instCommE proof.U2) = true
        · simp only [hE2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
          by_cases hT : b.ops.affineIsOnCurve proof.commT = true
          · simp only [hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
            by_cases hX : (b.ops.instX U1).size = (b.ops.instX proof.U2).size
            · simp only [hX, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
              have hne : (RelaxedNIFSCore.challenge b.ops tr U1 proof.U2 proof.commT).1 ≠ 0 :=
                b.squeezeNonZero_ne_zero _ "rnifs_rho"
              have hbeq : ((RelaxedNIFSCore.challenge b.ops tr U1 proof.U2 proof.commT).1 == 0) =
                  false := beq_false_of_ne hne
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
              change Except.ok _ = Except.ok res ↔ _
              rw [Except.ok.injEq, eq_comm]
            · simp only [bne_iff_ne.mpr hX, ↓reduceIte, hX, false_and,
                throw, throwThe, MonadExceptOf.throw, except_error_bind_rnifs, reduceCtorEq]
          · have hf : b.ops.affineIsOnCurve proof.commT = false := Bool.eq_false_iff.mpr hT
            simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
              throw, throwThe, MonadExceptOf.throw, except_error_bind_rnifs, reduceCtorEq]
        · have hf : b.ops.affineIsOnCurve (b.ops.instCommE proof.U2) = false :=
            Bool.eq_false_iff.mpr hE2
          simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
            throw, throwThe, MonadExceptOf.throw, except_error_bind_rnifs, reduceCtorEq]
      · have hf : b.ops.affineIsOnCurve (b.ops.instCommW proof.U2) = false :=
          Bool.eq_false_iff.mpr hW2
        simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
          throw, throwThe, MonadExceptOf.throw, except_error_bind_rnifs, reduceCtorEq]
    · have hf : b.ops.affineIsOnCurve (b.ops.instCommE U1) = false := Bool.eq_false_iff.mpr hE1
      simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
        throw, throwThe, MonadExceptOf.throw, except_error_bind_rnifs, reduceCtorEq]
  · have hf : b.ops.affineIsOnCurve (b.ops.instCommW U1) = false := Bool.eq_false_iff.mpr hW1
    simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
      throw, throwThe, MonadExceptOf.throw, except_error_bind_rnifs, reduceCtorEq]

private theorem core_fold_preserves_commitments
    {F Point Jac Params Inst Curve : Type} [FieldModel F] [AddCommGroup Curve]
    (b : CoreBridge F Point Jac Params Inst Curve)
    {ck : Params} (hPed : b.isPedersenHom ck)
    {U1 U2 : Inst} {W1 W2 : RelaxedR1CSWitness F} {T : Array F} {commT : Point} {rT rho : F}
    (hW : W1.W.size = W2.W.size) (hE1T : W1.E.size = T.size) (hE2T : T.size = W2.E.size)
    (hWle : W1.W.size ≤ b.ops.ckGensSize ck) (hEle : W1.E.size ≤ b.ops.ckGensSize ck)
    (hcW1 : b.ops.instCommW U1 = b.commitBlindedAffine ck W1.W W1.rW)
    (hcE1 : b.ops.instCommE U1 = b.commitBlindedAffine ck W1.E W1.rE)
    (hcW2 : b.ops.instCommW U2 = b.commitBlindedAffine ck W2.W W2.rW)
    (hcE2 : b.ops.instCommE U2 = b.commitBlindedAffine ck W2.E W2.rE)
    (hcT : commT = b.commitBlindedAffine ck T rT) :
    let UStar := RelaxedNIFSCore.foldInstance b.ops U1 U2 commT rho
    let WStar := RelaxedNIFSCore.foldWitness W1 W2 T rT rho
    b.ops.affineIsOnCurve (b.ops.instCommW UStar) = true ∧
    b.ops.affineIsOnCurve (b.ops.instCommE UStar) = true ∧
    b.ops.instCommW UStar = b.commitBlindedAffine ck WStar.W WStar.rW ∧
    b.ops.instCommE UStar = b.commitBlindedAffine ck WStar.E WStar.rE := by
  have hW2le : W2.W.size ≤ b.ops.ckGensSize ck := hW ▸ hWle
  have hTle : T.size ≤ b.ops.ckGensSize ck := hE1T ▸ hEle
  have hE2le : W2.E.size ≤ b.ops.ckGensSize ck := hE2T ▸ hTle
  have hpW1 : b.ops.affineIsOnCurve (b.ops.instCommW U1) = true :=
    hcW1 ▸ b.commit_isOnCurve hPed W1.W W1.rW hWle
  have hpW2 : b.ops.affineIsOnCurve (b.ops.instCommW U2) = true :=
    hcW2 ▸ b.commit_isOnCurve hPed W2.W W2.rW hW2le
  have hpE1 : b.ops.affineIsOnCurve (b.ops.instCommE U1) = true :=
    hcE1 ▸ b.commit_isOnCurve hPed W1.E W1.rE hEle
  have hpE2 : b.ops.affineIsOnCurve (b.ops.instCommE U2) = true :=
    hcE2 ▸ b.commit_isOnCurve hPed W2.E W2.rE hE2le
  have hpT : b.ops.affineIsOnCurve commT = true :=
    hcT ▸ b.commit_isOnCurve hPed T rT hTle
  obtain ⟨honW, honE, _, _, hmW, hmE⟩ :=
    core_foldInstance_spec b U1 U2 commT rho hpW1 hpE1 hpW2 hpE2 hpT
  have hWStar_le : (vecAddScaled W1.W W2.W rho).size ≤ b.ops.ckGensSize ck := by
    rw [vecAddScaled_size, ← hW, max_self]; exact hWle
  have hE1T_sz : (vecAddScaled W1.E T rho).size = W2.E.size := by
    rw [vecAddScaled_size, hE1T, max_self, hE2T]
  have hEStar_le : (vecAddScaled (vecAddScaled W1.E T rho) W2.E (rho * rho)).size ≤
      b.ops.ckGensSize ck := by
    rw [vecAddScaled_size, hE1T_sz, max_self]; exact hE2le
  rw [core_foldWitness_eq]
  dsimp only
  refine ⟨honW, honE, ?_, ?_⟩
  · apply b.toMathlib_injective honW (b.commit_isOnCurve hPed _ _ hWStar_le)
    rw [hmW, hcW1, hcW2, b.commit_vecAddScaled hPed W1.rW W2.rW rho hW hWle]
  · apply b.toMathlib_injective honE (b.commit_isOnCurve hPed _ _ hEStar_le)
    rw [hmE, hcE1, hcT, hcE2]
    rw [b.commit_vecAddScaled hPed (W1.rE + rho * rT) W2.rE (rho * rho)
      hE1T_sz (hE1T_sz ▸ hE2le)]
    rw [b.commit_vecAddScaled hPed W1.rE rT rho hE1T hEle]

private theorem core_prove_complete
    {F Point Jac Params Inst Curve : Type} [FieldModel F] [AddCommGroup Curve]
    (b : CoreBridge F Point Jac Params Inst Curve)
    {ck : Params} (hPed : b.isPedersenHom ck) (shape : R1CSShape F) (tr : ByteTranscript)
    {U1 U2 : Inst} {W1 W2 : RelaxedR1CSWitness F}
    (h1 : b.isSatRelaxed shape ck U1 W1 = true)
    (h2 : b.isSatRelaxed shape ck U2 W2 = true)
    (rT : F) :
    ∃ (proof : RelaxedNIFSProof Inst Point)
      (uStar : Inst) (wStar : RelaxedR1CSWitness F) (tr' : ByteTranscript),
      RelaxedNIFSCore.prove b.prefix_ b.ops shape ck tr U1 W1 U2 W2 rT = .ok (proof, uStar, wStar, tr') ∧
      RelaxedNIFSCore.verify b.prefix_ b.ops tr U1 proof = .ok (uStar, tr') ∧
      b.isSatRelaxed shape ck uStar wStar = true := by
  have h1' := (b.isSatRelaxed_iff hPed shape U1 W1).mp h1
  have h2' := (b.isSatRelaxed_iff hPed shape U2 W2).mp h2
  obtain ⟨hck, hsat1, hcW1, hcE1⟩ := h1'
  obtain ⟨_, hsat2, hcW2, hcE2⟩ := h2'
  have hwf : shape.isWellFormed = true := hsat1.1
  have hW1 : W1.W.size = shape.numAux := hsat1.2.1
  have hE1 : W1.E.size = shape.numCons := hsat1.2.2.1
  have hX1 : (b.ops.instX U1).size = shape.numPub := hsat1.2.2.2.1
  have hW2 : W2.W.size = shape.numAux := hsat2.2.1
  have hE2 : W2.E.size = shape.numCons := hsat2.2.2.1
  have hX2 : (b.ops.instX U2).size = shape.numPub := hsat2.2.2.2.1
  have hAux : shape.numAux ≤ b.ops.ckGensSize ck := le_trans (Nat.le_max_left _ _) hck
  have hCons : shape.numCons ≤ b.ops.ckGensSize ck := le_trans (Nat.le_max_right _ _) hck
  set z1 := R1CSShape.assembleRelaxed W1.W (b.ops.instU U1) (b.ops.instX U1)
  set z2 := R1CSShape.assembleRelaxed W2.W (b.ops.instU U2) (b.ops.instX U2)
  set T := computeCrossTermGeneral shape (b.ops.instU U1) (b.ops.instU U2) z1 z2
  set commT := b.commitBlindedAffine ck T rT
  have hT_sz : T.size = shape.numCons :=
    computeCrossTermGeneral_size shape (b.ops.instU U1) (b.ops.instU U2) z1 z2
  have hcommT_on : b.ops.affineIsOnCurve commT = true :=
    b.commit_isOnCurve hPed T rT (hT_sz ▸ hCons)
  set rho := (RelaxedNIFSCore.challenge b.ops tr U1 U2 commT).1
  set tr' := (RelaxedNIFSCore.challenge b.ops tr U1 U2 commT).2
  set uStar := RelaxedNIFSCore.foldInstance b.ops U1 U2 commT rho
  set wStar := RelaxedNIFSCore.foldWitness W1 W2 T rT rho
  have hprove : RelaxedNIFSCore.prove b.prefix_ b.ops shape ck tr U1 W1 U2 W2 rT =
      .ok (RelaxedNIFSProof.mk U2 commT, uStar, wStar, tr') := by
    unfold RelaxedNIFSCore.prove
    have hckf : ¬ shape.minGenerators > b.ops.ckGensSize ck := Nat.not_lt.mpr hck
    have hneW1 : (W1.W.size != shape.numAux) = false := by simp [hW1]
    have hneE1 : (W1.E.size != shape.numCons) = false := by simp [hE1]
    have hneW2 : (W2.W.size != shape.numAux) = false := by simp [hW2]
    have hneE2 : (W2.E.size != shape.numCons) = false := by simp [hE2]
    have hneX1 : ((b.ops.instX U1).size != shape.numPub) = false := by simp [hX1]
    have hneX2 : ((b.ops.instX U2).size != shape.numPub) = false := by simp [hX2]
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hckf,
      hneW1, hneE1, hneW2, hneE2, hneX1, hneX2]
    by_cases hzero :
        ((b.ops.instU U1 == 0 && (b.ops.instX U1).all (· == 0) && W1.W.all (· == 0)) ||
         (b.ops.instU U2 == 0 && (b.ops.instX U2).all (· == 0) && W2.W.all (· == 0))) = true
    · simp only [hzero, ↓reduceIte]
      have hTeq : Array.replicate shape.numCons (0 : F) = T := by
        rcases Bool.or_eq_true_iff.mp hzero with hZ1 | hZ2
        · simp only [Bool.and_eq_true, beq_iff_eq] at hZ1
          have hz1 : ∀ j (hj : j < z1.size), z1[j] = 0 :=
            assembleRelaxed_all_zero_of_rnifs hZ1.1.1
              ((array_all_beq_zero_iff_rnifs _).mp hZ1.1.2)
              ((array_all_beq_zero_iff_rnifs _).mp hZ1.2)
          change Array.replicate shape.numCons 0 =
            computeCrossTermGeneral shape (b.ops.instU U1) (b.ops.instU U2) z1 z2
          rw [hZ1.1.1]
          exact (computeCrossTermGeneral_zero_left shape (b.ops.instU U2) z2 hz1).symm
        · simp only [Bool.and_eq_true, beq_iff_eq] at hZ2
          have hz2 : ∀ j (hj : j < z2.size), z2[j] = 0 :=
            assembleRelaxed_all_zero_of_rnifs hZ2.1.1
              ((array_all_beq_zero_iff_rnifs _).mp hZ2.1.2)
              ((array_all_beq_zero_iff_rnifs _).mp hZ2.2)
          change Array.replicate shape.numCons 0 =
            computeCrossTermGeneral shape (b.ops.instU U1) (b.ops.instU U2) z1 z2
          rw [hZ2.1.1]
          exact (computeCrossTermGeneral_zero_right shape (b.ops.instU U1) z1 hz2).symm
      have hCeq :
          (if rT == 0 then b.ops.affineInf
           else b.ops.jacToAffine (b.ops.affineScalarMul (b.ops.ckH ck) rT)) = commT := by
        dsimp only [commT]
        rw [← hTeq]
        have hAllZ : (Array.replicate shape.numCons (0 : F)).all (· == 0) = true :=
          (array_all_beq_zero_iff_rnifs _).mpr fun _ h => Array.getElem_replicate h
        exact b.commit_all_zero hPed rT (by simpa using hCons) hAllZ
      change Except.ok (RelaxedNIFSProof.mk U2 _, _, _, _) = _
      rw [hTeq, hCeq]
      rfl
    · have hzf :
          ((b.ops.instU U1 == 0 && (b.ops.instX U1).all (· == 0) && W1.W.all (· == 0)) ||
           (b.ops.instU U2 == 0 && (b.ops.instX U2).all (· == 0) && W2.W.all (· == 0))) = false :=
        Bool.eq_false_iff.mpr hzero
      simp only [hzf, Bool.false_eq_true, ↓reduceIte]
      change (do
        let T1 := b.ops.computeCrossTermFast shape (b.ops.instU U1) (b.ops.instU U2) z1 z2
        let commT1 ← b.ops.commitBlindedAffineChecked ck T1 rT
        pure (RelaxedNIFSProof.mk U2 commT1,
          (Task.spawn fun _ => RelaxedNIFSCore.foldInstance b.ops U1 U2 commT1
            (RelaxedNIFSCore.challenge b.ops tr U1 U2 commT1).1).get,
          RelaxedNIFSCore.foldWitness W1 W2 T1 rT
            (RelaxedNIFSCore.challenge b.ops tr U1 U2 commT1).1,
          (RelaxedNIFSCore.challenge b.ops tr U1 U2 commT1).2)) = _
      rw [b.computeCrossTermFast_eq]
      dsimp only
      have hchk : b.ops.commitBlindedAffineChecked ck T rT = .ok commT :=
        (b.commitChecked_iff ck T rT commT).mpr ⟨hT_sz ▸ hCons, rfl⟩
      rw [hchk]
      rfl
  have hpW1 : b.ops.affineIsOnCurve (b.ops.instCommW U1) = true :=
    hcW1 ▸ b.commit_isOnCurve hPed W1.W W1.rW (hW1 ▸ hAux)
  have hpE1 : b.ops.affineIsOnCurve (b.ops.instCommE U1) = true :=
    hcE1 ▸ b.commit_isOnCurve hPed W1.E W1.rE (hE1 ▸ hCons)
  have hpW2 : b.ops.affineIsOnCurve (b.ops.instCommW U2) = true :=
    hcW2 ▸ b.commit_isOnCurve hPed W2.W W2.rW (hW2 ▸ hAux)
  have hpE2 : b.ops.affineIsOnCurve (b.ops.instCommE U2) = true :=
    hcE2 ▸ b.commit_isOnCurve hPed W2.E W2.rE (hE2 ▸ hCons)
  have hver : RelaxedNIFSCore.verify b.prefix_ b.ops tr U1 ⟨U2, commT⟩ = .ok (uStar, tr') :=
    (core_verify_eq_ok_iff b tr U1 ⟨U2, commT⟩ (uStar, tr')).mpr
      ⟨hpW1, hpE1, hpW2, hpE2, hcommT_on, hX1.trans hX2.symm, rfl⟩
  have hcomms := core_fold_preserves_commitments b hPed (rT := rT) (rho := rho)
    (hW1.trans hW2.symm) (hE1.trans hT_sz.symm) (hT_sz.trans hE2.symm)
    (hW1 ▸ hAux) (hE1 ▸ hCons) hcW1 hcE1 hcW2 hcE2 rfl
  have hsatStar : b.isSatRelaxed shape ck uStar wStar = true := by
    rw [b.isSatRelaxed_iff hPed]
    refine ⟨hck, ?_, hcomms.2.2.1, hcomms.2.2.2⟩
    dsimp only [wStar, uStar]
    rw [core_foldWitness_eq]
    have hsp := core_foldInstance_spec b U1 U2 commT rho hpW1 hpE1 hpW2 hpE2 hcommT_on
    change shape.SatRelaxedConstraints
      (vecAddScaled W1.W W2.W rho)
      (vecAddScaled (vecAddScaled W1.E T rho) W2.E (rho * rho))
      (b.ops.instU (RelaxedNIFSCore.foldInstance b.ops U1 U2 commT rho))
      (b.ops.instX (RelaxedNIFSCore.foldInstance b.ops U1 U2 commT rho))
    rw [hsp.2.2.1, hsp.2.2.2.1]
    exact satRelaxedConstraints_fold_relaxed shape hsat1 hsat2 rho
  exact ⟨⟨U2, commT⟩, uStar, wStar, tr', hprove, hver, hsatStar⟩

private noncomputable def core_extract_of_three_challenges
    {F Point Jac Params Inst Curve : Type} [FieldModel F] [AddCommGroup Curve]
    (b : CoreBridge F Point Jac Params Inst Curve)
    {ck : Params} (hPed : b.isPedersenHom ck) (shape : R1CSShape F)
    (hck : shape.minGenerators ≤ b.ops.ckGensSize ck)
    {U1 U2 : Inst} {commT : Point}
    (hpW1 : b.ops.affineIsOnCurve (b.ops.instCommW U1) = true)
    (hpE1 : b.ops.affineIsOnCurve (b.ops.instCommE U1) = true)
    (hpW2 : b.ops.affineIsOnCurve (b.ops.instCommW U2) = true)
    (hpE2 : b.ops.affineIsOnCurve (b.ops.instCommE U2) = true)
    (hpT : b.ops.affineIsOnCurve commT = true)
    (hX1 : (b.ops.instX U1).size = shape.numPub)
    (hX2 : (b.ops.instX U2).size = shape.numPub)
    {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness F}
    (hsat0 : b.isSatRelaxed shape ck (RelaxedNIFSCore.foldInstance b.ops U1 U2 commT r0) WStar0 = true)
    (hsat1 : b.isSatRelaxed shape ck (RelaxedNIFSCore.foldInstance b.ops U1 U2 commT r1) WStar1 = true)
    (hsat2 : b.isSatRelaxed shape ck (RelaxedNIFSCore.foldInstance b.ops U1 U2 commT r2) WStar2 = true) :
    Sum
      { res : RelaxedR1CSWitness F × RelaxedR1CSWitness F × Array F × F //
        b.isSatRelaxed shape ck U1 res.1 = true ∧
        b.isSatRelaxed shape ck U2 res.2.1 = true ∧
        res.2.2.1 = computeCrossTermGeneral shape (b.ops.instU U1) (b.ops.instU U2)
          (R1CSShape.assembleRelaxed res.1.W (b.ops.instU U1) (b.ops.instX U1))
          (R1CSShape.assembleRelaxed res.2.1.W (b.ops.instU U2) (b.ops.instX U2)) ∧
        commT = b.commitBlindedAffine ck res.2.2.1 res.2.2.2 }
      { coll : Array F × F × Array F × F //
        coll.1.size = coll.2.2.1.size ∧
        coll.1.size ≤ b.ops.ckGensSize ck ∧
        (coll.1, coll.2.1) ≠ (coll.2.2.1, coll.2.2.2) ∧
        b.commitBlindedAffine ck coll.1 coll.2.1 =
          b.commitBlindedAffine ck coll.2.2.1 coll.2.2.2 } := by
  have hAux : shape.numAux ≤ b.ops.ckGensSize ck := le_trans (Nat.le_max_left _ _) hck
  have hCons : shape.numCons ≤ b.ops.ckGensSize ck := le_trans (Nat.le_max_right _ _) hck
  have hs0 := (b.isSatRelaxed_iff hPed shape _ WStar0).mp hsat0
  have hs1 := (b.isSatRelaxed_iff hPed shape _ WStar1).mp hsat1
  have hs2 := (b.isSatRelaxed_iff hPed shape _ WStar2).mp hsat2
  obtain ⟨_, hsatC0, hcW0, hcE0⟩ := hs0
  obtain ⟨_, hsatC1, hcW1, hcE1⟩ := hs1
  obtain ⟨_, hsatC2, hcW2, hcE2⟩ := hs2
  obtain ⟨_, _, hu0, hx0, hcw0, hce0⟩ := core_foldInstance_spec b U1 U2 commT r0 hpW1 hpE1 hpW2 hpE2 hpT
  obtain ⟨_, _, hu1, hx1, hcw1, hce1⟩ := core_foldInstance_spec b U1 U2 commT r1 hpW1 hpE1 hpW2 hpE2 hpT
  obtain ⟨_, _, hu2, hx2, hcw2, hce2⟩ := core_foldInstance_spec b U1 U2 commT r2 hpW1 hpE1 hpW2 hpE2 hpT
  let W1_W := (extractVec2 shape.numAux r0 r1 WStar0.W WStar1.W).1
  let W2_W := (extractVec2 shape.numAux r0 r1 WStar0.W WStar1.W).2
  let rW1 := (vdm2Coeff r0 r1 WStar0.rW WStar1.rW).1
  let rW2 := (vdm2Coeff r0 r1 WStar0.rW WStar1.rW).2
  let E1 := (extractVec3 shape.numCons r0 r1 r2 WStar0.E WStar1.E WStar2.E).1
  let T := (extractVec3 shape.numCons r0 r1 r2 WStar0.E WStar1.E WStar2.E).2.1
  let E2 := (extractVec3 shape.numCons r0 r1 r2 WStar0.E WStar1.E WStar2.E).2.2
  let rE1 := (vdm3Coeff r0 r1 r2 WStar0.rE WStar1.rE WStar2.rE).1
  let rT := (vdm3Coeff r0 r1 r2 WStar0.rE WStar1.rE WStar2.rE).2.1
  let rE2 := (vdm3Coeff r0 r1 r2 WStar0.rE WStar1.rE WStar2.rE).2.2
  have hW1_sz : W1_W.size = shape.numAux := extractVec2_fst_size shape.numAux r0 r1 WStar0.W WStar1.W
  have hW2_sz : W2_W.size = shape.numAux := extractVec2_snd_size shape.numAux r0 r1 WStar0.W WStar1.W
  have hE1_sz : E1.size = shape.numCons :=
    extractVec3_fst_size shape.numCons r0 r1 r2 WStar0.E WStar1.E WStar2.E
  have hT_sz : T.size = shape.numCons :=
    extractVec3_snd_fst_size shape.numCons r0 r1 r2 WStar0.E WStar1.E WStar2.E
  have hE2_sz : E2.size = shape.numCons :=
    extractVec3_snd_snd_size shape.numCons r0 r1 r2 WStar0.E WStar1.E WStar2.E
  have hW_eq0 : vecAddScaled W1_W W2_W r0 = WStar0.W :=
    extractVec2_eval0 h01 hsatC0.2.1
  have hW_eq1 : vecAddScaled W1_W W2_W r1 = WStar1.W :=
    extractVec2_eval1 h01 hsatC1.2.1
  have hE_eq0 : vecAddScaled (vecAddScaled E1 T r0) E2 (r0 * r0) = WStar0.E :=
    extractVec3_eval0 h01 h02 h12 hsatC0.2.2.1
  have hE_eq1 : vecAddScaled (vecAddScaled E1 T r1) E2 (r1 * r1) = WStar1.E :=
    extractVec3_eval1 h01 h02 h12 hsatC1.2.2.1
  have hE_eq2 : vecAddScaled (vecAddScaled E1 T r2) E2 (r2 * r2) = WStar2.E :=
    extractVec3_eval2 h01 h02 h12 hsatC2.2.2.1
  have hcommW_lin : ∀ {r : F} {Wr : Array F} {rWr : F} {UStar : Inst},
      vecAddScaled W1_W W2_W r = Wr → rW1 + r * rW2 = rWr →
      b.ops.instCommW UStar = b.commitBlindedAffine ck Wr rWr →
      b.toMathlib (b.ops.instCommW UStar) =
        b.toMathlib (b.commitBlindedAffine ck W1_W rW1) +
          (FieldModel.toNat r) • b.toMathlib (b.commitBlindedAffine ck W2_W rW2) := by
    intro r Wr rWr UStar hWv hrWv hcv
    rw [hcv, ← hWv, ← hrWv]
    exact b.commit_vecAddScaled hPed rW1 rW2 r (hW1_sz.trans hW2_sz.symm) (hW1_sz ▸ hAux)
  have hWext := pedersen_extract_two_challenges_rnifs (b.point_order hPed) h01
    (hcw0.symm.trans (hcommW_lin hW_eq0 (vdm2Coeff_eval0 h01 WStar0.rW WStar1.rW) hcW0))
    (hcw1.symm.trans (hcommW_lin hW_eq1 (vdm2Coeff_eval1 h01 WStar0.rW WStar1.rW) hcW1))
  have hcU1W : b.ops.instCommW U1 = b.commitBlindedAffine ck W1_W rW1 :=
    b.toMathlib_injective hpW1 (b.commit_isOnCurve hPed _ _ (hW1_sz ▸ hAux)) hWext.1
  have hcU2W : b.ops.instCommW U2 = b.commitBlindedAffine ck W2_W rW2 :=
    b.toMathlib_injective hpW2 (b.commit_isOnCurve hPed _ _ (hW2_sz ▸ hAux)) hWext.2
  have hcommE_quad : ∀ {r : F} {Er : Array F} {rEr : F} {UStar : Inst},
      vecAddScaled (vecAddScaled E1 T r) E2 (r * r) = Er →
      rE1 + r * rT + (r * r) * rE2 = rEr →
      b.ops.instCommE UStar = b.commitBlindedAffine ck Er rEr →
      b.toMathlib (b.ops.instCommE UStar) =
        b.toMathlib (b.commitBlindedAffine ck E1 rE1) +
          (FieldModel.toNat r) • b.toMathlib (b.commitBlindedAffine ck T rT) +
          (FieldModel.toNat (r * r)) • b.toMathlib (b.commitBlindedAffine ck E2 rE2) := by
    intro r Er rEr UStar hEv hrEv hcv
    rw [hcv, ← hEv, ← hrEv]
    have hE1T_sz : (vecAddScaled E1 T r).size = E2.size := by
      rw [vecAddScaled_size, hE1_sz, hT_sz, max_self, hE2_sz]
    rw [b.commit_vecAddScaled hPed (rE1 + r * rT) rE2 (r * r) hE1T_sz (hE1T_sz ▸ hE2_sz ▸ hCons)]
    rw [b.commit_vecAddScaled hPed rE1 rT r (hE1_sz.trans hT_sz.symm) (hE1_sz ▸ hCons)]
  have hEext := pedersen_extract_three_challenges_rnifs (b.point_order hPed) h01 h02 h12
    (hce0.symm.trans (hcommE_quad hE_eq0
      (vdm3Coeff_eval0 h01 h02 h12 WStar0.rE WStar1.rE WStar2.rE) hcE0))
    (hce1.symm.trans (hcommE_quad hE_eq1
      (vdm3Coeff_eval1 h01 h02 h12 WStar0.rE WStar1.rE WStar2.rE) hcE1))
    (hce2.symm.trans (hcommE_quad hE_eq2
      (vdm3Coeff_eval2 h01 h02 h12 WStar0.rE WStar1.rE WStar2.rE) hcE2))
  have hcU1E : b.ops.instCommE U1 = b.commitBlindedAffine ck E1 rE1 :=
    b.toMathlib_injective hpE1 (b.commit_isOnCurve hPed _ _ (hE1_sz ▸ hCons)) hEext.1
  have hcCommT : commT = b.commitBlindedAffine ck T rT :=
    b.toMathlib_injective hpT (b.commit_isOnCurve hPed _ _ (hT_sz ▸ hCons)) hEext.2.1
  have hcU2E : b.ops.instCommE U2 = b.commitBlindedAffine ck E2 rE2 :=
    b.toMathlib_injective hpE2 (b.commit_isOnCurve hPed _ _ (hE2_sz ▸ hCons)) hEext.2.2
  open Classical in
  by_cases hAgree : (vecAddScaled W1_W W2_W r2, rW1 + r2 * rW2) = (WStar2.W, WStar2.rW)
  · have hW_eq2 : vecAddScaled W1_W W2_W r2 = WStar2.W := congrArg Prod.fst hAgree
    have hsC0 : shape.SatRelaxedConstraints
        (vecAddScaled W1_W W2_W r0) (vecAddScaled (vecAddScaled E1 T r0) E2 (r0 * r0))
        (b.ops.instU U1 + r0 * b.ops.instU U2)
        (vecAddScaled (b.ops.instX U1) (b.ops.instX U2) r0) := by
      simpa only [hW_eq0, hE_eq0, hu0, hx0] using hsatC0
    have hsC1 : shape.SatRelaxedConstraints
        (vecAddScaled W1_W W2_W r1) (vecAddScaled (vecAddScaled E1 T r1) E2 (r1 * r1))
        (b.ops.instU U1 + r1 * b.ops.instU U2)
        (vecAddScaled (b.ops.instX U1) (b.ops.instX U2) r1) := by
      simpa only [hW_eq1, hE_eq1, hu1, hx1] using hsatC1
    have hsC2 : shape.SatRelaxedConstraints
        (vecAddScaled W1_W W2_W r2) (vecAddScaled (vecAddScaled E1 T r2) E2 (r2 * r2))
        (b.ops.instU U1 + r2 * b.ops.instU U2)
        (vecAddScaled (b.ops.instX U1) (b.ops.instX U2) r2) := by
      simpa only [hW_eq2, hE_eq2, hu2, hx2] using hsatC2
    obtain ⟨hsatU1, hsatU2, hTeq⟩ :=
      satRelaxedConstraints_extract_three_challenges shape
        hW1_sz hW2_sz hE1_sz hT_sz hE2_sz hX1 hX2 h01 h02 h12 hsC0 hsC1 hsC2
    let W1 : RelaxedR1CSWitness F := { W := W1_W, E := E1, rW := rW1, rE := rE1 }
    let W2 : RelaxedR1CSWitness F := { W := W2_W, E := E2, rW := rW2, rE := rE2 }
    have hSat1 : b.isSatRelaxed shape ck U1 W1 = true :=
      (b.isSatRelaxed_iff hPed shape U1 W1).mpr ⟨hck, hsatU1, hcU1W, hcU1E⟩
    have hSat2 : b.isSatRelaxed shape ck U2 W2 = true :=
      (b.isSatRelaxed_iff hPed shape U2 W2).mpr ⟨hck, hsatU2, hcU2W, hcU2E⟩
    exact Sum.inl ⟨(W1, W2, T, rT), hSat1, hSat2, hTeq, hcCommT⟩
  · have hsz : (vecAddScaled W1_W W2_W r2).size = WStar2.W.size := by
      rw [vecAddScaled_size, hW1_sz, hW2_sz, max_self, hsatC2.2.1]
    have hle : (vecAddScaled W1_W W2_W r2).size ≤ b.ops.ckGensSize ck := by
      rw [hsz, hsatC2.2.1]; exact hAux
    have heqC : b.commitBlindedAffine ck (vecAddScaled W1_W W2_W r2) (rW1 + r2 * rW2) =
        b.commitBlindedAffine ck WStar2.W WStar2.rW := by
      apply b.toMathlib_injective
        (b.commit_isOnCurve hPed _ _ hle)
        (b.commit_isOnCurve hPed _ _ (hsatC2.2.1 ▸ hAux))
      rw [b.commit_vecAddScaled hPed rW1 rW2 r2 (hW1_sz.trans hW2_sz.symm) (hW1_sz ▸ hAux),
        ← hcU1W, ← hcU2W, ← hcw2, hcW2]
    exact Sum.inr ⟨(vecAddScaled W1_W W2_W r2, rW1 + r2 * rW2, WStar2.W, WStar2.rW),
      hsz, hle, hAgree, heqC⟩

private theorem core_extract_of_three_challenges_folded
    {F Point Jac Params Inst Curve : Type} [FieldModel F] [AddCommGroup Curve]
    (b : CoreBridge F Point Jac Params Inst Curve)
    {ck : Params} (hPed : b.isPedersenHom ck) (shape : R1CSShape F)
    {U1 U2 : Inst} {W1 W2 : RelaxedR1CSWitness F} {T : Array F} {commT : Point} {rT r0 r1 r2 : F}
    (hpW1 : b.ops.affineIsOnCurve (b.ops.instCommW U1) = true)
    (hpE1 : b.ops.affineIsOnCurve (b.ops.instCommE U1) = true)
    (hpW2 : b.ops.affineIsOnCurve (b.ops.instCommW U2) = true)
    (hpE2 : b.ops.affineIsOnCurve (b.ops.instCommE U2) = true)
    (hpT : b.ops.affineIsOnCurve commT = true)
    (hW1 : W1.W.size = shape.numAux) (hW2 : W2.W.size = shape.numAux)
    (hE1 : W1.E.size = shape.numCons) (hT : T.size = shape.numCons) (hE2 : W2.E.size = shape.numCons)
    (hX1 : (b.ops.instX U1).size = shape.numPub) (hX2 : (b.ops.instX U2).size = shape.numPub)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (hsat0 : b.isSatRelaxed shape ck (RelaxedNIFSCore.foldInstance b.ops U1 U2 commT r0)
      (RelaxedNIFSCore.foldWitness W1 W2 T rT r0) = true)
    (hsat1 : b.isSatRelaxed shape ck (RelaxedNIFSCore.foldInstance b.ops U1 U2 commT r1)
      (RelaxedNIFSCore.foldWitness W1 W2 T rT r1) = true)
    (hsat2 : b.isSatRelaxed shape ck (RelaxedNIFSCore.foldInstance b.ops U1 U2 commT r2)
      (RelaxedNIFSCore.foldWitness W1 W2 T rT r2) = true) :
    b.isSatRelaxed shape ck U1 W1 = true ∧
    b.isSatRelaxed shape ck U2 W2 = true ∧
    T = computeCrossTermGeneral shape (b.ops.instU U1) (b.ops.instU U2)
      (R1CSShape.assembleRelaxed W1.W (b.ops.instU U1) (b.ops.instX U1))
      (R1CSShape.assembleRelaxed W2.W (b.ops.instU U2) (b.ops.instX U2)) ∧
    commT = b.commitBlindedAffine ck T rT := by
  have hs0 := (b.isSatRelaxed_iff hPed shape _ _).mp hsat0
  have hs1 := (b.isSatRelaxed_iff hPed shape _ _).mp hsat1
  have hs2 := (b.isSatRelaxed_iff hPed shape _ _).mp hsat2
  obtain ⟨hck, hsatC0, hcW0, hcE0⟩ := hs0
  obtain ⟨_, hsatC1, hcW1, hcE1⟩ := hs1
  obtain ⟨_, hsatC2, _, hcE2⟩ := hs2
  rw [core_foldWitness_eq] at hsatC0 hsatC1 hsatC2 hcW0 hcE0 hcW1 hcE1 hcE2
  obtain ⟨_, _, hu0, hx0, hcw0, hce0⟩ := core_foldInstance_spec b U1 U2 commT r0 hpW1 hpE1 hpW2 hpE2 hpT
  obtain ⟨_, _, hu1, hx1, hcw1, hce1⟩ := core_foldInstance_spec b U1 U2 commT r1 hpW1 hpE1 hpW2 hpE2 hpT
  obtain ⟨_, _, hu2, hx2, hcw2, hce2⟩ := core_foldInstance_spec b U1 U2 commT r2 hpW1 hpE1 hpW2 hpE2 hpT
  rw [hu0, hx0] at hsatC0
  rw [hu1, hx1] at hsatC1
  rw [hu2, hx2] at hsatC2
  obtain ⟨hsatU1, hsatU2, hTeq⟩ :=
    satRelaxedConstraints_extract_three_challenges shape
      hW1 hW2 hE1 hT hE2 hX1 hX2 h01 h02 h12 hsatC0 hsatC1 hsatC2
  have hAux : shape.numAux ≤ b.ops.ckGensSize ck := le_trans (Nat.le_max_left _ _) hck
  have hCons : shape.numCons ≤ b.ops.ckGensSize ck := le_trans (Nat.le_max_right _ _) hck
  have hW0_eq : b.toMathlib (b.ops.instCommW U1) +
        (FieldModel.toNat r0) • b.toMathlib (b.ops.instCommW U2) =
      b.toMathlib (b.commitBlindedAffine ck W1.W W1.rW) +
        (FieldModel.toNat r0) • b.toMathlib (b.commitBlindedAffine ck W2.W W2.rW) := by
    rw [← hcw0, hcW0]
    exact b.commit_vecAddScaled hPed W1.rW W2.rW r0 (hW1.trans hW2.symm) (hW1 ▸ hAux)
  have hW1_eq : b.toMathlib (b.ops.instCommW U1) +
        (FieldModel.toNat r1) • b.toMathlib (b.ops.instCommW U2) =
      b.toMathlib (b.commitBlindedAffine ck W1.W W1.rW) +
        (FieldModel.toNat r1) • b.toMathlib (b.commitBlindedAffine ck W2.W W2.rW) := by
    rw [← hcw1, hcW1]
    exact b.commit_vecAddScaled hPed W1.rW W2.rW r1 (hW1.trans hW2.symm) (hW1 ▸ hAux)
  have hWext := pedersen_extract_two_challenges_rnifs (b.point_order hPed) h01 hW0_eq hW1_eq
  have hcU1W : b.ops.instCommW U1 = b.commitBlindedAffine ck W1.W W1.rW :=
    b.toMathlib_injective hpW1 (b.commit_isOnCurve hPed _ _ (hW1 ▸ hAux)) hWext.1
  have hcU2W : b.ops.instCommW U2 = b.commitBlindedAffine ck W2.W W2.rW :=
    b.toMathlib_injective hpW2 (b.commit_isOnCurve hPed _ _ (hW2 ▸ hAux)) hWext.2
  have hcommE_quad : ∀ {r : F} {UStar : Inst},
      b.ops.instCommE UStar =
        b.commitBlindedAffine ck (vecAddScaled (vecAddScaled W1.E T r) W2.E (r * r))
          (W1.rE + r * rT + (r * r) * W2.rE) →
      b.toMathlib (b.ops.instCommE UStar) =
        b.toMathlib (b.commitBlindedAffine ck W1.E W1.rE) +
          (FieldModel.toNat r) • b.toMathlib (b.commitBlindedAffine ck T rT) +
          (FieldModel.toNat (r * r)) • b.toMathlib (b.commitBlindedAffine ck W2.E W2.rE) := by
    intro r UStar hcv
    rw [hcv]
    have hE1T_sz : (vecAddScaled W1.E T r).size = W2.E.size := by
      rw [vecAddScaled_size, hE1, hT, max_self, hE2]
    rw [b.commit_vecAddScaled hPed (W1.rE + r * rT) W2.rE (r * r) hE1T_sz (hE1T_sz ▸ hE2 ▸ hCons)]
    rw [b.commit_vecAddScaled hPed W1.rE rT r (hE1.trans hT.symm) (hE1 ▸ hCons)]
  have hEext := pedersen_extract_three_challenges_rnifs (b.point_order hPed) h01 h02 h12
    (hce0.symm.trans (hcommE_quad hcE0))
    (hce1.symm.trans (hcommE_quad hcE1))
    (hce2.symm.trans (hcommE_quad hcE2))
  have hcU1E : b.ops.instCommE U1 = b.commitBlindedAffine ck W1.E W1.rE :=
    b.toMathlib_injective hpE1 (b.commit_isOnCurve hPed _ _ (hE1 ▸ hCons)) hEext.1
  have hcCommT : commT = b.commitBlindedAffine ck T rT :=
    b.toMathlib_injective hpT (b.commit_isOnCurve hPed _ _ (hT ▸ hCons)) hEext.2.1
  have hcU2E : b.ops.instCommE U2 = b.commitBlindedAffine ck W2.E W2.rE :=
    b.toMathlib_injective hpE2 (b.commit_isOnCurve hPed _ _ (hE2 ▸ hCons)) hEext.2.2
  exact ⟨(b.isSatRelaxed_iff hPed shape U1 W1).mpr ⟨hck, hsatU1, hcU1W, hcU1E⟩,
    (b.isSatRelaxed_iff hPed shape U2 W2).mpr ⟨hck, hsatU2, hcU2W, hcU2E⟩, hTeq, hcCommT⟩

/-- Padded relaxed satisfaction over `CoreBridge` (`AUD-40`): definitionally equal to
`Pallas.isSatRelaxedPadded` / `Vesta.isSatRelaxedPadded`. -/
private def CoreBridge.isSatRelaxedPadded
    {F Point Jac Params Inst Curve : Type} [FieldModel F] [AddCommGroup Curve]
    (b : CoreBridge F Point Jac Params Inst Curve)
    (shape : R1CSShape F) (ck : Params) (U : Inst) (W : RelaxedR1CSWitness F) : Prop :=
  shape.ipaKeySize ≤ b.ops.ckGensSize ck ∧
  W.W.size = shape.ipaKeySize ∧
  W.E.size = shape.ipaKeySize ∧
  shape.SatRelaxedConstraints (W.W.extract 0 shape.numAux) (W.E.extract 0 shape.numCons)
    (b.ops.instU U) (b.ops.instX U) ∧
  b.ops.instCommW U = b.commitBlindedAffine ck W.W W.rW ∧
  b.ops.instCommE U = b.commitBlindedAffine ck W.E W.rE

private noncomputable def core_extract_of_three_challenges_padded
    {F Point Jac Params Inst Curve : Type} [FieldModel F] [AddCommGroup Curve]
    (b : CoreBridge F Point Jac Params Inst Curve)
    {ck : Params} (hPed : b.isPedersenHom ck) (shape : R1CSShape F)
    {U1 U2 : Inst} {commT : Point}
    (hpW1 : b.ops.affineIsOnCurve (b.ops.instCommW U1) = true)
    (hpE1 : b.ops.affineIsOnCurve (b.ops.instCommE U1) = true)
    (hpW2 : b.ops.affineIsOnCurve (b.ops.instCommW U2) = true)
    (hpE2 : b.ops.affineIsOnCurve (b.ops.instCommE U2) = true)
    (hpT : b.ops.affineIsOnCurve commT = true)
    (hX1 : (b.ops.instX U1).size = shape.numPub)
    (hX2 : (b.ops.instX U2).size = shape.numPub)
    {r0 r1 r2 : F} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness F}
    (hsat0 : b.isSatRelaxedPadded shape ck (RelaxedNIFSCore.foldInstance b.ops U1 U2 commT r0) WStar0)
    (hsat1 : b.isSatRelaxedPadded shape ck (RelaxedNIFSCore.foldInstance b.ops U1 U2 commT r1) WStar1)
    (hsat2 : b.isSatRelaxedPadded shape ck (RelaxedNIFSCore.foldInstance b.ops U1 U2 commT r2) WStar2) :
    Sum
      { res : RelaxedR1CSWitness F × RelaxedR1CSWitness F × Array F × F //
        b.isSatRelaxedPadded shape ck U1 res.1 ∧
        b.isSatRelaxedPadded shape ck U2 res.2.1 ∧
        res.2.2.1.size = shape.ipaKeySize ∧
        res.2.2.1.extract 0 shape.numCons =
          computeCrossTermGeneral shape (b.ops.instU U1) (b.ops.instU U2)
            (R1CSShape.assembleRelaxed (res.1.W.extract 0 shape.numAux) (b.ops.instU U1) (b.ops.instX U1))
            (R1CSShape.assembleRelaxed (res.2.1.W.extract 0 shape.numAux) (b.ops.instU U2) (b.ops.instX U2)) ∧
        commT = b.commitBlindedAffine ck res.2.2.1 res.2.2.2 }
      { coll : Array F × F × Array F × F //
        coll.1.size = coll.2.2.1.size ∧
        coll.1.size ≤ b.ops.ckGensSize ck ∧
        (coll.1, coll.2.1) ≠ (coll.2.2.1, coll.2.2.2) ∧
        b.commitBlindedAffine ck coll.1 coll.2.1 =
          b.commitBlindedAffine ck coll.2.2.1 coll.2.2.2 } := by
  obtain ⟨hck, hW0_sz, hE0_sz, hsatC0, hcW0, hcE0⟩ := hsat0
  obtain ⟨_, hW1s_sz, hE1s_sz, hsatC1, hcW1, hcE1⟩ := hsat1
  obtain ⟨_, hW2s_sz, hE2s_sz, hsatC2, hcW2, hcE2⟩ := hsat2
  obtain ⟨_, _, hu0, hx0, hcw0, hce0⟩ := core_foldInstance_spec b U1 U2 commT r0 hpW1 hpE1 hpW2 hpE2 hpT
  obtain ⟨_, _, hu1, hx1, hcw1, hce1⟩ := core_foldInstance_spec b U1 U2 commT r1 hpW1 hpE1 hpW2 hpE2 hpT
  obtain ⟨_, _, hu2, hx2, hcw2, hce2⟩ := core_foldInstance_spec b U1 U2 commT r2 hpW1 hpE1 hpW2 hpE2 hpT
  let W1_W := (extractVec2 shape.ipaKeySize r0 r1 WStar0.W WStar1.W).1
  let W2_W := (extractVec2 shape.ipaKeySize r0 r1 WStar0.W WStar1.W).2
  let rW1 := (vdm2Coeff r0 r1 WStar0.rW WStar1.rW).1
  let rW2 := (vdm2Coeff r0 r1 WStar0.rW WStar1.rW).2
  let E1 := (extractVec3 shape.ipaKeySize r0 r1 r2 WStar0.E WStar1.E WStar2.E).1
  let T := (extractVec3 shape.ipaKeySize r0 r1 r2 WStar0.E WStar1.E WStar2.E).2.1
  let E2 := (extractVec3 shape.ipaKeySize r0 r1 r2 WStar0.E WStar1.E WStar2.E).2.2
  let rE1 := (vdm3Coeff r0 r1 r2 WStar0.rE WStar1.rE WStar2.rE).1
  let rT := (vdm3Coeff r0 r1 r2 WStar0.rE WStar1.rE WStar2.rE).2.1
  let rE2 := (vdm3Coeff r0 r1 r2 WStar0.rE WStar1.rE WStar2.rE).2.2
  have hW1_sz : W1_W.size = shape.ipaKeySize := extractVec2_fst_size shape.ipaKeySize r0 r1 WStar0.W WStar1.W
  have hW2_sz : W2_W.size = shape.ipaKeySize := extractVec2_snd_size shape.ipaKeySize r0 r1 WStar0.W WStar1.W
  have hE1_sz : E1.size = shape.ipaKeySize :=
    extractVec3_fst_size shape.ipaKeySize r0 r1 r2 WStar0.E WStar1.E WStar2.E
  have hT_sz : T.size = shape.ipaKeySize :=
    extractVec3_snd_fst_size shape.ipaKeySize r0 r1 r2 WStar0.E WStar1.E WStar2.E
  have hE2_sz : E2.size = shape.ipaKeySize :=
    extractVec3_snd_snd_size shape.ipaKeySize r0 r1 r2 WStar0.E WStar1.E WStar2.E
  have hW_eq0 : vecAddScaled W1_W W2_W r0 = WStar0.W := extractVec2_eval0 h01 hW0_sz
  have hW_eq1 : vecAddScaled W1_W W2_W r1 = WStar1.W := extractVec2_eval1 h01 hW1s_sz
  have hE_eq0 : vecAddScaled (vecAddScaled E1 T r0) E2 (r0 * r0) = WStar0.E :=
    extractVec3_eval0 h01 h02 h12 hE0_sz
  have hE_eq1 : vecAddScaled (vecAddScaled E1 T r1) E2 (r1 * r1) = WStar1.E :=
    extractVec3_eval1 h01 h02 h12 hE1s_sz
  have hE_eq2 : vecAddScaled (vecAddScaled E1 T r2) E2 (r2 * r2) = WStar2.E :=
    extractVec3_eval2 h01 h02 h12 hE2s_sz
  have hcommW_lin : ∀ {r : F} {Wr : Array F} {rWr : F} {UStar : Inst},
      vecAddScaled W1_W W2_W r = Wr → rW1 + r * rW2 = rWr →
      b.ops.instCommW UStar = b.commitBlindedAffine ck Wr rWr →
      b.toMathlib (b.ops.instCommW UStar) =
        b.toMathlib (b.commitBlindedAffine ck W1_W rW1) +
          (FieldModel.toNat r) • b.toMathlib (b.commitBlindedAffine ck W2_W rW2) := by
    intro r Wr rWr UStar hWv hrWv hcv
    rw [hcv, ← hWv, ← hrWv]
    exact b.commit_vecAddScaled hPed rW1 rW2 r (hW1_sz.trans hW2_sz.symm) (hW1_sz ▸ hck)
  have hWext := pedersen_extract_two_challenges_rnifs (b.point_order hPed) h01
    (hcw0.symm.trans (hcommW_lin hW_eq0 (vdm2Coeff_eval0 h01 WStar0.rW WStar1.rW) hcW0))
    (hcw1.symm.trans (hcommW_lin hW_eq1 (vdm2Coeff_eval1 h01 WStar0.rW WStar1.rW) hcW1))
  have hcU1W : b.ops.instCommW U1 = b.commitBlindedAffine ck W1_W rW1 :=
    b.toMathlib_injective hpW1 (b.commit_isOnCurve hPed _ _ (hW1_sz ▸ hck)) hWext.1
  have hcU2W : b.ops.instCommW U2 = b.commitBlindedAffine ck W2_W rW2 :=
    b.toMathlib_injective hpW2 (b.commit_isOnCurve hPed _ _ (hW2_sz ▸ hck)) hWext.2
  have hcommE_quad : ∀ {r : F} {Er : Array F} {rEr : F} {UStar : Inst},
      vecAddScaled (vecAddScaled E1 T r) E2 (r * r) = Er →
      rE1 + r * rT + (r * r) * rE2 = rEr →
      b.ops.instCommE UStar = b.commitBlindedAffine ck Er rEr →
      b.toMathlib (b.ops.instCommE UStar) =
        b.toMathlib (b.commitBlindedAffine ck E1 rE1) +
          (FieldModel.toNat r) • b.toMathlib (b.commitBlindedAffine ck T rT) +
          (FieldModel.toNat (r * r)) • b.toMathlib (b.commitBlindedAffine ck E2 rE2) := by
    intro r Er rEr UStar hEv hrEv hcv
    rw [hcv, ← hEv, ← hrEv]
    have hE1T_sz : (vecAddScaled E1 T r).size = E2.size := by
      rw [vecAddScaled_size, hE1_sz, hT_sz, max_self, hE2_sz]
    rw [b.commit_vecAddScaled hPed (rE1 + r * rT) rE2 (r * r) hE1T_sz (hE1T_sz ▸ hE2_sz ▸ hck)]
    rw [b.commit_vecAddScaled hPed rE1 rT r (hE1_sz.trans hT_sz.symm) (hE1_sz ▸ hck)]
  have hEext := pedersen_extract_three_challenges_rnifs (b.point_order hPed) h01 h02 h12
    (hce0.symm.trans (hcommE_quad hE_eq0
      (vdm3Coeff_eval0 h01 h02 h12 WStar0.rE WStar1.rE WStar2.rE) hcE0))
    (hce1.symm.trans (hcommE_quad hE_eq1
      (vdm3Coeff_eval1 h01 h02 h12 WStar0.rE WStar1.rE WStar2.rE) hcE1))
    (hce2.symm.trans (hcommE_quad hE_eq2
      (vdm3Coeff_eval2 h01 h02 h12 WStar0.rE WStar1.rE WStar2.rE) hcE2))
  have hcU1E : b.ops.instCommE U1 = b.commitBlindedAffine ck E1 rE1 :=
    b.toMathlib_injective hpE1 (b.commit_isOnCurve hPed _ _ (hE1_sz ▸ hck)) hEext.1
  have hcCommT : commT = b.commitBlindedAffine ck T rT :=
    b.toMathlib_injective hpT (b.commit_isOnCurve hPed _ _ (hT_sz ▸ hck)) hEext.2.1
  have hcU2E : b.ops.instCommE U2 = b.commitBlindedAffine ck E2 rE2 :=
    b.toMathlib_injective hpE2 (b.commit_isOnCurve hPed _ _ (hE2_sz ▸ hck)) hEext.2.2
  open Classical in
  by_cases hAgree : (vecAddScaled W1_W W2_W r2, rW1 + r2 * rW2) = (WStar2.W, WStar2.rW)
  · have hW_eq2 : vecAddScaled W1_W W2_W r2 = WStar2.W := congrArg Prod.fst hAgree
    have hAuxK : shape.numAux ≤ shape.ipaKeySize := shape.numAux_le_ipaKeySize
    have hConsK : shape.numCons ≤ shape.ipaKeySize := shape.numCons_le_ipaKeySize
    have hExtSz : ∀ {a : Array F} {m : Nat}, a.size = shape.ipaKeySize → m ≤ shape.ipaKeySize →
        (a.extract 0 m).size = m := fun hsz hle => by
      rw [Array.size_extract, hsz, Nat.min_eq_left hle, Nat.sub_zero]
    have hW1_ext : (W1_W.extract 0 shape.numAux).size = shape.numAux := hExtSz hW1_sz hAuxK
    have hW2_ext : (W2_W.extract 0 shape.numAux).size = shape.numAux := hExtSz hW2_sz hAuxK
    have hE1_ext : (E1.extract 0 shape.numCons).size = shape.numCons := hExtSz hE1_sz hConsK
    have hT_ext : (T.extract 0 shape.numCons).size = shape.numCons := hExtSz hT_sz hConsK
    have hE2_ext : (E2.extract 0 shape.numCons).size = shape.numCons := hExtSz hE2_sz hConsK
    have hW_ext_eq : ∀ {r : F} {Wr : Array F}, vecAddScaled W1_W W2_W r = Wr →
        vecAddScaled (W1_W.extract 0 shape.numAux) (W2_W.extract 0 shape.numAux) r =
          Wr.extract 0 shape.numAux := by
      intro r Wr hEq
      rw [← hEq, vecAddScaled_extract_zero W1_W W2_W r (hW1_sz ▸ hAuxK) (hW2_sz ▸ hAuxK)]
    have hE_ext_eq : ∀ {r : F} {Er : Array F},
        vecAddScaled (vecAddScaled E1 T r) E2 (r * r) = Er →
        vecAddScaled (vecAddScaled (E1.extract 0 shape.numCons) (T.extract 0 shape.numCons) r)
          (E2.extract 0 shape.numCons) (r * r) = Er.extract 0 shape.numCons := by
      intro r Er hEq
      have hE1T_ge : shape.numCons ≤ (vecAddScaled E1 T r).size := by
        rw [vecAddScaled_size, hE1_sz, hT_sz, max_self]; exact hConsK
      rw [← hEq, vecAddScaled_extract_zero (vecAddScaled E1 T r) E2 (r * r) hE1T_ge (hE2_sz ▸ hConsK),
        vecAddScaled_extract_zero E1 T r (hE1_sz ▸ hConsK) (hT_sz ▸ hConsK)]
    have hsC0 : shape.SatRelaxedConstraints
        (vecAddScaled (W1_W.extract 0 shape.numAux) (W2_W.extract 0 shape.numAux) r0)
        (vecAddScaled (vecAddScaled (E1.extract 0 shape.numCons) (T.extract 0 shape.numCons) r0)
          (E2.extract 0 shape.numCons) (r0 * r0))
        (b.ops.instU U1 + r0 * b.ops.instU U2)
        (vecAddScaled (b.ops.instX U1) (b.ops.instX U2) r0) := by
      rw [hW_ext_eq hW_eq0, hE_ext_eq hE_eq0, ← hu0, ← hx0]; exact hsatC0
    have hsC1 : shape.SatRelaxedConstraints
        (vecAddScaled (W1_W.extract 0 shape.numAux) (W2_W.extract 0 shape.numAux) r1)
        (vecAddScaled (vecAddScaled (E1.extract 0 shape.numCons) (T.extract 0 shape.numCons) r1)
          (E2.extract 0 shape.numCons) (r1 * r1))
        (b.ops.instU U1 + r1 * b.ops.instU U2)
        (vecAddScaled (b.ops.instX U1) (b.ops.instX U2) r1) := by
      rw [hW_ext_eq hW_eq1, hE_ext_eq hE_eq1, ← hu1, ← hx1]; exact hsatC1
    have hsC2 : shape.SatRelaxedConstraints
        (vecAddScaled (W1_W.extract 0 shape.numAux) (W2_W.extract 0 shape.numAux) r2)
        (vecAddScaled (vecAddScaled (E1.extract 0 shape.numCons) (T.extract 0 shape.numCons) r2)
          (E2.extract 0 shape.numCons) (r2 * r2))
        (b.ops.instU U1 + r2 * b.ops.instU U2)
        (vecAddScaled (b.ops.instX U1) (b.ops.instX U2) r2) := by
      rw [hW_ext_eq hW_eq2, hE_ext_eq hE_eq2, ← hu2, ← hx2]; exact hsatC2
    obtain ⟨hsatU1, hsatU2, hTeq⟩ :=
      satRelaxedConstraints_extract_three_challenges shape
        hW1_ext hW2_ext hE1_ext hT_ext hE2_ext hX1 hX2 h01 h02 h12 hsC0 hsC1 hsC2
    let W1 : RelaxedR1CSWitness F := { W := W1_W, E := E1, rW := rW1, rE := rE1 }
    let W2 : RelaxedR1CSWitness F := { W := W2_W, E := E2, rW := rW2, rE := rE2 }
    exact Sum.inl ⟨(W1, W2, T, rT),
      ⟨hck, hW1_sz, hE1_sz, hsatU1, hcU1W, hcU1E⟩,
      ⟨hck, hW2_sz, hE2_sz, hsatU2, hcU2W, hcU2E⟩,
      hT_sz, hTeq, hcCommT⟩
  · have hsz : (vecAddScaled W1_W W2_W r2).size = WStar2.W.size := by
      rw [vecAddScaled_size, hW1_sz, hW2_sz, max_self, hW2s_sz]
    have hle : (vecAddScaled W1_W W2_W r2).size ≤ b.ops.ckGensSize ck := by
      rw [hsz, hW2s_sz]; exact hck
    have heqC : b.commitBlindedAffine ck (vecAddScaled W1_W W2_W r2) (rW1 + r2 * rW2) =
        b.commitBlindedAffine ck WStar2.W WStar2.rW := by
      apply b.toMathlib_injective
        (b.commit_isOnCurve hPed _ _ hle)
        (b.commit_isOnCurve hPed _ _ (hW2s_sz ▸ hck))
      rw [b.commit_vecAddScaled hPed rW1 rW2 r2 (hW1_sz.trans hW2_sz.symm) (hW1_sz ▸ hck),
        ← hcU1W, ← hcU2W, ← hcw2, hcW2]
    exact Sum.inr ⟨(vecAddScaled W1_W W2_W r2, rW1 + r2 * rW2, WStar2.W, WStar2.rW),
      hsz, hle, hAgree, heqC⟩

private theorem core_extract_of_three_challenges_padded_folded
    {F Point Jac Params Inst Curve : Type} [FieldModel F] [AddCommGroup Curve]
    (b : CoreBridge F Point Jac Params Inst Curve)
    {ck : Params} (hPed : b.isPedersenHom ck) (shape : R1CSShape F)
    {U1 U2 : Inst} {W1 W2 : RelaxedR1CSWitness F} {T : Array F} {commT : Point} {rT r0 r1 r2 : F}
    (hpW1 : b.ops.affineIsOnCurve (b.ops.instCommW U1) = true)
    (hpE1 : b.ops.affineIsOnCurve (b.ops.instCommE U1) = true)
    (hpW2 : b.ops.affineIsOnCurve (b.ops.instCommW U2) = true)
    (hpE2 : b.ops.affineIsOnCurve (b.ops.instCommE U2) = true)
    (hpT : b.ops.affineIsOnCurve commT = true)
    (hW1 : W1.W.size = shape.ipaKeySize) (hW2 : W2.W.size = shape.ipaKeySize)
    (hE1 : W1.E.size = shape.ipaKeySize) (hT : T.size = shape.ipaKeySize)
    (hE2 : W2.E.size = shape.ipaKeySize)
    (hX1 : (b.ops.instX U1).size = shape.numPub) (hX2 : (b.ops.instX U2).size = shape.numPub)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (hsat0 : b.isSatRelaxedPadded shape ck (RelaxedNIFSCore.foldInstance b.ops U1 U2 commT r0)
      (RelaxedNIFSCore.foldWitness W1 W2 T rT r0))
    (hsat1 : b.isSatRelaxedPadded shape ck (RelaxedNIFSCore.foldInstance b.ops U1 U2 commT r1)
      (RelaxedNIFSCore.foldWitness W1 W2 T rT r1))
    (hsat2 : b.isSatRelaxedPadded shape ck (RelaxedNIFSCore.foldInstance b.ops U1 U2 commT r2)
      (RelaxedNIFSCore.foldWitness W1 W2 T rT r2)) :
    b.isSatRelaxedPadded shape ck U1 W1 ∧
    b.isSatRelaxedPadded shape ck U2 W2 ∧
    T.extract 0 shape.numCons =
      computeCrossTermGeneral shape (b.ops.instU U1) (b.ops.instU U2)
        (R1CSShape.assembleRelaxed (W1.W.extract 0 shape.numAux) (b.ops.instU U1) (b.ops.instX U1))
        (R1CSShape.assembleRelaxed (W2.W.extract 0 shape.numAux) (b.ops.instU U2) (b.ops.instX U2)) ∧
    commT = b.commitBlindedAffine ck T rT := by
  obtain ⟨hck, _, _, hsatC0, hcW0, hcE0⟩ := hsat0
  obtain ⟨_, _, _, hsatC1, hcW1, hcE1⟩ := hsat1
  obtain ⟨_, _, _, hsatC2, _, hcE2⟩ := hsat2
  rw [core_foldWitness_eq] at hsatC0 hsatC1 hsatC2 hcW0 hcE0 hcW1 hcE1 hcE2
  obtain ⟨_, _, hu0, hx0, hcw0, hce0⟩ := core_foldInstance_spec b U1 U2 commT r0 hpW1 hpE1 hpW2 hpE2 hpT
  obtain ⟨_, _, hu1, hx1, hcw1, hce1⟩ := core_foldInstance_spec b U1 U2 commT r1 hpW1 hpE1 hpW2 hpE2 hpT
  obtain ⟨_, _, hu2, hx2, hcw2, hce2⟩ := core_foldInstance_spec b U1 U2 commT r2 hpW1 hpE1 hpW2 hpE2 hpT
  have hAuxK : shape.numAux ≤ shape.ipaKeySize := shape.numAux_le_ipaKeySize
  have hConsK : shape.numCons ≤ shape.ipaKeySize := shape.numCons_le_ipaKeySize
  have hW1_ext : (W1.W.extract 0 shape.numAux).size = shape.numAux := by
    simp only [Array.size_extract, hW1]; omega
  have hW2_ext : (W2.W.extract 0 shape.numAux).size = shape.numAux := by
    simp only [Array.size_extract, hW2]; omega
  have hE1_ext : (W1.E.extract 0 shape.numCons).size = shape.numCons := by
    simp only [Array.size_extract, hE1]; omega
  have hT_ext : (T.extract 0 shape.numCons).size = shape.numCons := by
    simp only [Array.size_extract, hT]; omega
  have hE2_ext : (W2.E.extract 0 shape.numCons).size = shape.numCons := by
    simp only [Array.size_extract, hE2]; omega
  have hE1T_ge : ∀ r : F, shape.numCons ≤ (vecAddScaled W1.E T r).size := fun r => by
    rw [vecAddScaled_size, hE1, hT, max_self]; exact hConsK
  rw [hu0, hx0, vecAddScaled_extract_zero W1.W W2.W r0 (hW1 ▸ hAuxK) (hW2 ▸ hAuxK),
    vecAddScaled_extract_zero (vecAddScaled W1.E T r0) W2.E (r0 * r0) (hE1T_ge r0) (hE2 ▸ hConsK),
    vecAddScaled_extract_zero W1.E T r0 (hE1 ▸ hConsK) (hT ▸ hConsK)] at hsatC0
  rw [hu1, hx1, vecAddScaled_extract_zero W1.W W2.W r1 (hW1 ▸ hAuxK) (hW2 ▸ hAuxK),
    vecAddScaled_extract_zero (vecAddScaled W1.E T r1) W2.E (r1 * r1) (hE1T_ge r1) (hE2 ▸ hConsK),
    vecAddScaled_extract_zero W1.E T r1 (hE1 ▸ hConsK) (hT ▸ hConsK)] at hsatC1
  rw [hu2, hx2, vecAddScaled_extract_zero W1.W W2.W r2 (hW1 ▸ hAuxK) (hW2 ▸ hAuxK),
    vecAddScaled_extract_zero (vecAddScaled W1.E T r2) W2.E (r2 * r2) (hE1T_ge r2) (hE2 ▸ hConsK),
    vecAddScaled_extract_zero W1.E T r2 (hE1 ▸ hConsK) (hT ▸ hConsK)] at hsatC2
  obtain ⟨hsatU1, hsatU2, hTeq⟩ :=
    satRelaxedConstraints_extract_three_challenges shape
      hW1_ext hW2_ext hE1_ext hT_ext hE2_ext hX1 hX2 h01 h02 h12 hsatC0 hsatC1 hsatC2
  have hW0_eq : b.toMathlib (b.ops.instCommW U1) +
        (FieldModel.toNat r0) • b.toMathlib (b.ops.instCommW U2) =
      b.toMathlib (b.commitBlindedAffine ck W1.W W1.rW) +
        (FieldModel.toNat r0) • b.toMathlib (b.commitBlindedAffine ck W2.W W2.rW) := by
    rw [← hcw0, hcW0]
    exact b.commit_vecAddScaled hPed W1.rW W2.rW r0 (hW1.trans hW2.symm) (hW1 ▸ hck)
  have hW1_eq : b.toMathlib (b.ops.instCommW U1) +
        (FieldModel.toNat r1) • b.toMathlib (b.ops.instCommW U2) =
      b.toMathlib (b.commitBlindedAffine ck W1.W W1.rW) +
        (FieldModel.toNat r1) • b.toMathlib (b.commitBlindedAffine ck W2.W W2.rW) := by
    rw [← hcw1, hcW1]
    exact b.commit_vecAddScaled hPed W1.rW W2.rW r1 (hW1.trans hW2.symm) (hW1 ▸ hck)
  have hWext := pedersen_extract_two_challenges_rnifs (b.point_order hPed) h01 hW0_eq hW1_eq
  have hcU1W : b.ops.instCommW U1 = b.commitBlindedAffine ck W1.W W1.rW :=
    b.toMathlib_injective hpW1 (b.commit_isOnCurve hPed _ _ (hW1 ▸ hck)) hWext.1
  have hcU2W : b.ops.instCommW U2 = b.commitBlindedAffine ck W2.W W2.rW :=
    b.toMathlib_injective hpW2 (b.commit_isOnCurve hPed _ _ (hW2 ▸ hck)) hWext.2
  have hcommE_quad : ∀ {r : F} {UStar : Inst},
      b.ops.instCommE UStar =
        b.commitBlindedAffine ck (vecAddScaled (vecAddScaled W1.E T r) W2.E (r * r))
          (W1.rE + r * rT + (r * r) * W2.rE) →
      b.toMathlib (b.ops.instCommE UStar) =
        b.toMathlib (b.commitBlindedAffine ck W1.E W1.rE) +
          (FieldModel.toNat r) • b.toMathlib (b.commitBlindedAffine ck T rT) +
          (FieldModel.toNat (r * r)) • b.toMathlib (b.commitBlindedAffine ck W2.E W2.rE) := by
    intro r UStar hcv
    rw [hcv]
    have hE1T_sz : (vecAddScaled W1.E T r).size = W2.E.size := by
      rw [vecAddScaled_size, hE1, hT, max_self, hE2]
    rw [b.commit_vecAddScaled hPed (W1.rE + r * rT) W2.rE (r * r) hE1T_sz (hE1T_sz ▸ hE2 ▸ hck)]
    rw [b.commit_vecAddScaled hPed W1.rE rT r (hE1.trans hT.symm) (hE1 ▸ hck)]
  have hEext := pedersen_extract_three_challenges_rnifs (b.point_order hPed) h01 h02 h12
    (hce0.symm.trans (hcommE_quad hcE0))
    (hce1.symm.trans (hcommE_quad hcE1))
    (hce2.symm.trans (hcommE_quad hcE2))
  have hcU1E : b.ops.instCommE U1 = b.commitBlindedAffine ck W1.E W1.rE :=
    b.toMathlib_injective hpE1 (b.commit_isOnCurve hPed _ _ (hE1 ▸ hck)) hEext.1
  have hcCommT : commT = b.commitBlindedAffine ck T rT :=
    b.toMathlib_injective hpT (b.commit_isOnCurve hPed _ _ (hT ▸ hck)) hEext.2.1
  have hcU2E : b.ops.instCommE U2 = b.commitBlindedAffine ck W2.E W2.rE :=
    b.toMathlib_injective hpE2 (b.commit_isOnCurve hPed _ _ (hE2 ▸ hck)) hEext.2.2
  exact ⟨⟨hck, hW1, hE1, hsatU1, hcU1W, hcU1E⟩,
    ⟨hck, hW2, hE2, hsatU2, hcU2W, hcU2E⟩, hTeq, hcCommT⟩

end CoreBridge

/-! ## Section 4: Pallas-Committed General `RelaxedNIFS` (`VestaFp`, `Lurk.Pallas`) -/

namespace Pallas

/-! ### Item 1: Unboxed Parallel `computeCrossTermGeneralFast` & `computeRandE` Equivalence -/

private theorem evalRowDualVesta_or_zero (m : Array (Row VestaFp)) (z1 z2 : Array VestaFp)
    (i : Nat) :
    (if ha : i < m.size then
        evalRowDualVestaLoop m[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
      else (VestaFp.zero, VestaFp.zero)) =
      ((m.getD i #[]).eval z1, (m.getD i #[]).eval z2) := by
  by_cases h : i < m.size
  · simp only [h, ↓reduceDIte, getD_of_lt_rnifs _ _ h, evalRowDualVestaLoop_zero_eq_eval]
  · simp only [h, ↓reduceDIte, getD_of_ge_rnifs _ _ (Nat.le_of_not_lt h)]
    have h01 : Row.eval (#[] : Row VestaFp) z1 = 0 := by rw [Row.eval_eq_list]; rfl
    have h02 : Row.eval (#[] : Row VestaFp) z2 = 0 := by rw [Row.eval_eq_list]; rfl
    rw [h01, h02]
    rfl

private theorem evalRowVesta_or_zero (m : Array (Row VestaFp)) (z : Array VestaFp) (i : Nat) :
    (if ha : i < m.size then
        evalRowVestaLoop m[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero) =
      (m.getD i #[]).eval z := by
  by_cases h : i < m.size
  · simp only [h, ↓reduceDIte, getD_of_lt_rnifs _ _ h, evalRowVestaLoop_zero_eq_eval]
  · simp only [h, ↓reduceDIte, getD_of_ge_rnifs _ _ (Nat.le_of_not_lt h)]
    exact (by rw [Row.eval_eq_list]; rfl : Row.eval (#[] : Row VestaFp) z = 0).symm

/-- `Pallas.computeCrossTermGeneralFast` agrees identically with `computeCrossTermGeneral`. -/
theorem computeCrossTermGeneralFast_eq (shape : R1CSShape VestaFp) (u1 u2 : VestaFp)
    (z1 z2 : Array VestaFp) :
    computeCrossTermGeneralFast shape u1 u2 z1 z2 = computeCrossTermGeneral shape u1 u2 z1 z2 := by
  unfold computeCrossTermGeneralFast
  exact parallelRows_crossTerm_congr shape u1 u2 z1 z2 _ _ _
    (evalRowDualVesta_or_zero shape.r1cs.a z1 z2)
    (evalRowDualVesta_or_zero shape.r1cs.b z1 z2)
    (evalRowDualVesta_or_zero shape.r1cs.c z1 z2)

theorem computeCrossTermGeneralFast_toList (shape : R1CSShape VestaFp) (u1 u2 : VestaFp)
    (z1 z2 : Array VestaFp) :
    (computeCrossTermGeneralFast shape u1 u2 z1 z2).toList =
      (List.range' 0 shape.numCons).map (shape.CrossTermAt u1 u2 z1 z2) := by
  rw [computeCrossTermGeneralFast_eq, computeCrossTermGeneral_toList]

@[simp] theorem computeCrossTermGeneralFast_size (shape : R1CSShape VestaFp) (u1 u2 : VestaFp)
    (z1 z2 : Array VestaFp) :
    (computeCrossTermGeneralFast shape u1 u2 z1 z2).size = shape.numCons := by
  rw [computeCrossTermGeneralFast_eq, computeCrossTermGeneral_size]

theorem computeCrossTermGeneralFast_getElem (shape : R1CSShape VestaFp) (u1 u2 : VestaFp)
    (z1 z2 : Array VestaFp) {i : Nat}
    (hi : i < (computeCrossTermGeneralFast shape u1 u2 z1 z2).size) :
    (computeCrossTermGeneralFast shape u1 u2 z1 z2)[i] = shape.CrossTermAt u1 u2 z1 z2 i := by
  have h1 : (computeCrossTermGeneralFast shape u1 u2 z1 z2)[i] =
      (computeCrossTermGeneral shape u1 u2 z1 z2)[i]'(by
        simpa [computeCrossTermGeneralFast_eq] using hi) := by
    simp only [computeCrossTermGeneralFast_eq]
  rw [h1, computeCrossTermGeneral_getElem]

/-- `Pallas.computeRandE` agrees identically with the algebraic `Row.eval` specification
`E[i] = (A z)[i] * (B z)[i] - u * (C z)[i]`. -/
theorem computeRandE_eq (shape : R1CSShape VestaFp) (u : VestaFp) (z : Array VestaFp) :
    computeRandE shape u z =
      Array.ofFn fun i : Fin shape.numCons =>
        (shape.r1cs.a.getD i.val #[]).eval z * (shape.r1cs.b.getD i.val #[]).eval z -
          u * (shape.r1cs.c.getD i.val #[]).eval z := by
  unfold computeRandE
  exact parallelRows_randE_congr shape u z _ _ _
    (evalRowVesta_or_zero shape.r1cs.a z)
    (evalRowVesta_or_zero shape.r1cs.b z)
    (evalRowVesta_or_zero shape.r1cs.c z)

theorem computeRandE_toList (shape : R1CSShape VestaFp) (u : VestaFp) (z : Array VestaFp) :
    (computeRandE shape u z).toList = (List.range' 0 shape.numCons).map (shape.RandEAt u z) := by
  rw [computeRandE_eq, Array.toList_ofFn]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]
    rfl

@[simp] theorem computeRandE_size (shape : R1CSShape VestaFp) (u : VestaFp) (z : Array VestaFp) :
    (computeRandE shape u z).size = shape.numCons := by
  rw [computeRandE_eq, Array.size_ofFn]

theorem computeRandE_getElem (shape : R1CSShape VestaFp) (u : VestaFp) (z : Array VestaFp)
    {i : Nat} (hi : i < (computeRandE shape u z).size) :
    (computeRandE shape u z)[i] = shape.RandEAt u z i := by
  simp only [computeRandE_eq, Array.getElem_ofFn]
  rfl

private noncomputable def pallasBridge :
    CoreBridge VestaFp Lurk.Pallas.Affine Lurk.Pallas.Jacobian
      Lurk.Pallas.GeneratorParams RelaxedR1CSInstance PallasCurve where
  prefix_ := "Pallas"
  ops := relaxedNIFSOps
  isSatRelaxed := Pallas.isSatRelaxed
  commitBlindedAffine := Lurk.Pallas.commitBlindedAffine
  toMathlib := Pallas.toMathlib
  jacToMathlib := fun j => if h : j.isOnCurve = true then j.toWeierstrass h else 0
  jacOnCurve := Lurk.Pallas.Jacobian.isOnCurve
  isPedersenHom := Pallas.PedersenHomomorphic
  point_order := fun hPed P => hPed.order_dvd P
  inst_ext := by
    intro a b hcW hcE hu hx
    cases a; cases b; cases hcW; cases hcE; cases hu; cases hx; rfl
  instCommW_mk := fun _ _ _ _ => rfl
  instCommE_mk := fun _ _ _ _ => rfl
  instU_mk := fun _ _ _ _ => rfl
  instX_mk := fun _ _ _ _ => rfl
  toMathlib_injective := Pallas.toMathlib_injective
  isOnCurve_ofAffine := by
    intro p hp
    have hj := Lurk.Pallas.Jacobian.isOnCurve_ofAffine hp
    refine ⟨hj, Lurk.Pallas.Jacobian.toAffine_ofAffine hp, ?_⟩
    simp only [relaxedNIFSOps, hj, ↓reduceDIte, Pallas.toMathlib_eq_toWeierstrass hp,
      Lurk.Pallas.Jacobian.toWeierstrass_ofAffine p hp]
  isOnCurve_scalarMul := by
    intro p hp r
    have hj := Lurk.Pallas.Affine.isOnCurve_scalarMul hp r
    refine ⟨hj, ?_⟩
    simp only [relaxedNIFSOps, hj, ↓reduceDIte, Pallas.toMathlib_eq_toWeierstrass hp,
      Lurk.Pallas.Affine.toWeierstrass_scalarMul hp r]
    rfl
  isOnCurve_jacAdd := by
    intro j1 j2 h1 h2
    have hj := Lurk.Pallas.Jacobian.isOnCurve_add h1 h2
    refine ⟨hj, ?_⟩
    simp only [relaxedNIFSOps, hj, h1, h2, ↓reduceDIte, Lurk.Pallas.Jacobian.toWeierstrass_add h1 h2]
  isOnCurve_toAffine := by
    intro j hj
    have ha := Lurk.Pallas.Jacobian.isOnCurve_toAffine hj
    refine ⟨ha, ?_⟩
    simp only [relaxedNIFSOps, hj, ↓reduceDIte, Pallas.toMathlib_eq_toWeierstrass ha]
    rfl
  batchToAffine_size := Lurk.Pallas.batchToAffine_size
  batchToAffine_getElem := fun js i hi =>
    Lurk.Pallas.batchToAffine_getElem js i (by simpa [Lurk.Pallas.batchToAffine_size] using hi)
  commitChecked_iff := Pallas.commitBlindedAffineChecked_eq_ok_iff
  commit_isOnCurve := fun hPed => hPed.commitBlindedAffine_isOnCurve
  commit_vecAddScaled := fun hPed _ _ r1 r2 s hsz hle =>
    Pallas.commitBlindedAffine_vecAddScaled_toMathlib hPed r1 r2 s hsz hle
  commit_all_zero := by
    intro ck hPed v r hle hz
    dsimp only [relaxedNIFSOps]
    rw [Pallas.commitBlindedAffine_all_zero hPed r hle (by simpa using hz)]
    by_cases hr : r = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (beq_iff_eq.mpr hr)), hr]
      apply Pallas.toMathlib_injective Pallas.isOnCurve_inf
        (hPed.scalarMul_isOnCurve ck.h 0 hPed.h_onCurve)
      rw [Pallas.toMathlib_inf, hPed.scalarMul_toMathlib ck.h 0 hPed.h_onCurve]
      have hz0 : (0 : VestaFp).toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
      change 0 = (0 : VestaFp).toNat • Pallas.toMathlib ck.h
      rw [hz0, zero_nsmul]
    · have hrb : (r == 0) = false := beq_false_of_ne hr
      simp only [hrb, Bool.false_eq_true, ↓reduceIte]
  computeCrossTermFast_eq := computeCrossTermGeneralFast_eq
  computeRandE_eq := computeRandE_eq
  squeezeNonZero_ne_zero := squeezeNonZeroVesta_ne_zero_rnifs
  isSatRelaxed_iff := fun hPed => Pallas.isSatRelaxed_eq_true_iff hPed
  isSatRelaxed_default := fun hPed => Pallas.isSatRelaxed_default hPed

/-! ### Item 2: `Pallas.sampleRandomSatisfyingRelaxed` Completeness -/

/-- Exact iff characterization of `Pallas.sampleRandomSatisfyingRelaxed`. -/
theorem sampleRandomSatisfyingRelaxed_eq_ok_iff (shape : R1CSShape VestaFp)
    (ck : Lurk.Pallas.GeneratorParams) (rnd : RandomRelaxedSeed VestaFp)
    (res : RelaxedR1CSInstance × RelaxedR1CSWitness VestaFp) :
    sampleRandomSatisfyingRelaxed shape ck rnd = .ok res ↔
      shape.isWellFormed = true ∧
      shape.minGenerators ≤ ck.gens.size ∧
      ((rnd.W.isEmpty = true ∧ rnd.x.isEmpty = true ∧ rnd.u = 0 ∧ rnd.rW = 0 ∧ rnd.rE = 0 ∧
          rnd.rT = 0) ∨
       (rnd.W.size = shape.numAux ∧ rnd.x.size = shape.numPub)) ∧
      res =
        (if (rnd.W.isEmpty && rnd.x.isEmpty && rnd.u == 0 && rnd.rW == 0 && rnd.rE == 0 &&
              rnd.rT == 0) ||
            (rnd.W.size == shape.numAux && rnd.x.size == shape.numPub && rnd.u == 0 &&
              rnd.rW == 0 && rnd.rE == 0 && rnd.W.all (· == 0) && rnd.x.all (· == 0)) then
          (RelaxedR1CSInstance.default shape.numPub, RelaxedR1CSWitness.default shape)
        else
          let zRand := R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x
          let eRand := computeRandE shape rnd.u zRand
          ({ commW := Lurk.Pallas.commitBlindedAffine ck rnd.W rnd.rW
             commE := Lurk.Pallas.commitBlindedAffine ck eRand rnd.rE
             u := rnd.u
             x := rnd.x },
           { W := rnd.W, E := eRand, rW := rnd.rW, rE := rnd.rE })) :=
  core_sampleRandomSatisfyingRelaxed_eq_ok_iff pallasBridge shape ck rnd res

/-- Completeness of `Pallas.sampleRandomSatisfyingRelaxed` for any sized seed
(`rnd.W.size = shape.numAux` and `rnd.x.size = shape.numPub`). -/
theorem sampleRandomSatisfyingRelaxed_complete {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size)
    (rnd : RandomRelaxedSeed VestaFp)
    (hW : rnd.W.size = shape.numAux) (hX : rnd.x.size = shape.numPub) :
    ∃ (uRand : RelaxedR1CSInstance) (wRand : RelaxedR1CSWitness VestaFp),
      sampleRandomSatisfyingRelaxed shape ck rnd = .ok (uRand, wRand) ∧
      isSatRelaxed shape ck uRand wRand = true :=
  core_sampleRandomSatisfyingRelaxed_complete pallasBridge hPed shape hwf hck rnd hW hX

/-- Completeness of `Pallas.sampleRandomSatisfyingRelaxed` for `RandomRelaxedSeed.zero`. -/
theorem sampleRandomSatisfyingRelaxed_zero_complete {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size) :
    sampleRandomSatisfyingRelaxed shape ck RandomRelaxedSeed.zero =
      .ok (RelaxedR1CSInstance.default shape.numPub, RelaxedR1CSWitness.default shape) ∧
    isSatRelaxed shape ck (RelaxedR1CSInstance.default shape.numPub)
      (RelaxedR1CSWitness.default shape) = true :=
  core_sampleRandomSatisfyingRelaxed_zero_complete pallasBridge hPed shape hwf hck

/-- Concrete-generator completeness of `Pallas.sampleRandomSatisfyingRelaxed` via `PedersenBridge`. -/
theorem sampleRandomSatisfyingRelaxed_complete_of_generators (ck : Lurk.Pallas.GeneratorParams)
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (shape : R1CSShape VestaFp)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size)
    (rnd : RandomRelaxedSeed VestaFp)
    (hW : rnd.W.size = shape.numAux) (hX : rnd.x.size = shape.numPub) :
    ∃ (uRand : RelaxedR1CSInstance) (wRand : RelaxedR1CSWitness VestaFp),
      sampleRandomSatisfyingRelaxed shape ck rnd = .ok (uRand, wRand) ∧
      isSatRelaxed shape ck uRand wRand = true :=
  sampleRandomSatisfyingRelaxed_complete
    (mkPedersenHomomorphic ck hpacked hgens hh hUS hord) shape hwf hck rnd hW hX

/-- Concrete-`Valid` completeness of `Pallas.sampleRandomSatisfyingRelaxed` via `PedersenBridge`. -/
theorem sampleRandomSatisfyingRelaxed_complete_of_valid (ck : Lurk.Pallas.GeneratorParams)
    (hv : ck.Valid)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (shape : R1CSShape VestaFp)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size)
    (rnd : RandomRelaxedSeed VestaFp)
    (hW : rnd.W.size = shape.numAux) (hX : rnd.x.size = shape.numPub) :
    ∃ (uRand : RelaxedR1CSInstance) (wRand : RelaxedR1CSWitness VestaFp),
      sampleRandomSatisfyingRelaxed shape ck rnd = .ok (uRand, wRand) ∧
      isSatRelaxed shape ck uRand wRand = true :=
  sampleRandomSatisfyingRelaxed_complete
    (mkPedersenHomomorphic_of_valid ck hv hUS hord) shape hwf hck rnd hW hX

/-- Explicit constructive Pedersen binding collision predicate for `Lurk.Pallas.commitBlindedAffine ck`:
two distinct `(vector, blinding)` pairs of equal length `≤ ck.gens.size` open to the same point. -/
def PedersenCollision (ck : Lurk.Pallas.GeneratorParams) : Prop :=
  ∃ (v1 : Array VestaFp) (r1 : VestaFp) (v2 : Array VestaFp) (r2 : VestaFp),
    v1.size = v2.size ∧ v1.size ≤ ck.gens.size ∧ (v1, r1) ≠ (v2, r2) ∧
    Lurk.Pallas.commitBlindedAffine ck v1 r1 = Lurk.Pallas.commitBlindedAffine ck v2 r2

namespace RelaxedNIFS

/-! ### Item 3: `Pallas.RelaxedNIFS` Folding, Challenge, Completeness, & Verifier Iff -/

/-- `Pallas.RelaxedNIFS.challenge` always returns a non-zero `VestaFp` scalar. -/
theorem challenge_ne_zero (tr : ByteTranscript) (U1 U2 : RelaxedR1CSInstance)
    (commT : Lurk.Pallas.Affine) :
    (challenge tr U1 U2 commT).1 ≠ 0 := by
  unfold challenge RelaxedNIFSCore.challenge
  dsimp only [relaxedNIFSOps]
  exact squeezeNonZeroVesta_ne_zero_rnifs _ "rnifs_rho"

/-- Unwrapping `Pallas.RelaxedNIFS.foldWitness`. -/
theorem foldWitness_eq (W1 W2 : RelaxedR1CSWitness VestaFp) (T : Array VestaFp)
    (rT rho : VestaFp) :
    foldWitness W1 W2 T rT rho =
      { W := vecAddScaled W1.W W2.W rho
        E := vecAddScaled (vecAddScaled W1.E T rho) W2.E (rho * rho)
        rW := W1.rW + rho * W2.rW
        rE := W1.rE + rho * rT + (rho * rho) * W2.rE } :=
  core_foldWitness_eq W1 W2 T rT rho

/-- Curve-membership and `PallasCurve` homomorphism for `Pallas.RelaxedNIFS.foldInstance`. -/
theorem foldInstance_spec (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Pallas.Affine)
    (rho : VestaFp)
    (hW1 : U1.commW.isOnCurve = true) (hE1 : U1.commE.isOnCurve = true)
    (hW2 : U2.commW.isOnCurve = true) (hE2 : U2.commE.isOnCurve = true)
    (hT : commT.isOnCurve = true) :
    let UStar := foldInstance U1 U2 commT rho
    UStar.commW.isOnCurve = true ∧
    UStar.commE.isOnCurve = true ∧
    UStar.u = U1.u + rho * U2.u ∧
    UStar.x = vecAddScaled U1.x U2.x rho ∧
    toMathlib UStar.commW = toMathlib U1.commW + rho.toNat • toMathlib U2.commW ∧
    toMathlib UStar.commE =
      toMathlib U1.commE + rho.toNat • toMathlib commT + (rho * rho).toNat • toMathlib U2.commE :=
  core_foldInstance_spec pallasBridge U1 U2 commT rho hW1 hE1 hW2 hE2 hT

/-- Exact iff characterization of `Pallas.RelaxedNIFS.verify`. -/
theorem verify_eq_ok_iff (tr : ByteTranscript) (U1 : RelaxedR1CSInstance)
    (proof : RelaxedNIFSProof RelaxedR1CSInstance Lurk.Pallas.Affine)
    (res : RelaxedR1CSInstance × ByteTranscript) :
    verify tr U1 proof = .ok res ↔
      U1.commW.isOnCurve = true ∧
      U1.commE.isOnCurve = true ∧
      proof.U2.commW.isOnCurve = true ∧
      proof.U2.commE.isOnCurve = true ∧
      proof.commT.isOnCurve = true ∧
      U1.x.size = proof.U2.x.size ∧
      res =
        (foldInstance U1 proof.U2 proof.commT (challenge tr U1 proof.U2 proof.commT).1,
         (challenge tr U1 proof.U2 proof.commT).2) :=
  core_verify_eq_ok_iff pallasBridge tr U1 proof res

/-- Commitment-homomorphism preservation under `Pallas.RelaxedNIFS.foldInstance` and
`Pallas.RelaxedNIFS.foldWitness`. -/
theorem fold_preserves_commitments {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck)
    {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness VestaFp}
    {T : Array VestaFp} {commT : Lurk.Pallas.Affine} {rT rho : VestaFp}
    (hW : W1.W.size = W2.W.size) (hE1T : W1.E.size = T.size) (hE2T : T.size = W2.E.size)
    (hWle : W1.W.size ≤ ck.gens.size) (hEle : W1.E.size ≤ ck.gens.size)
    (hcW1 : U1.commW = Lurk.Pallas.commitBlindedAffine ck W1.W W1.rW)
    (hcE1 : U1.commE = Lurk.Pallas.commitBlindedAffine ck W1.E W1.rE)
    (hcW2 : U2.commW = Lurk.Pallas.commitBlindedAffine ck W2.W W2.rW)
    (hcE2 : U2.commE = Lurk.Pallas.commitBlindedAffine ck W2.E W2.rE)
    (hcT : commT = Lurk.Pallas.commitBlindedAffine ck T rT) :
    let UStar := foldInstance U1 U2 commT rho
    let WStar := foldWitness W1 W2 T rT rho
    UStar.commW.isOnCurve = true ∧
    UStar.commE.isOnCurve = true ∧
    UStar.commW = Lurk.Pallas.commitBlindedAffine ck WStar.W WStar.rW ∧
    UStar.commE = Lurk.Pallas.commitBlindedAffine ck WStar.E WStar.rE :=
  core_fold_preserves_commitments pallasBridge hPed
    hW hE1T hE2T hWle hEle hcW1 hcE1 hcW2 hcE2 hcT

/-- **Completeness of `Pallas.RelaxedNIFS.prove` & `verify`**:
under `PedersenHomomorphic ck` and two satisfying relaxed pairs `(U1, W1)` and `(U2, W2)`,
`RelaxedNIFS.prove` succeeds, `RelaxedNIFS.verify` accepts the proof returning `(U*, tr')`, and
`Pallas.isSatRelaxed shape ck U* W* = true`. -/
theorem prove_complete {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp) (tr : ByteTranscript)
    {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness VestaFp}
    (h1 : Pallas.isSatRelaxed shape ck U1 W1 = true)
    (h2 : Pallas.isSatRelaxed shape ck U2 W2 = true)
    (rT : VestaFp := 0) :
    ∃ (proof : RelaxedNIFSProof RelaxedR1CSInstance Lurk.Pallas.Affine)
      (uStar : RelaxedR1CSInstance) (wStar : RelaxedR1CSWitness VestaFp) (tr' : ByteTranscript),
      prove shape ck tr U1 W1 U2 W2 rT = .ok (proof, uStar, wStar, tr') ∧
      verify tr U1 proof = .ok (uStar, tr') ∧
      Pallas.isSatRelaxed shape ck uStar wStar = true :=
  core_prove_complete pallasBridge hPed shape tr h1 h2 rT

/-- Concrete-generator completeness of `Pallas.RelaxedNIFS.prove` & `verify` via `PedersenBridge`. -/
theorem prove_complete_of_generators (ck : Lurk.Pallas.GeneratorParams)
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (shape : R1CSShape VestaFp) (tr : ByteTranscript)
    {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness VestaFp}
    (h1 : Pallas.isSatRelaxed shape ck U1 W1 = true)
    (h2 : Pallas.isSatRelaxed shape ck U2 W2 = true)
    (rT : VestaFp := 0) :
    ∃ (proof : RelaxedNIFSProof RelaxedR1CSInstance Lurk.Pallas.Affine)
      (uStar : RelaxedR1CSInstance) (wStar : RelaxedR1CSWitness VestaFp) (tr' : ByteTranscript),
      prove shape ck tr U1 W1 U2 W2 rT = .ok (proof, uStar, wStar, tr') ∧
      verify tr U1 proof = .ok (uStar, tr') ∧
      Pallas.isSatRelaxed shape ck uStar wStar = true :=
  prove_complete (mkPedersenHomomorphic ck hpacked hgens hh hUS hord) shape tr h1 h2 rT

/-- Concrete-`Valid` completeness of `Pallas.RelaxedNIFS.prove` & `verify` via `PedersenBridge`. -/
theorem prove_complete_of_valid (ck : Lurk.Pallas.GeneratorParams)
    (hv : ck.Valid)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (shape : R1CSShape VestaFp) (tr : ByteTranscript)
    {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness VestaFp}
    (h1 : Pallas.isSatRelaxed shape ck U1 W1 = true)
    (h2 : Pallas.isSatRelaxed shape ck U2 W2 = true)
    (rT : VestaFp := 0) :
    ∃ (proof : RelaxedNIFSProof RelaxedR1CSInstance Lurk.Pallas.Affine)
      (uStar : RelaxedR1CSInstance) (wStar : RelaxedR1CSWitness VestaFp) (tr' : ByteTranscript),
      prove shape ck tr U1 W1 U2 W2 rT = .ok (proof, uStar, wStar, tr') ∧
      verify tr U1 proof = .ok (uStar, tr') ∧
      Pallas.isSatRelaxed shape ck uStar wStar = true :=
  prove_complete (mkPedersenHomomorphic_of_valid ck hv hUS hord) shape tr h1 h2 rT

/-! ### Item 4: `Pallas.RelaxedNIFS` 3-Challenge Vandermonde Extraction -/

/-- Constructive outcome of 3-challenge `Pallas.RelaxedNIFS` extraction: either valid extracted
witnesses `(W1, W2)` and cross-term `(T, rT)` or a concrete Pedersen binding collision for `ck`. -/
inductive ExtractOutcome (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Pallas.Affine) : Type where
  | extracted (W1 W2 : RelaxedR1CSWitness VestaFp) (T : Array VestaFp) (rT : VestaFp)
      (hsat1 : Pallas.isSatRelaxed shape ck U1 W1 = true)
      (hsat2 : Pallas.isSatRelaxed shape ck U2 W2 = true)
      (hT : T = computeCrossTermGeneral shape U1.u U2.u
        (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
        (R1CSShape.assembleRelaxed W2.W U2.u U2.x))
      (hcommT : commT = Lurk.Pallas.commitBlindedAffine ck T rT)
  | collision (v1 : Array VestaFp) (r1 : VestaFp) (v2 : Array VestaFp) (r2 : VestaFp)
      (hsz : v1.size = v2.size) (hle : v1.size ≤ ck.gens.size)
      (hne : (v1, r1) ≠ (v2, r2))
      (heq : Lurk.Pallas.commitBlindedAffine ck v1 r1 = Lurk.Pallas.commitBlindedAffine ck v2 r2)

/-- Constructive outcome of padded 3-challenge `Pallas.RelaxedNIFS` extraction (`AUD-40`):
either extracted length-`shape.ipaKeySize` padded witnesses `(W1, W2)` and padded cross-term
`(T, rT)` or a concrete Pedersen binding collision for `ck`. -/
inductive ExtractOutcomePadded (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Pallas.Affine) : Type where
  | extracted (W1 W2 : RelaxedR1CSWitness VestaFp) (T : Array VestaFp) (rT : VestaFp)
      (hsat1 : Pallas.isSatRelaxedPadded shape ck U1 W1)
      (hsat2 : Pallas.isSatRelaxedPadded shape ck U2 W2)
      (hTsz : T.size = shape.ipaKeySize)
      (hT : T.extract 0 shape.numCons = computeCrossTermGeneral shape U1.u U2.u
        (R1CSShape.assembleRelaxed (W1.W.extract 0 shape.numAux) U1.u U1.x)
        (R1CSShape.assembleRelaxed (W2.W.extract 0 shape.numAux) U2.u U2.x))
      (hcommT : commT = Lurk.Pallas.commitBlindedAffine ck T rT)
  | collision (v1 : Array VestaFp) (r1 : VestaFp) (v2 : Array VestaFp) (r2 : VestaFp)
      (hsz : v1.size = v2.size) (hle : v1.size ≤ ck.gens.size)
      (hne : (v1, r1) ≠ (v2, r2))
      (heq : Lurk.Pallas.commitBlindedAffine ck v1 r1 = Lurk.Pallas.commitBlindedAffine ck v2 r2)

/-! ### Item 5: `Pallas.RelaxedNIFS.otp_bijection` -/

/-- **One-time-pad witness-hiding bijection for `Pallas.RelaxedNIFS`**:
for any fixed secret `(W1, U1)`, fixed `ρ ≠ 0`, and fixed `rE2`, the masking map
`(W2, u2, x2, rW2, rT) ↦ (W1 + ρ·W2, U1.u + ρ·u2, U1.x + ρ·x2, rW1 + ρ·rW2, rE1 + ρ·rT + ρ²·rE2)`
is a bijection on
`{W : Array VestaFp // W.size = nAux} × VestaFp × {x : Array VestaFp // x.size = nPub} × VestaFp × VestaFp`. -/
theorem otp_bijection {nAux nPub : Nat}
    (W1 : RelaxedR1CSWitness VestaFp) (U1 : RelaxedR1CSInstance)
    (hW1 : W1.W.size = nAux) (hX1 : U1.x.size = nPub)
    {ρ : VestaFp} (hρ : ρ ≠ 0) (rE2 : VestaFp) :
    Function.Bijective (fun (s : {W : Array VestaFp // W.size = nAux} × VestaFp ×
        {x : Array VestaFp // x.size = nPub} × VestaFp × VestaFp) =>
      let (W2, u2, x2, rW2, rT) := s
      ((Subtype.mk (vecAddScaled W1.W W2.1 ρ) (by rw [vecAddScaled_size, hW1, W2.2, max_self]) :
          {W : Array VestaFp // W.size = nAux}),
       U1.u + ρ * u2,
       (Subtype.mk (vecAddScaled U1.x x2.1 ρ) (by rw [vecAddScaled_size, hX1, x2.2, max_self]) :
          {x : Array VestaFp // x.size = nPub}),
       W1.rW + ρ * rW2,
       W1.rE + ρ * rT + (ρ * ρ) * rE2)) :=
  otpMaskMap_bijective W1.W U1.u U1.x W1.rW W1.rE hW1 hX1 hρ rE2

/-- `Vector`-typed variant of `Pallas.RelaxedNIFS.otp_bijection`. -/
theorem otp_bijection_vec {nAux nPub : Nat}
    (W1 : Vector VestaFp nAux) (u1 : VestaFp) (x1 : Vector VestaFp nPub) (rW1 rE1 : VestaFp)
    {ρ : VestaFp} (hρ : ρ ≠ 0) (rE2 : VestaFp) :
    Function.Bijective (fun (s : Vector VestaFp nAux × VestaFp × Vector VestaFp nPub × VestaFp × VestaFp) =>
      let (W2, u2, x2, rW2, rT) := s
      ((Vector.mk (vecAddScaled W1.toArray W2.toArray ρ)
          (by rw [vecAddScaled_size, W1.size_toArray, W2.size_toArray, max_self]) :
            Vector VestaFp nAux),
       u1 + ρ * u2,
       (Vector.mk (vecAddScaled x1.toArray x2.toArray ρ)
          (by rw [vecAddScaled_size, x1.size_toArray, x2.size_toArray, max_self]) :
            Vector VestaFp nPub),
       rW1 + ρ * rW2,
       rE1 + ρ * rT + (ρ * ρ) * rE2)) :=
  otpMaskVec_bijective W1 u1 x1 rW1 rE1 hρ rE2

end RelaxedNIFS

end Pallas

/-! ## Section 5: Vesta-Committed General `RelaxedNIFS` (`PallasFp`, `Lurk.Vesta`) -/

namespace Vesta

/-! ### Item 1: Unboxed Parallel `computeCrossTermGeneralFast` & `computeRandE` Equivalence -/

private theorem evalRowDualPallas_or_zero (m : Array (Row PallasFp)) (z1 z2 : Array PallasFp)
    (i : Nat) :
    (if ha : i < m.size then
        evalRowDualPallasLoop m[i] z1 z2 (-PallasFp.one).val 0 0 0 0 0 0 0 0 0
      else (PallasFp.zero, PallasFp.zero)) =
      ((m.getD i #[]).eval z1, (m.getD i #[]).eval z2) := by
  by_cases h : i < m.size
  · simp only [h, ↓reduceDIte, getD_of_lt_rnifs _ _ h, evalRowDualPallasLoop_zero_eq_eval]
  · simp only [h, ↓reduceDIte, getD_of_ge_rnifs _ _ (Nat.le_of_not_lt h)]
    have h01 : Row.eval (#[] : Row PallasFp) z1 = 0 := by rw [Row.eval_eq_list]; rfl
    have h02 : Row.eval (#[] : Row PallasFp) z2 = 0 := by rw [Row.eval_eq_list]; rfl
    rw [h01, h02]
    rfl

private theorem evalRowPallas_or_zero (m : Array (Row PallasFp)) (z : Array PallasFp) (i : Nat) :
    (if ha : i < m.size then
        evalRowPallasLoop m[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero) =
      (m.getD i #[]).eval z := by
  by_cases h : i < m.size
  · simp only [h, ↓reduceDIte, getD_of_lt_rnifs _ _ h, evalRowPallasLoop_zero_eq_eval]
  · simp only [h, ↓reduceDIte, getD_of_ge_rnifs _ _ (Nat.le_of_not_lt h)]
    exact (by rw [Row.eval_eq_list]; rfl : Row.eval (#[] : Row PallasFp) z = 0).symm

/-- `Vesta.computeCrossTermGeneralFast` agrees identically with `computeCrossTermGeneral`. -/
theorem computeCrossTermGeneralFast_eq (shape : R1CSShape PallasFp) (u1 u2 : PallasFp)
    (z1 z2 : Array PallasFp) :
    computeCrossTermGeneralFast shape u1 u2 z1 z2 = computeCrossTermGeneral shape u1 u2 z1 z2 := by
  unfold computeCrossTermGeneralFast
  exact parallelRows_crossTerm_congr shape u1 u2 z1 z2 _ _ _
    (evalRowDualPallas_or_zero shape.r1cs.a z1 z2)
    (evalRowDualPallas_or_zero shape.r1cs.b z1 z2)
    (evalRowDualPallas_or_zero shape.r1cs.c z1 z2)

theorem computeCrossTermGeneralFast_toList (shape : R1CSShape PallasFp) (u1 u2 : PallasFp)
    (z1 z2 : Array PallasFp) :
    (computeCrossTermGeneralFast shape u1 u2 z1 z2).toList =
      (List.range' 0 shape.numCons).map (shape.CrossTermAt u1 u2 z1 z2) := by
  rw [computeCrossTermGeneralFast_eq, computeCrossTermGeneral_toList]

@[simp] theorem computeCrossTermGeneralFast_size (shape : R1CSShape PallasFp) (u1 u2 : PallasFp)
    (z1 z2 : Array PallasFp) :
    (computeCrossTermGeneralFast shape u1 u2 z1 z2).size = shape.numCons := by
  rw [computeCrossTermGeneralFast_eq, computeCrossTermGeneral_size]

theorem computeCrossTermGeneralFast_getElem (shape : R1CSShape PallasFp) (u1 u2 : PallasFp)
    (z1 z2 : Array PallasFp) {i : Nat}
    (hi : i < (computeCrossTermGeneralFast shape u1 u2 z1 z2).size) :
    (computeCrossTermGeneralFast shape u1 u2 z1 z2)[i] = shape.CrossTermAt u1 u2 z1 z2 i := by
  have h1 : (computeCrossTermGeneralFast shape u1 u2 z1 z2)[i] =
      (computeCrossTermGeneral shape u1 u2 z1 z2)[i]'(by
        simpa [computeCrossTermGeneralFast_eq] using hi) := by
    simp only [computeCrossTermGeneralFast_eq]
  rw [h1, computeCrossTermGeneral_getElem]

/-- `Vesta.computeRandE` agrees identically with the algebraic `Row.eval` specification
`E[i] = (A z)[i] * (B z)[i] - u * (C z)[i]`. -/
theorem computeRandE_eq (shape : R1CSShape PallasFp) (u : PallasFp) (z : Array PallasFp) :
    computeRandE shape u z =
      Array.ofFn fun i : Fin shape.numCons =>
        (shape.r1cs.a.getD i.val #[]).eval z * (shape.r1cs.b.getD i.val #[]).eval z -
          u * (shape.r1cs.c.getD i.val #[]).eval z := by
  unfold computeRandE
  exact parallelRows_randE_congr shape u z _ _ _
    (evalRowPallas_or_zero shape.r1cs.a z)
    (evalRowPallas_or_zero shape.r1cs.b z)
    (evalRowPallas_or_zero shape.r1cs.c z)

theorem computeRandE_toList (shape : R1CSShape PallasFp) (u : PallasFp) (z : Array PallasFp) :
    (computeRandE shape u z).toList = (List.range' 0 shape.numCons).map (shape.RandEAt u z) := by
  rw [computeRandE_eq, Array.toList_ofFn]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]
    rfl

@[simp] theorem computeRandE_size (shape : R1CSShape PallasFp) (u : PallasFp) (z : Array PallasFp) :
    (computeRandE shape u z).size = shape.numCons := by
  rw [computeRandE_eq, Array.size_ofFn]

theorem computeRandE_getElem (shape : R1CSShape PallasFp) (u : PallasFp) (z : Array PallasFp)
    {i : Nat} (hi : i < (computeRandE shape u z).size) :
    (computeRandE shape u z)[i] = shape.RandEAt u z i := by
  simp only [computeRandE_eq, Array.getElem_ofFn]
  rfl

private noncomputable def vestaBridge :
    CoreBridge PallasFp Lurk.Vesta.Affine Lurk.Vesta.Jacobian
      Lurk.Vesta.GeneratorParams RelaxedR1CSInstance VestaCurve where
  prefix_ := "Vesta"
  ops := relaxedNIFSOps
  isSatRelaxed := Vesta.isSatRelaxed
  commitBlindedAffine := Lurk.Vesta.commitBlindedAffine
  toMathlib := Vesta.toMathlib
  jacToMathlib := fun j => if h : j.isOnCurve = true then j.toWeierstrass h else 0
  jacOnCurve := Lurk.Vesta.Jacobian.isOnCurve
  isPedersenHom := Vesta.PedersenHomomorphic
  point_order := fun hPed P => hPed.order_dvd P
  inst_ext := by
    intro a b hcW hcE hu hx
    cases a; cases b; cases hcW; cases hcE; cases hu; cases hx; rfl
  instCommW_mk := fun _ _ _ _ => rfl
  instCommE_mk := fun _ _ _ _ => rfl
  instU_mk := fun _ _ _ _ => rfl
  instX_mk := fun _ _ _ _ => rfl
  toMathlib_injective := Vesta.toMathlib_injective
  isOnCurve_ofAffine := by
    intro p hp
    have hj := Lurk.Vesta.Jacobian.isOnCurve_ofAffine hp
    refine ⟨hj, Lurk.Vesta.Jacobian.toAffine_ofAffine hp, ?_⟩
    simp only [relaxedNIFSOps, hj, ↓reduceDIte, Vesta.toMathlib_eq_toWeierstrass hp,
      Lurk.Vesta.Jacobian.toWeierstrass_ofAffine p hp]
  isOnCurve_scalarMul := by
    intro p hp r
    have hj := Lurk.Vesta.Affine.isOnCurve_scalarMul hp r
    refine ⟨hj, ?_⟩
    simp only [relaxedNIFSOps, hj, ↓reduceDIte, Vesta.toMathlib_eq_toWeierstrass hp,
      Lurk.Vesta.Affine.toWeierstrass_scalarMul hp r]
    rfl
  isOnCurve_jacAdd := by
    intro j1 j2 h1 h2
    have hj := Lurk.Vesta.Jacobian.isOnCurve_add h1 h2
    refine ⟨hj, ?_⟩
    simp only [relaxedNIFSOps, hj, h1, h2, ↓reduceDIte, Lurk.Vesta.Jacobian.toWeierstrass_add h1 h2]
  isOnCurve_toAffine := by
    intro j hj
    have ha := Lurk.Vesta.Jacobian.isOnCurve_toAffine hj
    refine ⟨ha, ?_⟩
    simp only [relaxedNIFSOps, hj, ↓reduceDIte, Vesta.toMathlib_eq_toWeierstrass ha]
    rfl
  batchToAffine_size := Lurk.Vesta.batchToAffine_size
  batchToAffine_getElem := fun js i hi =>
    Lurk.Vesta.batchToAffine_getElem js i (by simpa [Lurk.Vesta.batchToAffine_size] using hi)
  commitChecked_iff := Vesta.commitBlindedAffineChecked_eq_ok_iff
  commit_isOnCurve := fun hPed => hPed.commitBlindedAffine_isOnCurve
  commit_vecAddScaled := fun hPed _ _ r1 r2 s hsz hle =>
    Vesta.commitBlindedAffine_vecAddScaled_toMathlib hPed r1 r2 s hsz hle
  commit_all_zero := by
    intro ck hPed v r hle hz
    dsimp only [relaxedNIFSOps]
    rw [Vesta.commitBlindedAffine_all_zero hPed r hle (by simpa using hz)]
    by_cases hr : r = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (beq_iff_eq.mpr hr)), hr]
      apply Vesta.toMathlib_injective Vesta.isOnCurve_inf
        (hPed.scalarMul_isOnCurve ck.h 0 hPed.h_onCurve)
      rw [Vesta.toMathlib_inf, hPed.scalarMul_toMathlib ck.h 0 hPed.h_onCurve]
      have hz0 : (0 : PallasFp).toNat = 0 := FieldModel.toNat_zero (F := PallasFp)
      change 0 = (0 : PallasFp).toNat • Vesta.toMathlib ck.h
      rw [hz0, zero_nsmul]
    · have hrb : (r == 0) = false := beq_false_of_ne hr
      simp only [hrb, Bool.false_eq_true, ↓reduceIte]
  computeCrossTermFast_eq := computeCrossTermGeneralFast_eq
  computeRandE_eq := computeRandE_eq
  squeezeNonZero_ne_zero := squeezeNonZeroPallas_ne_zero_rnifs
  isSatRelaxed_iff := fun hPed => Vesta.isSatRelaxed_eq_true_iff hPed
  isSatRelaxed_default := fun hPed => Vesta.isSatRelaxed_default hPed

/-! ### Item 2: `Vesta.sampleRandomSatisfyingRelaxed` Completeness -/

/-- Exact iff characterization of `Vesta.sampleRandomSatisfyingRelaxed`. -/
theorem sampleRandomSatisfyingRelaxed_eq_ok_iff (shape : R1CSShape PallasFp)
    (ck : Lurk.Vesta.GeneratorParams) (rnd : RandomRelaxedSeed PallasFp)
    (res : RelaxedR1CSInstance × RelaxedR1CSWitness PallasFp) :
    sampleRandomSatisfyingRelaxed shape ck rnd = .ok res ↔
      shape.isWellFormed = true ∧
      shape.minGenerators ≤ ck.gens.size ∧
      ((rnd.W.isEmpty = true ∧ rnd.x.isEmpty = true ∧ rnd.u = 0 ∧ rnd.rW = 0 ∧ rnd.rE = 0 ∧
          rnd.rT = 0) ∨
       (rnd.W.size = shape.numAux ∧ rnd.x.size = shape.numPub)) ∧
      res =
        (if (rnd.W.isEmpty && rnd.x.isEmpty && rnd.u == 0 && rnd.rW == 0 && rnd.rE == 0 &&
              rnd.rT == 0) ||
            (rnd.W.size == shape.numAux && rnd.x.size == shape.numPub && rnd.u == 0 &&
              rnd.rW == 0 && rnd.rE == 0 && rnd.W.all (· == 0) && rnd.x.all (· == 0)) then
          (RelaxedR1CSInstance.default shape.numPub, RelaxedR1CSWitness.default shape)
        else
          let zRand := R1CSShape.assembleRelaxed rnd.W rnd.u rnd.x
          let eRand := computeRandE shape rnd.u zRand
          ({ commW := Lurk.Vesta.commitBlindedAffine ck rnd.W rnd.rW
             commE := Lurk.Vesta.commitBlindedAffine ck eRand rnd.rE
             u := rnd.u
             x := rnd.x },
           { W := rnd.W, E := eRand, rW := rnd.rW, rE := rnd.rE })) :=
  core_sampleRandomSatisfyingRelaxed_eq_ok_iff vestaBridge shape ck rnd res

/-- Completeness of `Vesta.sampleRandomSatisfyingRelaxed` for any sized seed
(`rnd.W.size = shape.numAux` and `rnd.x.size = shape.numPub`). -/
theorem sampleRandomSatisfyingRelaxed_complete {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size)
    (rnd : RandomRelaxedSeed PallasFp)
    (hW : rnd.W.size = shape.numAux) (hX : rnd.x.size = shape.numPub) :
    ∃ (uRand : RelaxedR1CSInstance) (wRand : RelaxedR1CSWitness PallasFp),
      sampleRandomSatisfyingRelaxed shape ck rnd = .ok (uRand, wRand) ∧
      isSatRelaxed shape ck uRand wRand = true :=
  core_sampleRandomSatisfyingRelaxed_complete vestaBridge hPed shape hwf hck rnd hW hX

/-- Completeness of `Vesta.sampleRandomSatisfyingRelaxed` for `RandomRelaxedSeed.zero`. -/
theorem sampleRandomSatisfyingRelaxed_zero_complete {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size) :
    sampleRandomSatisfyingRelaxed shape ck RandomRelaxedSeed.zero =
      .ok (RelaxedR1CSInstance.default shape.numPub, RelaxedR1CSWitness.default shape) ∧
    isSatRelaxed shape ck (RelaxedR1CSInstance.default shape.numPub)
      (RelaxedR1CSWitness.default shape) = true :=
  core_sampleRandomSatisfyingRelaxed_zero_complete vestaBridge hPed shape hwf hck

/-- Concrete-generator completeness of `Vesta.sampleRandomSatisfyingRelaxed` via `PedersenBridge`. -/
theorem sampleRandomSatisfyingRelaxed_complete_of_generators (ck : Lurk.Vesta.GeneratorParams)
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (shape : R1CSShape PallasFp)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size)
    (rnd : RandomRelaxedSeed PallasFp)
    (hW : rnd.W.size = shape.numAux) (hX : rnd.x.size = shape.numPub) :
    ∃ (uRand : RelaxedR1CSInstance) (wRand : RelaxedR1CSWitness PallasFp),
      sampleRandomSatisfyingRelaxed shape ck rnd = .ok (uRand, wRand) ∧
      isSatRelaxed shape ck uRand wRand = true :=
  sampleRandomSatisfyingRelaxed_complete
    (mkPedersenHomomorphic ck hpacked hgens hh hUS hord) shape hwf hck rnd hW hX

/-- Concrete-`Valid` completeness of `Vesta.sampleRandomSatisfyingRelaxed` via `PedersenBridge`. -/
theorem sampleRandomSatisfyingRelaxed_complete_of_valid (ck : Lurk.Vesta.GeneratorParams)
    (hv : ck.Valid)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (shape : R1CSShape PallasFp)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size)
    (rnd : RandomRelaxedSeed PallasFp)
    (hW : rnd.W.size = shape.numAux) (hX : rnd.x.size = shape.numPub) :
    ∃ (uRand : RelaxedR1CSInstance) (wRand : RelaxedR1CSWitness PallasFp),
      sampleRandomSatisfyingRelaxed shape ck rnd = .ok (uRand, wRand) ∧
      isSatRelaxed shape ck uRand wRand = true :=
  sampleRandomSatisfyingRelaxed_complete
    (mkPedersenHomomorphic_of_valid ck hv hUS hord) shape hwf hck rnd hW hX

/-- Explicit constructive Pedersen binding collision predicate for `Lurk.Vesta.commitBlindedAffine ck`:
two distinct `(vector, blinding)` pairs of equal length `≤ ck.gens.size` open to the same point. -/
def PedersenCollision (ck : Lurk.Vesta.GeneratorParams) : Prop :=
  ∃ (v1 : Array PallasFp) (r1 : PallasFp) (v2 : Array PallasFp) (r2 : PallasFp),
    v1.size = v2.size ∧ v1.size ≤ ck.gens.size ∧ (v1, r1) ≠ (v2, r2) ∧
    Lurk.Vesta.commitBlindedAffine ck v1 r1 = Lurk.Vesta.commitBlindedAffine ck v2 r2

namespace RelaxedNIFS

/-! ### Item 3: `Vesta.RelaxedNIFS` Folding, Challenge, Completeness, & Verifier Iff -/

/-- `Vesta.RelaxedNIFS.challenge` always returns a non-zero `PallasFp` scalar. -/
theorem challenge_ne_zero (tr : ByteTranscript) (U1 U2 : RelaxedR1CSInstance)
    (commT : Lurk.Vesta.Affine) :
    (challenge tr U1 U2 commT).1 ≠ 0 := by
  unfold challenge RelaxedNIFSCore.challenge
  dsimp only [relaxedNIFSOps]
  exact squeezeNonZeroPallas_ne_zero_rnifs _ "rnifs_rho"

/-- Unwrapping `Vesta.RelaxedNIFS.foldWitness`. -/
theorem foldWitness_eq (W1 W2 : RelaxedR1CSWitness PallasFp) (T : Array PallasFp)
    (rT rho : PallasFp) :
    foldWitness W1 W2 T rT rho =
      { W := vecAddScaled W1.W W2.W rho
        E := vecAddScaled (vecAddScaled W1.E T rho) W2.E (rho * rho)
        rW := W1.rW + rho * W2.rW
        rE := W1.rE + rho * rT + (rho * rho) * W2.rE } :=
  core_foldWitness_eq W1 W2 T rT rho

/-- Curve-membership and `VestaCurve` homomorphism for `Vesta.RelaxedNIFS.foldInstance`. -/
theorem foldInstance_spec (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Vesta.Affine)
    (rho : PallasFp)
    (hW1 : U1.commW.isOnCurve = true) (hE1 : U1.commE.isOnCurve = true)
    (hW2 : U2.commW.isOnCurve = true) (hE2 : U2.commE.isOnCurve = true)
    (hT : commT.isOnCurve = true) :
    let UStar := foldInstance U1 U2 commT rho
    UStar.commW.isOnCurve = true ∧
    UStar.commE.isOnCurve = true ∧
    UStar.u = U1.u + rho * U2.u ∧
    UStar.x = vecAddScaled U1.x U2.x rho ∧
    toMathlib UStar.commW = toMathlib U1.commW + rho.toNat • toMathlib U2.commW ∧
    toMathlib UStar.commE =
      toMathlib U1.commE + rho.toNat • toMathlib commT + (rho * rho).toNat • toMathlib U2.commE :=
  core_foldInstance_spec vestaBridge U1 U2 commT rho hW1 hE1 hW2 hE2 hT

/-- Exact iff characterization of `Vesta.RelaxedNIFS.verify`. -/
theorem verify_eq_ok_iff (tr : ByteTranscript) (U1 : RelaxedR1CSInstance)
    (proof : RelaxedNIFSProof RelaxedR1CSInstance Lurk.Vesta.Affine)
    (res : RelaxedR1CSInstance × ByteTranscript) :
    verify tr U1 proof = .ok res ↔
      U1.commW.isOnCurve = true ∧
      U1.commE.isOnCurve = true ∧
      proof.U2.commW.isOnCurve = true ∧
      proof.U2.commE.isOnCurve = true ∧
      proof.commT.isOnCurve = true ∧
      U1.x.size = proof.U2.x.size ∧
      res =
        (foldInstance U1 proof.U2 proof.commT (challenge tr U1 proof.U2 proof.commT).1,
         (challenge tr U1 proof.U2 proof.commT).2) :=
  core_verify_eq_ok_iff vestaBridge tr U1 proof res

/-- Commitment-homomorphism preservation under `Vesta.RelaxedNIFS.foldInstance` and
`Vesta.RelaxedNIFS.foldWitness`. -/
theorem fold_preserves_commitments {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck)
    {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness PallasFp}
    {T : Array PallasFp} {commT : Lurk.Vesta.Affine} {rT rho : PallasFp}
    (hW : W1.W.size = W2.W.size) (hE1T : W1.E.size = T.size) (hE2T : T.size = W2.E.size)
    (hWle : W1.W.size ≤ ck.gens.size) (hEle : W1.E.size ≤ ck.gens.size)
    (hcW1 : U1.commW = Lurk.Vesta.commitBlindedAffine ck W1.W W1.rW)
    (hcE1 : U1.commE = Lurk.Vesta.commitBlindedAffine ck W1.E W1.rE)
    (hcW2 : U2.commW = Lurk.Vesta.commitBlindedAffine ck W2.W W2.rW)
    (hcE2 : U2.commE = Lurk.Vesta.commitBlindedAffine ck W2.E W2.rE)
    (hcT : commT = Lurk.Vesta.commitBlindedAffine ck T rT) :
    let UStar := foldInstance U1 U2 commT rho
    let WStar := foldWitness W1 W2 T rT rho
    UStar.commW.isOnCurve = true ∧
    UStar.commE.isOnCurve = true ∧
    UStar.commW = Lurk.Vesta.commitBlindedAffine ck WStar.W WStar.rW ∧
    UStar.commE = Lurk.Vesta.commitBlindedAffine ck WStar.E WStar.rE :=
  core_fold_preserves_commitments vestaBridge hPed
    hW hE1T hE2T hWle hEle hcW1 hcE1 hcW2 hcE2 hcT

/-- **Completeness of `Vesta.RelaxedNIFS.prove` & `verify`**:
under `PedersenHomomorphic ck` and two satisfying relaxed pairs `(U1, W1)` and `(U2, W2)`,
`RelaxedNIFS.prove` succeeds, `RelaxedNIFS.verify` accepts the proof returning `(U*, tr')`, and
`Vesta.isSatRelaxed shape ck U* W* = true`. -/
theorem prove_complete {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp) (tr : ByteTranscript)
    {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness PallasFp}
    (h1 : Vesta.isSatRelaxed shape ck U1 W1 = true)
    (h2 : Vesta.isSatRelaxed shape ck U2 W2 = true)
    (rT : PallasFp := 0) :
    ∃ (proof : RelaxedNIFSProof RelaxedR1CSInstance Lurk.Vesta.Affine)
      (uStar : RelaxedR1CSInstance) (wStar : RelaxedR1CSWitness PallasFp) (tr' : ByteTranscript),
      prove shape ck tr U1 W1 U2 W2 rT = .ok (proof, uStar, wStar, tr') ∧
      verify tr U1 proof = .ok (uStar, tr') ∧
      Vesta.isSatRelaxed shape ck uStar wStar = true :=
  core_prove_complete vestaBridge hPed shape tr h1 h2 rT

/-- Concrete-generator completeness of `Vesta.RelaxedNIFS.prove` & `verify` via `PedersenBridge`. -/
theorem prove_complete_of_generators (ck : Lurk.Vesta.GeneratorParams)
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (shape : R1CSShape PallasFp) (tr : ByteTranscript)
    {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness PallasFp}
    (h1 : Vesta.isSatRelaxed shape ck U1 W1 = true)
    (h2 : Vesta.isSatRelaxed shape ck U2 W2 = true)
    (rT : PallasFp := 0) :
    ∃ (proof : RelaxedNIFSProof RelaxedR1CSInstance Lurk.Vesta.Affine)
      (uStar : RelaxedR1CSInstance) (wStar : RelaxedR1CSWitness PallasFp) (tr' : ByteTranscript),
      prove shape ck tr U1 W1 U2 W2 rT = .ok (proof, uStar, wStar, tr') ∧
      verify tr U1 proof = .ok (uStar, tr') ∧
      Vesta.isSatRelaxed shape ck uStar wStar = true :=
  prove_complete (mkPedersenHomomorphic ck hpacked hgens hh hUS hord) shape tr h1 h2 rT

/-- Concrete-`Valid` completeness of `Vesta.RelaxedNIFS.prove` & `verify` via `PedersenBridge`. -/
theorem prove_complete_of_valid (ck : Lurk.Vesta.GeneratorParams)
    (hv : ck.Valid)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (shape : R1CSShape PallasFp) (tr : ByteTranscript)
    {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness PallasFp}
    (h1 : Vesta.isSatRelaxed shape ck U1 W1 = true)
    (h2 : Vesta.isSatRelaxed shape ck U2 W2 = true)
    (rT : PallasFp := 0) :
    ∃ (proof : RelaxedNIFSProof RelaxedR1CSInstance Lurk.Vesta.Affine)
      (uStar : RelaxedR1CSInstance) (wStar : RelaxedR1CSWitness PallasFp) (tr' : ByteTranscript),
      prove shape ck tr U1 W1 U2 W2 rT = .ok (proof, uStar, wStar, tr') ∧
      verify tr U1 proof = .ok (uStar, tr') ∧
      Vesta.isSatRelaxed shape ck uStar wStar = true :=
  prove_complete (mkPedersenHomomorphic_of_valid ck hv hUS hord) shape tr h1 h2 rT

/-! ### Item 4: `Vesta.RelaxedNIFS` 3-Challenge Vandermonde Extraction -/

/-- Constructive outcome of 3-challenge `Vesta.RelaxedNIFS` extraction: either valid extracted
witnesses `(W1, W2)` and cross-term `(T, rT)` or a concrete Pedersen binding collision for `ck`. -/
inductive ExtractOutcome (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Vesta.Affine) : Type where
  | extracted (W1 W2 : RelaxedR1CSWitness PallasFp) (T : Array PallasFp) (rT : PallasFp)
      (hsat1 : Vesta.isSatRelaxed shape ck U1 W1 = true)
      (hsat2 : Vesta.isSatRelaxed shape ck U2 W2 = true)
      (hT : T = computeCrossTermGeneral shape U1.u U2.u
        (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
        (R1CSShape.assembleRelaxed W2.W U2.u U2.x))
      (hcommT : commT = Lurk.Vesta.commitBlindedAffine ck T rT)
  | collision (v1 : Array PallasFp) (r1 : PallasFp) (v2 : Array PallasFp) (r2 : PallasFp)
      (hsz : v1.size = v2.size) (hle : v1.size ≤ ck.gens.size)
      (hne : (v1, r1) ≠ (v2, r2))
      (heq : Lurk.Vesta.commitBlindedAffine ck v1 r1 = Lurk.Vesta.commitBlindedAffine ck v2 r2)

/-- Constructive outcome of padded 3-challenge `Vesta.RelaxedNIFS` extraction (`AUD-40`):
either extracted length-`shape.ipaKeySize` padded witnesses `(W1, W2)` and padded cross-term
`(T, rT)` or a concrete Pedersen binding collision for `ck`. -/
inductive ExtractOutcomePadded (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (U1 U2 : RelaxedR1CSInstance) (commT : Lurk.Vesta.Affine) : Type where
  | extracted (W1 W2 : RelaxedR1CSWitness PallasFp) (T : Array PallasFp) (rT : PallasFp)
      (hsat1 : Vesta.isSatRelaxedPadded shape ck U1 W1)
      (hsat2 : Vesta.isSatRelaxedPadded shape ck U2 W2)
      (hTsz : T.size = shape.ipaKeySize)
      (hT : T.extract 0 shape.numCons = computeCrossTermGeneral shape U1.u U2.u
        (R1CSShape.assembleRelaxed (W1.W.extract 0 shape.numAux) U1.u U1.x)
        (R1CSShape.assembleRelaxed (W2.W.extract 0 shape.numAux) U2.u U2.x))
      (hcommT : commT = Lurk.Vesta.commitBlindedAffine ck T rT)
  | collision (v1 : Array PallasFp) (r1 : PallasFp) (v2 : Array PallasFp) (r2 : PallasFp)
      (hsz : v1.size = v2.size) (hle : v1.size ≤ ck.gens.size)
      (hne : (v1, r1) ≠ (v2, r2))
      (heq : Lurk.Vesta.commitBlindedAffine ck v1 r1 = Lurk.Vesta.commitBlindedAffine ck v2 r2)

/-! ### Item 5: `Vesta.RelaxedNIFS.otp_bijection` -/

/-- **One-time-pad witness-hiding bijection for `Vesta.RelaxedNIFS`**:
for any fixed secret `(W1, U1)`, fixed `ρ ≠ 0`, and fixed `rE2`, the masking map
`(W2, u2, x2, rW2, rT) ↦ (W1 + ρ·W2, U1.u + ρ·u2, U1.x + ρ·x2, rW1 + ρ·rW2, rE1 + ρ·rT + ρ²·rE2)`
is a bijection on
`{W : Array PallasFp // W.size = nAux} × PallasFp × {x : Array PallasFp // x.size = nPub} × PallasFp × PallasFp`. -/
theorem otp_bijection {nAux nPub : Nat}
    (W1 : RelaxedR1CSWitness PallasFp) (U1 : RelaxedR1CSInstance)
    (hW1 : W1.W.size = nAux) (hX1 : U1.x.size = nPub)
    {ρ : PallasFp} (hρ : ρ ≠ 0) (rE2 : PallasFp) :
    Function.Bijective (fun (s : {W : Array PallasFp // W.size = nAux} × PallasFp ×
        {x : Array PallasFp // x.size = nPub} × PallasFp × PallasFp) =>
      let (W2, u2, x2, rW2, rT) := s
      ((Subtype.mk (vecAddScaled W1.W W2.1 ρ) (by rw [vecAddScaled_size, hW1, W2.2, max_self]) :
          {W : Array PallasFp // W.size = nAux}),
       U1.u + ρ * u2,
       (Subtype.mk (vecAddScaled U1.x x2.1 ρ) (by rw [vecAddScaled_size, hX1, x2.2, max_self]) :
          {x : Array PallasFp // x.size = nPub}),
       W1.rW + ρ * rW2,
       W1.rE + ρ * rT + (ρ * ρ) * rE2)) :=
  otpMaskMap_bijective W1.W U1.u U1.x W1.rW W1.rE hW1 hX1 hρ rE2

/-- `Vector`-typed variant of `Vesta.RelaxedNIFS.otp_bijection`. -/
theorem otp_bijection_vec {nAux nPub : Nat}
    (W1 : Vector PallasFp nAux) (u1 : PallasFp) (x1 : Vector PallasFp nPub) (rW1 rE1 : PallasFp)
    {ρ : PallasFp} (hρ : ρ ≠ 0) (rE2 : PallasFp) :
    Function.Bijective (fun (s : Vector PallasFp nAux × PallasFp × Vector PallasFp nPub × PallasFp × PallasFp) =>
      let (W2, u2, x2, rW2, rT) := s
      ((Vector.mk (vecAddScaled W1.toArray W2.toArray ρ)
          (by rw [vecAddScaled_size, W1.size_toArray, W2.size_toArray, max_self]) :
            Vector PallasFp nAux),
       u1 + ρ * u2,
       (Vector.mk (vecAddScaled x1.toArray x2.toArray ρ)
          (by rw [vecAddScaled_size, x1.size_toArray, x2.size_toArray, max_self]) :
            Vector PallasFp nPub),
       rW1 + ρ * rW2,
       rE1 + ρ * rT + (ρ * ρ) * rE2)) :=
  otpMaskVec_bijective W1 u1 x1 rW1 rE1 hρ rE2

end RelaxedNIFS

end Vesta

end Lurk.Nova

end

/-! ## Section 6: Constructive 3-Challenge Extraction Entrypoints (Encapsulated Public Section) -/

public section

namespace Lurk.Nova

namespace Pallas.RelaxedNIFS

/-- **Constructive 3-challenge extraction for `Pallas.RelaxedNIFS`** (Nova Theorem 2):
given `U1, U2, commT` on curve with well-sized `x`, `shape.minGenerators ≤ ck.gens.size`,
`PedersenHomomorphic ck`, three pairwise distinct challenges `r0, r1, r2`, and three satisfying
folded witnesses `WStar0, WStar1, WStar2` for `foldInstance U1 U2 commT rᵢ`, constructively
returns via 2×2 and 3×3 Vandermonde inversion EITHER extracted `(W1, W2, T, rT)` OR a concrete
`PedersenCollision ck` witness. -/
noncomputable def extract_of_three_challenges {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (hck : shape.minGenerators ≤ ck.gens.size)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Pallas.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : VestaFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness VestaFp}
    (hsat0 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r0) WStar0 = true)
    (hsat1 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r1) WStar1 = true)
    (hsat2 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r2) WStar2 = true) :
    ExtractOutcome shape ck U1 U2 commT :=
  match core_extract_of_three_challenges pallasBridge hPed shape hck
      hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 with
  | .inl ⟨(W1, W2, T, rT), hs1, hs2, hT, hcT⟩ => .extracted W1 W2 T rT hs1 hs2 hT hcT
  | .inr ⟨(v1, r1, v2, r2), hsz, hle, hne, heq⟩ => .collision v1 r1 v2 r2 hsz hle hne heq

/-- Under `¬ Pallas.PedersenCollision ck`, 3-challenge extraction always yields valid
`(W1, W2, T, rT)` (constructively in `Type`). -/
noncomputable def extract_of_three_challenges_of_binding {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (hBind : ¬ Pallas.PedersenCollision ck)
    (shape : R1CSShape VestaFp) (hck : shape.minGenerators ≤ ck.gens.size)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Pallas.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : VestaFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness VestaFp}
    (hsat0 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r0) WStar0 = true)
    (hsat1 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r1) WStar1 = true)
    (hsat2 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r2) WStar2 = true) :
    { res : RelaxedR1CSWitness VestaFp × RelaxedR1CSWitness VestaFp × Array VestaFp × VestaFp //
      Pallas.isSatRelaxed shape ck U1 res.1 = true ∧
      Pallas.isSatRelaxed shape ck U2 res.2.1 = true ∧
      res.2.2.1 = computeCrossTermGeneral shape U1.u U2.u
        (R1CSShape.assembleRelaxed res.1.W U1.u U1.x)
        (R1CSShape.assembleRelaxed res.2.1.W U2.u U2.x) ∧
      commT = Lurk.Pallas.commitBlindedAffine ck res.2.2.1 res.2.2.2 } :=
  match extract_of_three_challenges hPed shape hck
      hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 with
  | .extracted W1 W2 T rT hs1 hs2 hT hcT => ⟨(W1, W2, T, rT), hs1, hs2, hT, hcT⟩
  | .collision v1 r1 v2 r2 hsz hle hne heq =>
    False.elim (hBind ⟨v1, r1, v2, r2, hsz, hle, hne, heq⟩)

/-- `Prop`-level disjunction form of `Pallas.RelaxedNIFS.extract_of_three_challenges`. -/
theorem extract_of_three_challenges_prop {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (hck : shape.minGenerators ≤ ck.gens.size)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Pallas.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : VestaFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness VestaFp}
    (hsat0 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r0) WStar0 = true)
    (hsat1 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r1) WStar1 = true)
    (hsat2 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r2) WStar2 = true) :
    (∃ (W1 W2 : RelaxedR1CSWitness VestaFp) (T : Array VestaFp) (rT : VestaFp),
      Pallas.isSatRelaxed shape ck U1 W1 = true ∧
      Pallas.isSatRelaxed shape ck U2 W2 = true ∧
      T = computeCrossTermGeneral shape U1.u U2.u
        (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
        (R1CSShape.assembleRelaxed W2.W U2.u U2.x) ∧
      commT = Lurk.Pallas.commitBlindedAffine ck T rT) ∨
    Pallas.PedersenCollision ck := by
  cases extract_of_three_challenges hPed shape hck
      hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 with
  | extracted W1 W2 T rT hs1 hs2 hT hcT => exact Or.inl ⟨W1, W2, T, rT, hs1, hs2, hT, hcT⟩
  | collision v1 r1 v2 r2 hsz hle hne heq => exact Or.inr ⟨v1, r1, v2, r2, hsz, hle, hne, heq⟩

/-- Fixed-witness 3-challenge extraction for `Pallas.RelaxedNIFS` (matching
`RelaxedR1CS.Pallas.extract_of_three_challenges` with zero collision disjunct). -/
theorem extract_of_three_challenges_folded {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness VestaFp}
    {T : Array VestaFp} {commT : Lurk.Pallas.Affine} {rT r0 r1 r2 : VestaFp}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hW1 : W1.W.size = shape.numAux) (hW2 : W2.W.size = shape.numAux)
    (hE1 : W1.E.size = shape.numCons) (hT : T.size = shape.numCons) (hE2 : W2.E.size = shape.numCons)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (hsat0 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r0) (foldWitness W1 W2 T rT r0) = true)
    (hsat1 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r1) (foldWitness W1 W2 T rT r1) = true)
    (hsat2 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r2) (foldWitness W1 W2 T rT r2) = true) :
    Pallas.isSatRelaxed shape ck U1 W1 = true ∧
    Pallas.isSatRelaxed shape ck U2 W2 = true ∧
    T = computeCrossTermGeneral shape U1.u U2.u
      (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
      (R1CSShape.assembleRelaxed W2.W U2.u U2.x) ∧
    commT = Lurk.Pallas.commitBlindedAffine ck T rT :=
  core_extract_of_three_challenges_folded pallasBridge hPed shape
    hpW1 hpE1 hpW2 hpE2 hpT hW1 hW2 hE1 hT hE2 hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2

/-- Concrete-generator variant of `Pallas.RelaxedNIFS.extract_of_three_challenges` via
`PedersenBridge`. -/
noncomputable def extract_of_three_challenges_of_generators (ck : Lurk.Pallas.GeneratorParams)
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (shape : R1CSShape VestaFp) (hck : shape.minGenerators ≤ ck.gens.size)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Pallas.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : VestaFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness VestaFp}
    (hsat0 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r0) WStar0 = true)
    (hsat1 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r1) WStar1 = true)
    (hsat2 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r2) WStar2 = true) :
    ExtractOutcome shape ck U1 U2 commT :=
  extract_of_three_challenges (mkPedersenHomomorphic ck hpacked hgens hh hUS hord) shape hck
    hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2

/-- Concrete-`Valid` variant of `Pallas.RelaxedNIFS.extract_of_three_challenges` via
`PedersenBridge`. -/
noncomputable def extract_of_three_challenges_of_valid (ck : Lurk.Pallas.GeneratorParams)
    (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (shape : R1CSShape VestaFp) (hck : shape.minGenerators ≤ ck.gens.size)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Pallas.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : VestaFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness VestaFp}
    (hsat0 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r0) WStar0 = true)
    (hsat1 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r1) WStar1 = true)
    (hsat2 : Pallas.isSatRelaxed shape ck (foldInstance U1 U2 commT r2) WStar2 = true) :
    ExtractOutcome shape ck U1 U2 commT :=
  extract_of_three_challenges (mkPedersenHomomorphic_of_valid ck hv hUS hord) shape hck
    hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2

/-- **Constructive padded 3-challenge extraction for `Pallas.RelaxedNIFS` (`AUD-40`)**:
given three pairwise distinct challenges `r0, r1, r2` and three length-`shape.ipaKeySize` padded
folded witnesses `WStar0, WStar1, WStar2`, constructively extracts via 2×2 and 3×3 Vandermonde
inversion EITHER padded pre-fold witnesses `(W1, W2, T, rT)` OR a concrete `PedersenCollision ck`. -/
noncomputable def extract_of_three_challenges_padded {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Pallas.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : VestaFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness VestaFp}
    (hsat0 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r0) WStar0)
    (hsat1 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r1) WStar1)
    (hsat2 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r2) WStar2) :
    ExtractOutcomePadded shape ck U1 U2 commT :=
  match core_extract_of_three_challenges_padded pallasBridge hPed shape
      hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 with
  | .inl ⟨(W1, W2, T, rT), hs1, hs2, hTsz, hT, hcT⟩ => .extracted W1 W2 T rT hs1 hs2 hTsz hT hcT
  | .inr ⟨(v1, r1, v2, r2), hsz, hle, hne, heq⟩ => .collision v1 r1 v2 r2 hsz hle hne heq

/-- Under `¬ Pallas.PedersenCollision ck`, padded 3-challenge extraction always yields valid padded
`(W1, W2, T, rT)` (`AUD-40`). -/
noncomputable def extract_of_three_challenges_padded_of_binding {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (hBind : ¬ Pallas.PedersenCollision ck)
    (shape : R1CSShape VestaFp)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Pallas.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : VestaFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness VestaFp}
    (hsat0 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r0) WStar0)
    (hsat1 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r1) WStar1)
    (hsat2 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r2) WStar2) :
    { res : RelaxedR1CSWitness VestaFp × RelaxedR1CSWitness VestaFp × Array VestaFp × VestaFp //
      Pallas.isSatRelaxedPadded shape ck U1 res.1 ∧
      Pallas.isSatRelaxedPadded shape ck U2 res.2.1 ∧
      res.2.2.1.size = shape.ipaKeySize ∧
      res.2.2.1.extract 0 shape.numCons = computeCrossTermGeneral shape U1.u U2.u
        (R1CSShape.assembleRelaxed (res.1.W.extract 0 shape.numAux) U1.u U1.x)
        (R1CSShape.assembleRelaxed (res.2.1.W.extract 0 shape.numAux) U2.u U2.x) ∧
      commT = Lurk.Pallas.commitBlindedAffine ck res.2.2.1 res.2.2.2 } :=
  match extract_of_three_challenges_padded hPed shape
      hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 with
  | .extracted W1 W2 T rT hs1 hs2 hTsz hT hcT => ⟨(W1, W2, T, rT), hs1, hs2, hTsz, hT, hcT⟩
  | .collision v1 r1 v2 r2 hsz hle hne heq =>
    False.elim (hBind ⟨v1, r1, v2, r2, hsz, hle, hne, heq⟩)

/-- `Prop`-level disjunction form of `Pallas.RelaxedNIFS.extract_of_three_challenges_padded`. -/
theorem extract_of_three_challenges_padded_prop {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Pallas.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : VestaFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness VestaFp}
    (hsat0 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r0) WStar0)
    (hsat1 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r1) WStar1)
    (hsat2 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r2) WStar2) :
    (∃ (W1 W2 : RelaxedR1CSWitness VestaFp) (T : Array VestaFp) (rT : VestaFp),
      Pallas.isSatRelaxedPadded shape ck U1 W1 ∧
      Pallas.isSatRelaxedPadded shape ck U2 W2 ∧
      T.size = shape.ipaKeySize ∧
      T.extract 0 shape.numCons = computeCrossTermGeneral shape U1.u U2.u
        (R1CSShape.assembleRelaxed (W1.W.extract 0 shape.numAux) U1.u U1.x)
        (R1CSShape.assembleRelaxed (W2.W.extract 0 shape.numAux) U2.u U2.x) ∧
      commT = Lurk.Pallas.commitBlindedAffine ck T rT) ∨
    Pallas.PedersenCollision ck := by
  cases extract_of_three_challenges_padded hPed shape
      hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 with
  | extracted W1 W2 T rT hs1 hs2 hTsz hT hcT => exact Or.inl ⟨W1, W2, T, rT, hs1, hs2, hTsz, hT, hcT⟩
  | collision v1 r1 v2 r2 hsz hle hne heq => exact Or.inr ⟨v1, r1, v2, r2, hsz, hle, hne, heq⟩

/-- Fixed-witness padded 3-challenge extraction for `Pallas.RelaxedNIFS` (`AUD-40`). -/
theorem extract_of_three_challenges_padded_folded {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness VestaFp}
    {T : Array VestaFp} {commT : Lurk.Pallas.Affine} {rT r0 r1 r2 : VestaFp}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hW1 : W1.W.size = shape.ipaKeySize) (hW2 : W2.W.size = shape.ipaKeySize)
    (hE1 : W1.E.size = shape.ipaKeySize) (hT : T.size = shape.ipaKeySize)
    (hE2 : W2.E.size = shape.ipaKeySize)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (hsat0 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r0) (foldWitness W1 W2 T rT r0))
    (hsat1 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r1) (foldWitness W1 W2 T rT r1))
    (hsat2 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r2) (foldWitness W1 W2 T rT r2)) :
    Pallas.isSatRelaxedPadded shape ck U1 W1 ∧
    Pallas.isSatRelaxedPadded shape ck U2 W2 ∧
    T.extract 0 shape.numCons = computeCrossTermGeneral shape U1.u U2.u
      (R1CSShape.assembleRelaxed (W1.W.extract 0 shape.numAux) U1.u U1.x)
      (R1CSShape.assembleRelaxed (W2.W.extract 0 shape.numAux) U2.u U2.x) ∧
    commT = Lurk.Pallas.commitBlindedAffine ck T rT :=
  core_extract_of_three_challenges_padded_folded pallasBridge hPed shape
    hpW1 hpE1 hpW2 hpE2 hpT hW1 hW2 hE1 hT hE2 hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2

/-- Concrete-generator variant of `Pallas.RelaxedNIFS.extract_of_three_challenges_padded` via
`PedersenBridge`. -/
noncomputable def extract_of_three_challenges_padded_of_generators (ck : Lurk.Pallas.GeneratorParams)
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (shape : R1CSShape VestaFp)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Pallas.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : VestaFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness VestaFp}
    (hsat0 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r0) WStar0)
    (hsat1 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r1) WStar1)
    (hsat2 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r2) WStar2) :
    ExtractOutcomePadded shape ck U1 U2 commT :=
  extract_of_three_challenges_padded (mkPedersenHomomorphic ck hpacked hgens hh hUS hord) shape
    hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2

/-- Concrete-`Valid` variant of `Pallas.RelaxedNIFS.extract_of_three_challenges_padded` via
`PedersenBridge`. -/
noncomputable def extract_of_three_challenges_padded_of_valid (ck : Lurk.Pallas.GeneratorParams)
    (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Pallas.Affine) (hP : P.isOnCurve = true),
      Pasta.q • P.toWeierstrass hP = 0)
    (shape : R1CSShape VestaFp)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Pallas.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : VestaFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness VestaFp}
    (hsat0 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r0) WStar0)
    (hsat1 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r1) WStar1)
    (hsat2 : Pallas.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r2) WStar2) :
    ExtractOutcomePadded shape ck U1 U2 commT :=
  extract_of_three_challenges_padded (mkPedersenHomomorphic_of_valid ck hv hUS hord) shape
    hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2

end Pallas.RelaxedNIFS

namespace Vesta.RelaxedNIFS

/-- **Constructive 3-challenge extraction for `Vesta.RelaxedNIFS`** (Nova Theorem 2):
given `U1, U2, commT` on curve with well-sized `x`, `shape.minGenerators ≤ ck.gens.size`,
`PedersenHomomorphic ck`, three pairwise distinct challenges `r0, r1, r2`, and three satisfying
folded witnesses `WStar0, WStar1, WStar2` for `foldInstance U1 U2 commT rᵢ`, constructively
returns via 2×2 and 3×3 Vandermonde inversion EITHER extracted `(W1, W2, T, rT)` OR a concrete
`PedersenCollision ck` witness. -/
noncomputable def extract_of_three_challenges {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (hck : shape.minGenerators ≤ ck.gens.size)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Vesta.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : PallasFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness PallasFp}
    (hsat0 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r0) WStar0 = true)
    (hsat1 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r1) WStar1 = true)
    (hsat2 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r2) WStar2 = true) :
    ExtractOutcome shape ck U1 U2 commT :=
  match core_extract_of_three_challenges vestaBridge hPed shape hck
      hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 with
  | .inl ⟨(W1, W2, T, rT), hs1, hs2, hT, hcT⟩ => .extracted W1 W2 T rT hs1 hs2 hT hcT
  | .inr ⟨(v1, r1, v2, r2), hsz, hle, hne, heq⟩ => .collision v1 r1 v2 r2 hsz hle hne heq

/-- Under `¬ Vesta.PedersenCollision ck`, 3-challenge extraction always yields valid
`(W1, W2, T, rT)` (constructively in `Type`). -/
noncomputable def extract_of_three_challenges_of_binding {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (hBind : ¬ Vesta.PedersenCollision ck)
    (shape : R1CSShape PallasFp) (hck : shape.minGenerators ≤ ck.gens.size)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Vesta.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : PallasFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness PallasFp}
    (hsat0 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r0) WStar0 = true)
    (hsat1 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r1) WStar1 = true)
    (hsat2 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r2) WStar2 = true) :
    { res : RelaxedR1CSWitness PallasFp × RelaxedR1CSWitness PallasFp × Array PallasFp × PallasFp //
      Vesta.isSatRelaxed shape ck U1 res.1 = true ∧
      Vesta.isSatRelaxed shape ck U2 res.2.1 = true ∧
      res.2.2.1 = computeCrossTermGeneral shape U1.u U2.u
        (R1CSShape.assembleRelaxed res.1.W U1.u U1.x)
        (R1CSShape.assembleRelaxed res.2.1.W U2.u U2.x) ∧
      commT = Lurk.Vesta.commitBlindedAffine ck res.2.2.1 res.2.2.2 } :=
  match extract_of_three_challenges hPed shape hck
      hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 with
  | .extracted W1 W2 T rT hs1 hs2 hT hcT => ⟨(W1, W2, T, rT), hs1, hs2, hT, hcT⟩
  | .collision v1 r1 v2 r2 hsz hle hne heq =>
    False.elim (hBind ⟨v1, r1, v2, r2, hsz, hle, hne, heq⟩)

/-- `Prop`-level disjunction form of `Vesta.RelaxedNIFS.extract_of_three_challenges`. -/
theorem extract_of_three_challenges_prop {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (hck : shape.minGenerators ≤ ck.gens.size)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Vesta.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : PallasFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness PallasFp}
    (hsat0 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r0) WStar0 = true)
    (hsat1 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r1) WStar1 = true)
    (hsat2 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r2) WStar2 = true) :
    (∃ (W1 W2 : RelaxedR1CSWitness PallasFp) (T : Array PallasFp) (rT : PallasFp),
      Vesta.isSatRelaxed shape ck U1 W1 = true ∧
      Vesta.isSatRelaxed shape ck U2 W2 = true ∧
      T = computeCrossTermGeneral shape U1.u U2.u
        (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
        (R1CSShape.assembleRelaxed W2.W U2.u U2.x) ∧
      commT = Lurk.Vesta.commitBlindedAffine ck T rT) ∨
    Vesta.PedersenCollision ck := by
  cases extract_of_three_challenges hPed shape hck
      hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 with
  | extracted W1 W2 T rT hs1 hs2 hT hcT => exact Or.inl ⟨W1, W2, T, rT, hs1, hs2, hT, hcT⟩
  | collision v1 r1 v2 r2 hsz hle hne heq => exact Or.inr ⟨v1, r1, v2, r2, hsz, hle, hne, heq⟩

/-- Fixed-witness 3-challenge extraction for `Vesta.RelaxedNIFS` (matching
`RelaxedR1CS.Vesta.extract_of_three_challenges` with zero collision disjunct). -/
theorem extract_of_three_challenges_folded {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness PallasFp}
    {T : Array PallasFp} {commT : Lurk.Vesta.Affine} {rT r0 r1 r2 : PallasFp}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hW1 : W1.W.size = shape.numAux) (hW2 : W2.W.size = shape.numAux)
    (hE1 : W1.E.size = shape.numCons) (hT : T.size = shape.numCons) (hE2 : W2.E.size = shape.numCons)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (hsat0 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r0) (foldWitness W1 W2 T rT r0) = true)
    (hsat1 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r1) (foldWitness W1 W2 T rT r1) = true)
    (hsat2 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r2) (foldWitness W1 W2 T rT r2) = true) :
    Vesta.isSatRelaxed shape ck U1 W1 = true ∧
    Vesta.isSatRelaxed shape ck U2 W2 = true ∧
    T = computeCrossTermGeneral shape U1.u U2.u
      (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
      (R1CSShape.assembleRelaxed W2.W U2.u U2.x) ∧
    commT = Lurk.Vesta.commitBlindedAffine ck T rT :=
  core_extract_of_three_challenges_folded vestaBridge hPed shape
    hpW1 hpE1 hpW2 hpE2 hpT hW1 hW2 hE1 hT hE2 hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2

/-- Concrete-generator variant of `Vesta.RelaxedNIFS.extract_of_three_challenges` via
`PedersenBridge`. -/
noncomputable def extract_of_three_challenges_of_generators (ck : Lurk.Vesta.GeneratorParams)
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (shape : R1CSShape PallasFp) (hck : shape.minGenerators ≤ ck.gens.size)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Vesta.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : PallasFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness PallasFp}
    (hsat0 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r0) WStar0 = true)
    (hsat1 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r1) WStar1 = true)
    (hsat2 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r2) WStar2 = true) :
    ExtractOutcome shape ck U1 U2 commT :=
  extract_of_three_challenges (mkPedersenHomomorphic ck hpacked hgens hh hUS hord) shape hck
    hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2

/-- Concrete-`Valid` variant of `Vesta.RelaxedNIFS.extract_of_three_challenges` via
`PedersenBridge`. -/
noncomputable def extract_of_three_challenges_of_valid (ck : Lurk.Vesta.GeneratorParams)
    (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (shape : R1CSShape PallasFp) (hck : shape.minGenerators ≤ ck.gens.size)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Vesta.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : PallasFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness PallasFp}
    (hsat0 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r0) WStar0 = true)
    (hsat1 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r1) WStar1 = true)
    (hsat2 : Vesta.isSatRelaxed shape ck (foldInstance U1 U2 commT r2) WStar2 = true) :
    ExtractOutcome shape ck U1 U2 commT :=
  extract_of_three_challenges (mkPedersenHomomorphic_of_valid ck hv hUS hord) shape hck
    hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2

/-- **Constructive padded 3-challenge extraction for `Vesta.RelaxedNIFS` (`AUD-40`)**:
given three pairwise distinct challenges `r0, r1, r2` and three length-`shape.ipaKeySize` padded
folded witnesses `WStar0, WStar1, WStar2`, constructively extracts via 2×2 and 3×3 Vandermonde
inversion EITHER padded pre-fold witnesses `(W1, W2, T, rT)` OR a concrete `PedersenCollision ck`. -/
noncomputable def extract_of_three_challenges_padded {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Vesta.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : PallasFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness PallasFp}
    (hsat0 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r0) WStar0)
    (hsat1 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r1) WStar1)
    (hsat2 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r2) WStar2) :
    ExtractOutcomePadded shape ck U1 U2 commT :=
  match core_extract_of_three_challenges_padded vestaBridge hPed shape
      hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 with
  | .inl ⟨(W1, W2, T, rT), hs1, hs2, hTsz, hT, hcT⟩ => .extracted W1 W2 T rT hs1 hs2 hTsz hT hcT
  | .inr ⟨(v1, r1, v2, r2), hsz, hle, hne, heq⟩ => .collision v1 r1 v2 r2 hsz hle hne heq

/-- Under `¬ Vesta.PedersenCollision ck`, padded 3-challenge extraction always yields valid padded
`(W1, W2, T, rT)` (`AUD-40`). -/
noncomputable def extract_of_three_challenges_padded_of_binding {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (hBind : ¬ Vesta.PedersenCollision ck)
    (shape : R1CSShape PallasFp)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Vesta.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : PallasFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness PallasFp}
    (hsat0 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r0) WStar0)
    (hsat1 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r1) WStar1)
    (hsat2 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r2) WStar2) :
    { res : RelaxedR1CSWitness PallasFp × RelaxedR1CSWitness PallasFp × Array PallasFp × PallasFp //
      Vesta.isSatRelaxedPadded shape ck U1 res.1 ∧
      Vesta.isSatRelaxedPadded shape ck U2 res.2.1 ∧
      res.2.2.1.size = shape.ipaKeySize ∧
      res.2.2.1.extract 0 shape.numCons = computeCrossTermGeneral shape U1.u U2.u
        (R1CSShape.assembleRelaxed (res.1.W.extract 0 shape.numAux) U1.u U1.x)
        (R1CSShape.assembleRelaxed (res.2.1.W.extract 0 shape.numAux) U2.u U2.x) ∧
      commT = Lurk.Vesta.commitBlindedAffine ck res.2.2.1 res.2.2.2 } :=
  match extract_of_three_challenges_padded hPed shape
      hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 with
  | .extracted W1 W2 T rT hs1 hs2 hTsz hT hcT => ⟨(W1, W2, T, rT), hs1, hs2, hTsz, hT, hcT⟩
  | .collision v1 r1 v2 r2 hsz hle hne heq =>
    False.elim (hBind ⟨v1, r1, v2, r2, hsz, hle, hne, heq⟩)

/-- `Prop`-level disjunction form of `Vesta.RelaxedNIFS.extract_of_three_challenges_padded`. -/
theorem extract_of_three_challenges_padded_prop {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Vesta.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : PallasFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness PallasFp}
    (hsat0 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r0) WStar0)
    (hsat1 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r1) WStar1)
    (hsat2 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r2) WStar2) :
    (∃ (W1 W2 : RelaxedR1CSWitness PallasFp) (T : Array PallasFp) (rT : PallasFp),
      Vesta.isSatRelaxedPadded shape ck U1 W1 ∧
      Vesta.isSatRelaxedPadded shape ck U2 W2 ∧
      T.size = shape.ipaKeySize ∧
      T.extract 0 shape.numCons = computeCrossTermGeneral shape U1.u U2.u
        (R1CSShape.assembleRelaxed (W1.W.extract 0 shape.numAux) U1.u U1.x)
        (R1CSShape.assembleRelaxed (W2.W.extract 0 shape.numAux) U2.u U2.x) ∧
      commT = Lurk.Vesta.commitBlindedAffine ck T rT) ∨
    Vesta.PedersenCollision ck := by
  cases extract_of_three_challenges_padded hPed shape
      hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2 with
  | extracted W1 W2 T rT hs1 hs2 hTsz hT hcT => exact Or.inl ⟨W1, W2, T, rT, hs1, hs2, hTsz, hT, hcT⟩
  | collision v1 r1 v2 r2 hsz hle hne heq => exact Or.inr ⟨v1, r1, v2, r2, hsz, hle, hne, heq⟩

/-- Fixed-witness padded 3-challenge extraction for `Vesta.RelaxedNIFS` (`AUD-40`). -/
theorem extract_of_three_challenges_padded_folded {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    {U1 U2 : RelaxedR1CSInstance} {W1 W2 : RelaxedR1CSWitness PallasFp}
    {T : Array PallasFp} {commT : Lurk.Vesta.Affine} {rT r0 r1 r2 : PallasFp}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hW1 : W1.W.size = shape.ipaKeySize) (hW2 : W2.W.size = shape.ipaKeySize)
    (hE1 : W1.E.size = shape.ipaKeySize) (hT : T.size = shape.ipaKeySize)
    (hE2 : W2.E.size = shape.ipaKeySize)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (hsat0 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r0) (foldWitness W1 W2 T rT r0))
    (hsat1 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r1) (foldWitness W1 W2 T rT r1))
    (hsat2 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r2) (foldWitness W1 W2 T rT r2)) :
    Vesta.isSatRelaxedPadded shape ck U1 W1 ∧
    Vesta.isSatRelaxedPadded shape ck U2 W2 ∧
    T.extract 0 shape.numCons = computeCrossTermGeneral shape U1.u U2.u
      (R1CSShape.assembleRelaxed (W1.W.extract 0 shape.numAux) U1.u U1.x)
      (R1CSShape.assembleRelaxed (W2.W.extract 0 shape.numAux) U2.u U2.x) ∧
    commT = Lurk.Vesta.commitBlindedAffine ck T rT :=
  core_extract_of_three_challenges_padded_folded vestaBridge hPed shape
    hpW1 hpE1 hpW2 hpE2 hpT hW1 hW2 hE1 hT hE2 hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2

/-- Concrete-generator variant of `Vesta.RelaxedNIFS.extract_of_three_challenges_padded` via
`PedersenBridge`. -/
noncomputable def extract_of_three_challenges_padded_of_generators (ck : Lurk.Vesta.GeneratorParams)
    (hpacked : ck.isValidPackedBases = true)
    (hgens : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true)
    (hh : ck.h.isOnCurve = true)
    (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (shape : R1CSShape PallasFp)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Vesta.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : PallasFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness PallasFp}
    (hsat0 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r0) WStar0)
    (hsat1 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r1) WStar1)
    (hsat2 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r2) WStar2) :
    ExtractOutcomePadded shape ck U1 U2 commT :=
  extract_of_three_challenges_padded (mkPedersenHomomorphic ck hpacked hgens hh hUS hord) shape
    hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2

/-- Concrete-`Valid` variant of `Vesta.RelaxedNIFS.extract_of_three_challenges_padded` via
`PedersenBridge`. -/
noncomputable def extract_of_three_challenges_padded_of_valid (ck : Lurk.Vesta.GeneratorParams)
    (hv : ck.Valid) (hUS : ck.gens.size * 64 < USize.size)
    (hord : ∀ (P : Lurk.Vesta.Affine) (hP : P.isOnCurve = true),
      Pasta.p • P.toWeierstrass hP = 0)
    (shape : R1CSShape PallasFp)
    {U1 U2 : RelaxedR1CSInstance} {commT : Lurk.Vesta.Affine}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : U2.commW.isOnCurve = true) (hpE2 : U2.commE.isOnCurve = true)
    (hpT : commT.isOnCurve = true)
    (hX1 : U1.x.size = shape.numPub) (hX2 : U2.x.size = shape.numPub)
    {r0 r1 r2 : PallasFp} (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    {WStar0 WStar1 WStar2 : RelaxedR1CSWitness PallasFp}
    (hsat0 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r0) WStar0)
    (hsat1 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r1) WStar1)
    (hsat2 : Vesta.isSatRelaxedPadded shape ck (foldInstance U1 U2 commT r2) WStar2) :
    ExtractOutcomePadded shape ck U1 U2 commT :=
  extract_of_three_challenges_padded (mkPedersenHomomorphic_of_valid ck hv hUS hord) shape
    hpW1 hpE1 hpW2 hpE2 hpT hX1 hX2 h01 h02 h12 hsat0 hsat1 hsat2

end Vesta.RelaxedNIFS

end Lurk.Nova

end
