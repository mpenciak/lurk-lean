module

public import Lurk.Util.Parallel

/-!
# Observational Equivalence of Parallel Range Combinators (`Lurk.Util.Parallel`)

Proves once that the `Task.spawn`-based chunking combinators in `Lurk/Util/Parallel.lean`
(`parallelChunks`, `parallelChunkAll`, `parallelMap`, `parallelAll`) are observationally equal
to their sequential counterparts (`docs/proof-modernization-design.md` §5.3, `D87`), eliminating
repeated `Std.Legacy.Range.forIn'.loop` + `Task.spawn` boilerplate across `Nova/*` proofs.
-/

@[expose] public section

namespace Lurk.Util

/-! ## `Task` Observational Semantics -/

/-- `Task.get` on `Task.spawn f` equals `f ()` definitionally. -/
@[simp] theorem task_get_spawn {α : Type} (f : Unit → α) : (Task.spawn f).get = f () := rfl

/-- `Task.get` on `Task.pure a` equals `a` definitionally. -/
@[simp] theorem task_get_pure {α : Type} (a : α) : (Task.pure a).get = a := rfl

/-! ## Arithmetic Helper for Contiguous Chunk Partitions -/

private theorem ceil_div_mul_ge (n k : Nat) (hk : 0 < k) : n ≤ k * ((n + k - 1) / k) := by
  have hdiv := Nat.div_add_mod (n + k - 1) k
  have hmod : (n + k - 1) % k < k := Nat.mod_lt _ hk
  omega

/-! ## `parallelChunks` Observational Equivalence -/

private theorem foldl_chunks_eq {α : Type} (n chunkSize : Nat)
    (runChunk : Nat → Nat → Array α)
    (hempty : ∀ a, a ≤ n → runChunk a a = #[])
    (hadd : ∀ a b c, a ≤ b → b ≤ c → c ≤ n → runChunk a b ++ runChunk b c = runChunk a c)
    (m : Nat) :
    (Array.ofFn (n := m) fun t =>
      let lo := min n (t.val * chunkSize)
      let hi := min n ((t.val + 1) * chunkSize)
      if lo < hi then Task.spawn fun _ => runChunk lo hi else Task.pure #[]).foldl
        (init := Array.emptyWithCapacity n) (fun acc task => acc ++ task.get) =
      runChunk 0 (min n (m * chunkSize)) := by
  induction m with
  | zero =>
      simp [hempty 0 (Nat.zero_le n)]
  | succ m ih =>
      rw [Array.ofFn_succ, Array.foldl_push]
      simp only [Fin.val_castSucc]
      rw [ih]
      have hle : min n (m * chunkSize) ≤ min n ((m + 1) * chunkSize) := by
        have : m * chunkSize ≤ (m + 1) * chunkSize := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      by_cases hlt : min n (m * chunkSize) < min n ((m + 1) * chunkSize)
      · simp only [hlt, ↓reduceIte, task_get_spawn]
        exact hadd 0 (min n (m * chunkSize)) (min n ((m + 1) * chunkSize))
          (Nat.zero_le _) hle (Nat.min_le_left _ _)
      · have heq : min n (m * chunkSize) = min n ((m + 1) * chunkSize) := by omega
        simp only [hlt, ↓reduceIte, task_get_pure, Array.append_empty]
        rw [heq]

/-- Observational equivalence of `parallelChunks` to sequential evaluation `runChunk 0 n`
for any additive range function `runChunk`. -/
theorem parallelChunks_eq_seq {α : Type} (n minPar maxTasks minChunk : Nat)
    (runChunk : Nat → Nat → Array α)
    (hempty : ∀ a, a ≤ n → runChunk a a = #[])
    (hadd : ∀ a b c, a ≤ b → b ≤ c → c ≤ n → runChunk a b ++ runChunk b c = runChunk a c) :
    parallelChunks n minPar maxTasks minChunk runChunk = runChunk 0 n := by
  unfold parallelChunks
  split
  · rfl
  · dsimp only
    split
    · rfl
    · rename_i hcond hnt
      let numTasks := max 1 (min maxTasks ((n + minChunk - 1) / minChunk))
      let chunkSize := (n + numTasks - 1) / numTasks
      have hnt_pos : 0 < numTasks := by omega
      have hcov : n ≤ numTasks * chunkSize := ceil_div_mul_ge n numTasks hnt_pos
      have hlastHi : min n (numTasks * chunkSize) = n := Nat.min_eq_left hcov
      change (Array.ofFn (n := numTasks - 1) fun t =>
        let lo := min n (t.val * chunkSize)
        let hi := min n ((t.val + 1) * chunkSize)
        if lo < hi then Task.spawn fun _ => runChunk lo hi else Task.pure #[]).foldl
          (init := Array.emptyWithCapacity n) (fun acc task => acc ++ task.get) ++
        (if min n ((numTasks - 1) * chunkSize) < min n (numTasks * chunkSize) then
          runChunk (min n ((numTasks - 1) * chunkSize)) (min n (numTasks * chunkSize))
        else #[]) = runChunk 0 n
      rw [foldl_chunks_eq n chunkSize runChunk hempty hadd (numTasks - 1), hlastHi]
      by_cases hlt : min n ((numTasks - 1) * chunkSize) < n
      · simp only [hlt, ↓reduceIte]
        exact hadd 0 (min n ((numTasks - 1) * chunkSize)) n
          (Nat.zero_le _) (Nat.min_le_left _ _) (Nat.le_refl n)
      · have heq : min n ((numTasks - 1) * chunkSize) = n := by
          have := Nat.min_le_left n ((numTasks - 1) * chunkSize); omega
        simp only [hlt, ↓reduceIte, Array.append_empty]
        rw [heq]

/-! ## `parallelChunkAll` Observational Equivalence -/

private theorem foldl_chunkAll_eq (n chunkSize : Nat)
    (checkChunk : Nat → Nat → Bool)
    (hempty : ∀ a, a ≤ n → checkChunk a a = true)
    (hand : ∀ a b c, a ≤ b → b ≤ c → c ≤ n →
      checkChunk a c = (checkChunk a b && checkChunk b c))
    (m : Nat) :
    (Array.ofFn (n := m) fun t =>
      let lo := min n (t.val * chunkSize)
      let hi := min n ((t.val + 1) * chunkSize)
      if lo < hi then Task.spawn fun _ => checkChunk lo hi else Task.pure true).foldl
        (init := true) (fun acc task => acc && task.get) =
      checkChunk 0 (min n (m * chunkSize)) := by
  induction m with
  | zero =>
      simp [hempty 0 (Nat.zero_le n)]
  | succ m ih =>
      rw [Array.ofFn_succ, Array.foldl_push]
      simp only [Fin.val_castSucc]
      rw [ih]
      have hle : min n (m * chunkSize) ≤ min n ((m + 1) * chunkSize) := by
        have : m * chunkSize ≤ (m + 1) * chunkSize := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      by_cases hlt : min n (m * chunkSize) < min n ((m + 1) * chunkSize)
      · simp only [hlt, ↓reduceIte, task_get_spawn]
        exact (hand 0 (min n (m * chunkSize)) (min n ((m + 1) * chunkSize))
          (Nat.zero_le _) hle (Nat.min_le_left _ _)).symm
      · have heq : min n (m * chunkSize) = min n ((m + 1) * chunkSize) := by omega
        simp only [hlt, ↓reduceIte, task_get_pure, Bool.and_true]
        rw [heq]

/-- Observational equivalence of `parallelChunkAll` to sequential evaluation `checkChunk 0 n`
for any conjunctive range predicate `checkChunk`. -/
theorem parallelChunkAll_eq_seq (n minPar maxTasks minChunk : Nat)
    (checkChunk : Nat → Nat → Bool)
    (hempty : ∀ a, a ≤ n → checkChunk a a = true)
    (hand : ∀ a b c, a ≤ b → b ≤ c → c ≤ n →
      checkChunk a c = (checkChunk a b && checkChunk b c)) :
    parallelChunkAll n minPar maxTasks minChunk checkChunk = checkChunk 0 n := by
  unfold parallelChunkAll
  split
  · rfl
  · dsimp only
    split
    · rfl
    · rename_i hcond hnt
      let numTasks := max 1 (min maxTasks ((n + minChunk - 1) / minChunk))
      let chunkSize := (n + numTasks - 1) / numTasks
      have hnt_pos : 0 < numTasks := by omega
      have hcov : n ≤ numTasks * chunkSize := ceil_div_mul_ge n numTasks hnt_pos
      have hlastHi : min n (numTasks * chunkSize) = n := Nat.min_eq_left hcov
      change ((Array.ofFn (n := numTasks - 1) fun t =>
        let lo := min n (t.val * chunkSize)
        let hi := min n ((t.val + 1) * chunkSize)
        if lo < hi then Task.spawn fun _ => checkChunk lo hi else Task.pure true).foldl
          (init := true) (fun acc task => acc && task.get) &&
        (if min n ((numTasks - 1) * chunkSize) < min n (numTasks * chunkSize) then
          checkChunk (min n ((numTasks - 1) * chunkSize)) (min n (numTasks * chunkSize))
        else true)) = checkChunk 0 n
      rw [foldl_chunkAll_eq n chunkSize checkChunk hempty hand (numTasks - 1), hlastHi]
      by_cases hlt : min n ((numTasks - 1) * chunkSize) < n
      · simp only [hlt, ↓reduceIte]
        exact (hand 0 (min n ((numTasks - 1) * chunkSize)) n
          (Nat.zero_le _) (Nat.min_le_left _ _) (Nat.le_refl n)).symm
      · have heq : min n ((numTasks - 1) * chunkSize) = n := by
          have := Nat.min_le_left n ((numTasks - 1) * chunkSize); omega
        simp only [hlt, ↓reduceIte, Bool.and_true]
        rw [heq]

/-! ## `mapRange` / `parallelMap` and `allRange` / `parallelAll` Lemmas -/

@[simp, grind =] theorem mapRange_size {α : Type} (lo hi : Nat) (f : Nat → α) :
    (mapRange lo hi f).size = hi - lo := by
  simp [mapRange]

@[simp, grind =] theorem mapRange_getElem {α : Type} (lo hi : Nat) (f : Nat → α)
    {i : Nat} (hi' : i < (mapRange lo hi f).size) :
    (mapRange lo hi f)[i] = f (lo + i) := by
  simp [mapRange]

theorem mapRange_self {α : Type} (a : Nat) (f : Nat → α) :
    mapRange a a f = #[] := by
  apply Array.ext
  · simp
  · intro i hi; simp at hi

theorem mapRange_append {α : Type} (a b c : Nat) (f : Nat → α) (hab : a ≤ b) (hbc : b ≤ c) :
    mapRange a b f ++ mapRange b c f = mapRange a c f := by
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    rw [mapRange_getElem]
    by_cases h : i < (mapRange a b f).size
    · rw [Array.getElem_append_left h, mapRange_getElem]
    · rw [Array.getElem_append_right (Nat.le_of_not_lt h), mapRange_getElem]
      simp only [mapRange_size] at h ⊢
      congr 1; omega

/-- `parallelMap` equals sequential `mapRange 0 n f`. -/
theorem parallelMap_eq_mapRange {α : Type} (n minPar maxTasks minChunk : Nat) (f : Nat → α) :
    parallelMap n minPar maxTasks minChunk f = mapRange 0 n f :=
  parallelChunks_eq_seq n minPar maxTasks minChunk (fun lo hi => mapRange lo hi f)
    (fun a _ => mapRange_self a f)
    (fun a b c hab hbc _ => mapRange_append a b c f hab hbc)

/-- `parallelMap` equals `Array.ofFn fun i : Fin n => f i.val`. -/
theorem parallelMap_eq_ofFn {α : Type} (n minPar maxTasks minChunk : Nat) (f : Nat → α) :
    parallelMap n minPar maxTasks minChunk f = Array.ofFn (n := n) (fun i => f i.val) := by
  rw [parallelMap_eq_mapRange]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp

@[simp, grind =] theorem parallelMap_size {α : Type} (n minPar maxTasks minChunk : Nat)
    (f : Nat → α) :
    (parallelMap n minPar maxTasks minChunk f).size = n := by
  rw [parallelMap_eq_mapRange]; simp

@[simp, grind =] theorem parallelMap_getElem {α : Type} (n minPar maxTasks minChunk : Nat)
    (f : Nat → α) {i : Nat} (hi : i < (parallelMap n minPar maxTasks minChunk f).size) :
    (parallelMap n minPar maxTasks minChunk f)[i] = f i := by
  have hi' : i < n := by simpa using hi
  simp only [parallelMap_eq_ofFn, Array.getElem_ofFn]

theorem allRangeLoop_eq_true_iff (hi : Nat) (p : Nat → Bool) (lo : Nat) :
    allRangeLoop hi p lo = true ↔ ∀ i, lo ≤ i → i < hi → p i = true := by
  generalize hk : hi - lo = k
  induction k generalizing lo with
  | zero =>
      have hge : ¬ lo < hi := by omega
      unfold allRangeLoop
      simp only [hge, ↓reduceIte, true_iff]
      intro i h1 h2; omega
  | succ k ih =>
      have hlt : lo < hi := by omega
      rw [allRangeLoop]
      simp only [hlt, ↓reduceIte]
      cases hp : p lo
      · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
        intro h
        have hlo := h lo (Nat.le_refl _) hlt
        rw [hp] at hlo
        cases hlo
      · simp only [↓reduceIte]
        rw [ih (lo + 1) (by omega)]
        constructor
        · intro h i h1 h2
          by_cases heq : i = lo
          · subst heq; exact hp
          · exact h i (by omega) h2
        · intro h i h1 h2
          exact h i (by omega) h2

/-- `allRange lo hi p = true` iff `p i = true` for every `i ∈ [lo, hi)`. -/
@[simp] theorem allRange_eq_true_iff (lo hi : Nat) (p : Nat → Bool) :
    allRange lo hi p = true ↔ ∀ i, lo ≤ i → i < hi → p i = true :=
  allRangeLoop_eq_true_iff hi p lo

theorem allRange_self (a : Nat) (p : Nat → Bool) : allRange a a p = true := by
  rw [allRange_eq_true_iff]; intro i h1 h2; omega

theorem allRange_append (a b c : Nat) (p : Nat → Bool) (hab : a ≤ b) (hbc : b ≤ c) :
    allRange a c p = (allRange a b p && allRange b c p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, allRange_eq_true_iff]
  constructor
  · intro h
    exact ⟨fun i h1 h2 => h i h1 (by omega), fun i h1 h2 => h i (by omega) h2⟩
  · rintro ⟨h1, h2⟩ i ha hc
    by_cases hlt : i < b
    · exact h1 i ha hlt
    · exact h2 i (by omega) hc

/-- `parallelAll` equals sequential `allRange 0 n p`. -/
theorem parallelAll_eq_allRange (n minPar maxTasks minChunk : Nat) (p : Nat → Bool) :
    parallelAll n minPar maxTasks minChunk p = allRange 0 n p :=
  parallelChunkAll_eq_seq n minPar maxTasks minChunk (fun lo hi => allRange lo hi p)
    (fun a _ => allRange_self a p)
    (fun a b c hab hbc _ => allRange_append a b c p hab hbc)

/-- `parallelAll n ... p = true` iff `p i = true` for every `i < n`. -/
@[simp] theorem parallelAll_eq_true_iff (n minPar maxTasks minChunk : Nat) (p : Nat → Bool) :
    parallelAll n minPar maxTasks minChunk p = true ↔ ∀ i, i < n → p i = true := by
  rw [parallelAll_eq_allRange, allRange_eq_true_iff]
  constructor
  · intro h i hi; exact h i (Nat.zero_le _) hi
  · intro h i _ hi; exact h i hi

end Lurk.Util
