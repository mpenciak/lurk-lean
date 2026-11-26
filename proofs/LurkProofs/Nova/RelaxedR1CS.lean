module

public import Lurk.Nova.RelaxedR1CS
public import LurkProofs.PastaField
public import LurkProofs.Compiler
public import LurkProofs.Gadgets.CurveGroup

/-!
# Formal Verification of Native Relaxed R1CS (`Lurk/Nova/RelaxedR1CS.lean`)

Verifies the native Nova Relaxed R1CS layer for both halves of the Pallas/Vesta cycle
(`Lurk.Nova.Pallas` over `VestaFp` and `Lurk.Nova.Vesta` over `PallasFp`):

1. **Shape well-formedness & Nova variable layout**: characterizes `R1CSShape.rowsInBounds`,
   `R1CSShape.isWellFormed`, and the exact bijection between `Compile.lean`'s `(aux, 1, pub)` wire
   numbering (`Var.col`, `oneCol`) and Nova's relaxed variable vector `z = (W, u, X)`
   (`R1CSShape.assembleRelaxed`), together with `vecAddScaled` / `vecAddScaledChecked` and
   `Row.eval` linearity.
2. **Parallel & unboxed fast-path equivalence**: proves that the `Task.spawn`-parallelized and
   register-unboxed 4-limb kernels (`evalRowFast`, `evalRowDualFast`, `mulVec`,
   `evalRowVestaLoop`, `evalRowDualVestaLoop`, `evalRowPallasLoop`, `evalRowDualPallasLoop`,
   `computeCrossTermFast`, `computeCrossTermAndSatFast`, `isSatConstraintsFast`,
   `isSatRelaxedConstraintsFast`, `isSat`, `isSatRelaxed`) agree exactly with the algebraic
   `Row.eval` / `R1CS.isSat` specifications.
3. **Core Relaxed R1CS folding algebra (polymorphic over `[FieldModel F]`, instantiated to
   `VestaFp` and `PallasFp`)**:
   - `RelaxedR1CSInstance.default` / `RelaxedR1CSWitness.default` and `fromR1CS` satisfaction,
   - Folding completeness for any scalar challenge `r`,
   - 3-challenge Vandermonde extraction soundness (3 pairwise distinct challenges `r₁, r₂, r₃`
     extracting `(U1, W1)` relaxed satisfaction, `(u2, W2)` standard satisfaction, and
     `T = computeCrossTerm shape U1.u z1 z2`),
   - Checked folding (`vecAddScaledChecked`, `RelaxedR1CSWitness.foldChecked`,
     `RelaxedR1CSInstance.foldChecked`) agreement.
4. **Commitment-homomorphism preservation (`Pallas` and `Vesta`)**: parameterized by abstract
   `CurveHomomorphic` and `PedersenHomomorphic ck` hypotheses targeting Mathlib's
   `WeierstrassCurve.Affine.Point`, proves `commitWitness`, `commitRelaxedWitness`, `commitT`
   (including the zero-`U1` fast path), `isSat`, `isSatRelaxed`, and `fold` preserve commitment
   consistency and admit full committed 3-challenge extraction.
-/

@[expose] public section

namespace Lurk.Nova

/-! ## Section 1: Loop & Parallel Chunking Infrastructure -/

section LoopHelpers

private theorem range_size_step_one (lo hi : Nat) :
    ([lo:hi] : Std.Legacy.Range).size = hi - lo := by
  simp [Std.Legacy.Range.size]

private theorem foldl_push_toList {α β : Type} (l : List α) (init : Array β) (f : α → β) :
    (l.foldl (fun acc x => acc.push (f x)) init).toList = init.toList ++ l.map f := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [ih (init.push (f x)), Array.toList_push, List.append_assoc, List.singleton_append]

private theorem ite_yield {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (@ite (Id (ForInStep β)) c _ (ForInStep.yield a) (ForInStep.yield b)) =
      (ForInStep.yield (if c then a else b) : Id (ForInStep β)) := by
  split_ifs <;> rfl

private theorem dite_yield {β : Type} (c : Prop) [Decidable c] (a : c → β) (b : ¬ c → β) :
    (@dite (Id (ForInStep β)) c _ (fun h => ForInStep.yield (a h)) (fun h => ForInStep.yield (b h))) =
      (ForInStep.yield (if h : c then a h else b h) : Id (ForInStep β)) := by
  split_ifs <;> rfl

private theorem list_forIn_id_yield {α β : Type} (l : List α) (init : β) (f : α → β → β) :
    forIn (m := Id) l init (fun a b => ForInStep.yield (f a b)) =
      l.foldl (fun b a => f a b) init := by
  simpa [pure] using (List.forIn_pure_yield_eq_foldl (m := Id) (l := l) f init)

private theorem range_push_toList {α : Type} (lo hi : Nat) (f : Nat → α) :
    (Id.run do
      let mut chunk := Array.emptyWithCapacity (hi - lo)
      for i in [lo:hi] do
        chunk := chunk.push (f i)
      return chunk).toList = (List.range' lo (hi - lo)).map f := by
  dsimp only [bind, pure, Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_id_yield]
  simp only [range_size_step_one]
  rw [foldl_push_toList]
  simp

private theorem forIn_list_early_false {α : Type} (l : List α) (p : α → Bool) :
    (forIn (m := Id) l ((none : Option Bool), ()) fun x _ =>
        if !p x then ForInStep.done (some false, ())
        else ForInStep.yield (none, ())).1 =
      if ∀ x ∈ l, p x = true then none else some false := by
  induction l with
  | nil => simp [pure]
  | cons x xs ih =>
      by_cases hx : p x = true
      · simp only [List.forIn_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          bind, List.mem_cons, forall_eq_or_imp, true_and]
        exact ih
      · have hxf : (!p x) = true := by cases h : p x <;> simp_all
        simp only [List.forIn_cons, hxf, ↓reduceIte, bind, pure, List.mem_cons]
        split_ifs with h
        · exact absurd (h x (List.mem_cons_self ..)) hx
        · rfl

private theorem range_early_false (lo hi : Nat) (p : Nat → Bool) :
    (Id.run do
      for i in [lo:hi] do
        if !p i then return false
      return true) = true ↔ ∀ i, lo ≤ i → i < hi → p i = true := by
  dsimp only [bind, pure, Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_step_one]
  dsimp only
  rw [forIn_list_early_false]
  split_ifs with h
  · simp only [true_iff]
    intro i hlo hhi
    exact h i (List.mem_range'_1.mpr ⟨hlo, by omega⟩)
  · simp only [false_iff]
    intro hall
    apply h
    intro i hi_mem
    have ⟨h1, h2⟩ := List.mem_range'_1.mp hi_mem
    exact hall i h1 (by omega)

private theorem range_push_and_bool {α : Type} (lo hi : Nat) (f : Nat → α) (p : Nat → Bool) :
    let res := Id.run do
      let mut chunk := Array.emptyWithCapacity (hi - lo)
      let mut ok := true
      for i in [lo:hi] do
        if !p i then ok := false
        chunk := chunk.push (f i)
      return (chunk, ok)
    res.1.toList = (List.range' lo (hi - lo)).map f ∧
      (res.2 = true ↔ ∀ i, lo ≤ i → i < hi → p i = true) := by
  have hfold : ∀ (l : List Nat) (arr : Array α) (ok : Bool),
      let r := l.foldl
        (fun (st : Array α × Bool) i =>
          if (!p i) = true then (st.1.push (f i), false) else (st.1.push (f i), st.2))
        (arr, ok)
      r.1.toList = arr.toList ++ l.map f ∧
        (r.2 = true ↔ ok = true ∧ ∀ i ∈ l, p i = true) := by
    intro l
    induction l with
    | nil => intro arr ok; simp
    | cons x xs ih =>
        intro arr ok
        dsimp only
        simp only [List.foldl_cons, List.map_cons, List.mem_cons, forall_eq_or_imp]
        by_cases hpx : p x = true
        · simp only [hpx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
          have hstep := ih (arr.push (f x)) ok
          refine ⟨?_, hstep.2⟩
          rw [hstep.1, Array.toList_push, List.append_assoc, List.singleton_append]
        · have hpxf : (!p x) = true := by cases h : p x <;> simp_all
          simp only [hpxf, ↓reduceIte]
          have hstep := ih (arr.push (f x)) false
          refine ⟨?_, ?_⟩
          · rw [hstep.1, Array.toList_push, List.append_assoc, List.singleton_append]
          · rw [hstep.2]
            simp [hpx]
  dsimp only [bind, pure, Id.run]
  simp_rw [ite_yield]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_id_yield]
  simp only [range_size_step_one]
  have h := hfold (List.range' lo (hi - lo)) (Array.emptyWithCapacity (hi - lo)) true
  refine ⟨by simpa using h.1, ?_⟩
  rw [h.2]
  simp only [true_and]
  constructor
  · intro hall i hlo hhi
    exact hall i (List.mem_range'_1.mpr ⟨hlo, by omega⟩)
  · intro hall i hi_mem
    have ⟨h1, h2⟩ := List.mem_range'_1.mp hi_mem
    exact hall i h1 (by omega)

private theorem range'_append_min (m a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    List.range' (min m a) (min m b - min m a) ++ List.range' (min m b) (min m c - min m b) =
      List.range' (min m a) (min m c - min m a) := by
  have h1 : min m a ≤ min m b := by omega
  have h2 : min m b ≤ min m c := by omega
  have h3 : min m a + 1 * (min m b - min m a) = min m b := by omega
  have h4 : (min m b - min m a) + (min m c - min m b) = min m c - min m a := by omega
  have h := List.range'_append (s := min m a) (m := min m b - min m a) (n := min m c - min m b) (step := 1)
  rw [h3, h4] at h
  exact h

private theorem ceil_div_mul_ge (m k : Nat) (hk : 1 ≤ k) :
    m ≤ k * ((m + k - 1) / k) := by
  have hdiv : m + k - 1 = k * ((m + k - 1) / k) + (m + k - 1) % k :=
    (Nat.div_add_mod (m + k - 1) k).symm
  have hmod : (m + k - 1) % k < k := Nat.mod_lt _ (by omega)
  omega

private theorem not_lt_min_add_eq (m lo cs : Nat) (h : ¬ lo < min m (lo + cs)) :
    min m lo = min m (lo + cs) := by
  omega

private theorem foldl_append_task_toList {α : Type} (l : List (Task (Array α))) (init : Array α) :
    (l.foldl (fun out (task : Task (Array α)) => out ++ task.get) init).toList =
      init.toList ++ l.flatMap (fun task => task.get.toList) := by
  induction l generalizing init with
  | nil => simp
  | cons t ts ih =>
      simp only [List.foldl_cons, List.flatMap_cons]
      rw [ih (init ++ t.get), Array.toList_append, List.append_assoc]

private theorem parallelChunkMap_toList {α : Type} (m numTasks : Nat) (hnt : 1 ≤ numTasks)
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
          have h1 := range'_append_min m 0 lo (lo + chunkSize) (Nat.zero_le _) (Nat.le_add_right _ _)
          simpa [hmin_lo, hi] using h1
        · simp only [hlt, ↓reduceIte]
          rw [ih, hmul_succ, not_lt_min_add_eq m lo chunkSize hlt]
  dsimp only [bind, pure, Id.run]
  simp_rw [ite_yield]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_id_yield]
  simp only [range_size_step_one, Nat.sub_zero]
  rw [← Array.forIn_toList, list_forIn_id_yield]
  simp only [Array.toList_append]
  rw [foldl_append_task_toList]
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
    exact ceil_div_mul_ge m numTasks hnt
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

private theorem parallelChunkAll_eq_true_iff (m numTasks : Nat) (hnt : 1 ≤ numTasks)
    (g : Nat → Nat → Bool) (p : Nat → Bool)
    (hg : ∀ lo hi, hi ≤ m → (g lo hi = true ↔ ∀ i, lo ≤ i → i < hi → p i = true)) :
    (Id.run do
      let chunkSize := (m + numTasks - 1) / numTasks
      let mut tasks : Array (Task Bool) := Array.emptyWithCapacity (numTasks - 1)
      for t in [:numTasks - 1] do
        let lo := t * chunkSize
        let hi := min m (lo + chunkSize)
        if lo < hi then
          tasks := tasks.push (Task.spawn fun _ => g lo hi)
      let lastLo := (numTasks - 1) * chunkSize
      let lastHi := min m (lastLo + chunkSize)
      let mut ok := g lastLo lastHi
      for task in tasks do
        if !task.get then ok := false
      return ok) = true ↔ ∀ i < m, p i = true := by
  set chunkSize := (m + numTasks - 1) / numTasks
  have hfold_ok : ∀ (l : List (Task Bool)) (init : Bool),
      l.foldl (fun ok (task : Task Bool) => if (!task.get) = true then false else ok) init = true ↔
        init = true ∧ ∀ t ∈ l, t.get = true := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons t ts ih =>
        intro init
        simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
        rw [ih]
        cases ht : t.get <;> cases init <;> simp
  have htasks_all : ∀ (k : Nat),
      (∀ task ∈ ((List.range' 0 k).foldl
        (fun (tasks : Array (Task Bool)) t =>
          if t * chunkSize < min m (t * chunkSize + chunkSize) then
            tasks.push (Task.spawn fun _ => g (t * chunkSize) (min m (t * chunkSize + chunkSize)))
          else tasks)
        (Array.emptyWithCapacity (numTasks - 1))).toList, task.get = true) ↔
        ∀ i < min m (k * chunkSize), p i = true := by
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
        · simp only [hlt, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton]
          have hiff : ∀ (l : List (Task Bool)) (t0 : Task Bool),
              (∀ task : Task Bool, (task ∈ l ∨ task = t0) → task.get = true) ↔
              (∀ task ∈ l, task.get = true) ∧ t0.get = true := by
            intro l t0
            constructor
            · intro h; exact ⟨fun t ht => h t (Or.inl ht), h _ (Or.inr rfl)⟩
            · rintro ⟨h1, h2⟩ t (ht | rfl); exact h1 t ht; exact h2
          rw [hiff, ih]
          have hget : (Task.spawn fun _ => g lo hi).get = g lo hi := rfl
          rw [hget, hg lo hi (Nat.min_le_left _ _), hmul_succ]
          have hmin_lo : min m lo = lo := by omega
          rw [hmin_lo]
          constructor
          · rintro ⟨h1, h2⟩ i hi_lt
            by_cases h : i < lo
            · exact h1 i h
            · exact h2 i (by omega) hi_lt
          · intro hall
            exact ⟨fun i hi_lt => hall i (by omega), fun i h1 h2 => hall i h2⟩
        · simp only [hlt, ↓reduceIte]
          rw [ih, hmul_succ, not_lt_min_add_eq m lo chunkSize hlt]
  dsimp only [bind, pure, Id.run]
  simp_rw [ite_yield]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_id_yield]
  simp only [range_size_step_one, Nat.sub_zero]
  rw [← Array.forIn_toList, list_forIn_id_yield]
  rw [hfold_ok, htasks_all (numTasks - 1)]
  set lastLo := (numTasks - 1) * chunkSize
  set lastHi := min m (lastLo + chunkSize)
  rw [hg lastLo lastHi (Nat.min_le_left _ _)]
  have hcover : m ≤ lastLo + chunkSize := by
    have hmul : lastLo + chunkSize = numTasks * chunkSize := by
      simp only [lastLo]
      have : numTasks = (numTasks - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
    rw [hmul]
    exact ceil_div_mul_ge m numTasks hnt
  have hlastHi : lastHi = m := Nat.min_eq_left hcover
  rw [hlastHi]
  constructor
  · rintro ⟨hlast, hprev⟩ i hi
    by_cases h : i < lastLo
    · exact hprev i (by omega)
    · exact hlast i (by omega) hi
  · intro hall
    exact ⟨fun i _ hhi => hall i hhi, fun i hi => hall i (by omega)⟩

private theorem parallelChunkMapAll_spec {α : Type} (m numTasks : Nat) (hnt : 1 ≤ numTasks)
    (g : Nat → Nat → Array α × Bool) (f : Nat → α) (p : Nat → Bool)
    (hg : ∀ lo hi, hi ≤ m →
      (g lo hi).1.toList = (List.range' lo (hi - lo)).map f ∧
      ((g lo hi).2 = true ↔ ∀ i, lo ≤ i → i < hi → p i = true)) :
    let res := Id.run do
      let chunkSize := (m + numTasks - 1) / numTasks
      let mut tasks : Array (Task (Array α × Bool)) := Array.emptyWithCapacity (numTasks - 1)
      for t in [:numTasks - 1] do
        let lo := t * chunkSize
        let hi := min m (lo + chunkSize)
        if lo < hi then
          tasks := tasks.push (Task.spawn fun _ => g lo hi)
      let lastLo := (numTasks - 1) * chunkSize
      let lastHi := min m (lastLo + chunkSize)
      let (lastChunk, lastOk) := g lastLo lastHi
      let mut T := Array.emptyWithCapacity m
      let mut allOk := lastOk
      for task in tasks do
        let (ch, ok) := task.get
        T := T ++ ch
        if !ok then allOk := false
      T := T ++ lastChunk
      return (T, allOk)
    res.1.toList = (List.range' 0 m).map f ∧ (res.2 = true ↔ ∀ i < m, p i = true) := by
  set chunkSize := (m + numTasks - 1) / numTasks
  have hfold_pair : ∀ (l : List (Task (Array α × Bool))) (initT : Array α) (initOk : Bool),
      let r := l.foldl
        (fun (st : Array α × Bool) (task : Task (Array α × Bool)) =>
          if (!task.get.2) = true then (st.1 ++ task.get.1, false)
          else (st.1 ++ task.get.1, st.2))
        (initT, initOk)
      r.1.toList = initT.toList ++ l.flatMap (fun t => t.get.1.toList) ∧
        (r.2 = true ↔ initOk = true ∧ ∀ t ∈ l, t.get.2 = true) := by
    intro l
    induction l with
    | nil => intro initT initOk; simp
    | cons t ts ih =>
        intro initT initOk
        dsimp only
        simp only [List.foldl_cons, List.flatMap_cons, List.mem_cons, forall_eq_or_imp]
        by_cases ht : t.get.2 = true
        · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
          have hstep := ih (initT ++ t.get.1) initOk
          refine ⟨?_, hstep.2⟩
          rw [hstep.1, Array.toList_append, List.append_assoc]
        · have htf : (!t.get.2) = true := by cases h : t.get.2 <;> simp_all
          simp only [htf, ↓reduceIte]
          have hstep := ih (initT ++ t.get.1) false
          refine ⟨?_, ?_⟩
          · rw [hstep.1, Array.toList_append, List.append_assoc]
          · rw [hstep.2]
            simp [ht]
  have htasks : ∀ (k : Nat),
      ((List.range' 0 k).foldl
        (fun (tasks : Array (Task (Array α × Bool))) t =>
          if t * chunkSize < min m (t * chunkSize + chunkSize) then
            tasks.push (Task.spawn fun _ => g (t * chunkSize) (min m (t * chunkSize + chunkSize)))
          else tasks)
        (Array.emptyWithCapacity (numTasks - 1))).toList.flatMap (fun task => task.get.1.toList) =
        (List.range' 0 (min m (k * chunkSize))).map f ∧
      ((∀ task ∈ ((List.range' 0 k).foldl
        (fun (tasks : Array (Task (Array α × Bool))) t =>
          if t * chunkSize < min m (t * chunkSize + chunkSize) then
            tasks.push (Task.spawn fun _ => g (t * chunkSize) (min m (t * chunkSize + chunkSize)))
          else tasks)
        (Array.emptyWithCapacity (numTasks - 1))).toList, task.get.2 = true) ↔
        ∀ i < min m (k * chunkSize), p i = true) := by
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
            List.flatMap_nil, List.append_nil, List.mem_append, List.mem_singleton]
          have hget : (Task.spawn fun _ => g lo hi).get = g lo hi := rfl
          have hgi := hg lo hi (Nat.min_le_left _ _)
          have hmin_lo : min m lo = lo := by omega
          refine ⟨?_, ?_⟩
          · rw [ih.1, hget, hgi.1, ← List.map_append, hmul_succ]
            congr 1
            have h1 := range'_append_min m 0 lo (lo + chunkSize) (Nat.zero_le _) (Nat.le_add_right _ _)
            simpa [hmin_lo, hi] using h1
          · have hiff : ∀ (l : List (Task (Array α × Bool))) (t0 : Task (Array α × Bool)),
                (∀ task : Task (Array α × Bool), (task ∈ l ∨ task = t0) → task.get.2 = true) ↔
                (∀ task ∈ l, task.get.2 = true) ∧ t0.get.2 = true := by
              intro l t0
              constructor
              · intro h; exact ⟨fun t ht => h t (Or.inl ht), h _ (Or.inr rfl)⟩
              · rintro ⟨h1, h2⟩ t (ht | rfl); exact h1 t ht; exact h2
            rw [hiff, ih.2, hget, hgi.2, hmul_succ, hmin_lo]
            constructor
            · rintro ⟨h1, h2⟩ i hi_lt
              by_cases h : i < lo
              · exact h1 i h
              · exact h2 i (by omega) hi_lt
            · intro hall
              exact ⟨fun i hi_lt => hall i (by omega), fun i h1 h2 => hall i h2⟩
        · simp only [hlt, ↓reduceIte]
          rw [hmul_succ, ← not_lt_min_add_eq m lo chunkSize hlt]
          exact ih
  dsimp only [bind, pure, Id.run]
  simp_rw [ite_yield]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_id_yield]
  simp only [range_size_step_one, Nat.sub_zero]
  rw [← Array.forIn_toList, list_forIn_id_yield]
  set lastLo := (numTasks - 1) * chunkSize
  set lastHi := min m (lastLo + chunkSize)
  have hcover : m ≤ lastLo + chunkSize := by
    have hmul : lastLo + chunkSize = numTasks * chunkSize := by
      simp only [lastLo]
      have : numTasks = (numTasks - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
    rw [hmul]
    exact ceil_div_mul_ge m numTasks hnt
  have hlastHi : lastHi = m := Nat.min_eq_left hcover
  have hp := hfold_pair
    ((List.range' 0 (numTasks - 1)).foldl
      (fun (tasks : Array (Task (Array α × Bool))) t =>
        if t * chunkSize < min m (t * chunkSize + chunkSize) then
          tasks.push (Task.spawn fun _ => g (t * chunkSize) (min m (t * chunkSize + chunkSize)))
        else tasks)
      (Array.emptyWithCapacity (numTasks - 1))).toList
    (Array.emptyWithCapacity m) (g lastLo lastHi).2
  have ht := htasks (numTasks - 1)
  have hglast := hg lastLo lastHi (Nat.min_le_left _ _)
  refine ⟨?_, ?_⟩
  · have hempty : (Array.emptyWithCapacity (α := α) m).toList = [] := by simp
    rw [Array.toList_append, hp.1, hempty, List.nil_append,
      ht.1, hglast.1, ← List.map_append]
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
  · rw [hp.2, ht.2, hglast.2, hlastHi]
    constructor
    · rintro ⟨hlast, hprev⟩ i hi
      by_cases h : i < lastLo
      · exact hprev i (by omega)
      · exact hlast i (by omega) hi
    · intro hall
      exact ⟨fun i _ hhi => hall i hhi, fun i hi => hall i (by omega)⟩

end LoopHelpers

/-! ## Section 2: Shape Well-Formedness, Nova Variable Layout, `vecAddScaled`, and `Row.eval` -/

section ShapeAndLayout

private theorem getD_of_lt {α : Type} (a : Array α) {i : Nat} (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, h]

private theorem getD_of_ge {α : Type} (a : Array α) {i : Nat} (d : α) (h : a.size ≤ i) :
    a.getD i d = d := by
  have hnot : ¬ i < a.size := Nat.not_lt.mpr h
  simp [Array.getD, hnot]

/-- `R1CSShape.rowsInBounds rows n = true` iff every column index in every row is `< n`. -/
theorem R1CSShape.rowsInBounds_eq_true_iff {F : Type} (rows : Array (Row F)) (n : Nat) :
    R1CSShape.rowsInBounds rows n = true ↔ ∀ row ∈ rows.toList, ∀ p ∈ row.toList, p.1 < n := by
  unfold R1CSShape.rowsInBounds
  dsimp only [bind, pure, Id.run]
  rw [← Array.forIn_toList]
  have hrow : ∀ (row : Row F),
      (forIn (m := Id) row ((none : Option Bool), ()) fun (x : Nat × F) _ =>
        if x.1 ≥ n then ForInStep.done (some false, ()) else ForInStep.yield (none, ())).1 =
      if ∀ p ∈ row.toList, p.1 < n then none else some false := by
    intro row
    rw [← Array.forIn_toList]
    have hcongr : (forIn (m := Id) row.toList ((none : Option Bool), ()) fun (x : Nat × F) _ =>
        if x.1 ≥ n then ForInStep.done (some false, ()) else ForInStep.yield (none, ())) =
      forIn (m := Id) row.toList ((none : Option Bool), ()) fun p _ =>
        if !(decide (p.1 < n)) then ForInStep.done (some false, ()) else ForInStep.yield (none, ()) := by
      congr 1; funext p _
      by_cases h : p.1 < n
      · have hge : ¬ p.1 ≥ n := by omega
        simp [h, hge]
      · have hge : p.1 ≥ n := by omega
        simp [h, hge]
    rw [hcongr, forIn_list_early_false]
    simp only [decide_eq_true_eq]
  generalize rows.toList = l
  induction l with
  | nil => simp [pure]
  | cons a as ih =>
      rw [List.forIn_cons]
      dsimp only [bind]
      rw [hrow a]
      by_cases ha : ∀ p ∈ a.toList, p.1 < n
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
        dsimp only
        exact ih.trans ⟨fun h r hr => (List.mem_cons.mp hr).elim (· ▸ ha) (h r),
          fun h r hr => h r (List.mem_cons_of_mem _ hr)⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
        simp only [pure, Bool.false_eq_true, false_iff]
        intro hall
        exact ha (hall a (List.mem_cons_self ..))

/-- Characterization of `R1CSShape.isWellFormed`: 64-bit dimension bounds (`< UInt64.size`,
preventing `.toUInt64` digest aliasing), equal row counts across `A`, `B`, `C`, and every sparse
matrix entry column strictly below `s.numVars`. -/
theorem R1CSShape.isWellFormed_eq_true_iff {F : Type} (s : R1CSShape F) :
    s.isWellFormed = true ↔
      s.numVars < UInt64.size ∧
      s.numPub < UInt64.size ∧
      s.numAux < UInt64.size ∧
      s.numCons < UInt64.size ∧
      s.r1cs.a.size = s.r1cs.b.size ∧
      s.r1cs.a.size = s.r1cs.c.size ∧
      (∀ row ∈ s.r1cs.a.toList, ∀ p ∈ row.toList, p.1 < s.numVars) ∧
      (∀ row ∈ s.r1cs.b.toList, ∀ p ∈ row.toList, p.1 < s.numVars) ∧
      (∀ row ∈ s.r1cs.c.toList, ∀ p ∈ row.toList, p.1 < s.numVars) := by
  unfold R1CSShape.isWellFormed
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, R1CSShape.rowsInBounds_eq_true_iff]
  tauto

private theorem lin_collect_col_lt {F : Type} [PrimeField F] (numPub numAux : Nat)
    (l : Lin F) (coef : F) (acc : Row F)
    (hl : l.inRange numPub numAux = true)
    (hacc : ∀ p ∈ acc.toList, p.1 < numAux + 1 + numPub) :
    ∀ p ∈ (l.collect numAux coef acc).toList, p.1 < numAux + 1 + numPub := by
  induction l generalizing coef acc with
  | var v =>
      intro p hp
      simp only [Lin.collect, Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hacc p hp
      · cases v with
        | aux i =>
            simp only [Lin.inRange, decide_eq_true_eq] at hl
            simp only [Var.col]; omega
        | pub i =>
            simp only [Lin.inRange, decide_eq_true_eq] at hl
            simp only [Var.col]; omega
  | const c =>
      intro p hp
      simp only [Lin.collect, Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hacc p hp
      · simp only [oneCol]; omega
  | add a b iha ihb =>
      simp only [Lin.inRange, Bool.and_eq_true] at hl
      exact ihb coef _ hl.2 (iha coef acc hl.1 hacc)
  | sub a b iha ihb =>
      simp only [Lin.inRange, Bool.and_eq_true] at hl
      exact ihb (-coef) _ hl.2 (iha coef acc hl.1 hacc)
  | neg a iha =>
      exact iha (-coef) acc hl hacc
  | scale c a iha =>
      exact iha (coef * c) acc hl hacc

private theorem mergeRowAux_col_lt {F : Type} [PrimeField F] (bound : Nat)
    (rest acc : List (Nat × F))
    (hacc : ∀ p ∈ acc, p.1 < bound) (hrest : ∀ p ∈ rest, p.1 < bound) :
    ∀ p ∈ mergeRowAux acc rest, p.1 < bound := by
  induction rest generalizing acc with
  | nil =>
      intro p hp
      simp only [mergeRowAux, List.mem_reverse] at hp
      exact hacc p hp
  | cons hd tl ih =>
      rcases hd with ⟨j, c⟩
      have hhd : j < bound := hrest (j, c) (List.mem_cons_self ..)
      have htl : ∀ p ∈ tl, p.1 < bound := fun p hp => hrest p (List.mem_cons_of_mem _ hp)
      cases acc with
      | nil =>
          simp only [mergeRowAux]
          split_ifs
          · exact ih [] hacc htl
          · exact ih [(j, c)] (by simpa using hhd) htl
      | cons hd' tail =>
          rcases hd' with ⟨j', c'⟩
          have hhd' : j' < bound := hacc (j', c') (List.mem_cons_self ..)
          have htail : ∀ p ∈ tail, p.1 < bound := fun p hp => hacc p (List.mem_cons_of_mem _ hp)
          simp only [mergeRowAux]
          split_ifs
          · exact ih tail htail htl
          · refine ih ((j', c' + c) :: tail) ?_ htl
            intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact hhd'
            · exact htail p hp
          · exact ih ((j', c') :: tail) hacc htl
          · refine ih ((j, c) :: (j', c') :: tail) ?_ htl
            intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact hhd
            · exact hacc p (List.mem_cons.mpr hp)

private theorem lin_toRow_col_lt {F : Type} [PrimeField F] (numPub numAux : Nat)
    (l : Lin F) (hl : l.inRange numPub numAux = true) :
    ∀ p ∈ (l.toRow numAux).toList, p.1 < numAux + 1 + numPub := by
  unfold Lin.toRow
  rw [List.toList_toArray]
  apply mergeRowAux_col_lt (numAux + 1 + numPub) _ [] (fun _ h => by cases h)
  intro p hp
  have hmem := (List.mergeSort_perm _ _).subset hp
  exact lin_collect_col_lt numPub numAux l 1 #[] hl (fun _ h => by cases h) p hmem

/-- Every circuit compiled by `compileOps` whose total variable and constraint counts fit in
`UInt64` yields a well-formed `R1CSShape`. -/
theorem R1CSShape.ofCompiled_isWellFormed {F H : Type} [PrimeField F]
    {numPub : Nat} {ops : List (Op F H)} {c : Compiled F H}
    (hcomp : compileOps numPub ops = .ok c)
    (hvars : (R1CSShape.ofCompiled c).numVars < UInt64.size)
    (hcons : (R1CSShape.ofCompiled c).numCons < UInt64.size) :
    (R1CSShape.ofCompiled c).isWellFormed = true := by
  obtain ⟨hpub, haux, _, ha, hb, hc, hrange, _⟩ := compileOps_spec hcomp
  rw [R1CSShape.isWellFormed_eq_true_iff]
  have hab : c.shape.a.size = c.shape.b.size := by
    have haL := congrArg List.length ha
    have hbL := congrArg List.length hb
    simp only [Array.length_toList, List.length_map] at haL hbL
    omega
  have hac : c.shape.a.size = c.shape.c.size := by
    have haL := congrArg List.length ha
    have hcL := congrArg List.length hc
    simp only [Array.length_toList, List.length_map] at haL hcL
    omega
  have hnumVars : (R1CSShape.ofCompiled c).numVars = allocCount ops + 1 + numPub := by
    simp [R1CSShape.ofCompiled, R1CSShape.numVars, R1CS.numVars, haux, hpub]
  have hpubLt : (R1CSShape.ofCompiled c).numPub < UInt64.size := by
    simp only [R1CSShape.ofCompiled, R1CSShape.numPub, hpub]
    omega
  have hauxLt : (R1CSShape.ofCompiled c).numAux < UInt64.size := by
    simp only [R1CSShape.ofCompiled, R1CSShape.numAux, haux]
    omega
  refine ⟨hvars, hpubLt, hauxLt, hcons, hab, hac, ?_, ?_, ?_⟩
  · intro row hrow
    rw [R1CSShape.ofCompiled, ha, List.mem_map] at hrow
    rcases hrow with ⟨t, ht, rfl⟩
    rw [hnumVars]
    exact lin_toRow_col_lt numPub (allocCount ops) t.1 (hrange t ht).1
  · intro row hrow
    rw [R1CSShape.ofCompiled, hb, List.mem_map] at hrow
    rcases hrow with ⟨t, ht, rfl⟩
    rw [hnumVars]
    exact lin_toRow_col_lt numPub (allocCount ops) t.2.1 (hrange t ht).2.1
  · intro row hrow
    rw [R1CSShape.ofCompiled, hc, List.mem_map] at hrow
    rcases hrow with ⟨t, ht, rfl⟩
    rw [hnumVars]
    exact lin_toRow_col_lt numPub (allocCount ops) t.2.2 (hrange t ht).2.2

/-! ### Nova variable vector `z = (W, u, X)` layout & column bijection -/

/-- `R1CSShape.assemble` is definitionally identical to `Compile.lean`'s `R1CS.assemble`. -/
theorem R1CSShape.assemble_eq_r1cs_assemble {F : Type} [PrimeField F] (W X : Array F) :
    R1CSShape.assemble W X = R1CS.assemble W X := rfl

/-- Total length of `R1CSShape.assembleRelaxed W u X`. -/
@[simp] theorem R1CSShape.assembleRelaxed_size {F : Type} (W : Array F) (u : F) (X : Array F) :
    (R1CSShape.assembleRelaxed W u X).size = W.size + 1 + X.size := by
  simp [R1CSShape.assembleRelaxed]

/-- Bijection between the logical wire namespace `(Fin numAux ⊕ Unit ⊕ Fin numPub)` (aux wires,
the relaxation/constant wire `oneCol`, and public inputs) and Nova's column indices
`Fin (numAux + 1 + numPub)` matching `Compile.lean`'s `Var.col` and `oneCol`. -/
def wireToCol (numAux numPub : Nat) :
    Fin numAux ⊕ Unit ⊕ Fin numPub → Fin (numAux + 1 + numPub)
  | .inl i => ⟨(Var.aux i.val).col numAux, by simp only [Var.col]; omega⟩
  | .inr (.inl ()) => ⟨oneCol numAux, by simp only [oneCol]; omega⟩
  | .inr (.inr i) => ⟨(Var.pub i.val).col numAux, by simp only [Var.col]; omega⟩

/-- Inverse map from Nova column indices `Fin (numAux + 1 + numPub)` back to the logical wire
namespace `(Fin numAux ⊕ Unit ⊕ Fin numPub)`. -/
def colToWire (numAux numPub : Nat) (j : Fin (numAux + 1 + numPub)) :
    Fin numAux ⊕ Unit ⊕ Fin numPub :=
  if h1 : j.val < numAux then
    .inl ⟨j.val, h1⟩
  else if h2 : j.val = numAux then
    .inr (.inl ())
  else
    .inr (.inr ⟨j.val - (numAux + 1), by omega⟩)

theorem colToWire_wireToCol (numAux numPub : Nat) (w : Fin numAux ⊕ Unit ⊕ Fin numPub) :
    colToWire numAux numPub (wireToCol numAux numPub w) = w := by
  rcases w with i | ⟨⟨⟩ | i⟩
  · simp [wireToCol, colToWire, Var.col, i.isLt]
  · simp [wireToCol, colToWire, oneCol]
  · have h1 : ¬ (numAux + 1 + i.val < numAux) := by omega
    have h2 : ¬ (numAux + 1 + i.val = numAux) := by omega
    simp [wireToCol, colToWire, Var.col, h1, h2]

theorem wireToCol_colToWire (numAux numPub : Nat) (j : Fin (numAux + 1 + numPub)) :
    wireToCol numAux numPub (colToWire numAux numPub j) = j := by
  unfold colToWire
  split_ifs with h1 h2
  · ext; simp [wireToCol, Var.col]
  · ext; simp [wireToCol, oneCol, h2]
  · ext; simp [wireToCol, Var.col]; omega

/-- `wireToCol` is a bijection between `(Fin numAux ⊕ Unit ⊕ Fin numPub)` and
`Fin (numAux + 1 + numPub)`. -/
theorem wireToCol_bijective (numAux numPub : Nat) :
    Function.Bijective (wireToCol numAux numPub) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨colToWire numAux numPub, colToWire_wireToCol numAux numPub, wireToCol_colToWire numAux numPub⟩

/-- Lookup of an in-range auxiliary variable in `assembleRelaxed W u X`. -/
theorem R1CSShape.assembleRelaxed_getD_aux {F : Type} [Zero F] (W : Array F) (u : F) (X : Array F)
    {i : Nat} (hi : i < W.size) :
    (R1CSShape.assembleRelaxed W u X).getD (Var.aux i |>.col W.size) 0 = W.getD i 0 := by
  unfold R1CSShape.assembleRelaxed
  simp only [Var.col]
  have h1 : i < (W.push u).size := by simp; omega
  have h2 : i < (W.push u ++ X).size := by simp; omega
  rw [getD_of_lt _ _ h2, getD_of_lt _ _ hi, Array.getElem_append_left h1, Array.getElem_push_lt hi]

/-- Lookup of the relaxation scalar column `oneCol W.size` in `assembleRelaxed W u X`. -/
theorem R1CSShape.assembleRelaxed_getD_one {F : Type} [Zero F] (W : Array F) (u : F) (X : Array F) :
    (R1CSShape.assembleRelaxed W u X).getD (oneCol W.size) 0 = u := by
  unfold R1CSShape.assembleRelaxed
  simp only [oneCol]
  have h1 : W.size < (W.push u).size := by simp
  have h2 : W.size < (W.push u ++ X).size := by simp; omega
  rw [getD_of_lt _ _ h2, Array.getElem_append_left h1, Array.getElem_push_eq]

/-- Lookup of a public input variable in `assembleRelaxed W u X`. -/
theorem R1CSShape.assembleRelaxed_getD_pub {F : Type} [Zero F] (W : Array F) (u : F) (X : Array F)
    (i : Nat) :
    (R1CSShape.assembleRelaxed W u X).getD (Var.pub i |>.col W.size) 0 = X.getD i 0 := by
  unfold R1CSShape.assembleRelaxed
  simp only [Var.col]
  by_cases hi : i < X.size
  · have hlt : W.size + 1 + i < (W.push u ++ X).size := by simp; omega
    have hge : (W.push u).size ≤ W.size + 1 + i := by simp
    rw [getD_of_lt _ _ hlt, getD_of_lt _ _ hi, Array.getElem_append_right hge]
    simp
  · have hge_x : X.size ≤ i := Nat.not_lt.mp hi
    have hge_z : (W.push u ++ X).size ≤ W.size + 1 + i := by simp; omega
    rw [getD_of_ge _ _ hge_z, getD_of_ge _ _ hge_x]

/-- Indexing `assembleRelaxed W u X` at `wireToCol` reads `W[i]`, `u`, and `X[i]` directly. -/
theorem R1CSShape.assembleRelaxed_getElem_wireToCol {F : Type} (W : Array F) (u : F) (X : Array F)
    (w : Fin W.size ⊕ Unit ⊕ Fin X.size) :
    (R1CSShape.assembleRelaxed W u X)[(wireToCol W.size X.size w).val]'(by simp) =
      match w with
      | .inl i => W[i.val]
      | .inr (.inl ()) => u
      | .inr (.inr i) => X[i.val] := by
  rcases w with i | ⟨⟨⟩ | i⟩
  · unfold R1CSShape.assembleRelaxed wireToCol
    simp only [Var.col]
    rw [Array.getElem_append_left (by simp only [Array.size_push]; omega), Array.getElem_push_lt i.isLt]
  · unfold R1CSShape.assembleRelaxed wireToCol
    simp only [oneCol]
    rw [Array.getElem_append_left (by simp), Array.getElem_push_eq]
  · unfold R1CSShape.assembleRelaxed wireToCol
    simp only [Var.col]
    rw [Array.getElem_append_right (by simp)]
    simp only [Array.size_push, Nat.add_sub_cancel_left]

end ShapeAndLayout

/-! ### `vecAddScaled`, `vecAddScaledChecked`, and `Row.eval` linearity -/

section LinearAlgebra

variable {F : Type} [FieldModel F]

/-- List specification of `vecAddScaled a b r` (covering both sequential and parallel branches). -/
theorem vecAddScaled_toList (a b : Array F) (r : F) :
    (vecAddScaled a b r).toList =
      (List.range' 0 (max a.size b.size)).map fun i => a.getD i 0 + r * b.getD i 0 := by
  have hstep : ∀ i,
      (let ai := if ha : i < a.size then a[i] else 0
       let bi := if hb : i < b.size then b[i] else 0
       if (bi == 0) = true then ai else ai + r * bi) =
      a.getD i 0 + r * b.getD i 0 := by
    intro i
    dsimp only
    have hai : (if ha : i < a.size then a[i] else 0) = a.getD i 0 := by simp [Array.getD]
    have hbi : (if hb : i < b.size then b[i] else 0) = b.getD i 0 := by simp [Array.getD]
    rw [hai, hbi]
    by_cases hb : b.getD i 0 = 0
    · simp only [hb, beq_self_eq_true, ↓reduceIte, mul_zero, add_zero]
    · have hne : (b.getD i 0 == 0) = false := beq_false_of_ne hb
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hrange : ∀ lo hi,
      (Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo)
        for i in [lo:hi] do
          let ai := if ha : i < a.size then a[i] else 0
          let bi := if hb : i < b.size then b[i] else 0
          chunk := chunk.push (if bi == 0 then ai else ai + r * bi)
        return chunk).toList =
      (List.range' lo (hi - lo)).map fun i => a.getD i 0 + r * b.getD i 0 := by
    intro lo hi
    rw [range_push_toList]
    exact List.map_congr_left fun i _ => hstep i
  unfold vecAddScaled
  dsimp only [Id.run, pure]
  split_ifs with hlt
  · exact hrange 0 (max a.size b.size)
  · exact parallelChunkMap_toList (max a.size b.size) 4 (by omega)
      (fun lo hi => Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo)
        for i in [lo:hi] do
          let ai := if ha : i < a.size then a[i] else 0
          let bi := if hb : i < b.size then b[i] else 0
          chunk := chunk.push (if bi == 0 then ai else ai + r * bi)
        return chunk)
      (fun i => a.getD i 0 + r * b.getD i 0)
      (fun lo hi _ => hrange lo hi)

@[simp] theorem vecAddScaled_size (a b : Array F) (r : F) :
    (vecAddScaled a b r).size = max a.size b.size := by
  have h := congrArg List.length (vecAddScaled_toList a b r)
  simpa using h

theorem vecAddScaled_getElem (a b : Array F) (r : F) {i : Nat}
    (hi : i < (vecAddScaled a b r).size) :
    (vecAddScaled a b r)[i] = a.getD i 0 + r * b.getD i 0 := by
  have hi' : i < max a.size b.size := by simpa using hi
  have hlist := vecAddScaled_toList a b r
  have hget : (vecAddScaled a b r).toList[i]'(by simpa using hi) =
      ((List.range' 0 (max a.size b.size)).map fun i => a.getD i 0 + r * b.getD i 0)[i]'(by simpa using hi') := by
    simp [hlist]
  simpa [Array.getElem_toList] using hget

@[simp] theorem vecAddScaled_getD (a b : Array F) (r : F) (i : Nat) :
    (vecAddScaled a b r).getD i 0 = a.getD i 0 + r * b.getD i 0 := by
  by_cases hi : i < (vecAddScaled a b r).size
  · unfold Array.getD
    simp only [hi, ↓reduceDIte]
    exact vecAddScaled_getElem a b r hi
  · have hge : max a.size b.size ≤ i := by
      rw [vecAddScaled_size] at hi; omega
    have ha : ¬ i < a.size := by omega
    have hb : ¬ i < b.size := by omega
    unfold Array.getD
    simp only [hi, ha, hb, ↓reduceDIte, mul_zero, add_zero]

/-- `vecAddScaledChecked a b r` succeeds iff `a.size = b.size`, returning `vecAddScaled a b r`. -/
theorem vecAddScaledChecked_eq_ok_iff (a b : Array F) (r : F) (v : Array F) :
    vecAddScaledChecked a b r = .ok v ↔ a.size = b.size ∧ v = vecAddScaled a b r := by
  unfold vecAddScaledChecked
  by_cases h : a.size = b.size
  · simp [h, pure, Except.pure, eq_comm]
  · have hne : (a.size != b.size) = true := bne_iff_ne.mpr h
    simp [hne, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- `assembleRelaxed` commutes with `vecAddScaled` when witness and public-input lengths match. -/
theorem R1CSShape.assembleRelaxed_vecAddScaled {W1 W2 X1 X2 : Array F} (u1 u2 r : F)
    (hW : W1.size = W2.size) (hX : X1.size = X2.size) :
    R1CSShape.assembleRelaxed (vecAddScaled W1 W2 r) (u1 + r * u2) (vecAddScaled X1 X2 r) =
      vecAddScaled (R1CSShape.assembleRelaxed W1 u1 X1) (R1CSShape.assembleRelaxed W2 u2 X2) r := by
  apply Array.ext
  · simp [hW, hX]
  · intro i hi1 hi2
    have hsz : i < W1.size + 1 + X1.size := by simpa [hW, hX] using hi1
    rw [vecAddScaled_getElem]
    by_cases h1 : i < W1.size
    · have hW2 : i < W2.size := hW ▸ h1
      have h1' : i < (vecAddScaled W1 W2 r).size := by rw [vecAddScaled_size, ← hW]; omega
      have hLHS : (R1CSShape.assembleRelaxed (vecAddScaled W1 W2 r) (u1 + r * u2) (vecAddScaled X1 X2 r))[i]'hi1 =
          (vecAddScaled W1 W2 r)[i]'h1' := by
        unfold R1CSShape.assembleRelaxed at hi1 ⊢
        rw [Array.getElem_append_left (by simp only [Array.size_push]; omega), Array.getElem_push_lt h1']
      rw [hLHS, vecAddScaled_getElem]
      have g1 := R1CSShape.assembleRelaxed_getD_aux W1 u1 X1 h1
      have g2 := R1CSShape.assembleRelaxed_getD_aux W2 u2 X2 hW2
      simp only [Var.col] at g1 g2
      rw [g1, g2]
    · by_cases h2 : i = W1.size
      · subst h2
        have hszW : (vecAddScaled W1 W2 r).size = W1.size := by rw [vecAddScaled_size, ← hW]; omega
        have hLHS : (R1CSShape.assembleRelaxed (vecAddScaled W1 W2 r) (u1 + r * u2) (vecAddScaled X1 X2 r))[W1.size]'hi1 =
            u1 + r * u2 := by
          unfold R1CSShape.assembleRelaxed at hi1 ⊢
          rw [Array.getElem_append_left (by simp only [Array.size_push, hszW]; omega)]
          simp only [Array.getElem_push, hszW, lt_irrefl, ↓reduceDIte]
        rw [hLHS]
        have g1 := R1CSShape.assembleRelaxed_getD_one W1 u1 X1
        have g2 := R1CSShape.assembleRelaxed_getD_one W2 u2 X2
        simp only [oneCol] at g1 g2
        rw [g1, hW, g2]
      · set j := i - (W1.size + 1)
        have hj : i = W1.size + 1 + j := by omega
        have hjX1 : j < X1.size := by omega
        have hjX2 : j < X2.size := hX ▸ hjX1
        have hszW : (vecAddScaled W1 W2 r).size = W1.size := by rw [vecAddScaled_size, ← hW]; omega
        have hjX' : j < (vecAddScaled X1 X2 r).size := by rw [vecAddScaled_size, ← hX]; omega
        have hLHS : (R1CSShape.assembleRelaxed (vecAddScaled W1 W2 r) (u1 + r * u2) (vecAddScaled X1 X2 r))[i]'hi1 =
            (vecAddScaled X1 X2 r)[j]'hjX' := by
          unfold R1CSShape.assembleRelaxed at hi1 ⊢
          rw [Array.getElem_append_right (by simp only [Array.size_push, hszW]; omega)]
          simp only [Array.size_push, hszW, j]
        rw [hLHS, vecAddScaled_getElem]
        have g1 := R1CSShape.assembleRelaxed_getD_pub W1 u1 X1 j
        have g2 := R1CSShape.assembleRelaxed_getD_pub W2 u2 X2 j
        simp only [Var.col] at g1 g2
        rw [hj, g1, hW, g2]

/-- Specialized `assembleRelaxed_vecAddScaled` for folding a fresh standard instance (`u2 = 1`). -/
theorem R1CSShape.assembleRelaxed_vecAddScaled_one {W1 W2 X1 X2 : Array F} (u1 r : F)
    (hW : W1.size = W2.size) (hX : X1.size = X2.size) :
    R1CSShape.assembleRelaxed (vecAddScaled W1 W2 r) (u1 + r) (vecAddScaled X1 X2 r) =
      vecAddScaled (R1CSShape.assembleRelaxed W1 u1 X1) (R1CSShape.assemble W2 X2) r := by
  simpa [R1CSShape.assemble, mul_one] using
    R1CSShape.assembleRelaxed_vecAddScaled (W1 := W1) (W2 := W2) (X1 := X1) (X2 := X2) u1 1 r hW hX

private theorem rowListEval_vecAddScaled (l : List (Nat × F)) (z1 z2 : Array F) (r : F) :
    rowListEval l (vecAddScaled z1 z2 r) = rowListEval l z1 + r * rowListEval l z2 := by
  induction l with
  | nil => simp
  | cons p tl ih =>
      simp only [rowListEval_cons, vecAddScaled_getD, ih]
      ring

/-- Linearity of `Row.eval` under `vecAddScaled z1 z2 r`:
`row · (z1 + r · z2) = row · z1 + r · (row · z2)`. -/
theorem Row.eval_vecAddScaled (row : Row F) (z1 z2 : Array F) (r : F) :
    row.eval (vecAddScaled z1 z2 r) = row.eval z1 + r * row.eval z2 := by
  rw [Row.eval_eq_list, Row.eval_eq_list, Row.eval_eq_list]
  exact rowListEval_vecAddScaled row.toList z1 z2 r

private theorem rowListEval_zero_of_forall (l : List (Nat × F)) {z : Array F}
    (hz : ∀ j (hj : j < z.size), z[j] = 0) :
    rowListEval l z = 0 := by
  induction l with
  | nil => simp
  | cons p tl ih =>
      simp only [rowListEval_cons, ih, add_zero]
      have hget : z.getD p.1 0 = 0 := by
        by_cases h : p.1 < z.size
        · simp [Array.getD, h, hz p.1 h]
        · simp [Array.getD, h]
      rw [hget, mul_zero]

/-- Evaluating any sparse row against an all-zero variable vector yields `0`. -/
theorem Row.eval_zero_of_forall (row : Row F) {z : Array F}
    (hz : ∀ j (hj : j < z.size), z[j] = 0) :
    row.eval z = 0 := by
  rw [Row.eval_eq_list]
  exact rowListEval_zero_of_forall row.toList hz

/-- Evaluating any sparse row against `Array.replicate n 0` yields `0`. -/
@[simp] theorem Row.eval_replicate_zero (row : Row F) (n : Nat) :
    row.eval (Array.replicate n (0 : F)) = 0 :=
  Row.eval_zero_of_forall row fun _ _ => by simp

/-! ### Fast-path equivalence for generic `evalRowFast`, `evalRowDualFast`, and `mulVec` -/

theorem R1CSShape.evalRowLoop_eq (row : Row F) (z : Array F) (k : Nat) (acc : F) :
    R1CSShape.evalRowLoop row z (-(1 : F)) k acc =
      acc + rowListEval (row.toList.drop k) z := by
  generalize hn : row.size - k = n
  induction n generalizing k acc with
  | zero =>
      have hk : ¬ k < row.size := by omega
      rw [R1CSShape.evalRowLoop]
      simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = [] := List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hk)
      rw [hdrop, rowListEval_nil, add_zero]
  | succ n ih =>
      have hk : k < row.size := by omega
      rw [R1CSShape.evalRowLoop]
      simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = row[k] :: row.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hk)]
        rfl
      rw [hdrop, rowListEval_cons]
      rcases hrowk : row[k] with ⟨j, c⟩
      dsimp only
      rw [ih (k + 1) _ (by omega)]
      have hstep :
          (if hj : j < z.size then
            let v := z[j]
            if (c == 1) = true then acc + v
            else if (c == -1) = true then acc - v
            else if (v != 0) = true then acc + c * v
            else acc
          else acc) = acc + c * z.getD j 0 := by
        by_cases hj : j < z.size
        · simp only [hj, ↓reduceDIte, Array.getD]
          by_cases hc1 : c = 1
          · simp [hc1]
          · have hc1f : (c == 1) = false := beq_false_of_ne hc1
            simp only [hc1f, Bool.false_eq_true, ↓reduceIte]
            by_cases hcm1 : c = -1
            · simp [hcm1, sub_eq_add_neg]
            · have hcm1f : (c == -1) = false := beq_false_of_ne hcm1
              simp only [hcm1f, Bool.false_eq_true, ↓reduceIte]
              by_cases hv : z[j] = 0
              · simp [hv]
              · have hvt : (z[j] != 0) = true := bne_iff_ne.mpr hv
                simp [hvt]
        · simp [Array.getD, hj]
      rw [hstep, add_assoc]

/-- `R1CSShape.evalRowFast` agrees identically with `Row.eval` over any `FieldModel`. -/
theorem R1CSShape.evalRowFast_eq_eval (row : Row F) (z : Array F) :
    R1CSShape.evalRowFast row z = row.eval z := by
  unfold R1CSShape.evalRowFast
  rw [R1CSShape.evalRowLoop_eq, List.drop_zero, zero_add, Row.eval_eq_list]

theorem R1CSShape.evalRowDualLoop_eq (row : Row F) (z1 z2 : Array F) (k : Nat) (acc1 acc2 : F) :
    R1CSShape.evalRowDualLoop row z1 z2 (-(1 : F)) k acc1 acc2 =
      (acc1 + rowListEval (row.toList.drop k) z1, acc2 + rowListEval (row.toList.drop k) z2) := by
  generalize hn : row.size - k = n
  induction n generalizing k acc1 acc2 with
  | zero =>
      have hk : ¬ k < row.size := by omega
      rw [R1CSShape.evalRowDualLoop]
      simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = [] := List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hk)
      simp [hdrop]
  | succ n ih =>
      have hk : k < row.size := by omega
      rw [R1CSShape.evalRowDualLoop]
      simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = row[k] :: row.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hk)]
        rfl
      rw [hdrop, rowListEval_cons, rowListEval_cons]
      rcases hrowk : row[k] with ⟨j, c⟩
      dsimp only
      have h1_step : ∀ (z : Array F) (acc : F),
          (if hj : j < z.size then acc + z[j] else acc) = acc + 1 * z.getD j 0 := by
        intro z acc
        by_cases hj : j < z.size <;> simp [Array.getD, hj]
      have hm1_step : ∀ (z : Array F) (acc : F),
          (if hj : j < z.size then acc - z[j] else acc) = acc + (-1) * z.getD j 0 := by
        intro z acc
        by_cases hj : j < z.size <;> simp [Array.getD, hj, sub_eq_add_neg]
      have hc_step : ∀ (z : Array F) (acc : F),
          (if hj : j < z.size then if (z[j] != 0) = true then acc + c * z[j] else acc else acc) =
            acc + c * z.getD j 0 := by
        intro z acc
        by_cases hj : j < z.size
        · simp only [hj, ↓reduceDIte, Array.getD]
          by_cases hv : z[j] = 0
          · simp [hv]
          · simp [bne_iff_ne.mpr hv]
        · simp [Array.getD, hj]
      by_cases hc1 : c = 1
      · simp only [hc1, beq_self_eq_true, ↓reduceIte]
        rw [ih (k + 1) _ _ (by omega), h1_step, h1_step]
        simp [add_assoc]
      · have hc1f : (c == 1) = false := beq_false_of_ne hc1
        simp only [hc1f, Bool.false_eq_true, ↓reduceIte]
        by_cases hcm1 : c = -1
        · simp only [hcm1, beq_self_eq_true, ↓reduceIte]
          rw [ih (k + 1) _ _ (by omega), hm1_step, hm1_step]
          simp [add_assoc]
        · have hcm1f : (c == -1) = false := beq_false_of_ne hcm1
          simp only [hcm1f, Bool.false_eq_true, ↓reduceIte]
          rw [ih (k + 1) _ _ (by omega), hc_step, hc_step]
          simp [add_assoc]

/-- `R1CSShape.evalRowDualFast` agrees identically with `(row.eval z1, row.eval z2)`. -/
theorem R1CSShape.evalRowDualFast_eq_eval (row : Row F) (z1 z2 : Array F) :
    R1CSShape.evalRowDualFast row z1 z2 = (row.eval z1, row.eval z2) := by
  unfold R1CSShape.evalRowDualFast
  rw [R1CSShape.evalRowDualLoop_eq, List.drop_zero, zero_add, zero_add,
    Row.eval_eq_list, Row.eval_eq_list]

/-- List specification of parallel sparse matrix-vector multiplication `R1CSShape.mulVec`. -/
theorem R1CSShape.mulVec_toList (M : Array (Row F)) (z : Array F) :
    (R1CSShape.mulVec M z).toList =
      (List.range' 0 M.size).map fun i => (M.getD i #[]).eval z := by
  have hrange : ∀ lo hi, hi ≤ M.size →
      (Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo)
        for i in [lo:hi] do
          if hiM : i < M.size then
            chunk := chunk.push (R1CSShape.evalRowFast M[i] z)
        return chunk).toList =
      (List.range' lo (hi - lo)).map fun i => (M.getD i #[]).eval z := by
    intro lo hi hhi
    dsimp only [bind, pure, Id.run]
    simp_rw [dite_yield]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_id_yield]
    simp only [range_size_step_one]
    have hfold : ∀ (l : List Nat) (init : Array F),
        (∀ i ∈ l, i < M.size) →
        (l.foldl (fun chunk i =>
          if hiM : i < M.size then chunk.push (R1CSShape.evalRowFast M[i] z) else chunk) init).toList =
        init.toList ++ l.map (fun i => (M.getD i #[]).eval z) := by
      intro l
      induction l with
      | nil => intro init _; simp
      | cons x xs ih =>
          intro init hall
          have hx : x < M.size := hall x (List.mem_cons_self ..)
          simp only [List.foldl_cons, List.map_cons, hx, ↓reduceDIte]
          rw [ih _ (fun i hi => hall i (List.mem_cons_of_mem _ hi)),
            Array.toList_push, R1CSShape.evalRowFast_eq_eval]
          simp [Array.getD, hx, List.append_assoc]
    have hmem : ∀ i ∈ List.range' lo (hi - lo), i < M.size := by
      intro i hi_mem
      have ⟨_, h2⟩ := List.mem_range'_1.mp hi_mem
      omega
    have hres := hfold (List.range' lo (hi - lo)) (Array.emptyWithCapacity (hi - lo)) hmem
    have hempty : (Array.emptyWithCapacity (α := F) (hi - lo)).toList = [] := by simp
    simpa [hempty] using hres
  unfold R1CSShape.mulVec
  dsimp only [Id.run, pure]
  split_ifs with hlt
  · dsimp only [bind, pure]
    rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    simp only [range_size_step_one, Nat.sub_zero]
    have hfold' : ∀ (l : List Nat) (hl : ∀ i ∈ l, i ∈ [:M.size]) (init : Array F),
        (forIn' (m := Id) l init fun i h chunk =>
          ForInStep.yield (chunk.push (R1CSShape.evalRowFast (M[i]'(by
            have hm := hl i h; exact hm.2.1)) z))).toList =
        init.toList ++ l.map (fun i => (M.getD i #[]).eval z) := by
      intro l
      induction l with
      | nil => intro _ init; simp [pure]
      | cons x xs ih =>
          intro hl init
          have hx : x < M.size := (hl x (List.mem_cons_self ..)).2.1
          simp only [List.forIn'_cons, bind, List.map_cons]
          rw [ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) _,
            Array.toList_push, R1CSShape.evalRowFast_eq_eval]
          simp [Array.getD, hx, List.append_assoc]
    have hmem : ∀ i ∈ List.range' 0 M.size, i ∈ [:M.size] := by
      intro i hi_mem
      have ⟨h1, h2⟩ := List.mem_range'_1.mp hi_mem
      refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    have hres := hfold' (List.range' 0 M.size) hmem (Array.emptyWithCapacity M.size)
    have hempty : (Array.emptyWithCapacity (α := F) M.size).toList = [] := by simp
    simpa [hempty] using hres
  · have hm : 512 ≤ M.size := Nat.le_of_not_lt hlt
    have hnt : 1 ≤ min 16 ((M.size + 255) / 256) := by omega
    exact parallelChunkMap_toList M.size (min 16 ((M.size + 255) / 256)) hnt
      (fun lo hi => Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo)
        for i in [lo:hi] do
          if hiM : i < M.size then
            chunk := chunk.push (R1CSShape.evalRowFast M[i] z)
        return chunk)
      (fun i => (M.getD i #[]).eval z)
      hrange

@[simp] theorem R1CSShape.mulVec_size (M : Array (Row F)) (z : Array F) :
    (R1CSShape.mulVec M z).size = M.size := by
  have h := congrArg List.length (R1CSShape.mulVec_toList M z)
  simpa using h

theorem R1CSShape.mulVec_getElem (M : Array (Row F)) (z : Array F) {i : Nat}
    (hi : i < (R1CSShape.mulVec M z).size) :
    (R1CSShape.mulVec M z)[i] = (M[i]'(by simpa using hi)).eval z := by
  have hi' : i < M.size := by simpa using hi
  have hlist := R1CSShape.mulVec_toList M z
  have hget : (R1CSShape.mulVec M z).toList[i]'(by simpa using hi) =
      ((List.range' 0 M.size).map fun i => (M.getD i #[]).eval z)[i]'(by simpa using hi') := by
    simp [hlist]
  rw [Array.getElem_toList] at hget
  simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul] at hget
  rw [hget]
  congr 1
  simp [Array.getD, hi']

end LinearAlgebra

/-! ## Section 3: Polymorphic Relaxed R1CS Algebra (Completeness & 3-Challenge Extraction) -/

section PolymorphicAlgebra

variable {F : Type} [FieldModel F]

/-- Row-`i` standard R1CS constraint `(A z)[i] * (B z)[i] = (C z)[i]`. -/
def R1CSShape.RowSat (shape : R1CSShape F) (z : Array F) (i : Nat) : Prop :=
  (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z =
    (shape.r1cs.c.getD i #[]).eval z

instance (shape : R1CSShape F) (z : Array F) (i : Nat) : Decidable (shape.RowSat z i) :=
  inferInstanceAs (Decidable (_ = _))

/-- Row-`i` relaxed R1CS constraint `(A z)[i] * (B z)[i] = u * (C z)[i] + E[i]`. -/
def R1CSShape.RowSatRelaxed (shape : R1CSShape F) (z E : Array F) (u : F) (i : Nat) : Prop :=
  (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z =
    u * (shape.r1cs.c.getD i #[]).eval z + E.getD i 0

instance (shape : R1CSShape F) (z E : Array F) (u : F) (i : Nat) :
    Decidable (shape.RowSatRelaxed z E u i) :=
  inferInstanceAs (Decidable (_ = _))

/-- Row-`i` Nova cross-term `(A z1)[i] * (B z2)[i] + (A z2)[i] * (B z1)[i] - u1 * (C z2)[i] - u2 * (C z1)[i]`. -/
def R1CSShape.CrossTermAt (shape : R1CSShape F) (u1 u2 : F) (z1 z2 : Array F) (i : Nat) : F :=
  (shape.r1cs.a.getD i #[]).eval z1 * (shape.r1cs.b.getD i #[]).eval z2 +
    (shape.r1cs.a.getD i #[]).eval z2 * (shape.r1cs.b.getD i #[]).eval z1 -
    u1 * (shape.r1cs.c.getD i #[]).eval z2 -
    u2 * (shape.r1cs.c.getD i #[]).eval z1

/-- Algebraic standard R1CS constraint satisfaction predicate for `R1CSShape`. -/
def R1CSShape.SatConstraints (shape : R1CSShape F) (W X : Array F) : Prop :=
  shape.isWellFormed = true ∧
  W.size = shape.numAux ∧
  X.size = shape.numPub ∧
  ∀ i < shape.numCons, shape.RowSat (R1CSShape.assemble W X) i

/-- Algebraic relaxed R1CS constraint satisfaction predicate for `R1CSShape`. -/
def R1CSShape.SatRelaxedConstraints (shape : R1CSShape F) (W E : Array F) (u : F) (X : Array F) :
    Prop :=
  shape.isWellFormed = true ∧
  W.size = shape.numAux ∧
  E.size = shape.numCons ∧
  X.size = shape.numPub ∧
  ∀ i < shape.numCons, shape.RowSatRelaxed (R1CSShape.assembleRelaxed W u X) E u i

/-- Exact equivalence between parallel `isSatConstraints` and algebraic `SatConstraints`. -/
theorem isSatConstraints_eq_true_iff (shape : R1CSShape F) (W X : Array F) :
    isSatConstraints shape W X = true ↔ shape.SatConstraints W X := by
  unfold isSatConstraints R1CSShape.SatConstraints
  dsimp only [Id.run, pure]
  by_cases hwf : shape.isWellFormed = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hsz : W.size = shape.numAux ∧ X.size = shape.numPub
    · have hszb : (W.size != shape.numAux || X.size != shape.numPub) = false := by
        simp [hsz.1, hsz.2]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hszb]))]
      have hrhs : (W.size = shape.numAux ∧ X.size = shape.numPub ∧
          ∀ i < shape.numCons, shape.RowSat (R1CSShape.assemble W X) i) ↔
          ∀ i < shape.numCons, shape.RowSat (R1CSShape.assemble W X) i := by
        simp [hsz.1, hsz.2]
      rw [hrhs]
      set z := R1CSShape.assemble W X
      have hpred : ∀ i,
          (let aVal := if ha : i < shape.r1cs.a.size then R1CSShape.evalRowFast shape.r1cs.a[i] z else 0
           let bVal := if hb : i < shape.r1cs.b.size then R1CSShape.evalRowFast shape.r1cs.b[i] z else 0
           let cVal := if hc : i < shape.r1cs.c.size then R1CSShape.evalRowFast shape.r1cs.c[i] z else 0
           (aVal * bVal != cVal)) =
          !decide (shape.RowSat z i) := by
        intro i
        dsimp only
        have ha : (if ha : i < shape.r1cs.a.size then R1CSShape.evalRowFast shape.r1cs.a[i] z else 0) =
            (shape.r1cs.a.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.a.size <;>
            simp [Array.getD, h, R1CSShape.evalRowFast_eq_eval]
        have hb : (if hb : i < shape.r1cs.b.size then R1CSShape.evalRowFast shape.r1cs.b[i] z else 0) =
            (shape.r1cs.b.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.b.size <;>
            simp [Array.getD, h, R1CSShape.evalRowFast_eq_eval]
        have hc : (if hc : i < shape.r1cs.c.size then R1CSShape.evalRowFast shape.r1cs.c[i] z else 0) =
            (shape.r1cs.c.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.c.size <;>
            simp [Array.getD, h, R1CSShape.evalRowFast_eq_eval]
        rw [ha, hb, hc]
        by_cases heq : shape.RowSat z i
        · have heq' : (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z =
              (shape.r1cs.c.getD i #[]).eval z := heq
          simp only [heq', bne_self_eq_false, decide_eq_true heq, Bool.not_true]
        · have hne' : (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z ≠
              (shape.r1cs.c.getD i #[]).eval z := heq
          simp only [bne_iff_ne.mpr hne', decide_eq_false heq, Bool.not_false]
      have hcheck : ∀ lo hi,
          (Id.run do
            for i in [lo:hi] do
              let aVal := if ha : i < shape.r1cs.a.size then R1CSShape.evalRowFast shape.r1cs.a[i] z else 0
              let bVal := if hb : i < shape.r1cs.b.size then R1CSShape.evalRowFast shape.r1cs.b[i] z else 0
              let cVal := if hc : i < shape.r1cs.c.size then R1CSShape.evalRowFast shape.r1cs.c[i] z else 0
              if aVal * bVal != cVal then return false
            return true) = true ↔ ∀ i, lo ≤ i → i < hi → decide (shape.RowSat z i) = true := by
        intro lo hi
        dsimp only [bind, pure, Id.run]
        simp_rw [hpred]
        exact range_early_false lo hi (fun i => decide (shape.RowSat z i))
      split_ifs with hlt
      · refine (hcheck 0 shape.numCons).trans ?_
        simp only [decide_eq_true_eq, Nat.zero_le, forall_true_left]
      · have hm : 512 ≤ shape.numCons := Nat.le_of_not_lt hlt
        have hnt : 1 ≤ min 16 ((shape.numCons + 255) / 256) := by omega
        refine (parallelChunkAll_eq_true_iff shape.numCons (min 16 ((shape.numCons + 255) / 256)) hnt
          (fun lo hi => Id.run do
            for i in [lo:hi] do
              let aVal := if ha : i < shape.r1cs.a.size then R1CSShape.evalRowFast shape.r1cs.a[i] z else 0
              let bVal := if hb : i < shape.r1cs.b.size then R1CSShape.evalRowFast shape.r1cs.b[i] z else 0
              let cVal := if hc : i < shape.r1cs.c.size then R1CSShape.evalRowFast shape.r1cs.c[i] z else 0
              if aVal * bVal != cVal then return false
            return true)
          (fun i => decide (shape.RowSat z i))
          (fun lo hi _ => hcheck lo hi)).trans ?_
        simp only [decide_eq_true_eq]
    · have hszb : (W.size != shape.numAux || X.size != shape.numPub) = true := by
        by_cases hW : W.size = shape.numAux
        · have hX : X.size ≠ shape.numPub := fun h => hsz ⟨hW, h⟩
          simp [hW, bne_iff_ne.mpr hX]
        · simp [bne_iff_ne.mpr hW]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hszb]))]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨h1, h2, _⟩
      exact hsz ⟨h1, h2⟩
  · simp [hwf]

/-- Direct bridge between `Lurk.Nova.isSatConstraints` and `Compile.lean`'s `R1CS.isSat`. -/
theorem isSatConstraints_iff_r1cs_isSat (shape : R1CSShape F) (W X : Array F)
    (hwf : shape.isWellFormed = true) (hW : W.size = shape.numAux) (hX : X.size = shape.numPub) :
    isSatConstraints shape W X = true ↔ shape.r1cs.isSat (R1CS.assemble W X) = true := by
  rw [isSatConstraints_eq_true_iff, R1CS.isSat_eq_true_iff]
  unfold R1CSShape.SatConstraints R1CSShape.RowSat
  have hz : (R1CS.assemble W X).size = shape.r1cs.numVars := by
    simp [R1CS.assemble, R1CS.numVars, hW, hX, R1CSShape.numAux, R1CSShape.numPub]
  simp [hwf, hW, hX, hz, R1CSShape.assemble_eq_r1cs_assemble, R1CSShape.numCons]

/-- Exact equivalence between parallel `isSatRelaxedConstraints` and algebraic
`SatRelaxedConstraints`. -/
theorem isSatRelaxedConstraints_eq_true_iff (shape : R1CSShape F) (W E : Array F) (u : F)
    (X : Array F) :
    isSatRelaxedConstraints shape W E u X = true ↔ shape.SatRelaxedConstraints W E u X := by
  unfold isSatRelaxedConstraints R1CSShape.SatRelaxedConstraints
  dsimp only [Id.run, pure]
  by_cases hwf : shape.isWellFormed = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hsz : W.size = shape.numAux ∧ E.size = shape.numCons ∧ X.size = shape.numPub
    · have hszb : (W.size != shape.numAux || E.size != shape.numCons || X.size != shape.numPub) = false := by
        simp [hsz.1, hsz.2.1, hsz.2.2]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hszb]))]
      have hrhs : (W.size = shape.numAux ∧ E.size = shape.numCons ∧ X.size = shape.numPub ∧
          ∀ i < shape.numCons, shape.RowSatRelaxed (R1CSShape.assembleRelaxed W u X) E u i) ↔
          ∀ i < shape.numCons, shape.RowSatRelaxed (R1CSShape.assembleRelaxed W u X) E u i := by
        simp [hsz.1, hsz.2.1, hsz.2.2]
      rw [hrhs]
      set z := R1CSShape.assembleRelaxed W u X
      have hpred : ∀ i,
          (let aVal := if ha : i < shape.r1cs.a.size then R1CSShape.evalRowFast shape.r1cs.a[i] z else 0
           let bVal := if hb : i < shape.r1cs.b.size then R1CSShape.evalRowFast shape.r1cs.b[i] z else 0
           let cVal := if hc : i < shape.r1cs.c.size then R1CSShape.evalRowFast shape.r1cs.c[i] z else 0
           let eVal := if he : i < E.size then E[i] else 0
           (aVal * bVal != u * cVal + eVal)) =
          !decide (shape.RowSatRelaxed z E u i) := by
        intro i
        dsimp only
        have ha : (if ha : i < shape.r1cs.a.size then R1CSShape.evalRowFast shape.r1cs.a[i] z else 0) =
            (shape.r1cs.a.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.a.size <;>
            simp [Array.getD, h, R1CSShape.evalRowFast_eq_eval]
        have hb : (if hb : i < shape.r1cs.b.size then R1CSShape.evalRowFast shape.r1cs.b[i] z else 0) =
            (shape.r1cs.b.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.b.size <;>
            simp [Array.getD, h, R1CSShape.evalRowFast_eq_eval]
        have hc : (if hc : i < shape.r1cs.c.size then R1CSShape.evalRowFast shape.r1cs.c[i] z else 0) =
            (shape.r1cs.c.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.c.size <;>
            simp [Array.getD, h, R1CSShape.evalRowFast_eq_eval]
        have he : (if he : i < E.size then E[i] else 0) = E.getD i 0 := by simp [Array.getD]
        rw [ha, hb, hc, he]
        by_cases heq : shape.RowSatRelaxed z E u i
        · have heq' : (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z =
              u * (shape.r1cs.c.getD i #[]).eval z + E.getD i 0 := heq
          simp only [heq', bne_self_eq_false, decide_eq_true heq, Bool.not_true]
        · have hne' : (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z ≠
              u * (shape.r1cs.c.getD i #[]).eval z + E.getD i 0 := heq
          simp only [bne_iff_ne.mpr hne', decide_eq_false heq, Bool.not_false]
      have hcheck : ∀ lo hi,
          (Id.run do
            for i in [lo:hi] do
              let aVal := if ha : i < shape.r1cs.a.size then R1CSShape.evalRowFast shape.r1cs.a[i] z else 0
              let bVal := if hb : i < shape.r1cs.b.size then R1CSShape.evalRowFast shape.r1cs.b[i] z else 0
              let cVal := if hc : i < shape.r1cs.c.size then R1CSShape.evalRowFast shape.r1cs.c[i] z else 0
              let eVal := if he : i < E.size then E[i] else 0
              if aVal * bVal != u * cVal + eVal then return false
            return true) = true ↔ ∀ i, lo ≤ i → i < hi → decide (shape.RowSatRelaxed z E u i) = true := by
        intro lo hi
        dsimp only [bind, pure, Id.run]
        simp_rw [hpred]
        exact range_early_false lo hi (fun i => decide (shape.RowSatRelaxed z E u i))
      split_ifs with hlt
      · refine (hcheck 0 shape.numCons).trans ?_
        simp only [decide_eq_true_eq, Nat.zero_le, forall_true_left]
      · have hm : 512 ≤ shape.numCons := Nat.le_of_not_lt hlt
        have hnt : 1 ≤ min 16 ((shape.numCons + 255) / 256) := by omega
        refine (parallelChunkAll_eq_true_iff shape.numCons (min 16 ((shape.numCons + 255) / 256)) hnt
          (fun lo hi => Id.run do
            for i in [lo:hi] do
              let aVal := if ha : i < shape.r1cs.a.size then R1CSShape.evalRowFast shape.r1cs.a[i] z else 0
              let bVal := if hb : i < shape.r1cs.b.size then R1CSShape.evalRowFast shape.r1cs.b[i] z else 0
              let cVal := if hc : i < shape.r1cs.c.size then R1CSShape.evalRowFast shape.r1cs.c[i] z else 0
              let eVal := if he : i < E.size then E[i] else 0
              if aVal * bVal != u * cVal + eVal then return false
            return true)
          (fun i => decide (shape.RowSatRelaxed z E u i))
          (fun lo hi _ => hcheck lo hi)).trans ?_
        simp only [decide_eq_true_eq]
    · have hszb : (W.size != shape.numAux || E.size != shape.numCons || X.size != shape.numPub) = true := by
        by_cases hW : W.size = shape.numAux
        · by_cases hE : E.size = shape.numCons
          · have hX : X.size ≠ shape.numPub := fun h => hsz ⟨hW, hE, h⟩
            simp [hW, hE, bne_iff_ne.mpr hX]
          · simp [hW, bne_iff_ne.mpr hE]
        · simp [bne_iff_ne.mpr hW]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hszb]))]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨h1, h2, h3, _⟩
      exact hsz ⟨h1, h2, h3⟩
  · simp [hwf]

/-- Exact list specification of parallel `computeCrossTermGeneral`. -/
theorem computeCrossTermGeneral_toList (shape : R1CSShape F) (u1 u2 : F) (z1 z2 : Array F) :
    (computeCrossTermGeneral shape u1 u2 z1 z2).toList =
      (List.range' 0 shape.numCons).map (shape.CrossTermAt u1 u2 z1 z2) := by
  have hrow : ∀ i,
      (let (az1, az2) :=
          if ha : i < shape.r1cs.a.size then R1CSShape.evalRowDualFast shape.r1cs.a[i] z1 z2 else (0, 0)
       let (bz1, bz2) :=
          if hb : i < shape.r1cs.b.size then R1CSShape.evalRowDualFast shape.r1cs.b[i] z1 z2 else (0, 0)
       let (cz1, cz2) :=
          if hc : i < shape.r1cs.c.size then R1CSShape.evalRowDualFast shape.r1cs.c[i] z1 z2 else (0, 0)
       az1 * bz2 + az2 * bz1 - u1 * cz2 - u2 * cz1) =
      shape.CrossTermAt u1 u2 z1 z2 i := by
    intro i
    have ha : (if ha : i < shape.r1cs.a.size then R1CSShape.evalRowDualFast shape.r1cs.a[i] z1 z2 else (0, 0)) =
        ((shape.r1cs.a.getD i #[]).eval z1, (shape.r1cs.a.getD i #[]).eval z2) := by
      by_cases h : i < shape.r1cs.a.size <;> simp [Array.getD, h, R1CSShape.evalRowDualFast_eq_eval]
    have hb : (if hb : i < shape.r1cs.b.size then R1CSShape.evalRowDualFast shape.r1cs.b[i] z1 z2 else (0, 0)) =
        ((shape.r1cs.b.getD i #[]).eval z1, (shape.r1cs.b.getD i #[]).eval z2) := by
      by_cases h : i < shape.r1cs.b.size <;> simp [Array.getD, h, R1CSShape.evalRowDualFast_eq_eval]
    have hc : (if hc : i < shape.r1cs.c.size then R1CSShape.evalRowDualFast shape.r1cs.c[i] z1 z2 else (0, 0)) =
        ((shape.r1cs.c.getD i #[]).eval z1, (shape.r1cs.c.getD i #[]).eval z2) := by
      by_cases h : i < shape.r1cs.c.size <;> simp [Array.getD, h, R1CSShape.evalRowDualFast_eq_eval]
    dsimp only
    rw [ha, hb, hc]
    rfl
  have hrange : ∀ lo hi,
      (Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo)
        for i in [lo:hi] do
          let (az1, az2) :=
            if ha : i < shape.r1cs.a.size then R1CSShape.evalRowDualFast shape.r1cs.a[i] z1 z2 else (0, 0)
          let (bz1, bz2) :=
            if hb : i < shape.r1cs.b.size then R1CSShape.evalRowDualFast shape.r1cs.b[i] z1 z2 else (0, 0)
          let (cz1, cz2) :=
            if hc : i < shape.r1cs.c.size then R1CSShape.evalRowDualFast shape.r1cs.c[i] z1 z2 else (0, 0)
          let term := az1 * bz2 + az2 * bz1 - u1 * cz2 - u2 * cz1
          chunk := chunk.push term
        return chunk).toList =
      (List.range' lo (hi - lo)).map (shape.CrossTermAt u1 u2 z1 z2) := by
    intro lo hi
    rw [range_push_toList]
    exact List.map_congr_left fun i _ => hrow i
  unfold computeCrossTermGeneral
  dsimp only [Id.run, pure]
  split_ifs with hlt
  · exact hrange 0 shape.numCons
  · have hm : 512 ≤ shape.numCons := Nat.le_of_not_lt hlt
    have hnt : 1 ≤ min 16 ((shape.numCons + 255) / 256) := by omega
    exact parallelChunkMap_toList shape.numCons (min 16 ((shape.numCons + 255) / 256)) hnt
      (fun lo hi => Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo)
        for i in [lo:hi] do
          let (az1, az2) :=
            if ha : i < shape.r1cs.a.size then R1CSShape.evalRowDualFast shape.r1cs.a[i] z1 z2 else (0, 0)
          let (bz1, bz2) :=
            if hb : i < shape.r1cs.b.size then R1CSShape.evalRowDualFast shape.r1cs.b[i] z1 z2 else (0, 0)
          let (cz1, cz2) :=
            if hc : i < shape.r1cs.c.size then R1CSShape.evalRowDualFast shape.r1cs.c[i] z1 z2 else (0, 0)
          let term := az1 * bz2 + az2 * bz1 - u1 * cz2 - u2 * cz1
          chunk := chunk.push term
        return chunk)
      (shape.CrossTermAt u1 u2 z1 z2)
      (fun lo hi _ => hrange lo hi)

/-- Exact list specification of parallel `computeCrossTerm`. -/
theorem computeCrossTerm_toList (shape : R1CSShape F) (u1 : F) (z1 z2 : Array F) :
    (computeCrossTerm shape u1 z1 z2).toList =
      (List.range' 0 shape.numCons).map (shape.CrossTermAt u1 1 z1 z2) := by
  have hrow : ∀ i,
      (let (az1, az2) :=
          if ha : i < shape.r1cs.a.size then R1CSShape.evalRowDualFast shape.r1cs.a[i] z1 z2 else (0, 0)
       let (bz1, bz2) :=
          if hb : i < shape.r1cs.b.size then R1CSShape.evalRowDualFast shape.r1cs.b[i] z1 z2 else (0, 0)
       let (cz1, cz2) :=
          if hc : i < shape.r1cs.c.size then R1CSShape.evalRowDualFast shape.r1cs.c[i] z1 z2 else (0, 0)
       az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1) =
      shape.CrossTermAt u1 1 z1 z2 i := by
    intro i
    have ha : (if ha : i < shape.r1cs.a.size then R1CSShape.evalRowDualFast shape.r1cs.a[i] z1 z2 else (0, 0)) =
        ((shape.r1cs.a.getD i #[]).eval z1, (shape.r1cs.a.getD i #[]).eval z2) := by
      by_cases h : i < shape.r1cs.a.size <;> simp [Array.getD, h, R1CSShape.evalRowDualFast_eq_eval]
    have hb : (if hb : i < shape.r1cs.b.size then R1CSShape.evalRowDualFast shape.r1cs.b[i] z1 z2 else (0, 0)) =
        ((shape.r1cs.b.getD i #[]).eval z1, (shape.r1cs.b.getD i #[]).eval z2) := by
      by_cases h : i < shape.r1cs.b.size <;> simp [Array.getD, h, R1CSShape.evalRowDualFast_eq_eval]
    have hc : (if hc : i < shape.r1cs.c.size then R1CSShape.evalRowDualFast shape.r1cs.c[i] z1 z2 else (0, 0)) =
        ((shape.r1cs.c.getD i #[]).eval z1, (shape.r1cs.c.getD i #[]).eval z2) := by
      by_cases h : i < shape.r1cs.c.size <;> simp [Array.getD, h, R1CSShape.evalRowDualFast_eq_eval]
    dsimp only
    rw [ha, hb, hc]
    simp [R1CSShape.CrossTermAt]
  have hrange : ∀ lo hi,
      (Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo)
        for i in [lo:hi] do
          let (az1, az2) :=
            if ha : i < shape.r1cs.a.size then R1CSShape.evalRowDualFast shape.r1cs.a[i] z1 z2 else (0, 0)
          let (bz1, bz2) :=
            if hb : i < shape.r1cs.b.size then R1CSShape.evalRowDualFast shape.r1cs.b[i] z1 z2 else (0, 0)
          let (cz1, cz2) :=
            if hc : i < shape.r1cs.c.size then R1CSShape.evalRowDualFast shape.r1cs.c[i] z1 z2 else (0, 0)
          let term := az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1
          chunk := chunk.push term
        return chunk).toList =
      (List.range' lo (hi - lo)).map (shape.CrossTermAt u1 1 z1 z2) := by
    intro lo hi
    rw [range_push_toList]
    exact List.map_congr_left fun i _ => hrow i
  unfold computeCrossTerm
  dsimp only [Id.run, pure]
  split_ifs with hlt
  · exact hrange 0 shape.numCons
  · have hm : 512 ≤ shape.numCons := Nat.le_of_not_lt hlt
    have hnt : 1 ≤ min 16 ((shape.numCons + 255) / 256) := by omega
    exact parallelChunkMap_toList shape.numCons (min 16 ((shape.numCons + 255) / 256)) hnt
      (fun lo hi => Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo)
        for i in [lo:hi] do
          let (az1, az2) :=
            if ha : i < shape.r1cs.a.size then R1CSShape.evalRowDualFast shape.r1cs.a[i] z1 z2 else (0, 0)
          let (bz1, bz2) :=
            if hb : i < shape.r1cs.b.size then R1CSShape.evalRowDualFast shape.r1cs.b[i] z1 z2 else (0, 0)
          let (cz1, cz2) :=
            if hc : i < shape.r1cs.c.size then R1CSShape.evalRowDualFast shape.r1cs.c[i] z1 z2 else (0, 0)
          let term := az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1
          chunk := chunk.push term
        return chunk)
      (shape.CrossTermAt u1 1 z1 z2)
      (fun lo hi _ => hrange lo hi)

theorem computeCrossTerm_eq_general (shape : R1CSShape F) (u1 : F) (z1 z2 : Array F) :
    computeCrossTerm shape u1 z1 z2 = computeCrossTermGeneral shape u1 1 z1 z2 :=
  Array.toList_inj.mp (by rw [computeCrossTerm_toList, computeCrossTermGeneral_toList])

@[simp] theorem computeCrossTerm_size (shape : R1CSShape F) (u1 : F) (z1 z2 : Array F) :
    (computeCrossTerm shape u1 z1 z2).size = shape.numCons := by
  have h := congrArg List.length (computeCrossTerm_toList shape u1 z1 z2)
  simpa using h

theorem computeCrossTerm_getElem (shape : R1CSShape F) (u1 : F) (z1 z2 : Array F) {i : Nat}
    (hi : i < (computeCrossTerm shape u1 z1 z2).size) :
    (computeCrossTerm shape u1 z1 z2)[i] = shape.CrossTermAt u1 1 z1 z2 i := by
  have hi' : i < shape.numCons := by simpa using hi
  have hlist := computeCrossTerm_toList shape u1 z1 z2
  have hget : (computeCrossTerm shape u1 z1 z2).toList[i]'(by simpa using hi) =
      ((List.range' 0 shape.numCons).map (shape.CrossTermAt u1 1 z1 z2))[i]'(by simpa using hi') := by
    simp [hlist]
  simpa [Array.getElem_toList] using hget

theorem computeCrossTerm_getD (shape : R1CSShape F) (u1 : F) (z1 z2 : Array F) {i : Nat}
    (hi : i < shape.numCons) :
    (computeCrossTerm shape u1 z1 z2).getD i 0 = shape.CrossTermAt u1 1 z1 z2 i := by
  have hi' : i < (computeCrossTerm shape u1 z1 z2).size := by simpa using hi
  unfold Array.getD
  simp only [hi', ↓reduceDIte]
  exact computeCrossTerm_getElem shape u1 z1 z2 hi'

/-- When `u1 = 0` and `z1` is all-zero, `computeCrossTerm shape 0 z1 z2` is identically the zero
vector `Array.replicate shape.numCons 0` (justifying `commitT`'s zero-`U1` fast path). -/
theorem computeCrossTerm_zero_left (shape : R1CSShape F) {z1 : Array F} (z2 : Array F)
    (hz1 : ∀ j (hj : j < z1.size), z1[j] = 0) :
    computeCrossTerm shape 0 z1 z2 = Array.replicate shape.numCons 0 := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    rw [computeCrossTerm_getElem, Array.getElem_replicate]
    unfold R1CSShape.CrossTermAt
    rw [Row.eval_zero_of_forall _ hz1, Row.eval_zero_of_forall _ hz1, Row.eval_zero_of_forall _ hz1]
    ring

/-- Unwrapping `RelaxedR1CSWitness.fold` (both sequential and `Task.spawn` branches coincide). -/
theorem RelaxedR1CSWitness.fold_eq (U1 : RelaxedR1CSWitness F) (u2 : R1CSWitness F)
    (T : Array F) (rT r : F) :
    U1.fold u2 T rT r =
      { W := vecAddScaled U1.W u2.W r
        E := vecAddScaled U1.E T r
        rW := U1.rW + r * u2.rW
        rE := U1.rE + r * rT } := by
  unfold RelaxedR1CSWitness.fold
  split_ifs <;> rfl

/-- `RelaxedR1CSWitness.foldChecked` succeeds iff `U1.W.size = u2.W.size` and `U1.E.size = T.size`. -/
theorem RelaxedR1CSWitness.foldChecked_eq_ok_iff (U1 : RelaxedR1CSWitness F) (u2 : R1CSWitness F)
    (T : Array F) (rT r : F) (w' : RelaxedR1CSWitness F) :
    U1.foldChecked u2 T rT r = .ok w' ↔
      U1.W.size = u2.W.size ∧ U1.E.size = T.size ∧ w' = U1.fold u2 T rT r := by
  unfold RelaxedR1CSWitness.foldChecked
  by_cases hW : U1.W.size = u2.W.size
  · by_cases hE : U1.E.size = T.size
    · simp [hW, hE, pure, Except.pure, eq_comm]
    · simp [hW, bne_iff_ne.mpr hE, hE, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp [bne_iff_ne.mpr hW, hW, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-! ### Default & `fromR1CS` satisfaction -/

/-- The trivial/default relaxed witness `(W = 0, E = 0)` with `(u = 0, X = 0)` satisfies relaxed
R1CS constraints for any well-formed shape. -/
theorem satRelaxedConstraints_default (shape : R1CSShape F) (hwf : shape.isWellFormed = true) :
    shape.SatRelaxedConstraints
      (RelaxedR1CSWitness.default shape).W
      (RelaxedR1CSWitness.default shape).E
      0
      (Array.replicate shape.numPub 0) := by
  refine ⟨hwf, by simp [RelaxedR1CSWitness.default], by simp [RelaxedR1CSWitness.default],
    by simp, ?_⟩
  intro i hi
  have hz0 : ∀ j (hj : j < (R1CSShape.assembleRelaxed (Array.replicate shape.numAux (0 : F)) 0
      (Array.replicate shape.numPub 0)).size),
      (R1CSShape.assembleRelaxed (Array.replicate shape.numAux (0 : F)) 0
        (Array.replicate shape.numPub 0))[j] = 0 := by
    intro j hj
    unfold R1CSShape.assembleRelaxed at hj ⊢
    by_cases h1 : j < shape.numAux
    · rw [Array.getElem_append_left (by simp only [Array.size_push, Array.size_replicate]; omega),
        Array.getElem_push_lt (by simp only [Array.size_replicate]; omega)]
      simp
    · by_cases h2 : j = shape.numAux
      · subst h2
        rw [Array.getElem_append_left (by simp only [Array.size_push, Array.size_replicate]; omega)]
        simp only [Array.getElem_push, Array.size_replicate, lt_irrefl, ↓reduceDIte]
      · rw [Array.getElem_append_right (by simp only [Array.size_push, Array.size_replicate]; omega)]
        simp
  unfold R1CSShape.RowSatRelaxed RelaxedR1CSWitness.default
  dsimp only
  rw [Row.eval_zero_of_forall _ hz0, Row.eval_zero_of_forall _ hz0, Row.eval_zero_of_forall _ hz0]
  have he : (Array.replicate shape.numCons (0 : F)).getD i 0 = 0 := by
    simp [Array.getD, hi]
  rw [he]
  ring

theorem isSatRelaxedConstraints_default (shape : R1CSShape F) (hwf : shape.isWellFormed = true) :
    isSatRelaxedConstraints shape
      (RelaxedR1CSWitness.default shape).W
      (RelaxedR1CSWitness.default shape).E
      0
      (Array.replicate shape.numPub 0) = true :=
  (isSatRelaxedConstraints_eq_true_iff ..).mpr (satRelaxedConstraints_default shape hwf)

/-- Standard R1CS satisfaction is equivalent to relaxed R1CS satisfaction with `E = 0` and `u = 1`. -/
theorem satRelaxedConstraints_fromR1CS_iff (shape : R1CSShape F) (W X : Array F) :
    shape.SatConstraints W X ↔
      shape.SatRelaxedConstraints W (Array.replicate shape.numCons 0) 1 X := by
  unfold R1CSShape.SatConstraints R1CSShape.SatRelaxedConstraints R1CSShape.RowSat
    R1CSShape.RowSatRelaxed R1CSShape.assemble
  constructor
  · rintro ⟨hwf, hW, hX, hrows⟩
    refine ⟨hwf, hW, by simp, hX, fun i hi => ?_⟩
    have he : (Array.replicate shape.numCons (0 : F)).getD i 0 = 0 := by simp [Array.getD, hi]
    rw [he, one_mul, add_zero]
    exact hrows i hi
  · rintro ⟨hwf, hW, _, hX, hrows⟩
    refine ⟨hwf, hW, hX, fun i hi => ?_⟩
    have hr := hrows i hi
    have he : (Array.replicate shape.numCons (0 : F)).getD i 0 = 0 := by simp [Array.getD, hi]
    rw [he, one_mul, add_zero] at hr
    exact hr

/-! ### Core Nova quadratic folding identity, completeness, and 3-challenge extraction -/

/-- Fundamental quadratic polynomial identity for Nova folding at row `i`:
evaluating the relaxed R1CS residual on `(z1 + r · z2, E1 + r · T, u1 + r)` decomposes as
`c₀ + r · c₁ + r² · c₂`, where:
- `c₀` is the running relaxed R1CS residual for `(z1, E1, u1)`,
- `c₁ = CrossTermAt shape u1 1 z1 z2 i - T[i]` is the cross-term discrepancy,
- `c₂` is the fresh standard R1CS residual for `z2`. -/
theorem row_fold_quadratic_identity (shape : R1CSShape F) (z1 z2 E1 T : Array F)
    (u1 r : F) (i : Nat) :
    let z' := vecAddScaled z1 z2 r
    let E' := vecAddScaled E1 T r
    let u' := u1 + r
    (shape.r1cs.a.getD i #[]).eval z' * (shape.r1cs.b.getD i #[]).eval z' -
        (u' * (shape.r1cs.c.getD i #[]).eval z' + E'.getD i 0) =
      ((shape.r1cs.a.getD i #[]).eval z1 * (shape.r1cs.b.getD i #[]).eval z1 -
          (u1 * (shape.r1cs.c.getD i #[]).eval z1 + E1.getD i 0)) +
        r * (shape.CrossTermAt u1 1 z1 z2 i - T.getD i 0) +
        r ^ 2 * ((shape.r1cs.a.getD i #[]).eval z2 * (shape.r1cs.b.getD i #[]).eval z2 -
          (shape.r1cs.c.getD i #[]).eval z2) := by
  dsimp only
  rw [Row.eval_vecAddScaled, Row.eval_vecAddScaled, Row.eval_vecAddScaled, vecAddScaled_getD]
  unfold R1CSShape.CrossTermAt
  ring

/-- **Nova folding completeness (algebraic, polymorphic over `[FieldModel F]`)**:
folding a satisfying relaxed witness `(W1, E1, u1, X1)` and a satisfying standard witness `(W2, X2)`
using `T = computeCrossTerm shape u1 z1 z2` yields a satisfying relaxed witness for ANY challenge `r`. -/
theorem satRelaxedConstraints_fold (shape : R1CSShape F)
    {W1 E1 X1 W2 X2 : Array F} {u1 : F}
    (h1 : shape.SatRelaxedConstraints W1 E1 u1 X1)
    (h2 : shape.SatConstraints W2 X2)
    (r : F) :
    let z1 := R1CSShape.assembleRelaxed W1 u1 X1
    let z2 := R1CSShape.assemble W2 X2
    let T := computeCrossTerm shape u1 z1 z2
    shape.SatRelaxedConstraints
      (vecAddScaled W1 W2 r) (vecAddScaled E1 T r) (u1 + r) (vecAddScaled X1 X2 r) := by
  obtain ⟨hwf, hW1, hE1, hX1, hrows1⟩ := h1
  obtain ⟨_, hW2, hX2, hrows2⟩ := h2
  have hW : W1.size = W2.size := hW1.trans hW2.symm
  have hX : X1.size = X2.size := hX1.trans hX2.symm
  dsimp only
  refine ⟨hwf, by simp [hW1, hW2], by simp [hE1], by simp [hX1, hX2], fun i hi => ?_⟩
  unfold R1CSShape.RowSatRelaxed
  rw [R1CSShape.assembleRelaxed_vecAddScaled_one u1 r hW hX]
  apply sub_eq_zero.mp
  rw [row_fold_quadratic_identity]
  have hr1 : (shape.r1cs.a.getD i #[]).eval (R1CSShape.assembleRelaxed W1 u1 X1) *
      (shape.r1cs.b.getD i #[]).eval (R1CSShape.assembleRelaxed W1 u1 X1) -
      (u1 * (shape.r1cs.c.getD i #[]).eval (R1CSShape.assembleRelaxed W1 u1 X1) + E1.getD i 0) = 0 :=
    sub_eq_zero.mpr (hrows1 i hi)
  have hr2 : (shape.r1cs.a.getD i #[]).eval (R1CSShape.assemble W2 X2) *
      (shape.r1cs.b.getD i #[]).eval (R1CSShape.assemble W2 X2) -
      (shape.r1cs.c.getD i #[]).eval (R1CSShape.assemble W2 X2) = 0 :=
    sub_eq_zero.mpr (hrows2 i hi)
  have hT : shape.CrossTermAt u1 1 (R1CSShape.assembleRelaxed W1 u1 X1) (R1CSShape.assemble W2 X2) i -
      (computeCrossTerm shape u1 (R1CSShape.assembleRelaxed W1 u1 X1) (R1CSShape.assemble W2 X2)).getD i 0 = 0 := by
    rw [computeCrossTerm_getD shape u1 _ _ hi, sub_self]
  rw [hr1, hr2, hT]
  ring

/-- Folding completeness stated directly on `isSatRelaxedConstraints` and `RelaxedR1CSWitness.fold`. -/
theorem isSatRelaxedConstraints_fold (shape : R1CSShape F)
    {W1 : RelaxedR1CSWitness F} {W2 : R1CSWitness F} {X1 X2 : Array F} {u1 rT r : F}
    (h1 : isSatRelaxedConstraints shape W1.W W1.E u1 X1 = true)
    (h2 : isSatConstraints shape W2.W X2 = true) :
    let T := computeCrossTerm shape u1 (R1CSShape.assembleRelaxed W1.W u1 X1) (R1CSShape.assemble W2.W X2)
    let W' := W1.fold W2 T rT r
    isSatRelaxedConstraints shape W'.W W'.E (u1 + r) (vecAddScaled X1 X2 r) = true := by
  dsimp only
  rw [RelaxedR1CSWitness.fold_eq, isSatRelaxedConstraints_eq_true_iff]
  exact satRelaxedConstraints_fold shape
    ((isSatRelaxedConstraints_eq_true_iff ..).mp h1)
    ((isSatConstraints_eq_true_iff ..).mp h2) r

/-- **3-point Vandermonde lemma over a field**: a quadratic polynomial `c₀ + r · c₁ + r² · c₂`
vanishing at 3 pairwise distinct field points `r₁, r₂, r₃` has all coefficients zero. -/
theorem quadratic_zero_of_three_roots {c0 c1 c2 r1 r2 r3 : F}
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (heq1 : c0 + r1 * c1 + r1 ^ 2 * c2 = 0)
    (heq2 : c0 + r2 * c1 + r2 ^ 2 * c2 = 0)
    (heq3 : c0 + r3 * c1 + r3 ^ 2 * c2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have hd12 : r2 - r1 ≠ 0 := sub_ne_zero.mpr h12.symm
  have hd13 : r3 - r1 ≠ 0 := sub_ne_zero.mpr h13.symm
  have hd23 : r3 - r2 ≠ 0 := sub_ne_zero.mpr h23.symm
  have hlin12 : c1 + (r2 + r1) * c2 = 0 := by
    have hmul : (r2 - r1) * (c1 + (r2 + r1) * c2) = 0 := by
      linear_combination heq2 - heq1
    exact (mul_eq_zero.mp hmul).resolve_left hd12
  have hlin13 : c1 + (r3 + r1) * c2 = 0 := by
    have hmul : (r3 - r1) * (c1 + (r3 + r1) * c2) = 0 := by
      linear_combination heq3 - heq1
    exact (mul_eq_zero.mp hmul).resolve_left hd13
  have hc2 : c2 = 0 := by
    have hmul : (r3 - r2) * c2 = 0 := by
      linear_combination hlin13 - hlin12
    exact (mul_eq_zero.mp hmul).resolve_left hd23
  have hc1 : c1 = 0 := by
    linear_combination hlin12 - (r2 + r1) * hc2
  have hc0 : c0 = 0 := by
    linear_combination heq1 - r1 * hc1 - r1 ^ 2 * hc2
  exact ⟨hc0, hc1, hc2⟩

/-- **3-challenge Vandermonde extraction soundness (polymorphic over `[FieldModel F]`)**:
if for 3 pairwise distinct challenges `r₁, r₂, r₃`, the folded witness
`(W1 + r_k · W2, E1 + r_k · T)` with `(u1 + r_k, X1 + r_k · X2)` satisfies the relaxed R1CS
constraints (with well-sized input vectors), then:
1. `(W1, E1, u1, X1)` satisfies the relaxed R1CS constraints,
2. `(W2, X2)` satisfies the standard R1CS constraints, and
3. `T = computeCrossTerm shape u1 (assembleRelaxed W1 u1 X1) (assemble W2 X2)`. -/
theorem extract_of_three_challenges (shape : R1CSShape F)
    {W1 E1 X1 W2 X2 T : Array F} {u1 r1 r2 r3 : F}
    (hW1 : W1.size = shape.numAux) (hW2 : W2.size = shape.numAux)
    (hE1 : E1.size = shape.numCons) (hT : T.size = shape.numCons)
    (hX1 : X1.size = shape.numPub) (hX2 : X2.size = shape.numPub)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (hsat1 : shape.SatRelaxedConstraints
      (vecAddScaled W1 W2 r1) (vecAddScaled E1 T r1) (u1 + r1) (vecAddScaled X1 X2 r1))
    (hsat2 : shape.SatRelaxedConstraints
      (vecAddScaled W1 W2 r2) (vecAddScaled E1 T r2) (u1 + r2) (vecAddScaled X1 X2 r2))
    (hsat3 : shape.SatRelaxedConstraints
      (vecAddScaled W1 W2 r3) (vecAddScaled E1 T r3) (u1 + r3) (vecAddScaled X1 X2 r3)) :
    shape.SatRelaxedConstraints W1 E1 u1 X1 ∧
    shape.SatConstraints W2 X2 ∧
    T = computeCrossTerm shape u1 (R1CSShape.assembleRelaxed W1 u1 X1) (R1CSShape.assemble W2 X2) := by
  have hwf : shape.isWellFormed = true := hsat1.1
  have hW : W1.size = W2.size := hW1.trans hW2.symm
  have hX : X1.size = X2.size := hX1.trans hX2.symm
  set z1 := R1CSShape.assembleRelaxed W1 u1 X1
  set z2 := R1CSShape.assemble W2 X2
  have hrow : ∀ i < shape.numCons,
      shape.RowSatRelaxed z1 E1 u1 i ∧
      shape.RowSat z2 i ∧
      T.getD i 0 = shape.CrossTermAt u1 1 z1 z2 i := by
    intro i hi
    have hpoly : ∀ r,
        shape.SatRelaxedConstraints
          (vecAddScaled W1 W2 r) (vecAddScaled E1 T r) (u1 + r) (vecAddScaled X1 X2 r) →
        ((shape.r1cs.a.getD i #[]).eval z1 * (shape.r1cs.b.getD i #[]).eval z1 -
            (u1 * (shape.r1cs.c.getD i #[]).eval z1 + E1.getD i 0)) +
          r * (shape.CrossTermAt u1 1 z1 z2 i - T.getD i 0) +
          r ^ 2 * ((shape.r1cs.a.getD i #[]).eval z2 * (shape.r1cs.b.getD i #[]).eval z2 -
            (shape.r1cs.c.getD i #[]).eval z2) = 0 := by
      intro r hsat
      have hri := hsat.2.2.2.2 i hi
      unfold R1CSShape.RowSatRelaxed at hri
      rw [R1CSShape.assembleRelaxed_vecAddScaled_one u1 r hW hX] at hri
      rw [← row_fold_quadratic_identity shape z1 z2 E1 T u1 r i]
      exact sub_eq_zero.mpr hri
    obtain ⟨hc0, hc1, hc2⟩ := quadratic_zero_of_three_roots h12 h13 h23
      (hpoly r1 hsat1) (hpoly r2 hsat2) (hpoly r3 hsat3)
    exact ⟨sub_eq_zero.mp hc0, sub_eq_zero.mp hc2, (sub_eq_zero.mp hc1).symm⟩
  refine ⟨⟨hwf, hW1, hE1, hX1, fun i hi => (hrow i hi).1⟩,
    ⟨hwf, hW2, hX2, fun i hi => (hrow i hi).2.1⟩, ?_⟩
  apply Array.ext
  · simp [hT]
  · intro i hi1 hi2
    have hi : i < shape.numCons := hT ▸ hi1
    have hTi := (hrow i hi).2.2
    rw [computeCrossTerm_getElem]
    simpa [Array.getD, hi1] using hTi

/-- 3-challenge Vandermonde extraction stated directly on `isSatRelaxedConstraints` and
`RelaxedR1CSWitness.fold`. -/
theorem extract_isSat_of_three_challenges (shape : R1CSShape F)
    {W1 : RelaxedR1CSWitness F} {W2 : R1CSWitness F} {X1 X2 T : Array F}
    {u1 rT r1 r2 r3 : F}
    (hW1 : W1.W.size = shape.numAux) (hW2 : W2.W.size = shape.numAux)
    (hE1 : W1.E.size = shape.numCons) (hT : T.size = shape.numCons)
    (hX1 : X1.size = shape.numPub) (hX2 : X2.size = shape.numPub)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (hsat1 : isSatRelaxedConstraints shape (W1.fold W2 T rT r1).W (W1.fold W2 T rT r1).E
      (u1 + r1) (vecAddScaled X1 X2 r1) = true)
    (hsat2 : isSatRelaxedConstraints shape (W1.fold W2 T rT r2).W (W1.fold W2 T rT r2).E
      (u1 + r2) (vecAddScaled X1 X2 r2) = true)
    (hsat3 : isSatRelaxedConstraints shape (W1.fold W2 T rT r3).W (W1.fold W2 T rT r3).E
      (u1 + r3) (vecAddScaled X1 X2 r3) = true) :
    isSatRelaxedConstraints shape W1.W W1.E u1 X1 = true ∧
    isSatConstraints shape W2.W X2 = true ∧
    T = computeCrossTerm shape u1 (R1CSShape.assembleRelaxed W1.W u1 X1) (R1CSShape.assemble W2.W X2) := by
  rw [RelaxedR1CSWitness.fold_eq, isSatRelaxedConstraints_eq_true_iff] at hsat1 hsat2 hsat3
  obtain ⟨h1, h2, hTeq⟩ := extract_of_three_challenges shape hW1 hW2 hE1 hT hX1 hX2 h12 h13 h23
    hsat1 hsat2 hsat3
  exact ⟨(isSatRelaxedConstraints_eq_true_iff ..).mpr h1,
    (isSatConstraints_eq_true_iff ..).mpr h2, hTeq⟩

end PolymorphicAlgebra

/-! ## Section 4: Unboxed 4-Limb Fast-Path Equivalence (`Pallas` / `VestaFp` and `Vesta` / `PallasFp`) -/

section ConcreteFastPaths

private theorem uint64_or_eq_zero_iff (a b : UInt64) :
    a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hbv : a.toBitVec ||| b.toBitVec = 0 := by
      have h1 := congrArg UInt64.toBitVec h
      simpa using h1
    have ha : a.toBitVec = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i
      have hi := congrArg (fun x => x.getLsbD i) hbv
      simp only [BitVec.getLsbD_or] at hi
      cases ha' : a.toBitVec.getLsbD i <;> simp_all
    have hb : b.toBitVec = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i
      have hi := congrArg (fun x => x.getLsbD i) hbv
      simp only [BitVec.getLsbD_or] at hi
      cases hb' : b.toBitVec.getLsbD i <;> simp_all
    exact ⟨UInt64.toBitVec_inj.mp ha, UInt64.toBitVec_inj.mp hb⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem limbs4_eq_bool_iff (a b : Limbs4) :
    (a.l0 == b.l0 && a.l1 == b.l1 && a.l2 == b.l2 && a.l3 == b.l3) = true ↔ a = b := by
  cases a; cases b
  simp [Bool.and_eq_true, beq_iff_eq, and_assoc]

private theorem limbs4_or_ne_zero_iff (v : Limbs4) :
    ((v.l0 ||| v.l1 ||| v.l2 ||| v.l3) != 0) = true ↔ v ≠ Limbs4.zero := by
  cases v with | mk v0 v1 v2 v3 =>
  simp only [bne_iff_ne, ne_eq, Limbs4.zero, Limbs4.mk.injEq]
  rw [uint64_or_eq_zero_iff, uint64_or_eq_zero_iff, uint64_or_eq_zero_iff]
  tauto

/-! ### `Lurk.Nova.Pallas` (`VestaFp`) unboxed kernels -/

namespace Pallas

/-- `toVestaFp` is a left inverse to `.val` on canonical `VestaFp` elements. -/
@[simp] theorem toVestaFp_val (x : VestaFp) : toVestaFp x.val = x := by
  unfold toVestaFp
  have hlt : Limbs4.lt x.val Pasta.qLimbs = true :=
    (Limbs4.lt_iff x.val Pasta.qLimbs).mpr (Pasta.qLimbs_toNat.symm ▸ x.isLt)
  simp only [hlt, ↓reduceDIte]

private theorem vestaFp_val_add (a b : VestaFp) :
    Limbs4.addMod Pasta.qLimbs a.val b.val = (a + b).val := rfl

private theorem vestaFp_val_sub (a b : VestaFp) :
    Limbs4.subMod Pasta.qLimbs a.val b.val = (a - b).val := rfl

private theorem vestaFp_val_mul (a b : VestaFp) :
    Limbs4.montMul Pasta.qLimbs Pasta.qNegInv a.val b.val = (a * b).val := rfl

/-- Unboxed 4-limb `evalRowVestaLoop` agrees exactly with `rowListEval` over `VestaFp`. -/
theorem evalRowVestaLoop_eq (row : Row VestaFp) (z : Array VestaFp) (k : Nat) (acc : VestaFp) :
    evalRowVestaLoop row z (-VestaFp.one).val k acc.val.l0 acc.val.l1 acc.val.l2 acc.val.l3 =
      acc + rowListEval (row.toList.drop k) z := by
  generalize hn : row.size - k = n
  induction n generalizing k acc with
  | zero =>
      have hk : ¬ k < row.size := by omega
      rw [evalRowVestaLoop]
      simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = [] :=
        List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hk)
      rw [hdrop, rowListEval_nil, add_zero]
      exact toVestaFp_val acc
  | succ n ih =>
      have hk : k < row.size := by omega
      rw [evalRowVestaLoop]
      simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = row[k] :: row.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hk)]
        rfl
      rw [hdrop, rowListEval_cons]
      set j := row[k].1
      set c := row[k].2
      by_cases hj : j < z.size
      · simp only [hj, ↓reduceDIte]
        set v := z[j]
        have hstep :
            (if (c.val.l0 == Pasta.qRMod.l0 && c.val.l1 == Pasta.qRMod.l1 &&
                  c.val.l2 == Pasta.qRMod.l2 && c.val.l3 == Pasta.qRMod.l3) = true then
                Limbs4.addMod Pasta.qLimbs acc.val v.val
              else if (c.val.l0 == (-VestaFp.one).val.l0 && c.val.l1 == (-VestaFp.one).val.l1 &&
                  c.val.l2 == (-VestaFp.one).val.l2 && c.val.l3 == (-VestaFp.one).val.l3) = true then
                Limbs4.subMod Pasta.qLimbs acc.val v.val
              else if ((v.val.l0 ||| v.val.l1 ||| v.val.l2 ||| v.val.l3) != 0) = true then
                Limbs4.addMod Pasta.qLimbs acc.val
                  (Limbs4.montMul Pasta.qLimbs Pasta.qNegInv c.val v.val)
              else acc.val) =
            (acc + c * v).val := by
          by_cases hc1 : c = 1
          · have hcv : c.val = Pasta.qRMod := by rw [hc1]; rfl
            have hb : (c.val.l0 == Pasta.qRMod.l0 && c.val.l1 == Pasta.qRMod.l1 &&
                c.val.l2 == Pasta.qRMod.l2 && c.val.l3 == Pasta.qRMod.l3) = true :=
              (limbs4_eq_bool_iff c.val Pasta.qRMod).mpr hcv
            rw [ite_eq_left_of_eq_true _ _ (eq_true hb), hc1, one_mul]
            exact vestaFp_val_add acc v
          · have hbf : (c.val.l0 == Pasta.qRMod.l0 && c.val.l1 == Pasta.qRMod.l1 &&
                c.val.l2 == Pasta.qRMod.l2 && c.val.l3 == Pasta.qRMod.l3) = false := by
              cases hb : (c.val.l0 == Pasta.qRMod.l0 && c.val.l1 == Pasta.qRMod.l1 &&
                  c.val.l2 == Pasta.qRMod.l2 && c.val.l3 == Pasta.qRMod.l3)
              · rfl
              · exact absurd (VestaFp.ext ((limbs4_eq_bool_iff c.val Pasta.qRMod).mp hb)) hc1
            rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hbf]))]
            by_cases hcm1 : c = -VestaFp.one
            · have hb2 : (c.val.l0 == (-VestaFp.one).val.l0 && c.val.l1 == (-VestaFp.one).val.l1 &&
                  c.val.l2 == (-VestaFp.one).val.l2 && c.val.l3 == (-VestaFp.one).val.l3) = true :=
                (limbs4_eq_bool_iff c.val (-VestaFp.one).val).mpr (by rw [hcm1])
              rw [ite_eq_left_of_eq_true _ _ (eq_true hb2), hcm1]
              have hsub : acc - v = acc + (-VestaFp.one) * v := by
                change acc - v = acc + (-1) * v; ring
              rw [← hsub]
              exact vestaFp_val_sub acc v
            · have hb2f : (c.val.l0 == (-VestaFp.one).val.l0 && c.val.l1 == (-VestaFp.one).val.l1 &&
                  c.val.l2 == (-VestaFp.one).val.l2 && c.val.l3 == (-VestaFp.one).val.l3) = false := by
                cases hb2 : (c.val.l0 == (-VestaFp.one).val.l0 && c.val.l1 == (-VestaFp.one).val.l1 &&
                    c.val.l2 == (-VestaFp.one).val.l2 && c.val.l3 == (-VestaFp.one).val.l3)
                · rfl
                · exact absurd (VestaFp.ext ((limbs4_eq_bool_iff c.val (-VestaFp.one).val).mp hb2)) hcm1
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hb2f]))]
              by_cases hv : v = 0
              · have hvf : ((v.val.l0 ||| v.val.l1 ||| v.val.l2 ||| v.val.l3) != 0) = false := by
                  have hvv : v.val = Limbs4.zero := by rw [hv]; rfl
                  cases hbo : ((v.val.l0 ||| v.val.l1 ||| v.val.l2 ||| v.val.l3) != 0)
                  · rfl
                  · exact absurd hvv ((limbs4_or_ne_zero_iff v.val).mp hbo)
                rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hvf])), hv, mul_zero, add_zero]
              · have hvt : ((v.val.l0 ||| v.val.l1 ||| v.val.l2 ||| v.val.l3) != 0) = true :=
                  (limbs4_or_ne_zero_iff v.val).mpr (fun heq => hv (VestaFp.ext heq))
                rw [ite_eq_left_of_eq_true _ _ (eq_true hvt), vestaFp_val_mul, vestaFp_val_add]
        have hrec := ih (k + 1) (acc + c * v) (by omega)
        rw [hstep, hrec, getD_of_lt z 0 hj, add_assoc]
      · simp only [hj, ↓reduceDIte]
        rw [ih (k + 1) acc (by omega), getD_of_ge z 0 (Nat.le_of_not_lt hj), mul_zero, zero_add]

/-- Corollary: starting `evalRowVestaLoop` at `k = 0` with zero accumulator computes `row.eval z`. -/
theorem evalRowVestaLoop_zero_eq_eval (row : Row VestaFp) (z : Array VestaFp) :
    evalRowVestaLoop row z (-VestaFp.one).val 0 0 0 0 0 = row.eval z := by
  have h := evalRowVestaLoop_eq row z 0 0
  rw [List.drop_zero, zero_add, ← Row.eval_eq_list] at h
  exact h

/-- Unboxed 8-limb `evalRowDualVestaLoop` agrees with `(rowListEval · z1, rowListEval · z2)`. -/
theorem evalRowDualVestaLoop_eq (row : Row VestaFp) (z1 z2 : Array VestaFp) (k : Nat)
    (acc1 acc2 : VestaFp) :
    evalRowDualVestaLoop row z1 z2 (-VestaFp.one).val k
        acc1.val.l0 acc1.val.l1 acc1.val.l2 acc1.val.l3
        acc2.val.l0 acc2.val.l1 acc2.val.l2 acc2.val.l3 =
      (acc1 + rowListEval (row.toList.drop k) z1, acc2 + rowListEval (row.toList.drop k) z2) := by
  generalize hn : row.size - k = n
  induction n generalizing k acc1 acc2 with
  | zero =>
      have hk : ¬ k < row.size := by omega
      rw [evalRowDualVestaLoop]
      simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = [] :=
        List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hk)
      rw [hdrop, rowListEval_nil, rowListEval_nil, add_zero, add_zero, toVestaFp_val, toVestaFp_val]
  | succ n ih =>
      have hk : k < row.size := by omega
      rw [evalRowDualVestaLoop]
      simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = row[k] :: row.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hk)]
        rfl
      rw [hdrop, rowListEval_cons, rowListEval_cons]
      set j := row[k].1
      set c := row[k].2
      have hstep1 : ∀ (z : Array VestaFp) (acc : VestaFp),
          (if hj : j < z.size then Limbs4.addMod Pasta.qLimbs acc.val z[j].val else acc.val) =
            (acc + 1 * z.getD j 0).val := by
        intro z acc
        by_cases hj : j < z.size
        · simp only [hj, ↓reduceDIte, getD_of_lt z 0 hj, one_mul]
          exact vestaFp_val_add acc z[j]
        · simp only [hj, ↓reduceDIte, getD_of_ge z 0 (Nat.le_of_not_lt hj), mul_zero, add_zero]
      have hstepm1 : ∀ (z : Array VestaFp) (acc : VestaFp),
          (if hj : j < z.size then Limbs4.subMod Pasta.qLimbs acc.val z[j].val else acc.val) =
            (acc + (-VestaFp.one) * z.getD j 0).val := by
        intro z acc
        by_cases hj : j < z.size
        · simp only [hj, ↓reduceDIte, getD_of_lt z 0 hj]
          have hsub : acc - z[j] = acc + (-VestaFp.one) * z[j] := by
            change acc - z[j] = acc + (-1) * z[j]; ring
          rw [← hsub]
          exact vestaFp_val_sub acc z[j]
        · simp only [hj, ↓reduceDIte, getD_of_ge z 0 (Nat.le_of_not_lt hj), mul_zero, add_zero]
      have hstepc : ∀ (z : Array VestaFp) (acc : VestaFp),
          (if hj : j < z.size then
            let v := z[j].val
            if ((v.l0 ||| v.l1 ||| v.l2 ||| v.l3) != 0) = true then
              Limbs4.addMod Pasta.qLimbs acc.val
                (Limbs4.montMul Pasta.qLimbs Pasta.qNegInv c.val v)
            else acc.val
          else acc.val) = (acc + c * z.getD j 0).val := by
        intro z acc
        by_cases hj : j < z.size
        · simp only [hj, ↓reduceDIte, getD_of_lt z 0 hj]
          by_cases hv : z[j] = 0
          · have hvf : ((z[j].val.l0 ||| z[j].val.l1 ||| z[j].val.l2 ||| z[j].val.l3) != 0) = false := by
              have hvv : z[j].val = Limbs4.zero := by rw [hv]; rfl
              cases hbo : ((z[j].val.l0 ||| z[j].val.l1 ||| z[j].val.l2 ||| z[j].val.l3) != 0)
              · rfl
              · exact absurd hvv ((limbs4_or_ne_zero_iff z[j].val).mp hbo)
            rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hvf])), hv, mul_zero, add_zero]
          · have hvt : ((z[j].val.l0 ||| z[j].val.l1 ||| z[j].val.l2 ||| z[j].val.l3) != 0) = true :=
              (limbs4_or_ne_zero_iff z[j].val).mpr (fun heq => hv (VestaFp.ext heq))
            rw [ite_eq_left_of_eq_true _ _ (eq_true hvt), vestaFp_val_mul, vestaFp_val_add]
        · simp only [hj, ↓reduceDIte, getD_of_ge z 0 (Nat.le_of_not_lt hj), mul_zero, add_zero]
      by_cases hc1 : c = 1
      · have hb : (c.val.l0 == Pasta.qRMod.l0 && c.val.l1 == Pasta.qRMod.l1 &&
            c.val.l2 == Pasta.qRMod.l2 && c.val.l3 == Pasta.qRMod.l3) = true :=
          (limbs4_eq_bool_iff c.val Pasta.qRMod).mpr (by rw [hc1]; rfl)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
        rw [hstep1 z1 acc1, hstep1 z2 acc2, ih (k + 1) _ _ (by omega), hc1]
        simp only [add_assoc]
      · have hbf : (c.val.l0 == Pasta.qRMod.l0 && c.val.l1 == Pasta.qRMod.l1 &&
            c.val.l2 == Pasta.qRMod.l2 && c.val.l3 == Pasta.qRMod.l3) = false := by
          cases hb : (c.val.l0 == Pasta.qRMod.l0 && c.val.l1 == Pasta.qRMod.l1 &&
              c.val.l2 == Pasta.qRMod.l2 && c.val.l3 == Pasta.qRMod.l3)
          · rfl
          · exact absurd (VestaFp.ext ((limbs4_eq_bool_iff c.val Pasta.qRMod).mp hb)) hc1
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hbf]))]
        by_cases hcm1 : c = -VestaFp.one
        · have hb2 : (c.val.l0 == (-VestaFp.one).val.l0 && c.val.l1 == (-VestaFp.one).val.l1 &&
              c.val.l2 == (-VestaFp.one).val.l2 && c.val.l3 == (-VestaFp.one).val.l3) = true :=
            (limbs4_eq_bool_iff c.val (-VestaFp.one).val).mpr (by rw [hcm1])
          rw [ite_eq_left_of_eq_true _ _ (eq_true hb2)]
          rw [hstepm1 z1 acc1, hstepm1 z2 acc2, ih (k + 1) _ _ (by omega), hcm1]
          simp only [add_assoc]
        · have hb2f : (c.val.l0 == (-VestaFp.one).val.l0 && c.val.l1 == (-VestaFp.one).val.l1 &&
              c.val.l2 == (-VestaFp.one).val.l2 && c.val.l3 == (-VestaFp.one).val.l3) = false := by
            cases hb2 : (c.val.l0 == (-VestaFp.one).val.l0 && c.val.l1 == (-VestaFp.one).val.l1 &&
                c.val.l2 == (-VestaFp.one).val.l2 && c.val.l3 == (-VestaFp.one).val.l3)
            · rfl
            · exact absurd (VestaFp.ext ((limbs4_eq_bool_iff c.val (-VestaFp.one).val).mp hb2)) hcm1
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hb2f]))]
          rw [hstepc z1 acc1, hstepc z2 acc2, ih (k + 1) _ _ (by omega)]
          simp only [add_assoc]

/-- Corollary: starting `evalRowDualVestaLoop` at `k = 0` with zero accumulators computes
`(row.eval z1, row.eval z2)`. -/
theorem evalRowDualVestaLoop_zero_eq_eval (row : Row VestaFp) (z1 z2 : Array VestaFp) :
    evalRowDualVestaLoop row z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0 =
      (row.eval z1, row.eval z2) := by
  have h := evalRowDualVestaLoop_eq row z1 z2 0 0 0
  rw [List.drop_zero, zero_add, zero_add, ← Row.eval_eq_list, ← Row.eval_eq_list] at h
  exact h

/-- `Pallas.computeCrossTermFast` agrees identically with `computeCrossTerm`. -/
theorem computeCrossTermFast_eq (shape : R1CSShape VestaFp) (u1 : VestaFp)
    (z1 z2 : Array VestaFp) :
    computeCrossTermFast shape u1 z1 z2 = computeCrossTerm shape u1 z1 z2 := by
  apply Array.toList_inj.mp
  rw [computeCrossTerm_toList]
  have hrow : ∀ i,
      (let (az1, az2) :=
          if ha : i < shape.r1cs.a.size then
            evalRowDualVestaLoop shape.r1cs.a[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
          else (VestaFp.zero, VestaFp.zero)
       let (bz1, bz2) :=
          if hb : i < shape.r1cs.b.size then
            evalRowDualVestaLoop shape.r1cs.b[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
          else (VestaFp.zero, VestaFp.zero)
       let (cz1, cz2) :=
          if hc : i < shape.r1cs.c.size then
            evalRowDualVestaLoop shape.r1cs.c[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
          else (VestaFp.zero, VestaFp.zero)
       az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1) =
      shape.CrossTermAt u1 1 z1 z2 i := by
    intro i
    have ha : (if ha : i < shape.r1cs.a.size then
          evalRowDualVestaLoop shape.r1cs.a[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
        else (VestaFp.zero, VestaFp.zero)) =
        ((shape.r1cs.a.getD i #[]).eval z1, (shape.r1cs.a.getD i #[]).eval z2) := by
      by_cases h : i < shape.r1cs.a.size
      · simp [Array.getD, h, evalRowDualVestaLoop_zero_eq_eval]
      · simp [Array.getD, h]; rfl
    have hb : (if hb : i < shape.r1cs.b.size then
          evalRowDualVestaLoop shape.r1cs.b[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
        else (VestaFp.zero, VestaFp.zero)) =
        ((shape.r1cs.b.getD i #[]).eval z1, (shape.r1cs.b.getD i #[]).eval z2) := by
      by_cases h : i < shape.r1cs.b.size
      · simp [Array.getD, h, evalRowDualVestaLoop_zero_eq_eval]
      · simp [Array.getD, h]; rfl
    have hc : (if hc : i < shape.r1cs.c.size then
          evalRowDualVestaLoop shape.r1cs.c[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
        else (VestaFp.zero, VestaFp.zero)) =
        ((shape.r1cs.c.getD i #[]).eval z1, (shape.r1cs.c.getD i #[]).eval z2) := by
      by_cases h : i < shape.r1cs.c.size
      · simp [Array.getD, h, evalRowDualVestaLoop_zero_eq_eval]
      · simp [Array.getD, h]; rfl
    dsimp only
    rw [ha, hb, hc]
    simp [R1CSShape.CrossTermAt]
  have hrange : ∀ lo hi,
      (Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo)
        for i in [lo:hi] do
          let (az1, az2) :=
            if ha : i < shape.r1cs.a.size then
              evalRowDualVestaLoop shape.r1cs.a[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
            else (VestaFp.zero, VestaFp.zero)
          let (bz1, bz2) :=
            if hb : i < shape.r1cs.b.size then
              evalRowDualVestaLoop shape.r1cs.b[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
            else (VestaFp.zero, VestaFp.zero)
          let (cz1, cz2) :=
            if hc : i < shape.r1cs.c.size then
              evalRowDualVestaLoop shape.r1cs.c[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
            else (VestaFp.zero, VestaFp.zero)
          let term := az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1
          chunk := chunk.push term
        return chunk).toList =
      (List.range' lo (hi - lo)).map (shape.CrossTermAt u1 1 z1 z2) := by
    intro lo hi
    rw [range_push_toList]
    exact List.map_congr_left fun i _ => hrow i
  unfold computeCrossTermFast
  dsimp only [Id.run, pure]
  split_ifs with hlt
  · exact hrange 0 shape.numCons
  · have hm : 512 ≤ shape.numCons := Nat.le_of_not_lt hlt
    have hnt : 1 ≤ min 16 ((shape.numCons + 255) / 256) := by omega
    exact parallelChunkMap_toList shape.numCons (min 16 ((shape.numCons + 255) / 256)) hnt
      (fun lo hi => Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo)
        for i in [lo:hi] do
          let (az1, az2) :=
            if ha : i < shape.r1cs.a.size then
              evalRowDualVestaLoop shape.r1cs.a[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
            else (VestaFp.zero, VestaFp.zero)
          let (bz1, bz2) :=
            if hb : i < shape.r1cs.b.size then
              evalRowDualVestaLoop shape.r1cs.b[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
            else (VestaFp.zero, VestaFp.zero)
          let (cz1, cz2) :=
            if hc : i < shape.r1cs.c.size then
              evalRowDualVestaLoop shape.r1cs.c[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
            else (VestaFp.zero, VestaFp.zero)
          let term := az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1
          chunk := chunk.push term
        return chunk)
      (shape.CrossTermAt u1 1 z1 z2)
      (fun lo hi _ => hrange lo hi)

/-- Fused `Pallas.computeCrossTermAndSatFast` returns `(computeCrossTerm shape u1 z1 z2, isSat2)`
where `isSat2 = true ↔ ∀ i < shape.numCons, shape.RowSat z2 i`. -/
theorem computeCrossTermAndSatFast_spec (shape : R1CSShape VestaFp) (u1 : VestaFp)
    (z1 z2 : Array VestaFp) :
    (computeCrossTermAndSatFast shape u1 z1 z2).1 = computeCrossTerm shape u1 z1 z2 ∧
    ((computeCrossTermAndSatFast shape u1 z1 z2).2 = true ↔
      ∀ i < shape.numCons, shape.RowSat z2 i) := by
  have hrow : ∀ i,
      (let (az1, az2) :=
          if ha : i < shape.r1cs.a.size then
            evalRowDualVestaLoop shape.r1cs.a[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
          else (VestaFp.zero, VestaFp.zero)
       let (bz1, bz2) :=
          if hb : i < shape.r1cs.b.size then
            evalRowDualVestaLoop shape.r1cs.b[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
          else (VestaFp.zero, VestaFp.zero)
       let (cz1, cz2) :=
          if hc : i < shape.r1cs.c.size then
            evalRowDualVestaLoop shape.r1cs.c[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
          else (VestaFp.zero, VestaFp.zero)
       (az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1, az2 * bz2 != cz2)) =
      (shape.CrossTermAt u1 1 z1 z2 i, !decide (shape.RowSat z2 i)) := by
    intro i
    have ha : (if ha : i < shape.r1cs.a.size then
          evalRowDualVestaLoop shape.r1cs.a[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
        else (VestaFp.zero, VestaFp.zero)) =
        ((shape.r1cs.a.getD i #[]).eval z1, (shape.r1cs.a.getD i #[]).eval z2) := by
      by_cases h : i < shape.r1cs.a.size
      · simp [Array.getD, h, evalRowDualVestaLoop_zero_eq_eval]
      · simp [Array.getD, h]; rfl
    have hb : (if hb : i < shape.r1cs.b.size then
          evalRowDualVestaLoop shape.r1cs.b[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
        else (VestaFp.zero, VestaFp.zero)) =
        ((shape.r1cs.b.getD i #[]).eval z1, (shape.r1cs.b.getD i #[]).eval z2) := by
      by_cases h : i < shape.r1cs.b.size
      · simp [Array.getD, h, evalRowDualVestaLoop_zero_eq_eval]
      · simp [Array.getD, h]; rfl
    have hc : (if hc : i < shape.r1cs.c.size then
          evalRowDualVestaLoop shape.r1cs.c[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
        else (VestaFp.zero, VestaFp.zero)) =
        ((shape.r1cs.c.getD i #[]).eval z1, (shape.r1cs.c.getD i #[]).eval z2) := by
      by_cases h : i < shape.r1cs.c.size
      · simp [Array.getD, h, evalRowDualVestaLoop_zero_eq_eval]
      · simp [Array.getD, h]; rfl
    dsimp only
    rw [ha, hb, hc]
    refine Prod.ext (by simp [R1CSShape.CrossTermAt]) ?_
    by_cases heq : shape.RowSat z2 i
    · have heq' : (shape.r1cs.a.getD i #[]).eval z2 * (shape.r1cs.b.getD i #[]).eval z2 =
          (shape.r1cs.c.getD i #[]).eval z2 := heq
      simp only [heq', bne_self_eq_false, decide_eq_true heq, Bool.not_true]
    · have hne' : (shape.r1cs.a.getD i #[]).eval z2 * (shape.r1cs.b.getD i #[]).eval z2 ≠
          (shape.r1cs.c.getD i #[]).eval z2 := heq
      simp only [bne_iff_ne.mpr hne', decide_eq_false heq, Bool.not_false]
  have hrange : ∀ lo hi,
      let res := Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo)
        let mut ok := true
        for i in [lo:hi] do
          let (az1, az2) :=
            if ha : i < shape.r1cs.a.size then
              evalRowDualVestaLoop shape.r1cs.a[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
            else (VestaFp.zero, VestaFp.zero)
          let (bz1, bz2) :=
            if hb : i < shape.r1cs.b.size then
              evalRowDualVestaLoop shape.r1cs.b[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
            else (VestaFp.zero, VestaFp.zero)
          let (cz1, cz2) :=
            if hc : i < shape.r1cs.c.size then
              evalRowDualVestaLoop shape.r1cs.c[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
            else (VestaFp.zero, VestaFp.zero)
          if az2 * bz2 != cz2 then ok := false
          let term := az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1
          chunk := chunk.push term
        return (chunk, ok)
      res.1.toList = (List.range' lo (hi - lo)).map (shape.CrossTermAt u1 1 z1 z2) ∧
        (res.2 = true ↔ ∀ i, lo ≤ i → i < hi → decide (shape.RowSat z2 i) = true) := by
    intro lo hi
    have hstep1 : ∀ i, (let (az1, az2) :=
          if ha : i < shape.r1cs.a.size then
            evalRowDualVestaLoop shape.r1cs.a[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
          else (VestaFp.zero, VestaFp.zero)
        let (bz1, bz2) :=
          if hb : i < shape.r1cs.b.size then
            evalRowDualVestaLoop shape.r1cs.b[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
          else (VestaFp.zero, VestaFp.zero)
        let (cz1, cz2) :=
          if hc : i < shape.r1cs.c.size then
            evalRowDualVestaLoop shape.r1cs.c[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
          else (VestaFp.zero, VestaFp.zero)
        az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1) = shape.CrossTermAt u1 1 z1 z2 i :=
      fun i => congrArg Prod.fst (hrow i)
    have hstep2 : ∀ i, (let (_, az2) :=
          if ha : i < shape.r1cs.a.size then
            evalRowDualVestaLoop shape.r1cs.a[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
          else (VestaFp.zero, VestaFp.zero)
        let (_, bz2) :=
          if hb : i < shape.r1cs.b.size then
            evalRowDualVestaLoop shape.r1cs.b[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
          else (VestaFp.zero, VestaFp.zero)
        let (_, cz2) :=
          if hc : i < shape.r1cs.c.size then
            evalRowDualVestaLoop shape.r1cs.c[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
          else (VestaFp.zero, VestaFp.zero)
        az2 * bz2 != cz2) = !decide (shape.RowSat z2 i) :=
      fun i => congrArg Prod.snd (hrow i)
    dsimp only [bind, pure, Id.run]
    simp_rw [hstep1, hstep2]
    exact range_push_and_bool lo hi (shape.CrossTermAt u1 1 z1 z2) (fun i => decide (shape.RowSat z2 i))
  suffices hspec :
      (computeCrossTermAndSatFast shape u1 z1 z2).1.toList =
        (List.range' 0 shape.numCons).map (shape.CrossTermAt u1 1 z1 z2) ∧
      ((computeCrossTermAndSatFast shape u1 z1 z2).2 = true ↔
        ∀ i < shape.numCons, decide (shape.RowSat z2 i) = true) by
    refine ⟨Array.toList_inj.mp (hspec.1.trans (computeCrossTerm_toList shape u1 z1 z2).symm),
      hspec.2.trans (by simp only [decide_eq_true_eq])⟩
  unfold computeCrossTermAndSatFast
  dsimp only [Id.run, pure]
  split_ifs with hlt
  · have h0 := hrange 0 shape.numCons
    exact ⟨h0.1, h0.2.trans (by simp only [Nat.zero_le, forall_true_left])⟩
  · have hm : 512 ≤ shape.numCons := Nat.le_of_not_lt hlt
    have hnt : 1 ≤ min 16 ((shape.numCons + 255) / 256) := by omega
    exact parallelChunkMapAll_spec shape.numCons (min 16 ((shape.numCons + 255) / 256)) hnt
      (fun lo hi => Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo)
        let mut ok := true
        for i in [lo:hi] do
          let (az1, az2) :=
            if ha : i < shape.r1cs.a.size then
              evalRowDualVestaLoop shape.r1cs.a[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
            else (VestaFp.zero, VestaFp.zero)
          let (bz1, bz2) :=
            if hb : i < shape.r1cs.b.size then
              evalRowDualVestaLoop shape.r1cs.b[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
            else (VestaFp.zero, VestaFp.zero)
          let (cz1, cz2) :=
            if hc : i < shape.r1cs.c.size then
              evalRowDualVestaLoop shape.r1cs.c[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
            else (VestaFp.zero, VestaFp.zero)
          if az2 * bz2 != cz2 then ok := false
          let term := az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1
          chunk := chunk.push term
        return (chunk, ok))
      (shape.CrossTermAt u1 1 z1 z2)
      (fun i => decide (shape.RowSat z2 i))
      (fun lo hi _ => hrange lo hi)

/-- `Pallas.isSatConstraintsFast` agrees identically with `isSatConstraints`. -/
theorem isSatConstraintsFast_eq (shape : R1CSShape VestaFp) (W X : Array VestaFp) :
    isSatConstraintsFast shape W X = isSatConstraints shape W X := by
  apply Bool.eq_iff_iff.mpr
  rw [isSatConstraints_eq_true_iff]
  unfold isSatConstraintsFast R1CSShape.SatConstraints
  dsimp only [Id.run, pure]
  by_cases hwf : shape.isWellFormed = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hsz : W.size = shape.numAux ∧ X.size = shape.numPub
    · have hszb : (W.size != shape.numAux || X.size != shape.numPub) = false := by
        simp [hsz.1, hsz.2]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hszb]))]
      have hrhs : (W.size = shape.numAux ∧ X.size = shape.numPub ∧
          ∀ i < shape.numCons, shape.RowSat (R1CSShape.assemble W X) i) ↔
          ∀ i < shape.numCons, shape.RowSat (R1CSShape.assemble W X) i := by
        simp [hsz.1, hsz.2]
      rw [hrhs]
      set z := R1CSShape.assemble W X
      have hpred : ∀ i,
          (let aVal := if ha : i < shape.r1cs.a.size then
              evalRowVestaLoop shape.r1cs.a[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
           let bVal := if hb : i < shape.r1cs.b.size then
              evalRowVestaLoop shape.r1cs.b[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
           let cVal := if hc : i < shape.r1cs.c.size then
              evalRowVestaLoop shape.r1cs.c[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
           (aVal * bVal != cVal)) =
          !decide (shape.RowSat z i) := by
        intro i
        dsimp only
        have ha : (if ha : i < shape.r1cs.a.size then
              evalRowVestaLoop shape.r1cs.a[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero) =
            (shape.r1cs.a.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.a.size
          · simp [Array.getD, h, evalRowVestaLoop_zero_eq_eval]
          · simp [Array.getD, h]; rfl
        have hb : (if hb : i < shape.r1cs.b.size then
              evalRowVestaLoop shape.r1cs.b[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero) =
            (shape.r1cs.b.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.b.size
          · simp [Array.getD, h, evalRowVestaLoop_zero_eq_eval]
          · simp [Array.getD, h]; rfl
        have hc : (if hc : i < shape.r1cs.c.size then
              evalRowVestaLoop shape.r1cs.c[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero) =
            (shape.r1cs.c.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.c.size
          · simp [Array.getD, h, evalRowVestaLoop_zero_eq_eval]
          · simp [Array.getD, h]; rfl
        rw [ha, hb, hc]
        by_cases heq : shape.RowSat z i
        · have heq' : (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z =
              (shape.r1cs.c.getD i #[]).eval z := heq
          simp only [heq', bne_self_eq_false, decide_eq_true heq, Bool.not_true]
        · have hne' : (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z ≠
              (shape.r1cs.c.getD i #[]).eval z := heq
          simp only [bne_iff_ne.mpr hne', decide_eq_false heq, Bool.not_false]
      have hcheck : ∀ lo hi,
          (Id.run do
            for i in [lo:hi] do
              let aVal := if ha : i < shape.r1cs.a.size then
                evalRowVestaLoop shape.r1cs.a[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
              let bVal := if hb : i < shape.r1cs.b.size then
                evalRowVestaLoop shape.r1cs.b[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
              let cVal := if hc : i < shape.r1cs.c.size then
                evalRowVestaLoop shape.r1cs.c[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
              if aVal * bVal != cVal then return false
            return true) = true ↔ ∀ i, lo ≤ i → i < hi → decide (shape.RowSat z i) = true := by
        intro lo hi
        dsimp only [bind, pure, Id.run]
        simp_rw [hpred]
        exact range_early_false lo hi (fun i => decide (shape.RowSat z i))
      split_ifs with hlt
      · refine (hcheck 0 shape.numCons).trans ?_
        simp only [decide_eq_true_eq, Nat.zero_le, forall_true_left]
      · have hm : 512 ≤ shape.numCons := Nat.le_of_not_lt hlt
        have hnt : 1 ≤ min 16 ((shape.numCons + 255) / 256) := by omega
        refine (parallelChunkAll_eq_true_iff shape.numCons (min 16 ((shape.numCons + 255) / 256)) hnt
          (fun lo hi => Id.run do
            for i in [lo:hi] do
              let aVal := if ha : i < shape.r1cs.a.size then
                evalRowVestaLoop shape.r1cs.a[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
              let bVal := if hb : i < shape.r1cs.b.size then
                evalRowVestaLoop shape.r1cs.b[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
              let cVal := if hc : i < shape.r1cs.c.size then
                evalRowVestaLoop shape.r1cs.c[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
              if aVal * bVal != cVal then return false
            return true)
          (fun i => decide (shape.RowSat z i))
          (fun lo hi _ => hcheck lo hi)).trans ?_
        simp only [decide_eq_true_eq]
    · have hszb : (W.size != shape.numAux || X.size != shape.numPub) = true := by
        by_cases hW : W.size = shape.numAux
        · have hX : X.size ≠ shape.numPub := fun h => hsz ⟨hW, h⟩
          simp [hW, bne_iff_ne.mpr hX]
        · simp [bne_iff_ne.mpr hW]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hszb]))]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨h1, h2, _⟩
      exact hsz ⟨h1, h2⟩
  · simp [hwf]

/-- `Pallas.isSatRelaxedConstraintsFast` agrees identically with `isSatRelaxedConstraints`. -/
theorem isSatRelaxedConstraintsFast_eq (shape : R1CSShape VestaFp) (W E : Array VestaFp)
    (u : VestaFp) (X : Array VestaFp) :
    isSatRelaxedConstraintsFast shape W E u X = isSatRelaxedConstraints shape W E u X := by
  apply Bool.eq_iff_iff.mpr
  rw [isSatRelaxedConstraints_eq_true_iff]
  unfold isSatRelaxedConstraintsFast R1CSShape.SatRelaxedConstraints
  dsimp only [Id.run, pure]
  by_cases hwf : shape.isWellFormed = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hsz : W.size = shape.numAux ∧ E.size = shape.numCons ∧ X.size = shape.numPub
    · have hszb : (W.size != shape.numAux || E.size != shape.numCons || X.size != shape.numPub) = false := by
        simp [hsz.1, hsz.2.1, hsz.2.2]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hszb]))]
      have hrhs : (W.size = shape.numAux ∧ E.size = shape.numCons ∧ X.size = shape.numPub ∧
          ∀ i < shape.numCons, shape.RowSatRelaxed (R1CSShape.assembleRelaxed W u X) E u i) ↔
          ∀ i < shape.numCons, shape.RowSatRelaxed (R1CSShape.assembleRelaxed W u X) E u i := by
        simp [hsz.1, hsz.2.1, hsz.2.2]
      rw [hrhs]
      set z := R1CSShape.assembleRelaxed W u X
      have hpred : ∀ i,
          (let aVal := if ha : i < shape.r1cs.a.size then
              evalRowVestaLoop shape.r1cs.a[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
           let bVal := if hb : i < shape.r1cs.b.size then
              evalRowVestaLoop shape.r1cs.b[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
           let cVal := if hc : i < shape.r1cs.c.size then
              evalRowVestaLoop shape.r1cs.c[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
           let eVal := if he : i < E.size then E[i] else VestaFp.zero
           (aVal * bVal != u * cVal + eVal)) =
          !decide (shape.RowSatRelaxed z E u i) := by
        intro i
        dsimp only
        have ha : (if ha : i < shape.r1cs.a.size then
              evalRowVestaLoop shape.r1cs.a[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero) =
            (shape.r1cs.a.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.a.size
          · simp [Array.getD, h, evalRowVestaLoop_zero_eq_eval]
          · simp [Array.getD, h]; rfl
        have hb : (if hb : i < shape.r1cs.b.size then
              evalRowVestaLoop shape.r1cs.b[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero) =
            (shape.r1cs.b.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.b.size
          · simp [Array.getD, h, evalRowVestaLoop_zero_eq_eval]
          · simp [Array.getD, h]; rfl
        have hc : (if hc : i < shape.r1cs.c.size then
              evalRowVestaLoop shape.r1cs.c[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero) =
            (shape.r1cs.c.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.c.size
          · simp [Array.getD, h, evalRowVestaLoop_zero_eq_eval]
          · simp [Array.getD, h]; rfl
        have he : (if he : i < E.size then E[i] else VestaFp.zero) = E.getD i 0 := by
          by_cases h : i < E.size <;> simp [Array.getD, h]; rfl
        rw [ha, hb, hc, he]
        by_cases heq : shape.RowSatRelaxed z E u i
        · have heq' : (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z =
              u * (shape.r1cs.c.getD i #[]).eval z + E.getD i 0 := heq
          simp only [heq', bne_self_eq_false, decide_eq_true heq, Bool.not_true]
        · have hne' : (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z ≠
              u * (shape.r1cs.c.getD i #[]).eval z + E.getD i 0 := heq
          simp only [bne_iff_ne.mpr hne', decide_eq_false heq, Bool.not_false]
      have hcheck : ∀ lo hi,
          (Id.run do
            for i in [lo:hi] do
              let aVal := if ha : i < shape.r1cs.a.size then
                evalRowVestaLoop shape.r1cs.a[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
              let bVal := if hb : i < shape.r1cs.b.size then
                evalRowVestaLoop shape.r1cs.b[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
              let cVal := if hc : i < shape.r1cs.c.size then
                evalRowVestaLoop shape.r1cs.c[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
              let eVal := if he : i < E.size then E[i] else VestaFp.zero
              if aVal * bVal != u * cVal + eVal then return false
            return true) = true ↔ ∀ i, lo ≤ i → i < hi → decide (shape.RowSatRelaxed z E u i) = true := by
        intro lo hi
        dsimp only [bind, pure, Id.run]
        simp_rw [hpred]
        exact range_early_false lo hi (fun i => decide (shape.RowSatRelaxed z E u i))
      split_ifs with hlt
      · refine (hcheck 0 shape.numCons).trans ?_
        simp only [decide_eq_true_eq, Nat.zero_le, forall_true_left]
      · have hm : 512 ≤ shape.numCons := Nat.le_of_not_lt hlt
        have hnt : 1 ≤ min 16 ((shape.numCons + 255) / 256) := by omega
        refine (parallelChunkAll_eq_true_iff shape.numCons (min 16 ((shape.numCons + 255) / 256)) hnt
          (fun lo hi => Id.run do
            for i in [lo:hi] do
              let aVal := if ha : i < shape.r1cs.a.size then
                evalRowVestaLoop shape.r1cs.a[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
              let bVal := if hb : i < shape.r1cs.b.size then
                evalRowVestaLoop shape.r1cs.b[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
              let cVal := if hc : i < shape.r1cs.c.size then
                evalRowVestaLoop shape.r1cs.c[i] z (-VestaFp.one).val 0 0 0 0 0 else VestaFp.zero
              let eVal := if he : i < E.size then E[i] else VestaFp.zero
              if aVal * bVal != u * cVal + eVal then return false
            return true)
          (fun i => decide (shape.RowSatRelaxed z E u i))
          (fun lo hi _ => hcheck lo hi)).trans ?_
        simp only [decide_eq_true_eq]
    · have hszb : (W.size != shape.numAux || E.size != shape.numCons || X.size != shape.numPub) = true := by
        by_cases hW : W.size = shape.numAux
        · by_cases hE : E.size = shape.numCons
          · have hX : X.size ≠ shape.numPub := fun h => hsz ⟨hW, hE, h⟩
            simp [hW, hE, bne_iff_ne.mpr hX]
          · simp [hW, bne_iff_ne.mpr hE]
        · simp [bne_iff_ne.mpr hW]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hszb]))]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨h1, h2, h3, _⟩
      exact hsz ⟨h1, h2, h3⟩
  · simp [hwf]

end Pallas

/-! ### `Lurk.Nova.Vesta` (`PallasFp`) unboxed kernels -/

namespace Vesta

/-- `toPallasFp` is a left inverse to `.val` on canonical `PallasFp` elements. -/
@[simp] theorem toPallasFp_val (x : PallasFp) : toPallasFp x.val = x := by
  unfold toPallasFp
  have hlt : Limbs4.lt x.val Pasta.pLimbs = true :=
    (Limbs4.lt_iff x.val Pasta.pLimbs).mpr (Pasta.pLimbs_toNat.symm ▸ x.isLt)
  simp only [hlt, ↓reduceDIte]

private theorem pallasFp_val_add (a b : PallasFp) :
    Limbs4.addMod Pasta.pLimbs a.val b.val = (a + b).val := rfl

private theorem pallasFp_val_sub (a b : PallasFp) :
    Limbs4.subMod Pasta.pLimbs a.val b.val = (a - b).val := rfl

private theorem pallasFp_val_mul (a b : PallasFp) :
    Limbs4.montMul Pasta.pLimbs Pasta.pNegInv a.val b.val = (a * b).val := rfl

/-- Unboxed 4-limb `evalRowPallasLoop` agrees exactly with `rowListEval` over `PallasFp`. -/
theorem evalRowPallasLoop_eq (row : Row PallasFp) (z : Array PallasFp) (k : Nat) (acc : PallasFp) :
    evalRowPallasLoop row z (-PallasFp.one).val k acc.val.l0 acc.val.l1 acc.val.l2 acc.val.l3 =
      acc + rowListEval (row.toList.drop k) z := by
  generalize hn : row.size - k = n
  induction n generalizing k acc with
  | zero =>
      have hk : ¬ k < row.size := by omega
      rw [evalRowPallasLoop]
      simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = [] :=
        List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hk)
      rw [hdrop, rowListEval_nil, add_zero]
      exact toPallasFp_val acc
  | succ n ih =>
      have hk : k < row.size := by omega
      rw [evalRowPallasLoop]
      simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = row[k] :: row.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hk)]
        rfl
      rw [hdrop, rowListEval_cons]
      set j := row[k].1
      set c := row[k].2
      by_cases hj : j < z.size
      · simp only [hj, ↓reduceDIte]
        set v := z[j]
        have hstep :
            (if (c.val.l0 == Pasta.pRMod.l0 && c.val.l1 == Pasta.pRMod.l1 &&
                  c.val.l2 == Pasta.pRMod.l2 && c.val.l3 == Pasta.pRMod.l3) = true then
                Limbs4.addMod Pasta.pLimbs acc.val v.val
              else if (c.val.l0 == (-PallasFp.one).val.l0 && c.val.l1 == (-PallasFp.one).val.l1 &&
                  c.val.l2 == (-PallasFp.one).val.l2 && c.val.l3 == (-PallasFp.one).val.l3) = true then
                Limbs4.subMod Pasta.pLimbs acc.val v.val
              else if ((v.val.l0 ||| v.val.l1 ||| v.val.l2 ||| v.val.l3) != 0) = true then
                Limbs4.addMod Pasta.pLimbs acc.val
                  (Limbs4.montMul Pasta.pLimbs Pasta.pNegInv c.val v.val)
              else acc.val) =
            (acc + c * v).val := by
          by_cases hc1 : c = 1
          · have hcv : c.val = Pasta.pRMod := by rw [hc1]; rfl
            have hb : (c.val.l0 == Pasta.pRMod.l0 && c.val.l1 == Pasta.pRMod.l1 &&
                c.val.l2 == Pasta.pRMod.l2 && c.val.l3 == Pasta.pRMod.l3) = true :=
              (limbs4_eq_bool_iff c.val Pasta.pRMod).mpr hcv
            rw [ite_eq_left_of_eq_true _ _ (eq_true hb), hc1, one_mul]
            exact pallasFp_val_add acc v
          · have hbf : (c.val.l0 == Pasta.pRMod.l0 && c.val.l1 == Pasta.pRMod.l1 &&
                c.val.l2 == Pasta.pRMod.l2 && c.val.l3 == Pasta.pRMod.l3) = false := by
              cases hb : (c.val.l0 == Pasta.pRMod.l0 && c.val.l1 == Pasta.pRMod.l1 &&
                  c.val.l2 == Pasta.pRMod.l2 && c.val.l3 == Pasta.pRMod.l3)
              · rfl
              · exact absurd (PallasFp.ext ((limbs4_eq_bool_iff c.val Pasta.pRMod).mp hb)) hc1
            rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hbf]))]
            by_cases hcm1 : c = -PallasFp.one
            · have hb2 : (c.val.l0 == (-PallasFp.one).val.l0 && c.val.l1 == (-PallasFp.one).val.l1 &&
                  c.val.l2 == (-PallasFp.one).val.l2 && c.val.l3 == (-PallasFp.one).val.l3) = true :=
                (limbs4_eq_bool_iff c.val (-PallasFp.one).val).mpr (by rw [hcm1])
              rw [ite_eq_left_of_eq_true _ _ (eq_true hb2), hcm1]
              have hsub : acc - v = acc + (-PallasFp.one) * v := by
                change acc - v = acc + (-1) * v; ring
              rw [← hsub]
              exact pallasFp_val_sub acc v
            · have hb2f : (c.val.l0 == (-PallasFp.one).val.l0 && c.val.l1 == (-PallasFp.one).val.l1 &&
                  c.val.l2 == (-PallasFp.one).val.l2 && c.val.l3 == (-PallasFp.one).val.l3) = false := by
                cases hb2 : (c.val.l0 == (-PallasFp.one).val.l0 && c.val.l1 == (-PallasFp.one).val.l1 &&
                    c.val.l2 == (-PallasFp.one).val.l2 && c.val.l3 == (-PallasFp.one).val.l3)
                · rfl
                · exact absurd (PallasFp.ext ((limbs4_eq_bool_iff c.val (-PallasFp.one).val).mp hb2)) hcm1
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hb2f]))]
              by_cases hv : v = 0
              · have hvf : ((v.val.l0 ||| v.val.l1 ||| v.val.l2 ||| v.val.l3) != 0) = false := by
                  have hvv : v.val = Limbs4.zero := by rw [hv]; rfl
                  cases hbo : ((v.val.l0 ||| v.val.l1 ||| v.val.l2 ||| v.val.l3) != 0)
                  · rfl
                  · exact absurd hvv ((limbs4_or_ne_zero_iff v.val).mp hbo)
                rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hvf])), hv, mul_zero, add_zero]
              · have hvt : ((v.val.l0 ||| v.val.l1 ||| v.val.l2 ||| v.val.l3) != 0) = true :=
                  (limbs4_or_ne_zero_iff v.val).mpr (fun heq => hv (PallasFp.ext heq))
                rw [ite_eq_left_of_eq_true _ _ (eq_true hvt), pallasFp_val_mul, pallasFp_val_add]
        have hrec := ih (k + 1) (acc + c * v) (by omega)
        rw [hstep, hrec, getD_of_lt z 0 hj, add_assoc]
      · simp only [hj, ↓reduceDIte]
        rw [ih (k + 1) acc (by omega), getD_of_ge z 0 (Nat.le_of_not_lt hj), mul_zero, zero_add]

/-- Corollary: starting `evalRowPallasLoop` at `k = 0` with zero accumulator computes `row.eval z`. -/
theorem evalRowPallasLoop_zero_eq_eval (row : Row PallasFp) (z : Array PallasFp) :
    evalRowPallasLoop row z (-PallasFp.one).val 0 0 0 0 0 = row.eval z := by
  have h := evalRowPallasLoop_eq row z 0 0
  rw [List.drop_zero, zero_add, ← Row.eval_eq_list] at h
  exact h

/-- Unboxed 8-limb `evalRowDualPallasLoop` agrees with `(rowListEval · z1, rowListEval · z2)`. -/
theorem evalRowDualPallasLoop_eq (row : Row PallasFp) (z1 z2 : Array PallasFp) (k : Nat)
    (acc1 acc2 : PallasFp) :
    evalRowDualPallasLoop row z1 z2 (-PallasFp.one).val k
        acc1.val.l0 acc1.val.l1 acc1.val.l2 acc1.val.l3
        acc2.val.l0 acc2.val.l1 acc2.val.l2 acc2.val.l3 =
      (acc1 + rowListEval (row.toList.drop k) z1, acc2 + rowListEval (row.toList.drop k) z2) := by
  generalize hn : row.size - k = n
  induction n generalizing k acc1 acc2 with
  | zero =>
      have hk : ¬ k < row.size := by omega
      rw [evalRowDualPallasLoop]
      simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = [] :=
        List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hk)
      rw [hdrop, rowListEval_nil, rowListEval_nil, add_zero, add_zero, toPallasFp_val, toPallasFp_val]
  | succ n ih =>
      have hk : k < row.size := by omega
      rw [evalRowDualPallasLoop]
      simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = row[k] :: row.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hk)]
        rfl
      rw [hdrop, rowListEval_cons, rowListEval_cons]
      set j := row[k].1
      set c := row[k].2
      have hstep1 : ∀ (z : Array PallasFp) (acc : PallasFp),
          (if hj : j < z.size then Limbs4.addMod Pasta.pLimbs acc.val z[j].val else acc.val) =
            (acc + 1 * z.getD j 0).val := by
        intro z acc
        by_cases hj : j < z.size
        · simp only [hj, ↓reduceDIte, getD_of_lt z 0 hj, one_mul]
          exact pallasFp_val_add acc z[j]
        · simp only [hj, ↓reduceDIte, getD_of_ge z 0 (Nat.le_of_not_lt hj), mul_zero, add_zero]
      have hstepm1 : ∀ (z : Array PallasFp) (acc : PallasFp),
          (if hj : j < z.size then Limbs4.subMod Pasta.pLimbs acc.val z[j].val else acc.val) =
            (acc + (-PallasFp.one) * z.getD j 0).val := by
        intro z acc
        by_cases hj : j < z.size
        · simp only [hj, ↓reduceDIte, getD_of_lt z 0 hj]
          have hsub : acc - z[j] = acc + (-PallasFp.one) * z[j] := by
            change acc - z[j] = acc + (-1) * z[j]; ring
          rw [← hsub]
          exact pallasFp_val_sub acc z[j]
        · simp only [hj, ↓reduceDIte, getD_of_ge z 0 (Nat.le_of_not_lt hj), mul_zero, add_zero]
      have hstepc : ∀ (z : Array PallasFp) (acc : PallasFp),
          (if hj : j < z.size then
            let v := z[j].val
            if ((v.l0 ||| v.l1 ||| v.l2 ||| v.l3) != 0) = true then
              Limbs4.addMod Pasta.pLimbs acc.val
                (Limbs4.montMul Pasta.pLimbs Pasta.pNegInv c.val v)
            else acc.val
          else acc.val) = (acc + c * z.getD j 0).val := by
        intro z acc
        by_cases hj : j < z.size
        · simp only [hj, ↓reduceDIte, getD_of_lt z 0 hj]
          by_cases hv : z[j] = 0
          · have hvf : ((z[j].val.l0 ||| z[j].val.l1 ||| z[j].val.l2 ||| z[j].val.l3) != 0) = false := by
              have hvv : z[j].val = Limbs4.zero := by rw [hv]; rfl
              cases hbo : ((z[j].val.l0 ||| z[j].val.l1 ||| z[j].val.l2 ||| z[j].val.l3) != 0)
              · rfl
              · exact absurd hvv ((limbs4_or_ne_zero_iff z[j].val).mp hbo)
            rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hvf])), hv, mul_zero, add_zero]
          · have hvt : ((z[j].val.l0 ||| z[j].val.l1 ||| z[j].val.l2 ||| z[j].val.l3) != 0) = true :=
              (limbs4_or_ne_zero_iff z[j].val).mpr (fun heq => hv (PallasFp.ext heq))
            rw [ite_eq_left_of_eq_true _ _ (eq_true hvt), pallasFp_val_mul, pallasFp_val_add]
        · simp only [hj, ↓reduceDIte, getD_of_ge z 0 (Nat.le_of_not_lt hj), mul_zero, add_zero]
      by_cases hc1 : c = 1
      · have hb : (c.val.l0 == Pasta.pRMod.l0 && c.val.l1 == Pasta.pRMod.l1 &&
            c.val.l2 == Pasta.pRMod.l2 && c.val.l3 == Pasta.pRMod.l3) = true :=
          (limbs4_eq_bool_iff c.val Pasta.pRMod).mpr (by rw [hc1]; rfl)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
        rw [hstep1 z1 acc1, hstep1 z2 acc2, ih (k + 1) _ _ (by omega), hc1]
        simp only [add_assoc]
      · have hbf : (c.val.l0 == Pasta.pRMod.l0 && c.val.l1 == Pasta.pRMod.l1 &&
            c.val.l2 == Pasta.pRMod.l2 && c.val.l3 == Pasta.pRMod.l3) = false := by
          cases hb : (c.val.l0 == Pasta.pRMod.l0 && c.val.l1 == Pasta.pRMod.l1 &&
              c.val.l2 == Pasta.pRMod.l2 && c.val.l3 == Pasta.pRMod.l3)
          · rfl
          · exact absurd (PallasFp.ext ((limbs4_eq_bool_iff c.val Pasta.pRMod).mp hb)) hc1
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hbf]))]
        by_cases hcm1 : c = -PallasFp.one
        · have hb2 : (c.val.l0 == (-PallasFp.one).val.l0 && c.val.l1 == (-PallasFp.one).val.l1 &&
              c.val.l2 == (-PallasFp.one).val.l2 && c.val.l3 == (-PallasFp.one).val.l3) = true :=
            (limbs4_eq_bool_iff c.val (-PallasFp.one).val).mpr (by rw [hcm1])
          rw [ite_eq_left_of_eq_true _ _ (eq_true hb2)]
          rw [hstepm1 z1 acc1, hstepm1 z2 acc2, ih (k + 1) _ _ (by omega), hcm1]
          simp only [add_assoc]
        · have hb2f : (c.val.l0 == (-PallasFp.one).val.l0 && c.val.l1 == (-PallasFp.one).val.l1 &&
              c.val.l2 == (-PallasFp.one).val.l2 && c.val.l3 == (-PallasFp.one).val.l3) = false := by
            cases hb2 : (c.val.l0 == (-PallasFp.one).val.l0 && c.val.l1 == (-PallasFp.one).val.l1 &&
                c.val.l2 == (-PallasFp.one).val.l2 && c.val.l3 == (-PallasFp.one).val.l3)
            · rfl
            · exact absurd (PallasFp.ext ((limbs4_eq_bool_iff c.val (-PallasFp.one).val).mp hb2)) hcm1
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hb2f]))]
          rw [hstepc z1 acc1, hstepc z2 acc2, ih (k + 1) _ _ (by omega)]
          simp only [add_assoc]

/-- Corollary: starting `evalRowDualPallasLoop` at `k = 0` with zero accumulators computes
`(row.eval z1, row.eval z2)`. -/
theorem evalRowDualPallasLoop_zero_eq_eval (row : Row PallasFp) (z1 z2 : Array PallasFp) :
    evalRowDualPallasLoop row z1 z2 (-PallasFp.one).val 0 0 0 0 0 0 0 0 0 =
      (row.eval z1, row.eval z2) := by
  have h := evalRowDualPallasLoop_eq row z1 z2 0 0 0
  rw [List.drop_zero, zero_add, zero_add, ← Row.eval_eq_list, ← Row.eval_eq_list] at h
  exact h

/-- `Vesta.computeCrossTermFast` agrees identically with `computeCrossTerm`. -/
theorem computeCrossTermFast_eq (shape : R1CSShape PallasFp) (u1 : PallasFp)
    (z1 z2 : Array PallasFp) :
    computeCrossTermFast shape u1 z1 z2 = computeCrossTerm shape u1 z1 z2 := by
  apply Array.toList_inj.mp
  rw [computeCrossTerm_toList]
  have hrow : ∀ i,
      (let (az1, az2) :=
          if ha : i < shape.r1cs.a.size then
            evalRowDualPallasLoop shape.r1cs.a[i] z1 z2 (-PallasFp.one).val 0 0 0 0 0 0 0 0 0
          else (PallasFp.zero, PallasFp.zero)
       let (bz1, bz2) :=
          if hb : i < shape.r1cs.b.size then
            evalRowDualPallasLoop shape.r1cs.b[i] z1 z2 (-PallasFp.one).val 0 0 0 0 0 0 0 0 0
          else (PallasFp.zero, PallasFp.zero)
       let (cz1, cz2) :=
          if hc : i < shape.r1cs.c.size then
            evalRowDualPallasLoop shape.r1cs.c[i] z1 z2 (-PallasFp.one).val 0 0 0 0 0 0 0 0 0
          else (PallasFp.zero, PallasFp.zero)
       az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1) =
      shape.CrossTermAt u1 1 z1 z2 i := by
    intro i
    have ha : (if ha : i < shape.r1cs.a.size then
          evalRowDualPallasLoop shape.r1cs.a[i] z1 z2 (-PallasFp.one).val 0 0 0 0 0 0 0 0 0
        else (PallasFp.zero, PallasFp.zero)) =
        ((shape.r1cs.a.getD i #[]).eval z1, (shape.r1cs.a.getD i #[]).eval z2) := by
      by_cases h : i < shape.r1cs.a.size
      · simp [Array.getD, h, evalRowDualPallasLoop_zero_eq_eval]
      · simp [Array.getD, h]; rfl
    have hb : (if hb : i < shape.r1cs.b.size then
          evalRowDualPallasLoop shape.r1cs.b[i] z1 z2 (-PallasFp.one).val 0 0 0 0 0 0 0 0 0
        else (PallasFp.zero, PallasFp.zero)) =
        ((shape.r1cs.b.getD i #[]).eval z1, (shape.r1cs.b.getD i #[]).eval z2) := by
      by_cases h : i < shape.r1cs.b.size
      · simp [Array.getD, h, evalRowDualPallasLoop_zero_eq_eval]
      · simp [Array.getD, h]; rfl
    have hc : (if hc : i < shape.r1cs.c.size then
          evalRowDualPallasLoop shape.r1cs.c[i] z1 z2 (-PallasFp.one).val 0 0 0 0 0 0 0 0 0
        else (PallasFp.zero, PallasFp.zero)) =
        ((shape.r1cs.c.getD i #[]).eval z1, (shape.r1cs.c.getD i #[]).eval z2) := by
      by_cases h : i < shape.r1cs.c.size
      · simp [Array.getD, h, evalRowDualPallasLoop_zero_eq_eval]
      · simp [Array.getD, h]; rfl
    dsimp only
    rw [ha, hb, hc]
    simp [R1CSShape.CrossTermAt]
  have hrange : ∀ lo hi,
      (Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo)
        for i in [lo:hi] do
          let (az1, az2) :=
            if ha : i < shape.r1cs.a.size then
              evalRowDualPallasLoop shape.r1cs.a[i] z1 z2 (-PallasFp.one).val 0 0 0 0 0 0 0 0 0
            else (PallasFp.zero, PallasFp.zero)
          let (bz1, bz2) :=
            if hb : i < shape.r1cs.b.size then
              evalRowDualPallasLoop shape.r1cs.b[i] z1 z2 (-PallasFp.one).val 0 0 0 0 0 0 0 0 0
            else (PallasFp.zero, PallasFp.zero)
          let (cz1, cz2) :=
            if hc : i < shape.r1cs.c.size then
              evalRowDualPallasLoop shape.r1cs.c[i] z1 z2 (-PallasFp.one).val 0 0 0 0 0 0 0 0 0
            else (PallasFp.zero, PallasFp.zero)
          let term := az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1
          chunk := chunk.push term
        return chunk).toList =
      (List.range' lo (hi - lo)).map (shape.CrossTermAt u1 1 z1 z2) := by
    intro lo hi
    rw [range_push_toList]
    exact List.map_congr_left fun i _ => hrow i
  unfold computeCrossTermFast
  dsimp only [Id.run, pure]
  split_ifs with hlt
  · exact hrange 0 shape.numCons
  · have hm : 512 ≤ shape.numCons := Nat.le_of_not_lt hlt
    have hnt : 1 ≤ min 16 ((shape.numCons + 255) / 256) := by omega
    exact parallelChunkMap_toList shape.numCons (min 16 ((shape.numCons + 255) / 256)) hnt
      (fun lo hi => Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo)
        for i in [lo:hi] do
          let (az1, az2) :=
            if ha : i < shape.r1cs.a.size then
              evalRowDualPallasLoop shape.r1cs.a[i] z1 z2 (-PallasFp.one).val 0 0 0 0 0 0 0 0 0
            else (PallasFp.zero, PallasFp.zero)
          let (bz1, bz2) :=
            if hb : i < shape.r1cs.b.size then
              evalRowDualPallasLoop shape.r1cs.b[i] z1 z2 (-PallasFp.one).val 0 0 0 0 0 0 0 0 0
            else (PallasFp.zero, PallasFp.zero)
          let (cz1, cz2) :=
            if hc : i < shape.r1cs.c.size then
              evalRowDualPallasLoop shape.r1cs.c[i] z1 z2 (-PallasFp.one).val 0 0 0 0 0 0 0 0 0
            else (PallasFp.zero, PallasFp.zero)
          let term := az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1
          chunk := chunk.push term
        return chunk)
      (shape.CrossTermAt u1 1 z1 z2)
      (fun lo hi _ => hrange lo hi)

/-- `Vesta.isSatConstraintsFast` agrees identically with `isSatConstraints`. -/
theorem isSatConstraintsFast_eq (shape : R1CSShape PallasFp) (W X : Array PallasFp) :
    isSatConstraintsFast shape W X = isSatConstraints shape W X := by
  apply Bool.eq_iff_iff.mpr
  rw [isSatConstraints_eq_true_iff]
  unfold isSatConstraintsFast R1CSShape.SatConstraints
  dsimp only [Id.run, pure]
  by_cases hwf : shape.isWellFormed = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hsz : W.size = shape.numAux ∧ X.size = shape.numPub
    · have hszb : (W.size != shape.numAux || X.size != shape.numPub) = false := by
        simp [hsz.1, hsz.2]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hszb]))]
      have hrhs : (W.size = shape.numAux ∧ X.size = shape.numPub ∧
          ∀ i < shape.numCons, shape.RowSat (R1CSShape.assemble W X) i) ↔
          ∀ i < shape.numCons, shape.RowSat (R1CSShape.assemble W X) i := by
        simp [hsz.1, hsz.2]
      rw [hrhs]
      set z := R1CSShape.assemble W X
      have hpred : ∀ i,
          (let aVal := if ha : i < shape.r1cs.a.size then
              evalRowPallasLoop shape.r1cs.a[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
           let bVal := if hb : i < shape.r1cs.b.size then
              evalRowPallasLoop shape.r1cs.b[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
           let cVal := if hc : i < shape.r1cs.c.size then
              evalRowPallasLoop shape.r1cs.c[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
           (aVal * bVal != cVal)) =
          !decide (shape.RowSat z i) := by
        intro i
        dsimp only
        have ha : (if ha : i < shape.r1cs.a.size then
              evalRowPallasLoop shape.r1cs.a[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero) =
            (shape.r1cs.a.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.a.size
          · simp [Array.getD, h, evalRowPallasLoop_zero_eq_eval]
          · simp [Array.getD, h]; rfl
        have hb : (if hb : i < shape.r1cs.b.size then
              evalRowPallasLoop shape.r1cs.b[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero) =
            (shape.r1cs.b.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.b.size
          · simp [Array.getD, h, evalRowPallasLoop_zero_eq_eval]
          · simp [Array.getD, h]; rfl
        have hc : (if hc : i < shape.r1cs.c.size then
              evalRowPallasLoop shape.r1cs.c[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero) =
            (shape.r1cs.c.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.c.size
          · simp [Array.getD, h, evalRowPallasLoop_zero_eq_eval]
          · simp [Array.getD, h]; rfl
        rw [ha, hb, hc]
        by_cases heq : shape.RowSat z i
        · have heq' : (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z =
              (shape.r1cs.c.getD i #[]).eval z := heq
          simp only [heq', bne_self_eq_false, decide_eq_true heq, Bool.not_true]
        · have hne' : (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z ≠
              (shape.r1cs.c.getD i #[]).eval z := heq
          simp only [bne_iff_ne.mpr hne', decide_eq_false heq, Bool.not_false]
      have hcheck : ∀ lo hi,
          (Id.run do
            for i in [lo:hi] do
              let aVal := if ha : i < shape.r1cs.a.size then
                evalRowPallasLoop shape.r1cs.a[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
              let bVal := if hb : i < shape.r1cs.b.size then
                evalRowPallasLoop shape.r1cs.b[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
              let cVal := if hc : i < shape.r1cs.c.size then
                evalRowPallasLoop shape.r1cs.c[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
              if aVal * bVal != cVal then return false
            return true) = true ↔ ∀ i, lo ≤ i → i < hi → decide (shape.RowSat z i) = true := by
        intro lo hi
        dsimp only [bind, pure, Id.run]
        simp_rw [hpred]
        exact range_early_false lo hi (fun i => decide (shape.RowSat z i))
      split_ifs with hlt
      · refine (hcheck 0 shape.numCons).trans ?_
        simp only [decide_eq_true_eq, Nat.zero_le, forall_true_left]
      · have hm : 512 ≤ shape.numCons := Nat.le_of_not_lt hlt
        have hnt : 1 ≤ min 16 ((shape.numCons + 255) / 256) := by omega
        refine (parallelChunkAll_eq_true_iff shape.numCons (min 16 ((shape.numCons + 255) / 256)) hnt
          (fun lo hi => Id.run do
            for i in [lo:hi] do
              let aVal := if ha : i < shape.r1cs.a.size then
                evalRowPallasLoop shape.r1cs.a[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
              let bVal := if hb : i < shape.r1cs.b.size then
                evalRowPallasLoop shape.r1cs.b[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
              let cVal := if hc : i < shape.r1cs.c.size then
                evalRowPallasLoop shape.r1cs.c[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
              if aVal * bVal != cVal then return false
            return true)
          (fun i => decide (shape.RowSat z i))
          (fun lo hi _ => hcheck lo hi)).trans ?_
        simp only [decide_eq_true_eq]
    · have hszb : (W.size != shape.numAux || X.size != shape.numPub) = true := by
        by_cases hW : W.size = shape.numAux
        · have hX : X.size ≠ shape.numPub := fun h => hsz ⟨hW, h⟩
          simp [hW, bne_iff_ne.mpr hX]
        · simp [bne_iff_ne.mpr hW]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hszb]))]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨h1, h2, _⟩
      exact hsz ⟨h1, h2⟩
  · simp [hwf]

/-- `Vesta.isSatRelaxedConstraintsFast` agrees identically with `isSatRelaxedConstraints`. -/
theorem isSatRelaxedConstraintsFast_eq (shape : R1CSShape PallasFp) (W E : Array PallasFp)
    (u : PallasFp) (X : Array PallasFp) :
    isSatRelaxedConstraintsFast shape W E u X = isSatRelaxedConstraints shape W E u X := by
  apply Bool.eq_iff_iff.mpr
  rw [isSatRelaxedConstraints_eq_true_iff]
  unfold isSatRelaxedConstraintsFast R1CSShape.SatRelaxedConstraints
  dsimp only [Id.run, pure]
  by_cases hwf : shape.isWellFormed = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hsz : W.size = shape.numAux ∧ E.size = shape.numCons ∧ X.size = shape.numPub
    · have hszb : (W.size != shape.numAux || E.size != shape.numCons || X.size != shape.numPub) = false := by
        simp [hsz.1, hsz.2.1, hsz.2.2]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hszb]))]
      have hrhs : (W.size = shape.numAux ∧ E.size = shape.numCons ∧ X.size = shape.numPub ∧
          ∀ i < shape.numCons, shape.RowSatRelaxed (R1CSShape.assembleRelaxed W u X) E u i) ↔
          ∀ i < shape.numCons, shape.RowSatRelaxed (R1CSShape.assembleRelaxed W u X) E u i := by
        simp [hsz.1, hsz.2.1, hsz.2.2]
      rw [hrhs]
      set z := R1CSShape.assembleRelaxed W u X
      have hpred : ∀ i,
          (let aVal := if ha : i < shape.r1cs.a.size then
              evalRowPallasLoop shape.r1cs.a[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
           let bVal := if hb : i < shape.r1cs.b.size then
              evalRowPallasLoop shape.r1cs.b[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
           let cVal := if hc : i < shape.r1cs.c.size then
              evalRowPallasLoop shape.r1cs.c[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
           let eVal := if he : i < E.size then E[i] else PallasFp.zero
           (aVal * bVal != u * cVal + eVal)) =
          !decide (shape.RowSatRelaxed z E u i) := by
        intro i
        dsimp only
        have ha : (if ha : i < shape.r1cs.a.size then
              evalRowPallasLoop shape.r1cs.a[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero) =
            (shape.r1cs.a.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.a.size
          · simp [Array.getD, h, evalRowPallasLoop_zero_eq_eval]
          · simp [Array.getD, h]; rfl
        have hb : (if hb : i < shape.r1cs.b.size then
              evalRowPallasLoop shape.r1cs.b[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero) =
            (shape.r1cs.b.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.b.size
          · simp [Array.getD, h, evalRowPallasLoop_zero_eq_eval]
          · simp [Array.getD, h]; rfl
        have hc : (if hc : i < shape.r1cs.c.size then
              evalRowPallasLoop shape.r1cs.c[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero) =
            (shape.r1cs.c.getD i #[]).eval z := by
          by_cases h : i < shape.r1cs.c.size
          · simp [Array.getD, h, evalRowPallasLoop_zero_eq_eval]
          · simp [Array.getD, h]; rfl
        have he : (if he : i < E.size then E[i] else PallasFp.zero) = E.getD i 0 := by
          by_cases h : i < E.size <;> simp [Array.getD, h]; rfl
        rw [ha, hb, hc, he]
        by_cases heq : shape.RowSatRelaxed z E u i
        · have heq' : (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z =
              u * (shape.r1cs.c.getD i #[]).eval z + E.getD i 0 := heq
          simp only [heq', bne_self_eq_false, decide_eq_true heq, Bool.not_true]
        · have hne' : (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z ≠
              u * (shape.r1cs.c.getD i #[]).eval z + E.getD i 0 := heq
          simp only [bne_iff_ne.mpr hne', decide_eq_false heq, Bool.not_false]
      have hcheck : ∀ lo hi,
          (Id.run do
            for i in [lo:hi] do
              let aVal := if ha : i < shape.r1cs.a.size then
                evalRowPallasLoop shape.r1cs.a[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
              let bVal := if hb : i < shape.r1cs.b.size then
                evalRowPallasLoop shape.r1cs.b[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
              let cVal := if hc : i < shape.r1cs.c.size then
                evalRowPallasLoop shape.r1cs.c[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
              let eVal := if he : i < E.size then E[i] else PallasFp.zero
              if aVal * bVal != u * cVal + eVal then return false
            return true) = true ↔ ∀ i, lo ≤ i → i < hi → decide (shape.RowSatRelaxed z E u i) = true := by
        intro lo hi
        dsimp only [bind, pure, Id.run]
        simp_rw [hpred]
        exact range_early_false lo hi (fun i => decide (shape.RowSatRelaxed z E u i))
      split_ifs with hlt
      · refine (hcheck 0 shape.numCons).trans ?_
        simp only [decide_eq_true_eq, Nat.zero_le, forall_true_left]
      · have hm : 512 ≤ shape.numCons := Nat.le_of_not_lt hlt
        have hnt : 1 ≤ min 16 ((shape.numCons + 255) / 256) := by omega
        refine (parallelChunkAll_eq_true_iff shape.numCons (min 16 ((shape.numCons + 255) / 256)) hnt
          (fun lo hi => Id.run do
            for i in [lo:hi] do
              let aVal := if ha : i < shape.r1cs.a.size then
                evalRowPallasLoop shape.r1cs.a[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
              let bVal := if hb : i < shape.r1cs.b.size then
                evalRowPallasLoop shape.r1cs.b[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
              let cVal := if hc : i < shape.r1cs.c.size then
                evalRowPallasLoop shape.r1cs.c[i] z (-PallasFp.one).val 0 0 0 0 0 else PallasFp.zero
              let eVal := if he : i < E.size then E[i] else PallasFp.zero
              if aVal * bVal != u * cVal + eVal then return false
            return true)
          (fun i => decide (shape.RowSatRelaxed z E u i))
          (fun lo hi _ => hcheck lo hi)).trans ?_
        simp only [decide_eq_true_eq]
    · have hszb : (W.size != shape.numAux || E.size != shape.numCons || X.size != shape.numPub) = true := by
        by_cases hW : W.size = shape.numAux
        · by_cases hE : E.size = shape.numCons
          · have hX : X.size ≠ shape.numPub := fun h => hsz ⟨hW, hE, h⟩
            simp [hW, hE, bne_iff_ne.mpr hX]
          · simp [hW, bne_iff_ne.mpr hE]
        · simp [bne_iff_ne.mpr hW]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hszb]))]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨h1, h2, h3, _⟩
      exact hsz ⟨h1, h2, h3⟩
  · simp [hwf]

end Vesta

end ConcreteFastPaths

/-! ## Section 5: Commitment-Homomorphism Preservation & Full Committed Folding (`Pallas` & `Vesta`) -/

section PrimeOrderGroup

variable {F G : Type} [FieldModel F] [AddCommGroup G]

private theorem smul_mod_eq {P : G} (hord : FieldModel.modulus F • P = 0) (n : Nat) :
    (n % FieldModel.modulus F) • P = n • P := by
  have hdiv : FieldModel.modulus F * (n / FieldModel.modulus F) + n % FieldModel.modulus F = n :=
    Nat.div_add_mod n (FieldModel.modulus F)
  conv_rhs => rw [← hdiv]
  rw [add_nsmul, mul_nsmul, hord, smul_zero, zero_add]

private theorem toNat_add_smul {P : G} (hord : FieldModel.modulus F • P = 0) (a b : F) :
    (FieldModel.toNat (a + b)) • P = (FieldModel.toNat a) • P + (FieldModel.toNat b) • P := by
  rw [FieldModel.toNat_add, smul_mod_eq hord, add_nsmul]

private theorem toNat_mul_smul {P : G} (hord : FieldModel.modulus F • P = 0) (a b : F) :
    (FieldModel.toNat (a * b)) • P = (FieldModel.toNat a) • ((FieldModel.toNat b) • P) := by
  rw [FieldModel.toNat_mul, smul_mod_eq hord, mul_comm, mul_nsmul]

private theorem toNat_sub_smul {P : G} (hord : FieldModel.modulus F • P = 0) (a b : F) :
    (FieldModel.toNat (a - b)) • P = (FieldModel.toNat a) • P - (FieldModel.toNat b) • P := by
  have h : (FieldModel.toNat (a - b)) • P + (FieldModel.toNat b) • P = (FieldModel.toNat a) • P := by
    rw [← toNat_add_smul hord, sub_add_cancel]
  exact eq_sub_of_add_eq h

private theorem toNat_smul_eq_zero_iff {P : G} (hord : FieldModel.modulus F • P = 0)
    {s : F} (hs : s ≠ 0) :
    (FieldModel.toNat s) • P = 0 ↔ P = 0 := by
  constructor
  · intro h
    have h1 : (FieldModel.toNat (s⁻¹ * s)) • P = 0 := by
      rw [toNat_mul_smul hord, h, smul_zero]
    rw [inv_mul_cancel₀ hs, FieldModel.toNat_one, one_nsmul] at h1
    exact h1
  · intro h
    rw [h, smul_zero]

private theorem pedersen_sum_vecAddScaled (gen : Nat → G) (H : G)
    (hordG : ∀ i, FieldModel.modulus F • gen i = 0)
    (hordH : FieldModel.modulus F • H = 0)
    {a b : Array F} (hab : a.size = b.size) (rA rB r : F) :
    (∑ i ∈ Finset.range (vecAddScaled a b r).size,
        (FieldModel.toNat ((vecAddScaled a b r).getD i 0)) • gen i) +
      (FieldModel.toNat (rA + r * rB)) • H =
    ((∑ i ∈ Finset.range a.size, (FieldModel.toNat (a.getD i 0)) • gen i) +
      (FieldModel.toNat rA) • H) +
    (FieldModel.toNat r) •
      ((∑ i ∈ Finset.range b.size, (FieldModel.toNat (b.getD i 0)) • gen i) +
        (FieldModel.toNat rB) • H) := by
  have hsz : (vecAddScaled a b r).size = a.size := by rw [vecAddScaled_size, ← hab, max_self]
  rw [hsz, ← hab, smul_add, Finset.smul_sum, toNat_add_smul hordH, toNat_mul_smul hordH]
  have hsum :
      (∑ i ∈ Finset.range a.size, (FieldModel.toNat ((vecAddScaled a b r).getD i 0)) • gen i) =
      (∑ i ∈ Finset.range a.size, (FieldModel.toNat (a.getD i 0)) • gen i) +
      (∑ i ∈ Finset.range a.size, (FieldModel.toNat r) • ((FieldModel.toNat (b.getD i 0)) • gen i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vecAddScaled_getD, toNat_add_smul (hordG i), toNat_mul_smul (hordG i)]
  rw [hsum]
  abel

private theorem pedersen_extract_two_challenges
    (hord : ∀ P : G, FieldModel.modulus F • P = 0)
    {P1 Q1 P2 Q2 : G} {r1 r2 : F} (h12 : r1 ≠ r2)
    (heq1 : P1 + (FieldModel.toNat r1) • Q1 = P2 + (FieldModel.toNat r1) • Q2)
    (heq2 : P1 + (FieldModel.toNat r2) • Q1 = P2 + (FieldModel.toNat r2) • Q2) :
    P1 = P2 ∧ Q1 = Q2 := by
  have hdiff : (FieldModel.toNat (r2 - r1)) • (Q1 - Q2) = 0 := by
    rw [toNat_sub_smul (hord _), smul_sub, smul_sub]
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
    sub_eq_zero.mp ((toNat_smul_eq_zero_iff (hord _) (sub_ne_zero.mpr h12.symm)).mp hdiff)
  subst hQ
  have hP : P1 = P2 := add_right_cancel heq1
  exact ⟨hP, rfl⟩

private theorem array_all_beq_zero_iff {α : Type} [Zero α] [BEq α] [LawfulBEq α] (a : Array α) :
    a.all (· == 0) = true ↔ ∀ i (hi : i < a.size), a[i] = 0 := by
  rw [Array.all_eq_true]
  simp only [beq_iff_eq]

private theorem assembleRelaxed_all_zero_of {F : Type} [FieldModel F]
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

/-- Mathlib short Weierstrass group `Y² = X³ + b` using the canonical `[FieldModel F]` `Zero`
instance (matching `toWeierstrassPoint` definitionally without concrete diamond unfolding). -/
abbrev ShortWeierstrassPoint {F : Type} [FieldModel F] (b : F) :=
  (shortWeierstrass b).toAffine.Point

/-- Polymorphic helper mapping a `CurvePoint F` with a boolean `onC` guard into
`ShortWeierstrassPoint b` (mapping off-curve points to `.zero`). -/
noncomputable def toWeierstrassOrZero {F : Type} [FieldModel F] {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (p : CurvePoint F) (onC : Bool) (hon : onC = true → onCurve b p) :
    ShortWeierstrassPoint b :=
  if h : onC = true then toWeierstrassPoint h3 hb p (hon h) else .zero

/-- Polymorphic helper avoiding concrete field typeclass diamonds when building `onCurve` for
finite affine points. -/
private theorem onCurve_affine_of_eq {F : Type} [FieldModel F] {b x y : F}
    (h : y * y = x * x * x + b) :
    onCurve b (⟨x, y, 0⟩ : CurvePoint F) :=
  ⟨Or.inl rfl, fun _ => h, fun h1 => absurd h1 zero_ne_one⟩

/-- Polymorphic helper avoiding concrete field typeclass diamonds for `0 ≠ 1`. -/
private theorem fieldModel_zero_ne_one {F : Type} [FieldModel F] : (0 : F) ≠ 1 :=
  zero_ne_one

/-- Polymorphic helper: `toWeierstrassOrZero` on a verified point equals `toWeierstrassPoint`. -/
private theorem toWeierstrassOrZero_of_true {F : Type} [FieldModel F] {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (p : CurvePoint F) {onC : Bool} (hon : onC = true → onCurve b p) (h : onC = true) :
    toWeierstrassOrZero h3 hb p onC hon = toWeierstrassPoint h3 hb p (hon h) := by
  simp only [toWeierstrassOrZero, h, ↓reduceDIte]

private theorem except_error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

end PrimeOrderGroup

/-! ### `Lurk.Nova.Pallas` Commitment Homomorphism, Completeness, and Committed 3-Challenge Extraction -/

namespace Pallas

/-- Mathlib short Weierstrass group for the Pallas curve `y² = x³ + 5` over `PallasFp`. -/
abbrev PallasCurve := ShortWeierstrassPoint Lurk.Pallas.b

theorem pallas_three_lt_p : 3 < FieldModel.modulus PallasFp := by
  change 3 < Pasta.p
  norm_num [Pasta.p]

theorem pallas_b_ne_zero : Lurk.Pallas.b ≠ (0 : PallasFp) := by
  intro h
  have hnat := congrArg (FieldModel.toNat (F := PallasFp)) h
  change (PallasFp.ofNat 5).toNat = FieldModel.toNat (0 : PallasFp) at hnat
  rw [PallasFp.toNat_natCast, FieldModel.toNat_zero] at hnat
  have h5 : 5 % Pasta.p = 5 := Nat.mod_eq_of_lt (by norm_num [Pasta.p])
  omega

private theorem pallasFp_sqr_eq_mul (x : PallasFp) : x.sqr = x * x :=
  PallasFp.toZMod_injective (by rw [PallasFp.toZMod_sqr, PallasFp.toZMod_mul, sq])

/-- Any `Lurk.Pallas.Affine` point passing `isOnCurve` satisfies the canonical in-circuit
`onCurve Lurk.Pallas.b` predicate after `toCurvePoint`. -/
theorem onCurve_toCurvePoint {p : Lurk.Pallas.Affine} (h : p.isOnCurve = true) :
    onCurve Lurk.Pallas.b p.toCurvePoint := by
  unfold Lurk.Pallas.Affine.isOnCurve at h
  unfold Lurk.Pallas.Affine.toCurvePoint
  cases hinf : p.isInf
  · simp only [hinf, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have heq : p.y.sqr = p.x.sqr * p.x + Lurk.Pallas.b := beq_iff_eq.mp h
    rw [pallasFp_sqr_eq_mul, pallasFp_sqr_eq_mul] at heq
    exact onCurve_affine_of_eq heq
  · simp only [↓reduceIte]
    exact onCurve_inf Lurk.Pallas.b

/-- Canonical embedding of `Lurk.Pallas.Affine` into Mathlib's `PallasCurve`
(mapping off-curve points to `0`). -/
noncomputable def toMathlib (p : Lurk.Pallas.Affine) : PallasCurve :=
  toWeierstrassOrZero pallas_three_lt_p pallas_b_ne_zero p.toCurvePoint p.isOnCurve
    onCurve_toCurvePoint

@[simp] theorem isOnCurve_inf : Lurk.Pallas.Affine.inf.isOnCurve = true := by
  simp [Lurk.Pallas.Affine.isOnCurve, Lurk.Pallas.Affine.inf]

@[simp] theorem toMathlib_inf : toMathlib Lurk.Pallas.Affine.inf = 0 := by
  unfold toMathlib
  rw [toWeierstrassOrZero_of_true _ _ _ _ isOnCurve_inf]
  simp [Lurk.Pallas.Affine.toCurvePoint, Lurk.Pallas.Affine.inf]

/-- `toMathlib` is injective on canonical on-curve `Lurk.Pallas.Affine` points. -/
theorem toMathlib_injective {p q : Lurk.Pallas.Affine}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true)
    (h : toMathlib p = toMathlib q) : p = q := by
  unfold toMathlib at h
  rw [toWeierstrassOrZero_of_true _ _ _ _ hp, toWeierstrassOrZero_of_true _ _ _ _ hq] at h
  have hcp := toWeierstrassPoint_injective pallas_three_lt_p pallas_b_ne_zero
    (onCurve_toCurvePoint hp) (onCurve_toCurvePoint hq) h
  cases p with | mk px py pinf =>
  cases q with | mk qx qy qinf =>
  unfold Lurk.Pallas.Affine.isOnCurve at hp hq
  unfold Lurk.Pallas.Affine.toCurvePoint at hcp
  cases pinf <;> cases qinf
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcp
    cases hcp
    rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, CurvePoint.inf] at hcp
    have h01 : (0 : PallasFp) = 1 := congrArg CurvePoint.isInf hcp
    exact absurd h01 fieldModel_zero_ne_one
  · simp only [Bool.false_eq_true, ↓reduceIte, CurvePoint.inf] at hcp
    have h10 : (1 : PallasFp) = 0 := congrArg CurvePoint.isInf hcp
    exact absurd h10.symm fieldModel_zero_ne_one
  · simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hp hq
    rcases hp with ⟨rfl, rfl⟩
    rcases hq with ⟨rfl, rfl⟩
    rfl

/-- Abstract soundness interface for native Pallas curve operations used by Relaxed R1CS folding
and zero-vector commitment fast paths (discharged by `LurkProofs.Curve.Pasta`). -/
structure CurveHomomorphic : Prop where
  /-- Pallas has prime group order `Pasta.q` (`VestaFp`'s modulus). -/
  order_dvd : ∀ P : PallasCurve, Pasta.q • P = 0
  /-- `Affine.scalarMul` followed by `toAffine` stays on curve. -/
  scalarMul_isOnCurve : ∀ (P : Lurk.Pallas.Affine) (r : VestaFp),
    P.isOnCurve = true → (P.scalarMul r).toAffine.isOnCurve = true
  /-- `Affine.scalarMul` followed by `toAffine` computes `r.toNat • toMathlib P`. -/
  scalarMul_toMathlib : ∀ (P : Lurk.Pallas.Affine) (r : VestaFp),
    P.isOnCurve = true → toMathlib (P.scalarMul r).toAffine = r.toNat • toMathlib P
  /-- `batchToAffine` on a 2-element Jacobian folding pair computes affine `P_k + r • Q_k`. -/
  foldPair_spec : ∀ (P1 Q1 P2 Q2 : Lurk.Pallas.Affine) (r : VestaFp),
    P1.isOnCurve = true → Q1.isOnCurve = true → P2.isOnCurve = true → Q2.isOnCurve = true →
    let j1 := if r == VestaFp.zero then P1.toJacobian else P1.toJacobian.add (Q1.scalarMul r)
    let j2 := if r == VestaFp.zero then P2.toJacobian else P2.toJacobian.add (Q2.scalarMul r)
    let aff := Lurk.Pallas.batchToAffine #[j1, j2]
    (aff.getD 0 Lurk.Pallas.Affine.inf).isOnCurve = true ∧
    (aff.getD 1 Lurk.Pallas.Affine.inf).isOnCurve = true ∧
    toMathlib (aff.getD 0 Lurk.Pallas.Affine.inf) = toMathlib P1 + r.toNat • toMathlib Q1 ∧
    toMathlib (aff.getD 1 Lurk.Pallas.Affine.inf) = toMathlib P2 + r.toNat • toMathlib Q2

/-- Abstract Pedersen commitment homomorphism hypothesis for a Pallas commitment key `ck`
(matching `toMathlib (commitBlindedAffine ck v r) = ∑ i, v[i] • G_i + r • H`). -/
structure PedersenHomomorphic (ck : Lurk.Pallas.GeneratorParams) : Prop extends CurveHomomorphic where
  /-- Every message generator `G_i` lies on Pallas. -/
  gens_onCurve : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true
  /-- Blinding generator `H` lies on Pallas. -/
  h_onCurve : ck.h.isOnCurve = true
  /-- Blinded Pedersen commitments lie on Pallas whenever `v.size ≤ ck.gens.size`. -/
  commitBlindedAffine_isOnCurve : ∀ (v : Array VestaFp) (r : VestaFp),
    v.size ≤ ck.gens.size → (Lurk.Pallas.commitBlindedAffine ck v r).isOnCurve = true
  /-- Homomorphic expansion of `commitBlindedAffine ck v r` in `PallasCurve`. -/
  commitBlindedAffine_toMathlib : ∀ (v : Array VestaFp) (r : VestaFp),
    v.size ≤ ck.gens.size →
    toMathlib (Lurk.Pallas.commitBlindedAffine ck v r) =
      (∑ i ∈ Finset.range v.size,
        (v.getD i 0).toNat • toMathlib (ck.gens.getD i Lurk.Pallas.Affine.inf)) +
      r.toNat • toMathlib ck.h

/-- Checked Pallas blinded Pedersen commitment succeeds iff `v.size ≤ ck.gens.size`, returning
`commitBlindedAffine ck v r`. -/
theorem commitBlindedAffineChecked_eq_ok_iff (ck : Lurk.Pallas.GeneratorParams)
    (v : Array VestaFp) (r : VestaFp) (res : Lurk.Pallas.Affine) :
    Lurk.Pallas.commitBlindedAffineChecked ck v r = .ok res ↔
      v.size ≤ ck.gens.size ∧ res = Lurk.Pallas.commitBlindedAffine ck v r := by
  unfold Lurk.Pallas.commitBlindedAffineChecked Lurk.Pallas.commitBlindedChecked
    Lurk.Pallas.commitChecked Lurk.Pallas.commitBlindedAffine Lurk.Pallas.commitBlinded
    Lurk.Pallas.commit
  by_cases hle : v.size ≤ ck.gens.size
  · have hgt : ¬ v.size > ck.gens.size := by omega
    simp only [hgt, ↓reduceIte, hle, true_and]
    by_cases hpack : ck.packedBases.size = ck.gens.size * 64
    · have hpackb : (ck.packedBases.size == ck.gens.size * 64) = true := beq_iff_eq.mpr hpack
      simp only [hpackb, ↓reduceIte]
      unfold Lurk.Pallas.msmPrepackedChecked
      have hmod : (ck.packedBases.size % 64 != 0) = false := by
        rw [hpack, Nat.mul_mod_left]; rfl
      have hdiv : ¬ v.size > ck.packedBases.size / 64 := by
        rw [hpack, Nat.mul_div_cancel _ (by omega)]; omega
      simp only [hmod, Bool.false_eq_true, ↓reduceIte, hdiv, pure, Except.pure, bind, Except.bind,
        Except.ok.injEq]
      exact eq_comm
    · have hpackb : (ck.packedBases.size == ck.gens.size * 64) = false := beq_false_of_ne hpack
      simp only [hpackb, Bool.false_eq_true, ↓reduceIte]
      unfold Lurk.Pallas.msmChecked
      simp only [hgt, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq]
      exact eq_comm
  · have hgt : v.size > ck.gens.size := by omega
    simp only [hgt, ↓reduceIte, hle, false_and, throw, throwThe, MonadExceptOf.throw, bind,
      Except.bind, reduceCtorEq]

/-- `Pallas.commitWitnessChecked` succeeds iff `w.W.size ≤ ck.gens.size`, returning
`Pallas.commitWitness ck w x`. -/
theorem commitWitnessChecked_eq_ok_iff (ck : Lurk.Pallas.GeneratorParams)
    (w : R1CSWitness VestaFp) (x : Array VestaFp) (inst : R1CSInstance) :
    commitWitnessChecked ck w x = .ok inst ↔
      w.W.size ≤ ck.gens.size ∧ inst = commitWitness ck w x := by
  unfold commitWitnessChecked commitWitness
  cases h : Lurk.Pallas.commitBlindedAffineChecked ck w.W w.rW with
  | error e =>
      have hnot : ¬ w.W.size ≤ ck.gens.size := by
        intro hle
        have hok := (commitBlindedAffineChecked_eq_ok_iff ck w.W w.rW
          (Lurk.Pallas.commitBlindedAffine ck w.W w.rW)).mpr ⟨hle, rfl⟩
        rw [h] at hok; cases hok
      simp [bind, Except.bind, hnot]
  | ok c =>
      have ⟨hle, hc⟩ := (commitBlindedAffineChecked_eq_ok_iff ck w.W w.rW c).mp h
      subst hc
      simp [bind, Except.bind, pure, Except.pure, hle, eq_comm]

/-- `Pallas.commitRelaxedWitnessChecked` succeeds iff `w.W.size ≤ ck.gens.size` and
`w.E.size ≤ ck.gens.size`, returning `Pallas.commitRelaxedWitness ck w u x`. -/
theorem commitRelaxedWitnessChecked_eq_ok_iff (ck : Lurk.Pallas.GeneratorParams)
    (w : RelaxedR1CSWitness VestaFp) (u : VestaFp) (x : Array VestaFp)
    (inst : RelaxedR1CSInstance) :
    commitRelaxedWitnessChecked ck w u x = .ok inst ↔
      w.W.size ≤ ck.gens.size ∧ w.E.size ≤ ck.gens.size ∧
      inst = commitRelaxedWitness ck w u x := by
  unfold commitRelaxedWitnessChecked commitRelaxedWitness
  cases hW : Lurk.Pallas.commitBlindedAffineChecked ck w.W w.rW with
  | error e =>
      have hnot : ¬ w.W.size ≤ ck.gens.size := by
        intro hle
        have hok := (commitBlindedAffineChecked_eq_ok_iff ck w.W w.rW
          (Lurk.Pallas.commitBlindedAffine ck w.W w.rW)).mpr ⟨hle, rfl⟩
        rw [hW] at hok; cases hok
      simp [bind, Except.bind, hnot]
  | ok cW =>
      have ⟨hleW, hcW⟩ := (commitBlindedAffineChecked_eq_ok_iff ck w.W w.rW cW).mp hW
      subst hcW
      cases hE : Lurk.Pallas.commitBlindedAffineChecked ck w.E w.rE with
      | error e =>
          have hnot : ¬ w.E.size ≤ ck.gens.size := by
            intro hle
            have hok := (commitBlindedAffineChecked_eq_ok_iff ck w.E w.rE
              (Lurk.Pallas.commitBlindedAffine ck w.E w.rE)).mpr ⟨hle, rfl⟩
            rw [hE] at hok; cases hok
          simp [bind, Except.bind, hleW, hnot]
      | ok cE =>
          have ⟨hleE, hcE⟩ := (commitBlindedAffineChecked_eq_ok_iff ck w.E w.rE cE).mp hE
          subst hcE
          simp [bind, Except.bind, pure, Except.pure, hleW, hleE, eq_comm]

/-- `Pallas.RelaxedR1CSInstance.foldChecked` succeeds iff `U1.x.size = u2.x.size`, returning
`U1.fold u2 commT r`. -/
theorem RelaxedR1CSInstance.foldChecked_eq_ok_iff (U1 : RelaxedR1CSInstance)
    (u2 : R1CSInstance) (commT : Lurk.Pallas.Affine) (r : VestaFp)
    (res : RelaxedR1CSInstance) :
    U1.foldChecked u2 commT r = .ok res ↔
      U1.x.size = u2.x.size ∧ res = U1.fold u2 commT r := by
  unfold RelaxedR1CSInstance.foldChecked
  by_cases h : U1.x.size = u2.x.size
  · simp [h, pure, Except.pure, eq_comm]
  · simp [bne_iff_ne.mpr h, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- Commitment to an all-zero vector collapses to `(ck.h.scalarMul r).toAffine` (justifying the
zero-`U1` fast path in `commitT` and the zero-`E` fast path in `isSatRelaxed`). -/
theorem commitBlindedAffine_all_zero {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) {v : Array VestaFp} (r : VestaFp)
    (hle : v.size ≤ ck.gens.size) (hz : v.all (· == VestaFp.zero) = true) :
    Lurk.Pallas.commitBlindedAffine ck v r = (ck.h.scalarMul r).toAffine := by
  have hall : ∀ i (hi : i < v.size), v[i] = 0 :=
    (array_all_beq_zero_iff v).mp hz
  apply toMathlib_injective
    (hPed.commitBlindedAffine_isOnCurve v r hle)
    (hPed.scalarMul_isOnCurve ck.h r hPed.h_onCurve)
  rw [hPed.commitBlindedAffine_toMathlib v r hle,
    hPed.scalarMul_toMathlib ck.h r hPed.h_onCurve]
  have hsum : (∑ i ∈ Finset.range v.size,
      (v.getD i 0).toNat • toMathlib (ck.gens.getD i Lurk.Pallas.Affine.inf)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < v.size := Finset.mem_range.mp hi
    rw [getD_of_lt v 0 hi', hall i hi']
    have hz0 : (0 : VestaFp).toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
    rw [hz0, zero_nsmul]
  rw [hsum, zero_add]

/-- Commitment to an all-zero vector with zero blinding equals `Lurk.Pallas.Affine.inf`. -/
theorem commitBlindedAffine_replicate_zero_zero {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) {n : Nat} (hle : n ≤ ck.gens.size) :
    Lurk.Pallas.commitBlindedAffine ck (Array.replicate n VestaFp.zero) VestaFp.zero =
      Lurk.Pallas.Affine.inf := by
  have hsz : (Array.replicate n VestaFp.zero).size ≤ ck.gens.size := by simpa using hle
  have hz0 : (0 : VestaFp).toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
  apply toMathlib_injective (hPed.commitBlindedAffine_isOnCurve _ _ hsz) isOnCurve_inf
  rw [hPed.commitBlindedAffine_toMathlib _ _ hsz, toMathlib_inf]
  have hsum : (∑ i ∈ Finset.range (Array.replicate n VestaFp.zero).size,
      ((Array.replicate n VestaFp.zero).getD i 0).toNat •
        toMathlib (ck.gens.getD i Lurk.Pallas.Affine.inf)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < (Array.replicate n VestaFp.zero).size := Finset.mem_range.mp hi
    rw [getD_of_lt _ 0 hi', Array.getElem_replicate]
    change (0 : VestaFp).toNat • _ = 0
    rw [hz0, zero_nsmul]
  rw [hsum, zero_add]
  change (0 : VestaFp).toNat • _ = 0
  rw [hz0, zero_nsmul]

/-- Homomorphic linearity of `commitBlindedAffine` under `vecAddScaled` in `PallasCurve`. -/
theorem commitBlindedAffine_vecAddScaled_toMathlib {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) {a b : Array VestaFp} (rA rB r : VestaFp)
    (hab : a.size = b.size) (hle : a.size ≤ ck.gens.size) :
    toMathlib (Lurk.Pallas.commitBlindedAffine ck (vecAddScaled a b r) (rA + r * rB)) =
      toMathlib (Lurk.Pallas.commitBlindedAffine ck a rA) +
        r.toNat • toMathlib (Lurk.Pallas.commitBlindedAffine ck b rB) := by
  have hle' : (vecAddScaled a b r).size ≤ ck.gens.size := by
    rw [vecAddScaled_size, ← hab, max_self]; exact hle
  have hleB : b.size ≤ ck.gens.size := hab ▸ hle
  rw [hPed.commitBlindedAffine_toMathlib _ _ hle',
    hPed.commitBlindedAffine_toMathlib _ _ hle,
    hPed.commitBlindedAffine_toMathlib _ _ hleB]
  have hord : ∀ P : PallasCurve, FieldModel.modulus VestaFp • P = 0 := hPed.order_dvd
  exact pedersen_sum_vecAddScaled (F := VestaFp) (G := PallasCurve)
    (fun i => toMathlib (ck.gens.getD i Lurk.Pallas.Affine.inf))
    (toMathlib ck.h)
    (fun i => hord _)
    (hord _)
    hab rA rB r

/-- Exact specification of `Pallas.commitT` (including its zero-`U1` fast path):
for well-sized inputs and `shape.numCons ≤ ck.gens.size`, `commitT` always returns
`T = computeCrossTerm shape U1.u z1 z2` and `commT = commitBlindedAffine ck T rT`. -/
theorem commitT_eq_spec {ck : Lurk.Pallas.GeneratorParams} (hPed : PedersenHomomorphic ck)
    (shape : R1CSShape VestaFp)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness VestaFp)
    (U2 : R1CSInstance) (W2 : R1CSWitness VestaFp) (rT : VestaFp)
    (hck : shape.numCons ≤ ck.gens.size) :
    let res := commitT shape ck U1 W1 U2 W2 rT
    let z1 := R1CSShape.assembleRelaxed W1.W U1.u U1.x
    let z2 := R1CSShape.assemble W2.W U2.x
    res.1 = computeCrossTerm shape U1.u z1 z2 ∧
    res.2 = Lurk.Pallas.commitBlindedAffine ck res.1 rT := by
  unfold commitT
  by_cases hzero : (U1.u == VestaFp.zero && U1.x.all (· == VestaFp.zero) &&
      W1.W.all (· == VestaFp.zero)) = true
  · simp only [hzero, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hzero
    obtain ⟨⟨hu, hX⟩, hW⟩ := hzero
    have hu0 : U1.u = 0 := hu
    have hz1 : ∀ j (hj : j < (R1CSShape.assembleRelaxed W1.W U1.u U1.x).size),
        (R1CSShape.assembleRelaxed W1.W U1.u U1.x)[j] = 0 :=
      assembleRelaxed_all_zero_of hu0
        ((array_all_beq_zero_iff U1.x).mp hX)
        ((array_all_beq_zero_iff W1.W).mp hW)
    have hT : Array.replicate shape.numCons VestaFp.zero =
        computeCrossTerm shape U1.u (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
          (R1CSShape.assemble W2.W U2.x) := by
      rw [hu0] at hz1 ⊢
      exact (computeCrossTerm_zero_left shape (R1CSShape.assemble W2.W U2.x) hz1).symm
    have hAllZero : (Array.replicate shape.numCons VestaFp.zero).all (· == VestaFp.zero) = true :=
      (array_all_beq_zero_iff _).mpr fun _ _ => by rw [Array.getElem_replicate]; rfl
    have hComm := (commitBlindedAffine_all_zero hPed rT (by simpa using hck) hAllZero).symm
    exact ⟨hT, hComm⟩
  · simp only [hzero]
    exact ⟨computeCrossTermFast_eq shape U1.u _ _, rfl⟩

/-- `Pallas.commitTChecked` succeeds iff all shape/key/length checks pass, agreeing with `commitT`. -/
theorem commitTChecked_eq_ok_iff (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness VestaFp)
    (U2 : R1CSInstance) (W2 : R1CSWitness VestaFp) (rT : VestaFp)
    (res : Array VestaFp × Lurk.Pallas.Affine) :
    commitTChecked shape ck U1 W1 U2 W2 rT = .ok res ↔
      shape.isWellFormed = true ∧ shape.numCons ≤ ck.gens.size ∧
      W1.W.size = shape.numAux ∧ W2.W.size = shape.numAux ∧
      U1.x.size = shape.numPub ∧ U2.x.size = shape.numPub ∧
      res = commitT shape ck U1 W1 U2 W2 rT := by
  unfold commitTChecked commitT
  cases hwf : shape.isWellFormed
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
      throw, throwThe, MonadExceptOf.throw, except_error_bind, reduceCtorEq]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hck : shape.numCons ≤ ck.gens.size
    · have hckf : ¬ shape.numCons > ck.gens.size := by omega
      simp only [hckf, ↓reduceIte, hck, true_and]
      by_cases hW1 : W1.W.size = shape.numAux
      · simp only [hW1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
        by_cases hW2 : W2.W.size = shape.numAux
        · simp only [hW2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
          by_cases hX1 : U1.x.size = shape.numPub
          · simp only [hX1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
            by_cases hX2 : U2.x.size = shape.numPub
            · simp only [hX2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
              split_ifs
              · simp only [pure, Except.pure, Except.ok.injEq]
                exact eq_comm
              · have hTsz : (computeCrossTermFast shape U1.u
                    (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
                    (R1CSShape.assemble W2.W U2.x)).size ≤ ck.gens.size := by
                  rw [computeCrossTermFast_eq, computeCrossTerm_size]; exact hck
                have hok := (commitBlindedAffineChecked_eq_ok_iff ck
                  (computeCrossTermFast shape U1.u (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
                    (R1CSShape.assemble W2.W U2.x)) rT
                  (Lurk.Pallas.commitBlindedAffine ck
                    (computeCrossTermFast shape U1.u (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
                      (R1CSShape.assemble W2.W U2.x)) rT)).mpr ⟨hTsz, rfl⟩
                rw [hok]
                simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
                exact eq_comm
            · simp only [bne_iff_ne.mpr hX2, ↓reduceIte, hX2, false_and,
                throw, throwThe, MonadExceptOf.throw, except_error_bind, reduceCtorEq]
          · simp only [bne_iff_ne.mpr hX1, ↓reduceIte, hX1, false_and,
              throw, throwThe, MonadExceptOf.throw, except_error_bind, reduceCtorEq]
        · simp only [bne_iff_ne.mpr hW2, ↓reduceIte, hW2, false_and,
            throw, throwThe, MonadExceptOf.throw, except_error_bind, reduceCtorEq]
      · simp only [bne_iff_ne.mpr hW1, ↓reduceIte, hW1, false_and,
          throw, throwThe, MonadExceptOf.throw, except_error_bind, reduceCtorEq]
    · have hckt : shape.numCons > ck.gens.size := by omega
      simp only [hckt, ↓reduceIte, hck, false_and,
        throw, throwThe, MonadExceptOf.throw, except_error_bind, reduceCtorEq]

/-- Full algebraic + commitment specification of `Pallas.isSat`. -/
theorem isSat_eq_true_iff (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (inst : R1CSInstance) (wit : R1CSWitness VestaFp) :
    isSat shape ck inst wit = true ↔
      shape.numAux ≤ ck.gens.size ∧
      shape.SatConstraints wit.W inst.x ∧
      inst.commW = Lurk.Pallas.commitBlindedAffine ck wit.W wit.rW := by
  unfold isSat
  by_cases hpre : (shape.numAux ≤ ck.gens.size && shape.isWellFormed &&
      wit.W.size == shape.numAux && inst.x.size == shape.numPub) = true
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hget : (Task.spawn fun _ => isSatConstraintsFast shape wit.W inst.x).get =
        isSatConstraintsFast shape wit.W inst.x := rfl
    rw [hget, isSatConstraintsFast_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre ⊢
    rw [isSatConstraints_eq_true_iff]
    tauto
  · have hpref : (!(shape.numAux ≤ ck.gens.size && shape.isWellFormed &&
        wit.W.size == shape.numAux && inst.x.size == shape.numPub)) = true := by
      cases h : (shape.numAux ≤ ck.gens.size && shape.isWellFormed &&
        wit.W.size == shape.numAux && inst.x.size == shape.numPub) <;> simp_all
    rw [ite_eq_left_of_eq_true _ _ (eq_true hpref)]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hck, ⟨hwf, hW, hX, _⟩, _⟩
    apply hpre
    simp [hck, hwf, hW, hX]

/-- Full algebraic + commitment specification of `Pallas.isSatRelaxed` (including its zero-`E`
fast path under `PedersenHomomorphic ck`). -/
theorem isSatRelaxed_eq_true_iff {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (inst : RelaxedR1CSInstance) (wit : RelaxedR1CSWitness VestaFp) :
    isSatRelaxed shape ck inst wit = true ↔
      shape.minGenerators ≤ ck.gens.size ∧
      shape.SatRelaxedConstraints wit.W wit.E inst.u inst.x ∧
      inst.commW = Lurk.Pallas.commitBlindedAffine ck wit.W wit.rW ∧
      inst.commE = Lurk.Pallas.commitBlindedAffine ck wit.E wit.rE := by
  unfold isSatRelaxed
  by_cases hpre : (shape.minGenerators ≤ ck.gens.size && shape.isWellFormed &&
      wit.W.size == shape.numAux && wit.E.size == shape.numCons &&
      inst.x.size == shape.numPub) = true
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hpre' : shape.minGenerators ≤ ck.gens.size ∧ shape.isWellFormed = true ∧
        wit.W.size = shape.numAux ∧ wit.E.size = shape.numCons ∧ inst.x.size = shape.numPub := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre
      tauto
    have hE_le : wit.E.size ≤ ck.gens.size := by
      have hm : shape.numCons ≤ shape.minGenerators := Nat.le_max_right _ _
      omega
    have hcommE :
        (if wit.E.all (· == VestaFp.zero) = true then (ck.h.scalarMul wit.rE).toAffine
         else Lurk.Pallas.commitBlindedAffine ck wit.E wit.rE) =
        Lurk.Pallas.commitBlindedAffine ck wit.E wit.rE := by
      by_cases hz : wit.E.all (· == VestaFp.zero) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
        exact (commitBlindedAffine_all_zero hPed wit.rE hE_le hz).symm
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
    have hget1 : (Task.spawn fun _ => isSatRelaxedConstraintsFast shape wit.W wit.E inst.u inst.x).get =
        isSatRelaxedConstraintsFast shape wit.W wit.E inst.u inst.x := rfl
    have hget2 : (Task.spawn fun _ => inst.commW == Lurk.Pallas.commitBlindedAffine ck wit.W wit.rW).get =
        (inst.commW == Lurk.Pallas.commitBlindedAffine ck wit.W wit.rW) := rfl
    rw [hget1, hget2, hcommE, isSatRelaxedConstraintsFast_eq]
    simp only [Bool.and_eq_true, beq_iff_eq]
    rw [isSatRelaxedConstraints_eq_true_iff]
    tauto
  · have hpref : (!(shape.minGenerators ≤ ck.gens.size && shape.isWellFormed &&
        wit.W.size == shape.numAux && wit.E.size == shape.numCons &&
        inst.x.size == shape.numPub)) = true := by
      cases h : (shape.minGenerators ≤ ck.gens.size && shape.isWellFormed &&
        wit.W.size == shape.numAux && wit.E.size == shape.numCons &&
        inst.x.size == shape.numPub) <;> simp_all
    rw [ite_eq_left_of_eq_true _ _ (eq_true hpref)]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hck, ⟨hwf, hW, hE, hX, _⟩, _, _⟩
    apply hpre
    simp [hck, hwf, hW, hE, hX]

/-- `Pallas.RelaxedR1CSInstance.default` and `RelaxedR1CSWitness.default` satisfy `Pallas.isSatRelaxed`. -/
theorem isSatRelaxed_default {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size) :
    isSatRelaxed shape ck (RelaxedR1CSInstance.default shape.numPub)
      (RelaxedR1CSWitness.default shape) = true := by
  rw [isSatRelaxed_eq_true_iff hPed]
  have hAux : shape.numAux ≤ ck.gens.size := le_trans (Nat.le_max_left _ _) hck
  have hCons : shape.numCons ≤ ck.gens.size := le_trans (Nat.le_max_right _ _) hck
  refine ⟨hck, satRelaxedConstraints_default shape hwf, ?_, ?_⟩
  · exact (commitBlindedAffine_replicate_zero_zero hPed hAux).symm
  · exact (commitBlindedAffine_replicate_zero_zero hPed hCons).symm

/-- Lifting a satisfying standard Pallas R1CS pair via `fromR1CS` satisfies `Pallas.isSatRelaxed`. -/
theorem isSatRelaxed_fromR1CS {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    {inst : R1CSInstance} {wit : R1CSWitness VestaFp}
    (hck : shape.minGenerators ≤ ck.gens.size)
    (hsat : isSat shape ck inst wit = true) :
    isSatRelaxed shape ck (RelaxedR1CSInstance.fromR1CS inst)
      (RelaxedR1CSWitness.fromR1CS shape wit) = true := by
  rw [isSat_eq_true_iff] at hsat
  rw [isSatRelaxed_eq_true_iff hPed]
  have hCons : shape.numCons ≤ ck.gens.size := le_trans (Nat.le_max_right _ _) hck
  refine ⟨hck, (satRelaxedConstraints_fromR1CS_iff shape wit.W inst.x).mp hsat.2.1, hsat.2.2, ?_⟩
  exact (commitBlindedAffine_replicate_zero_zero hPed hCons).symm

/-- **Commitment-homomorphism preservation under `Pallas.RelaxedR1CSInstance.fold` and
`RelaxedR1CSWitness.fold`**: if `U1`, `u2`, and `commT` are valid blinded Pedersen commitments to
`W1`, `W2`, and `T`, then `U1.fold u2 commT r` commits to `W1.fold W2 T rT r`. -/
theorem fold_preserves_commitments {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck)
    {U1 : RelaxedR1CSInstance} {W1 : RelaxedR1CSWitness VestaFp}
    {u2 : R1CSInstance} {W2 : R1CSWitness VestaFp}
    {T : Array VestaFp} {commT : Lurk.Pallas.Affine} {rT r : VestaFp}
    (hW : W1.W.size = W2.W.size) (hE : W1.E.size = T.size)
    (hWle : W1.W.size ≤ ck.gens.size) (hEle : W1.E.size ≤ ck.gens.size)
    (hcW1 : U1.commW = Lurk.Pallas.commitBlindedAffine ck W1.W W1.rW)
    (hcE1 : U1.commE = Lurk.Pallas.commitBlindedAffine ck W1.E W1.rE)
    (hcW2 : u2.commW = Lurk.Pallas.commitBlindedAffine ck W2.W W2.rW)
    (hcT : commT = Lurk.Pallas.commitBlindedAffine ck T rT) :
    let U' := U1.fold u2 commT r
    let W' := W1.fold W2 T rT r
    U'.commW = Lurk.Pallas.commitBlindedAffine ck W'.W W'.rW ∧
    U'.commE = Lurk.Pallas.commitBlindedAffine ck W'.E W'.rE := by
  have hW2le : W2.W.size ≤ ck.gens.size := hW ▸ hWle
  have hTle : T.size ≤ ck.gens.size := hE ▸ hEle
  have hW'le : (vecAddScaled W1.W W2.W r).size ≤ ck.gens.size := by
    rw [vecAddScaled_size, ← hW, max_self]; exact hWle
  have hE'le : (vecAddScaled W1.E T r).size ≤ ck.gens.size := by
    rw [vecAddScaled_size, ← hE, max_self]; exact hEle
  have hpW1 : U1.commW.isOnCurve = true := hcW1 ▸ hPed.commitBlindedAffine_isOnCurve W1.W W1.rW hWle
  have hpW2 : u2.commW.isOnCurve = true := hcW2 ▸ hPed.commitBlindedAffine_isOnCurve W2.W W2.rW hW2le
  have hpE1 : U1.commE.isOnCurve = true := hcE1 ▸ hPed.commitBlindedAffine_isOnCurve W1.E W1.rE hEle
  have hpT : commT.isOnCurve = true := hcT ▸ hPed.commitBlindedAffine_isOnCurve T rT hTle
  obtain ⟨honW', honE', hmathW', hmathE'⟩ :=
    hPed.foldPair_spec U1.commW u2.commW U1.commE commT r hpW1 hpW2 hpE1 hpT
  dsimp only [RelaxedR1CSInstance.fold]
  rw [RelaxedR1CSWitness.fold_eq]
  refine ⟨?_, ?_⟩
  · apply toMathlib_injective honW' (hPed.commitBlindedAffine_isOnCurve _ _ hW'le)
    rw [hmathW', hcW1, hcW2, commitBlindedAffine_vecAddScaled_toMathlib hPed W1.rW W2.rW r hW hWle]
  · apply toMathlib_injective honE' (hPed.commitBlindedAffine_isOnCurve _ _ hE'le)
    rw [hmathE', hcE1, hcT, commitBlindedAffine_vecAddScaled_toMathlib hPed W1.rE rT r hE hEle]

/-- Direct folding homomorphism on `commitRelaxedWitness` and `commitWitness`. -/
theorem fold_commitRelaxedWitness_commitWitness {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck)
    (W1 : RelaxedR1CSWitness VestaFp) (u1 : VestaFp) (X1 : Array VestaFp)
    (W2 : R1CSWitness VestaFp) (X2 : Array VestaFp)
    (T : Array VestaFp) (rT r : VestaFp)
    (hW : W1.W.size = W2.W.size) (hE : W1.E.size = T.size)
    (hWle : W1.W.size ≤ ck.gens.size) (hEle : W1.E.size ≤ ck.gens.size) :
    (commitRelaxedWitness ck W1 u1 X1).fold (commitWitness ck W2 X2)
        (Lurk.Pallas.commitBlindedAffine ck T rT) r =
      commitRelaxedWitness ck (W1.fold W2 T rT r) (u1 + r) (vecAddScaled X1 X2 r) := by
  have ⟨hcW, hcE⟩ := fold_preserves_commitments hPed
    (U1 := commitRelaxedWitness ck W1 u1 X1) (W1 := W1)
    (u2 := commitWitness ck W2 X2) (W2 := W2)
    (T := T) (commT := Lurk.Pallas.commitBlindedAffine ck T rT) (rT := rT) (r := r)
    hW hE hWle hEle rfl rfl rfl rfl
  cases hLHS : (commitRelaxedWitness ck W1 u1 X1).fold (commitWitness ck W2 X2)
      (Lurk.Pallas.commitBlindedAffine ck T rT) r with
  | mk cW cE u x =>
      have hcW' : cW = Lurk.Pallas.commitBlindedAffine ck (W1.fold W2 T rT r).W (W1.fold W2 T rT r).rW := by
        simpa [hLHS] using hcW
      have hcE' : cE = Lurk.Pallas.commitBlindedAffine ck (W1.fold W2 T rT r).E (W1.fold W2 T rT r).rE := by
        simpa [hLHS] using hcE
      have hu' : u = u1 + r := by
        have := congrArg RelaxedR1CSInstance.u hLHS; simpa [RelaxedR1CSInstance.fold, commitRelaxedWitness] using this.symm
      have hx' : x = vecAddScaled X1 X2 r := by
        have := congrArg RelaxedR1CSInstance.x hLHS; simpa [RelaxedR1CSInstance.fold, commitRelaxedWitness, commitWitness] using this.symm
      subst hcW'; subst hcE'; subst hu'; subst hx'
      rfl

/-- **Full Pallas folding completeness (constraints + commitments + checked entrypoints)**:
if `(U1, W1)` satisfies `Pallas.isSatRelaxed` and `(u2, W2)` satisfies `Pallas.isSat`, and
`(T, commT) = Pallas.commitT shape ck U1 W1 u2 W2 rT`, then for ANY scalar `r : VestaFp`:
1. `Pallas.commitTChecked` succeeds and agrees with `commitT`,
2. `RelaxedR1CSInstance.foldChecked` and `RelaxedR1CSWitness.foldChecked` succeed and agree,
3. `(U1.fold u2 commT r, W1.fold W2 T rT r)` satisfies `Pallas.isSatRelaxed`. -/
theorem isSatRelaxed_fold {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    {U1 : RelaxedR1CSInstance} {W1 : RelaxedR1CSWitness VestaFp}
    {u2 : R1CSInstance} {W2 : R1CSWitness VestaFp}
    (h1 : isSatRelaxed shape ck U1 W1 = true)
    (h2 : isSat shape ck u2 W2 = true)
    (rT r : VestaFp) :
    let (T, commT) := commitT shape ck U1 W1 u2 W2 rT
    commitTChecked shape ck U1 W1 u2 W2 rT = .ok (T, commT) ∧
    U1.foldChecked u2 commT r = .ok (U1.fold u2 commT r) ∧
    W1.foldChecked W2 T rT r = .ok (W1.fold W2 T rT r) ∧
    isSatRelaxed shape ck (U1.fold u2 commT r) (W1.fold W2 T rT r) = true := by
  rw [isSatRelaxed_eq_true_iff hPed] at h1
  rw [isSat_eq_true_iff] at h2
  obtain ⟨hck, hsat1, hcW1, hcE1⟩ := h1
  obtain ⟨_, hsat2, hcW2⟩ := h2
  have ⟨hwf, hW1, hE1, hX1, _⟩ := hsat1
  have ⟨_, hW2, hX2, _⟩ := hsat2
  have hAux : shape.numAux ≤ ck.gens.size := le_trans (Nat.le_max_left _ _) hck
  have hCons : shape.numCons ≤ ck.gens.size := le_trans (Nat.le_max_right _ _) hck
  have hTspec := commitT_eq_spec hPed shape U1 W1 u2 W2 rT hCons
  dsimp only
  set T := (commitT shape ck U1 W1 u2 W2 rT).1
  set commT := (commitT shape ck U1 W1 u2 W2 rT).2
  have hT_eq : T = computeCrossTerm shape U1.u (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
      (R1CSShape.assemble W2.W u2.x) := hTspec.1
  have hcommT_eq : commT = Lurk.Pallas.commitBlindedAffine ck T rT := hTspec.2
  have hT_sz : T.size = shape.numCons := by rw [hT_eq, computeCrossTerm_size]
  have hW : W1.W.size = W2.W.size := hW1.trans hW2.symm
  have hE : W1.E.size = T.size := hE1.trans hT_sz.symm
  have hX : U1.x.size = u2.x.size := hX1.trans hX2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (commitTChecked_eq_ok_iff ..).mpr ⟨hwf, hCons, hW1, hW2, hX1, hX2, rfl⟩
  · exact (RelaxedR1CSInstance.foldChecked_eq_ok_iff ..).mpr ⟨hX, rfl⟩
  · exact (RelaxedR1CSWitness.foldChecked_eq_ok_iff ..).mpr ⟨hW, hE, rfl⟩
  · rw [isSatRelaxed_eq_true_iff hPed]
    have hcomms := fold_preserves_commitments hPed (r := r) hW hE (hW1 ▸ hAux) (hE1 ▸ hCons)
      hcW1 hcE1 hcW2 hcommT_eq
    refine ⟨hck, ?_, hcomms.1, hcomms.2⟩
    rw [RelaxedR1CSWitness.fold_eq]
    dsimp only [RelaxedR1CSInstance.fold]
    rw [hT_eq]
    exact satRelaxedConstraints_fold shape hsat1 hsat2 r

/-- **Full committed 3-challenge Vandermonde extraction soundness on Pallas**:
given 3 pairwise distinct challenges `r1, r2, r3 : VestaFp` for which the folded pair
`(U1.fold u2 commT r_k, W1.fold W2 T rT r_k)` satisfies `Pallas.isSatRelaxed` (with on-curve
instance commitments and well-sized vectors), extracts:
1. `Pallas.isSatRelaxed shape ck U1 W1 = true`,
2. `Pallas.isSat shape ck u2 W2 = true`,
3. `T = computeCrossTerm shape U1.u (assembleRelaxed W1.W U1.u U1.x) (assemble W2.W u2.x)`,
4. `commT = Lurk.Pallas.commitBlindedAffine ck T rT`. -/
theorem extract_of_three_challenges {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    {U1 : RelaxedR1CSInstance} {W1 : RelaxedR1CSWitness VestaFp}
    {u2 : R1CSInstance} {W2 : R1CSWitness VestaFp}
    {T : Array VestaFp} {commT : Lurk.Pallas.Affine} {rT r1 r2 r3 : VestaFp}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : u2.commW.isOnCurve = true) (hpT : commT.isOnCurve = true)
    (hW1 : W1.W.size = shape.numAux) (hW2 : W2.W.size = shape.numAux)
    (hE1 : W1.E.size = shape.numCons) (hT : T.size = shape.numCons)
    (hX1 : U1.x.size = shape.numPub) (hX2 : u2.x.size = shape.numPub)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (hsat1 : isSatRelaxed shape ck (U1.fold u2 commT r1) (W1.fold W2 T rT r1) = true)
    (hsat2 : isSatRelaxed shape ck (U1.fold u2 commT r2) (W1.fold W2 T rT r2) = true)
    (hsat3 : isSatRelaxed shape ck (U1.fold u2 commT r3) (W1.fold W2 T rT r3) = true) :
    isSatRelaxed shape ck U1 W1 = true ∧
    isSat shape ck u2 W2 = true ∧
    T = computeCrossTerm shape U1.u (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
          (R1CSShape.assemble W2.W u2.x) ∧
    commT = Lurk.Pallas.commitBlindedAffine ck T rT := by
  rw [isSatRelaxed_eq_true_iff hPed] at hsat1 hsat2 hsat3
  obtain ⟨hck, hc1, hcommW1, hcommE1⟩ := hsat1
  obtain ⟨_, hc2, hcommW2, hcommE2⟩ := hsat2
  obtain ⟨_, hc3, _, _⟩ := hsat3
  rw [RelaxedR1CSWitness.fold_eq] at hc1 hc2 hc3 hcommW1 hcommE1 hcommW2 hcommE2
  dsimp only [RelaxedR1CSInstance.fold] at hc1 hc2 hc3
  obtain ⟨hSat1, hSat2, hTeq⟩ := Lurk.Nova.extract_of_three_challenges shape
    hW1 hW2 hE1 hT hX1 hX2 h12 h13 h23 hc1 hc2 hc3
  have hAux : shape.numAux ≤ ck.gens.size := le_trans (Nat.le_max_left _ _) hck
  have hCons : shape.numCons ≤ ck.gens.size := le_trans (Nat.le_max_right _ _) hck
  have hW : W1.W.size = W2.W.size := hW1.trans hW2.symm
  have hE : W1.E.size = T.size := hE1.trans hT.symm
  obtain ⟨_, _, hmathW1, hmathE1⟩ := hPed.foldPair_spec U1.commW u2.commW U1.commE commT r1 hpW1 hpW2 hpE1 hpT
  obtain ⟨_, _, hmathW2, hmathE2⟩ := hPed.foldPair_spec U1.commW u2.commW U1.commE commT r2 hpW1 hpW2 hpE1 hpT
  have hW_eq1 : toMathlib U1.commW + r1.toNat • toMathlib u2.commW =
      toMathlib (Lurk.Pallas.commitBlindedAffine ck W1.W W1.rW) +
        r1.toNat • toMathlib (Lurk.Pallas.commitBlindedAffine ck W2.W W2.rW) := by
    rw [← hmathW1, ← commitBlindedAffine_vecAddScaled_toMathlib hPed W1.rW W2.rW r1 hW (hW1 ▸ hAux)]
    exact congrArg toMathlib hcommW1
  have hW_eq2 : toMathlib U1.commW + r2.toNat • toMathlib u2.commW =
      toMathlib (Lurk.Pallas.commitBlindedAffine ck W1.W W1.rW) +
        r2.toNat • toMathlib (Lurk.Pallas.commitBlindedAffine ck W2.W W2.rW) := by
    rw [← hmathW2, ← commitBlindedAffine_vecAddScaled_toMathlib hPed W1.rW W2.rW r2 hW (hW1 ▸ hAux)]
    exact congrArg toMathlib hcommW2
  have hE_eq1 : toMathlib U1.commE + r1.toNat • toMathlib commT =
      toMathlib (Lurk.Pallas.commitBlindedAffine ck W1.E W1.rE) +
        r1.toNat • toMathlib (Lurk.Pallas.commitBlindedAffine ck T rT) := by
    rw [← hmathE1, ← commitBlindedAffine_vecAddScaled_toMathlib hPed W1.rE rT r1 hE (hE1 ▸ hCons)]
    exact congrArg toMathlib hcommE1
  have hE_eq2 : toMathlib U1.commE + r2.toNat • toMathlib commT =
      toMathlib (Lurk.Pallas.commitBlindedAffine ck W1.E W1.rE) +
        r2.toNat • toMathlib (Lurk.Pallas.commitBlindedAffine ck T rT) := by
    rw [← hmathE2, ← commitBlindedAffine_vecAddScaled_toMathlib hPed W1.rE rT r2 hE (hE1 ▸ hCons)]
    exact congrArg toMathlib hcommE2
  obtain ⟨hmW1, hmW2⟩ := pedersen_extract_two_challenges (F := VestaFp) hPed.order_dvd h12 hW_eq1 hW_eq2
  obtain ⟨hmE1, hmT⟩ := pedersen_extract_two_challenges (F := VestaFp) hPed.order_dvd h12 hE_eq1 hE_eq2
  have hcW1 : U1.commW = Lurk.Pallas.commitBlindedAffine ck W1.W W1.rW :=
    toMathlib_injective hpW1 (hPed.commitBlindedAffine_isOnCurve W1.W W1.rW (hW1 ▸ hAux)) hmW1
  have hcW2 : u2.commW = Lurk.Pallas.commitBlindedAffine ck W2.W W2.rW :=
    toMathlib_injective hpW2 (hPed.commitBlindedAffine_isOnCurve W2.W W2.rW (hW2 ▸ hAux)) hmW2
  have hcE1 : U1.commE = Lurk.Pallas.commitBlindedAffine ck W1.E W1.rE :=
    toMathlib_injective hpE1 (hPed.commitBlindedAffine_isOnCurve W1.E W1.rE (hE1 ▸ hCons)) hmE1
  have hcT : commT = Lurk.Pallas.commitBlindedAffine ck T rT :=
    toMathlib_injective hpT (hPed.commitBlindedAffine_isOnCurve T rT (hT ▸ hCons)) hmT
  refine ⟨(isSatRelaxed_eq_true_iff hPed ..).mpr ⟨hck, hSat1, hcW1, hcE1⟩,
    (isSat_eq_true_iff ..).mpr ⟨hAux, hSat2, hcW2⟩, hTeq, hcT⟩

end Pallas

/-! ### `Lurk.Nova.Vesta` Commitment Homomorphism, Completeness, and Committed 3-Challenge Extraction -/

namespace Vesta

/-- Mathlib short Weierstrass group for the Vesta curve `y² = x³ + 5` over `VestaFp`. -/
abbrev VestaCurve := ShortWeierstrassPoint Lurk.Vesta.b

theorem vesta_three_lt_q : 3 < FieldModel.modulus VestaFp := by
  change 3 < Pasta.q
  norm_num [Pasta.q]

theorem vesta_b_ne_zero : Lurk.Vesta.b ≠ (0 : VestaFp) := by
  intro h
  have hnat := congrArg (FieldModel.toNat (F := VestaFp)) h
  change (VestaFp.ofNat 5).toNat = FieldModel.toNat (0 : VestaFp) at hnat
  rw [VestaFp.toNat_natCast, FieldModel.toNat_zero] at hnat
  have h5 : 5 % Pasta.q = 5 := Nat.mod_eq_of_lt (by norm_num [Pasta.q])
  omega

private theorem vestaFp_sqr_eq_mul (x : VestaFp) : x.sqr = x * x :=
  VestaFp.toZMod_injective (by rw [VestaFp.toZMod_sqr, VestaFp.toZMod_mul, sq])

/-- Any `Lurk.Vesta.Affine` point passing `isOnCurve` satisfies the canonical in-circuit
`onCurve Lurk.Vesta.b` predicate after `toCurvePoint`. -/
theorem onCurve_toCurvePoint {p : Lurk.Vesta.Affine} (h : p.isOnCurve = true) :
    onCurve Lurk.Vesta.b p.toCurvePoint := by
  unfold Lurk.Vesta.Affine.isOnCurve at h
  unfold Lurk.Vesta.Affine.toCurvePoint
  cases hinf : p.isInf
  · simp only [hinf, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have heq : p.y.sqr = p.x.sqr * p.x + Lurk.Vesta.b := beq_iff_eq.mp h
    rw [vestaFp_sqr_eq_mul, vestaFp_sqr_eq_mul] at heq
    exact onCurve_affine_of_eq heq
  · simp only [↓reduceIte]
    exact onCurve_inf Lurk.Vesta.b

/-- Canonical embedding of `Lurk.Vesta.Affine` into Mathlib's `VestaCurve`
(mapping off-curve points to `0`). -/
noncomputable def toMathlib (p : Lurk.Vesta.Affine) : VestaCurve :=
  toWeierstrassOrZero vesta_three_lt_q vesta_b_ne_zero p.toCurvePoint p.isOnCurve
    onCurve_toCurvePoint

@[simp] theorem isOnCurve_inf : Lurk.Vesta.Affine.inf.isOnCurve = true := by
  simp [Lurk.Vesta.Affine.isOnCurve, Lurk.Vesta.Affine.inf]

@[simp] theorem toMathlib_inf : toMathlib Lurk.Vesta.Affine.inf = 0 := by
  unfold toMathlib
  rw [toWeierstrassOrZero_of_true _ _ _ _ isOnCurve_inf]
  simp [Lurk.Vesta.Affine.toCurvePoint, Lurk.Vesta.Affine.inf]

/-- `toMathlib` is injective on canonical on-curve `Lurk.Vesta.Affine` points. -/
theorem toMathlib_injective {p q : Lurk.Vesta.Affine}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true)
    (h : toMathlib p = toMathlib q) : p = q := by
  unfold toMathlib at h
  rw [toWeierstrassOrZero_of_true _ _ _ _ hp, toWeierstrassOrZero_of_true _ _ _ _ hq] at h
  have hcp := toWeierstrassPoint_injective vesta_three_lt_q vesta_b_ne_zero
    (onCurve_toCurvePoint hp) (onCurve_toCurvePoint hq) h
  cases p with | mk px py pinf =>
  cases q with | mk qx qy qinf =>
  unfold Lurk.Vesta.Affine.isOnCurve at hp hq
  unfold Lurk.Vesta.Affine.toCurvePoint at hcp
  cases pinf <;> cases qinf
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcp
    cases hcp
    rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, CurvePoint.inf] at hcp
    have h01 : (0 : VestaFp) = 1 := congrArg CurvePoint.isInf hcp
    exact absurd h01 fieldModel_zero_ne_one
  · simp only [Bool.false_eq_true, ↓reduceIte, CurvePoint.inf] at hcp
    have h10 : (1 : VestaFp) = 0 := congrArg CurvePoint.isInf hcp
    exact absurd h10.symm fieldModel_zero_ne_one
  · simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hp hq
    rcases hp with ⟨rfl, rfl⟩
    rcases hq with ⟨rfl, rfl⟩
    rfl

/-- Abstract soundness interface for native Vesta curve operations used by Relaxed R1CS folding
and zero-vector commitment fast paths (discharged by `LurkProofs.Curve.Pasta`). -/
structure CurveHomomorphic : Prop where
  /-- Vesta has prime group order `Pasta.p` (`PallasFp`'s modulus). -/
  order_dvd : ∀ P : VestaCurve, Pasta.p • P = 0
  /-- `Affine.scalarMul` followed by `toAffine` stays on curve. -/
  scalarMul_isOnCurve : ∀ (P : Lurk.Vesta.Affine) (r : PallasFp),
    P.isOnCurve = true → (P.scalarMul r).toAffine.isOnCurve = true
  /-- `Affine.scalarMul` followed by `toAffine` computes `r.toNat • toMathlib P`. -/
  scalarMul_toMathlib : ∀ (P : Lurk.Vesta.Affine) (r : PallasFp),
    P.isOnCurve = true → toMathlib (P.scalarMul r).toAffine = r.toNat • toMathlib P
  /-- `batchToAffine` on a 2-element Jacobian folding pair computes affine `P_k + r • Q_k`. -/
  foldPair_spec : ∀ (P1 Q1 P2 Q2 : Lurk.Vesta.Affine) (r : PallasFp),
    P1.isOnCurve = true → Q1.isOnCurve = true → P2.isOnCurve = true → Q2.isOnCurve = true →
    let j1 := if r == PallasFp.zero then P1.toJacobian else P1.toJacobian.add (Q1.scalarMul r)
    let j2 := if r == PallasFp.zero then P2.toJacobian else P2.toJacobian.add (Q2.scalarMul r)
    let aff := Lurk.Vesta.batchToAffine #[j1, j2]
    (aff.getD 0 Lurk.Vesta.Affine.inf).isOnCurve = true ∧
    (aff.getD 1 Lurk.Vesta.Affine.inf).isOnCurve = true ∧
    toMathlib (aff.getD 0 Lurk.Vesta.Affine.inf) = toMathlib P1 + r.toNat • toMathlib Q1 ∧
    toMathlib (aff.getD 1 Lurk.Vesta.Affine.inf) = toMathlib P2 + r.toNat • toMathlib Q2

/-- Abstract Pedersen commitment homomorphism hypothesis for a Vesta commitment key `ck`
(matching `toMathlib (commitBlindedAffine ck v r) = ∑ i, v[i] • G_i + r • H`). -/
structure PedersenHomomorphic (ck : Lurk.Vesta.GeneratorParams) : Prop extends CurveHomomorphic where
  /-- Every message generator `G_i` lies on Vesta. -/
  gens_onCurve : ∀ i (hi : i < ck.gens.size), ck.gens[i].isOnCurve = true
  /-- Blinding generator `H` lies on Vesta. -/
  h_onCurve : ck.h.isOnCurve = true
  /-- Blinded Pedersen commitments lie on Vesta whenever `v.size ≤ ck.gens.size`. -/
  commitBlindedAffine_isOnCurve : ∀ (v : Array PallasFp) (r : PallasFp),
    v.size ≤ ck.gens.size → (Lurk.Vesta.commitBlindedAffine ck v r).isOnCurve = true
  /-- Homomorphic expansion of `commitBlindedAffine ck v r` in `VestaCurve`. -/
  commitBlindedAffine_toMathlib : ∀ (v : Array PallasFp) (r : PallasFp),
    v.size ≤ ck.gens.size →
    toMathlib (Lurk.Vesta.commitBlindedAffine ck v r) =
      (∑ i ∈ Finset.range v.size,
        (v.getD i 0).toNat • toMathlib (ck.gens.getD i Lurk.Vesta.Affine.inf)) +
      r.toNat • toMathlib ck.h

/-- Checked Vesta blinded Pedersen commitment succeeds iff `v.size ≤ ck.gens.size`, returning
`commitBlindedAffine ck v r`. -/
theorem commitBlindedAffineChecked_eq_ok_iff (ck : Lurk.Vesta.GeneratorParams)
    (v : Array PallasFp) (r : PallasFp) (res : Lurk.Vesta.Affine) :
    Lurk.Vesta.commitBlindedAffineChecked ck v r = .ok res ↔
      v.size ≤ ck.gens.size ∧ res = Lurk.Vesta.commitBlindedAffine ck v r := by
  unfold Lurk.Vesta.commitBlindedAffineChecked Lurk.Vesta.commitBlindedChecked
    Lurk.Vesta.commitChecked Lurk.Vesta.commitBlindedAffine Lurk.Vesta.commitBlinded
    Lurk.Vesta.commit
  by_cases hle : v.size ≤ ck.gens.size
  · have hgt : ¬ v.size > ck.gens.size := by omega
    simp only [hgt, ↓reduceIte, hle, true_and]
    by_cases hpack : ck.packedBases.size = ck.gens.size * 64
    · have hpackb : (ck.packedBases.size == ck.gens.size * 64) = true := beq_iff_eq.mpr hpack
      simp only [hpackb, ↓reduceIte]
      unfold Lurk.Vesta.msmPrepackedChecked
      have hmod : (ck.packedBases.size % 64 != 0) = false := by
        rw [hpack, Nat.mul_mod_left]; rfl
      have hdiv : ¬ v.size > ck.packedBases.size / 64 := by
        rw [hpack, Nat.mul_div_cancel _ (by omega)]; omega
      simp only [hmod, Bool.false_eq_true, ↓reduceIte, hdiv, pure, Except.pure, bind, Except.bind,
        Except.ok.injEq]
      exact eq_comm
    · have hpackb : (ck.packedBases.size == ck.gens.size * 64) = false := beq_false_of_ne hpack
      simp only [hpackb, Bool.false_eq_true, ↓reduceIte]
      unfold Lurk.Vesta.msmChecked
      simp only [hgt, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq]
      exact eq_comm
  · have hgt : v.size > ck.gens.size := by omega
    simp only [hgt, ↓reduceIte, hle, false_and, throw, throwThe, MonadExceptOf.throw, bind,
      Except.bind, reduceCtorEq]

/-- `Vesta.commitWitnessChecked` succeeds iff `w.W.size ≤ ck.gens.size`, returning
`Vesta.commitWitness ck w x`. -/
theorem commitWitnessChecked_eq_ok_iff (ck : Lurk.Vesta.GeneratorParams)
    (w : R1CSWitness PallasFp) (x : Array PallasFp) (inst : R1CSInstance) :
    commitWitnessChecked ck w x = .ok inst ↔
      w.W.size ≤ ck.gens.size ∧ inst = commitWitness ck w x := by
  unfold commitWitnessChecked commitWitness
  cases h : Lurk.Vesta.commitBlindedAffineChecked ck w.W w.rW with
  | error e =>
      have hnot : ¬ w.W.size ≤ ck.gens.size := by
        intro hle
        have hok := (commitBlindedAffineChecked_eq_ok_iff ck w.W w.rW
          (Lurk.Vesta.commitBlindedAffine ck w.W w.rW)).mpr ⟨hle, rfl⟩
        rw [h] at hok; cases hok
      simp [bind, Except.bind, hnot]
  | ok c =>
      have ⟨hle, hc⟩ := (commitBlindedAffineChecked_eq_ok_iff ck w.W w.rW c).mp h
      subst hc
      simp [bind, Except.bind, pure, Except.pure, hle, eq_comm]

/-- `Vesta.commitRelaxedWitnessChecked` succeeds iff `w.W.size ≤ ck.gens.size` and
`w.E.size ≤ ck.gens.size`, returning `Vesta.commitRelaxedWitness ck w u x`. -/
theorem commitRelaxedWitnessChecked_eq_ok_iff (ck : Lurk.Vesta.GeneratorParams)
    (w : RelaxedR1CSWitness PallasFp) (u : PallasFp) (x : Array PallasFp)
    (inst : RelaxedR1CSInstance) :
    commitRelaxedWitnessChecked ck w u x = .ok inst ↔
      w.W.size ≤ ck.gens.size ∧ w.E.size ≤ ck.gens.size ∧
      inst = commitRelaxedWitness ck w u x := by
  unfold commitRelaxedWitnessChecked commitRelaxedWitness
  cases hW : Lurk.Vesta.commitBlindedAffineChecked ck w.W w.rW with
  | error e =>
      have hnot : ¬ w.W.size ≤ ck.gens.size := by
        intro hle
        have hok := (commitBlindedAffineChecked_eq_ok_iff ck w.W w.rW
          (Lurk.Vesta.commitBlindedAffine ck w.W w.rW)).mpr ⟨hle, rfl⟩
        rw [hW] at hok; cases hok
      simp [bind, Except.bind, hnot]
  | ok cW =>
      have ⟨hleW, hcW⟩ := (commitBlindedAffineChecked_eq_ok_iff ck w.W w.rW cW).mp hW
      subst hcW
      cases hE : Lurk.Vesta.commitBlindedAffineChecked ck w.E w.rE with
      | error e =>
          have hnot : ¬ w.E.size ≤ ck.gens.size := by
            intro hle
            have hok := (commitBlindedAffineChecked_eq_ok_iff ck w.E w.rE
              (Lurk.Vesta.commitBlindedAffine ck w.E w.rE)).mpr ⟨hle, rfl⟩
            rw [hE] at hok; cases hok
          simp [bind, Except.bind, hleW, hnot]
      | ok cE =>
          have ⟨hleE, hcE⟩ := (commitBlindedAffineChecked_eq_ok_iff ck w.E w.rE cE).mp hE
          subst hcE
          simp [bind, Except.bind, pure, Except.pure, hleW, hleE, eq_comm]

/-- `Vesta.RelaxedR1CSInstance.foldChecked` succeeds iff `U1.x.size = u2.x.size`, returning
`U1.fold u2 commT r`. -/
theorem RelaxedR1CSInstance.foldChecked_eq_ok_iff (U1 : RelaxedR1CSInstance)
    (u2 : R1CSInstance) (commT : Lurk.Vesta.Affine) (r : PallasFp)
    (res : RelaxedR1CSInstance) :
    U1.foldChecked u2 commT r = .ok res ↔
      U1.x.size = u2.x.size ∧ res = U1.fold u2 commT r := by
  unfold RelaxedR1CSInstance.foldChecked
  by_cases h : U1.x.size = u2.x.size
  · simp [h, pure, Except.pure, eq_comm]
  · simp [bne_iff_ne.mpr h, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- Commitment to an all-zero vector collapses to `(ck.h.scalarMul r).toAffine` (justifying the
zero-`U1` fast path in `commitT` and the zero-`E` fast path in `isSatRelaxed`). -/
theorem commitBlindedAffine_all_zero {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) {v : Array PallasFp} (r : PallasFp)
    (hle : v.size ≤ ck.gens.size) (hz : v.all (· == PallasFp.zero) = true) :
    Lurk.Vesta.commitBlindedAffine ck v r = (ck.h.scalarMul r).toAffine := by
  have hall : ∀ i (hi : i < v.size), v[i] = 0 :=
    (array_all_beq_zero_iff v).mp hz
  apply toMathlib_injective
    (hPed.commitBlindedAffine_isOnCurve v r hle)
    (hPed.scalarMul_isOnCurve ck.h r hPed.h_onCurve)
  rw [hPed.commitBlindedAffine_toMathlib v r hle,
    hPed.scalarMul_toMathlib ck.h r hPed.h_onCurve]
  have hsum : (∑ i ∈ Finset.range v.size,
      (v.getD i 0).toNat • toMathlib (ck.gens.getD i Lurk.Vesta.Affine.inf)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < v.size := Finset.mem_range.mp hi
    rw [getD_of_lt v 0 hi', hall i hi']
    have hz0 : (0 : PallasFp).toNat = 0 := FieldModel.toNat_zero (F := PallasFp)
    rw [hz0, zero_nsmul]
  rw [hsum, zero_add]

/-- Commitment to an all-zero vector with zero blinding equals `Lurk.Vesta.Affine.inf`. -/
theorem commitBlindedAffine_replicate_zero_zero {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) {n : Nat} (hle : n ≤ ck.gens.size) :
    Lurk.Vesta.commitBlindedAffine ck (Array.replicate n PallasFp.zero) PallasFp.zero =
      Lurk.Vesta.Affine.inf := by
  have hsz : (Array.replicate n PallasFp.zero).size ≤ ck.gens.size := by simpa using hle
  have hz0 : (0 : PallasFp).toNat = 0 := FieldModel.toNat_zero (F := PallasFp)
  apply toMathlib_injective (hPed.commitBlindedAffine_isOnCurve _ _ hsz) isOnCurve_inf
  rw [hPed.commitBlindedAffine_toMathlib _ _ hsz, toMathlib_inf]
  have hsum : (∑ i ∈ Finset.range (Array.replicate n PallasFp.zero).size,
      ((Array.replicate n PallasFp.zero).getD i 0).toNat •
        toMathlib (ck.gens.getD i Lurk.Vesta.Affine.inf)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < (Array.replicate n PallasFp.zero).size := Finset.mem_range.mp hi
    rw [getD_of_lt _ 0 hi', Array.getElem_replicate]
    change (0 : PallasFp).toNat • _ = 0
    rw [hz0, zero_nsmul]
  rw [hsum, zero_add]
  change (0 : PallasFp).toNat • _ = 0
  rw [hz0, zero_nsmul]

/-- Homomorphic linearity of `commitBlindedAffine` under `vecAddScaled` in `VestaCurve`. -/
theorem commitBlindedAffine_vecAddScaled_toMathlib {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) {a b : Array PallasFp} (rA rB r : PallasFp)
    (hab : a.size = b.size) (hle : a.size ≤ ck.gens.size) :
    toMathlib (Lurk.Vesta.commitBlindedAffine ck (vecAddScaled a b r) (rA + r * rB)) =
      toMathlib (Lurk.Vesta.commitBlindedAffine ck a rA) +
        r.toNat • toMathlib (Lurk.Vesta.commitBlindedAffine ck b rB) := by
  have hle' : (vecAddScaled a b r).size ≤ ck.gens.size := by
    rw [vecAddScaled_size, ← hab, max_self]; exact hle
  have hleB : b.size ≤ ck.gens.size := hab ▸ hle
  rw [hPed.commitBlindedAffine_toMathlib _ _ hle',
    hPed.commitBlindedAffine_toMathlib _ _ hle,
    hPed.commitBlindedAffine_toMathlib _ _ hleB]
  have hord : ∀ P : VestaCurve, FieldModel.modulus PallasFp • P = 0 := hPed.order_dvd
  exact pedersen_sum_vecAddScaled (F := PallasFp) (G := VestaCurve)
    (fun i => toMathlib (ck.gens.getD i Lurk.Vesta.Affine.inf))
    (toMathlib ck.h)
    (fun i => hord _)
    (hord _)
    hab rA rB r

/-- Exact specification of `Vesta.commitT` (including its zero-`U1` fast path):
for well-sized inputs and `shape.numCons ≤ ck.gens.size`, `commitT` always returns
`T = computeCrossTerm shape U1.u z1 z2` and `commT = commitBlindedAffine ck T rT`. -/
theorem commitT_eq_spec {ck : Lurk.Vesta.GeneratorParams} (hPed : PedersenHomomorphic ck)
    (shape : R1CSShape PallasFp)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness PallasFp)
    (U2 : R1CSInstance) (W2 : R1CSWitness PallasFp) (rT : PallasFp)
    (hck : shape.numCons ≤ ck.gens.size) :
    let res := commitT shape ck U1 W1 U2 W2 rT
    let z1 := R1CSShape.assembleRelaxed W1.W U1.u U1.x
    let z2 := R1CSShape.assemble W2.W U2.x
    res.1 = computeCrossTerm shape U1.u z1 z2 ∧
    res.2 = Lurk.Vesta.commitBlindedAffine ck res.1 rT := by
  unfold commitT
  by_cases hzero : (U1.u == PallasFp.zero && U1.x.all (· == PallasFp.zero) &&
      W1.W.all (· == PallasFp.zero)) = true
  · simp only [hzero, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hzero
    obtain ⟨⟨hu, hX⟩, hW⟩ := hzero
    have hu0 : U1.u = 0 := hu
    have hz1 : ∀ j (hj : j < (R1CSShape.assembleRelaxed W1.W U1.u U1.x).size),
        (R1CSShape.assembleRelaxed W1.W U1.u U1.x)[j] = 0 :=
      assembleRelaxed_all_zero_of hu0
        ((array_all_beq_zero_iff U1.x).mp hX)
        ((array_all_beq_zero_iff W1.W).mp hW)
    have hT : Array.replicate shape.numCons PallasFp.zero =
        computeCrossTerm shape U1.u (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
          (R1CSShape.assemble W2.W U2.x) := by
      rw [hu0] at hz1 ⊢
      exact (computeCrossTerm_zero_left shape (R1CSShape.assemble W2.W U2.x) hz1).symm
    have hAllZero : (Array.replicate shape.numCons PallasFp.zero).all (· == PallasFp.zero) = true :=
      (array_all_beq_zero_iff _).mpr fun _ _ => by rw [Array.getElem_replicate]; rfl
    have hComm := (commitBlindedAffine_all_zero hPed rT (by simpa using hck) hAllZero).symm
    exact ⟨hT, hComm⟩
  · simp only [hzero]
    exact ⟨computeCrossTermFast_eq shape U1.u _ _, rfl⟩

/-- `Vesta.commitTChecked` succeeds iff all shape/key/length checks pass, agreeing with `commitT`. -/
theorem commitTChecked_eq_ok_iff (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness PallasFp)
    (U2 : R1CSInstance) (W2 : R1CSWitness PallasFp) (rT : PallasFp)
    (res : Array PallasFp × Lurk.Vesta.Affine) :
    commitTChecked shape ck U1 W1 U2 W2 rT = .ok res ↔
      shape.isWellFormed = true ∧ shape.numCons ≤ ck.gens.size ∧
      W1.W.size = shape.numAux ∧ W2.W.size = shape.numAux ∧
      U1.x.size = shape.numPub ∧ U2.x.size = shape.numPub ∧
      res = commitT shape ck U1 W1 U2 W2 rT := by
  unfold commitTChecked commitT
  cases hwf : shape.isWellFormed
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and,
      throw, throwThe, MonadExceptOf.throw, except_error_bind, reduceCtorEq]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hck : shape.numCons ≤ ck.gens.size
    · have hckf : ¬ shape.numCons > ck.gens.size := by omega
      simp only [hckf, ↓reduceIte, hck, true_and]
      by_cases hW1 : W1.W.size = shape.numAux
      · simp only [hW1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
        by_cases hW2 : W2.W.size = shape.numAux
        · simp only [hW2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
          by_cases hX1 : U1.x.size = shape.numPub
          · simp only [hX1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
            by_cases hX2 : U2.x.size = shape.numPub
            · simp only [hX2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
              split_ifs
              · simp only [pure, Except.pure, Except.ok.injEq]
                exact eq_comm
              · have hTsz : (computeCrossTermFast shape U1.u
                    (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
                    (R1CSShape.assemble W2.W U2.x)).size ≤ ck.gens.size := by
                  rw [computeCrossTermFast_eq, computeCrossTerm_size]; exact hck
                have hok := (commitBlindedAffineChecked_eq_ok_iff ck
                  (computeCrossTermFast shape U1.u (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
                    (R1CSShape.assemble W2.W U2.x)) rT
                  (Lurk.Vesta.commitBlindedAffine ck
                    (computeCrossTermFast shape U1.u (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
                      (R1CSShape.assemble W2.W U2.x)) rT)).mpr ⟨hTsz, rfl⟩
                rw [hok]
                simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
                exact eq_comm
            · simp only [bne_iff_ne.mpr hX2, ↓reduceIte, hX2, false_and,
                throw, throwThe, MonadExceptOf.throw, except_error_bind, reduceCtorEq]
          · simp only [bne_iff_ne.mpr hX1, ↓reduceIte, hX1, false_and,
              throw, throwThe, MonadExceptOf.throw, except_error_bind, reduceCtorEq]
        · simp only [bne_iff_ne.mpr hW2, ↓reduceIte, hW2, false_and,
            throw, throwThe, MonadExceptOf.throw, except_error_bind, reduceCtorEq]
      · simp only [bne_iff_ne.mpr hW1, ↓reduceIte, hW1, false_and,
          throw, throwThe, MonadExceptOf.throw, except_error_bind, reduceCtorEq]
    · have hckt : shape.numCons > ck.gens.size := by omega
      simp only [hckt, ↓reduceIte, hck, false_and,
        throw, throwThe, MonadExceptOf.throw, except_error_bind, reduceCtorEq]

/-- Full algebraic + commitment specification of `Vesta.isSat`. -/
theorem isSat_eq_true_iff (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (inst : R1CSInstance) (wit : R1CSWitness PallasFp) :
    isSat shape ck inst wit = true ↔
      shape.numAux ≤ ck.gens.size ∧
      shape.SatConstraints wit.W inst.x ∧
      inst.commW = Lurk.Vesta.commitBlindedAffine ck wit.W wit.rW := by
  unfold isSat
  by_cases hpre : (shape.numAux ≤ ck.gens.size && shape.isWellFormed &&
      wit.W.size == shape.numAux && inst.x.size == shape.numPub) = true
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hget : (Task.spawn fun _ => isSatConstraintsFast shape wit.W inst.x).get =
        isSatConstraintsFast shape wit.W inst.x := rfl
    rw [hget, isSatConstraintsFast_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre ⊢
    rw [isSatConstraints_eq_true_iff]
    tauto
  · have hpref : (!(shape.numAux ≤ ck.gens.size && shape.isWellFormed &&
        wit.W.size == shape.numAux && inst.x.size == shape.numPub)) = true := by
      cases h : (shape.numAux ≤ ck.gens.size && shape.isWellFormed &&
        wit.W.size == shape.numAux && inst.x.size == shape.numPub) <;> simp_all
    rw [ite_eq_left_of_eq_true _ _ (eq_true hpref)]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hck, ⟨hwf, hW, hX, _⟩, _⟩
    apply hpre
    simp [hck, hwf, hW, hX]

/-- Full algebraic + commitment specification of `Vesta.isSatRelaxed` (including its zero-`E`
fast path under `PedersenHomomorphic ck`). -/
theorem isSatRelaxed_eq_true_iff {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (inst : RelaxedR1CSInstance) (wit : RelaxedR1CSWitness PallasFp) :
    isSatRelaxed shape ck inst wit = true ↔
      shape.minGenerators ≤ ck.gens.size ∧
      shape.SatRelaxedConstraints wit.W wit.E inst.u inst.x ∧
      inst.commW = Lurk.Vesta.commitBlindedAffine ck wit.W wit.rW ∧
      inst.commE = Lurk.Vesta.commitBlindedAffine ck wit.E wit.rE := by
  unfold isSatRelaxed
  by_cases hpre : (shape.minGenerators ≤ ck.gens.size && shape.isWellFormed &&
      wit.W.size == shape.numAux && wit.E.size == shape.numCons &&
      inst.x.size == shape.numPub) = true
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hpre' : shape.minGenerators ≤ ck.gens.size ∧ shape.isWellFormed = true ∧
        wit.W.size = shape.numAux ∧ wit.E.size = shape.numCons ∧ inst.x.size = shape.numPub := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre
      tauto
    have hE_le : wit.E.size ≤ ck.gens.size := by
      have hm : shape.numCons ≤ shape.minGenerators := Nat.le_max_right _ _
      omega
    have hcommE :
        (if wit.E.all (· == PallasFp.zero) = true then (ck.h.scalarMul wit.rE).toAffine
         else Lurk.Vesta.commitBlindedAffine ck wit.E wit.rE) =
        Lurk.Vesta.commitBlindedAffine ck wit.E wit.rE := by
      by_cases hz : wit.E.all (· == PallasFp.zero) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
        exact (commitBlindedAffine_all_zero hPed wit.rE hE_le hz).symm
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
    have hget1 : (Task.spawn fun _ => isSatRelaxedConstraintsFast shape wit.W wit.E inst.u inst.x).get =
        isSatRelaxedConstraintsFast shape wit.W wit.E inst.u inst.x := rfl
    have hget2 : (Task.spawn fun _ => inst.commW == Lurk.Vesta.commitBlindedAffine ck wit.W wit.rW).get =
        (inst.commW == Lurk.Vesta.commitBlindedAffine ck wit.W wit.rW) := rfl
    rw [hget1, hget2, hcommE, isSatRelaxedConstraintsFast_eq]
    simp only [Bool.and_eq_true, beq_iff_eq]
    rw [isSatRelaxedConstraints_eq_true_iff]
    tauto
  · have hpref : (!(shape.minGenerators ≤ ck.gens.size && shape.isWellFormed &&
        wit.W.size == shape.numAux && wit.E.size == shape.numCons &&
        inst.x.size == shape.numPub)) = true := by
      cases h : (shape.minGenerators ≤ ck.gens.size && shape.isWellFormed &&
        wit.W.size == shape.numAux && wit.E.size == shape.numCons &&
        inst.x.size == shape.numPub) <;> simp_all
    rw [ite_eq_left_of_eq_true _ _ (eq_true hpref)]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hck, ⟨hwf, hW, hE, hX, _⟩, _, _⟩
    apply hpre
    simp [hck, hwf, hW, hE, hX]

/-- `Vesta.RelaxedR1CSInstance.default` and `RelaxedR1CSWitness.default` satisfy `Vesta.isSatRelaxed`. -/
theorem isSatRelaxed_default {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size) :
    isSatRelaxed shape ck (RelaxedR1CSInstance.default shape.numPub)
      (RelaxedR1CSWitness.default shape) = true := by
  rw [isSatRelaxed_eq_true_iff hPed]
  have hAux : shape.numAux ≤ ck.gens.size := le_trans (Nat.le_max_left _ _) hck
  have hCons : shape.numCons ≤ ck.gens.size := le_trans (Nat.le_max_right _ _) hck
  refine ⟨hck, satRelaxedConstraints_default shape hwf, ?_, ?_⟩
  · exact (commitBlindedAffine_replicate_zero_zero hPed hAux).symm
  · exact (commitBlindedAffine_replicate_zero_zero hPed hCons).symm

/-- Lifting a satisfying standard Vesta R1CS pair via `fromR1CS` satisfies `Vesta.isSatRelaxed`. -/
theorem isSatRelaxed_fromR1CS {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    {inst : R1CSInstance} {wit : R1CSWitness PallasFp}
    (hck : shape.minGenerators ≤ ck.gens.size)
    (hsat : isSat shape ck inst wit = true) :
    isSatRelaxed shape ck (RelaxedR1CSInstance.fromR1CS inst)
      (RelaxedR1CSWitness.fromR1CS shape wit) = true := by
  rw [isSat_eq_true_iff] at hsat
  rw [isSatRelaxed_eq_true_iff hPed]
  have hCons : shape.numCons ≤ ck.gens.size := le_trans (Nat.le_max_right _ _) hck
  refine ⟨hck, (satRelaxedConstraints_fromR1CS_iff shape wit.W inst.x).mp hsat.2.1, hsat.2.2, ?_⟩
  exact (commitBlindedAffine_replicate_zero_zero hPed hCons).symm

/-- **Commitment-homomorphism preservation under `Vesta.RelaxedR1CSInstance.fold` and
`RelaxedR1CSWitness.fold`**: if `U1`, `u2`, and `commT` are valid blinded Pedersen commitments to
`W1`, `W2`, and `T`, then `U1.fold u2 commT r` commits to `W1.fold W2 T rT r`. -/
theorem fold_preserves_commitments {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck)
    {U1 : RelaxedR1CSInstance} {W1 : RelaxedR1CSWitness PallasFp}
    {u2 : R1CSInstance} {W2 : R1CSWitness PallasFp}
    {T : Array PallasFp} {commT : Lurk.Vesta.Affine} {rT r : PallasFp}
    (hW : W1.W.size = W2.W.size) (hE : W1.E.size = T.size)
    (hWle : W1.W.size ≤ ck.gens.size) (hEle : W1.E.size ≤ ck.gens.size)
    (hcW1 : U1.commW = Lurk.Vesta.commitBlindedAffine ck W1.W W1.rW)
    (hcE1 : U1.commE = Lurk.Vesta.commitBlindedAffine ck W1.E W1.rE)
    (hcW2 : u2.commW = Lurk.Vesta.commitBlindedAffine ck W2.W W2.rW)
    (hcT : commT = Lurk.Vesta.commitBlindedAffine ck T rT) :
    let U' := U1.fold u2 commT r
    let W' := W1.fold W2 T rT r
    U'.commW = Lurk.Vesta.commitBlindedAffine ck W'.W W'.rW ∧
    U'.commE = Lurk.Vesta.commitBlindedAffine ck W'.E W'.rE := by
  have hW2le : W2.W.size ≤ ck.gens.size := hW ▸ hWle
  have hTle : T.size ≤ ck.gens.size := hE ▸ hEle
  have hW'le : (vecAddScaled W1.W W2.W r).size ≤ ck.gens.size := by
    rw [vecAddScaled_size, ← hW, max_self]; exact hWle
  have hE'le : (vecAddScaled W1.E T r).size ≤ ck.gens.size := by
    rw [vecAddScaled_size, ← hE, max_self]; exact hEle
  have hpW1 : U1.commW.isOnCurve = true := hcW1 ▸ hPed.commitBlindedAffine_isOnCurve W1.W W1.rW hWle
  have hpW2 : u2.commW.isOnCurve = true := hcW2 ▸ hPed.commitBlindedAffine_isOnCurve W2.W W2.rW hW2le
  have hpE1 : U1.commE.isOnCurve = true := hcE1 ▸ hPed.commitBlindedAffine_isOnCurve W1.E W1.rE hEle
  have hpT : commT.isOnCurve = true := hcT ▸ hPed.commitBlindedAffine_isOnCurve T rT hTle
  obtain ⟨honW', honE', hmathW', hmathE'⟩ :=
    hPed.foldPair_spec U1.commW u2.commW U1.commE commT r hpW1 hpW2 hpE1 hpT
  dsimp only [RelaxedR1CSInstance.fold]
  rw [RelaxedR1CSWitness.fold_eq]
  refine ⟨?_, ?_⟩
  · apply toMathlib_injective honW' (hPed.commitBlindedAffine_isOnCurve _ _ hW'le)
    rw [hmathW', hcW1, hcW2, commitBlindedAffine_vecAddScaled_toMathlib hPed W1.rW W2.rW r hW hWle]
  · apply toMathlib_injective honE' (hPed.commitBlindedAffine_isOnCurve _ _ hE'le)
    rw [hmathE', hcE1, hcT, commitBlindedAffine_vecAddScaled_toMathlib hPed W1.rE rT r hE hEle]

/-- Direct folding homomorphism on `commitRelaxedWitness` and `commitWitness`. -/
theorem fold_commitRelaxedWitness_commitWitness {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck)
    (W1 : RelaxedR1CSWitness PallasFp) (u1 : PallasFp) (X1 : Array PallasFp)
    (W2 : R1CSWitness PallasFp) (X2 : Array PallasFp)
    (T : Array PallasFp) (rT r : PallasFp)
    (hW : W1.W.size = W2.W.size) (hE : W1.E.size = T.size)
    (hWle : W1.W.size ≤ ck.gens.size) (hEle : W1.E.size ≤ ck.gens.size) :
    (commitRelaxedWitness ck W1 u1 X1).fold (commitWitness ck W2 X2)
        (Lurk.Vesta.commitBlindedAffine ck T rT) r =
      commitRelaxedWitness ck (W1.fold W2 T rT r) (u1 + r) (vecAddScaled X1 X2 r) := by
  have ⟨hcW, hcE⟩ := fold_preserves_commitments hPed
    (U1 := commitRelaxedWitness ck W1 u1 X1) (W1 := W1)
    (u2 := commitWitness ck W2 X2) (W2 := W2)
    (T := T) (commT := Lurk.Vesta.commitBlindedAffine ck T rT) (rT := rT) (r := r)
    hW hE hWle hEle rfl rfl rfl rfl
  cases hLHS : (commitRelaxedWitness ck W1 u1 X1).fold (commitWitness ck W2 X2)
      (Lurk.Vesta.commitBlindedAffine ck T rT) r with
  | mk cW cE u x =>
      have hcW' : cW = Lurk.Vesta.commitBlindedAffine ck (W1.fold W2 T rT r).W (W1.fold W2 T rT r).rW := by
        simpa [hLHS] using hcW
      have hcE' : cE = Lurk.Vesta.commitBlindedAffine ck (W1.fold W2 T rT r).E (W1.fold W2 T rT r).rE := by
        simpa [hLHS] using hcE
      have hu' : u = u1 + r := by
        have := congrArg RelaxedR1CSInstance.u hLHS; simpa [RelaxedR1CSInstance.fold, commitRelaxedWitness] using this.symm
      have hx' : x = vecAddScaled X1 X2 r := by
        have := congrArg RelaxedR1CSInstance.x hLHS; simpa [RelaxedR1CSInstance.fold, commitRelaxedWitness, commitWitness] using this.symm
      subst hcW'; subst hcE'; subst hu'; subst hx'
      rfl

/-- **Full Vesta folding completeness (constraints + commitments + checked entrypoints)**:
if `(U1, W1)` satisfies `Vesta.isSatRelaxed` and `(u2, W2)` satisfies `Vesta.isSat`, and
`(T, commT) = Vesta.commitT shape ck U1 W1 u2 W2 rT`, then for ANY scalar `r : PallasFp`:
1. `Vesta.commitTChecked` succeeds and agrees with `commitT`,
2. `RelaxedR1CSInstance.foldChecked` and `RelaxedR1CSWitness.foldChecked` succeed and agree,
3. `(U1.fold u2 commT r, W1.fold W2 T rT r)` satisfies `Vesta.isSatRelaxed`. -/
theorem isSatRelaxed_fold {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    {U1 : RelaxedR1CSInstance} {W1 : RelaxedR1CSWitness PallasFp}
    {u2 : R1CSInstance} {W2 : R1CSWitness PallasFp}
    (h1 : isSatRelaxed shape ck U1 W1 = true)
    (h2 : isSat shape ck u2 W2 = true)
    (rT r : PallasFp) :
    let (T, commT) := commitT shape ck U1 W1 u2 W2 rT
    commitTChecked shape ck U1 W1 u2 W2 rT = .ok (T, commT) ∧
    U1.foldChecked u2 commT r = .ok (U1.fold u2 commT r) ∧
    W1.foldChecked W2 T rT r = .ok (W1.fold W2 T rT r) ∧
    isSatRelaxed shape ck (U1.fold u2 commT r) (W1.fold W2 T rT r) = true := by
  rw [isSatRelaxed_eq_true_iff hPed] at h1
  rw [isSat_eq_true_iff] at h2
  obtain ⟨hck, hsat1, hcW1, hcE1⟩ := h1
  obtain ⟨_, hsat2, hcW2⟩ := h2
  have ⟨hwf, hW1, hE1, hX1, _⟩ := hsat1
  have ⟨_, hW2, hX2, _⟩ := hsat2
  have hAux : shape.numAux ≤ ck.gens.size := le_trans (Nat.le_max_left _ _) hck
  have hCons : shape.numCons ≤ ck.gens.size := le_trans (Nat.le_max_right _ _) hck
  have hTspec := commitT_eq_spec hPed shape U1 W1 u2 W2 rT hCons
  dsimp only
  set T := (commitT shape ck U1 W1 u2 W2 rT).1
  set commT := (commitT shape ck U1 W1 u2 W2 rT).2
  have hT_eq : T = computeCrossTerm shape U1.u (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
      (R1CSShape.assemble W2.W u2.x) := hTspec.1
  have hcommT_eq : commT = Lurk.Vesta.commitBlindedAffine ck T rT := hTspec.2
  have hT_sz : T.size = shape.numCons := by rw [hT_eq, computeCrossTerm_size]
  have hW : W1.W.size = W2.W.size := hW1.trans hW2.symm
  have hE : W1.E.size = T.size := hE1.trans hT_sz.symm
  have hX : U1.x.size = u2.x.size := hX1.trans hX2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (commitTChecked_eq_ok_iff ..).mpr ⟨hwf, hCons, hW1, hW2, hX1, hX2, rfl⟩
  · exact (RelaxedR1CSInstance.foldChecked_eq_ok_iff ..).mpr ⟨hX, rfl⟩
  · exact (RelaxedR1CSWitness.foldChecked_eq_ok_iff ..).mpr ⟨hW, hE, rfl⟩
  · rw [isSatRelaxed_eq_true_iff hPed]
    have hcomms := fold_preserves_commitments hPed (r := r) hW hE (hW1 ▸ hAux) (hE1 ▸ hCons)
      hcW1 hcE1 hcW2 hcommT_eq
    refine ⟨hck, ?_, hcomms.1, hcomms.2⟩
    rw [RelaxedR1CSWitness.fold_eq]
    dsimp only [RelaxedR1CSInstance.fold]
    rw [hT_eq]
    exact satRelaxedConstraints_fold shape hsat1 hsat2 r

/-- **Full committed 3-challenge Vandermonde extraction soundness on Vesta**:
given 3 pairwise distinct challenges `r1, r2, r3 : PallasFp` for which the folded pair
`(U1.fold u2 commT r_k, W1.fold W2 T rT r_k)` satisfies `Vesta.isSatRelaxed` (with on-curve
instance commitments and well-sized vectors), extracts:
1. `Vesta.isSatRelaxed shape ck U1 W1 = true`,
2. `Vesta.isSat shape ck u2 W2 = true`,
3. `T = computeCrossTerm shape U1.u (assembleRelaxed W1.W U1.u U1.x) (assemble W2.W u2.x)`,
4. `commT = Lurk.Vesta.commitBlindedAffine ck T rT`. -/
theorem extract_of_three_challenges {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    {U1 : RelaxedR1CSInstance} {W1 : RelaxedR1CSWitness PallasFp}
    {u2 : R1CSInstance} {W2 : R1CSWitness PallasFp}
    {T : Array PallasFp} {commT : Lurk.Vesta.Affine} {rT r1 r2 r3 : PallasFp}
    (hpW1 : U1.commW.isOnCurve = true) (hpE1 : U1.commE.isOnCurve = true)
    (hpW2 : u2.commW.isOnCurve = true) (hpT : commT.isOnCurve = true)
    (hW1 : W1.W.size = shape.numAux) (hW2 : W2.W.size = shape.numAux)
    (hE1 : W1.E.size = shape.numCons) (hT : T.size = shape.numCons)
    (hX1 : U1.x.size = shape.numPub) (hX2 : u2.x.size = shape.numPub)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (hsat1 : isSatRelaxed shape ck (U1.fold u2 commT r1) (W1.fold W2 T rT r1) = true)
    (hsat2 : isSatRelaxed shape ck (U1.fold u2 commT r2) (W1.fold W2 T rT r2) = true)
    (hsat3 : isSatRelaxed shape ck (U1.fold u2 commT r3) (W1.fold W2 T rT r3) = true) :
    isSatRelaxed shape ck U1 W1 = true ∧
    isSat shape ck u2 W2 = true ∧
    T = computeCrossTerm shape U1.u (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
          (R1CSShape.assemble W2.W u2.x) ∧
    commT = Lurk.Vesta.commitBlindedAffine ck T rT := by
  rw [isSatRelaxed_eq_true_iff hPed] at hsat1 hsat2 hsat3
  obtain ⟨hck, hc1, hcommW1, hcommE1⟩ := hsat1
  obtain ⟨_, hc2, hcommW2, hcommE2⟩ := hsat2
  obtain ⟨_, hc3, _, _⟩ := hsat3
  rw [RelaxedR1CSWitness.fold_eq] at hc1 hc2 hc3 hcommW1 hcommE1 hcommW2 hcommE2
  dsimp only [RelaxedR1CSInstance.fold] at hc1 hc2 hc3
  obtain ⟨hSat1, hSat2, hTeq⟩ := Lurk.Nova.extract_of_three_challenges shape
    hW1 hW2 hE1 hT hX1 hX2 h12 h13 h23 hc1 hc2 hc3
  have hAux : shape.numAux ≤ ck.gens.size := le_trans (Nat.le_max_left _ _) hck
  have hCons : shape.numCons ≤ ck.gens.size := le_trans (Nat.le_max_right _ _) hck
  have hW : W1.W.size = W2.W.size := hW1.trans hW2.symm
  have hE : W1.E.size = T.size := hE1.trans hT.symm
  obtain ⟨_, _, hmathW1, hmathE1⟩ := hPed.foldPair_spec U1.commW u2.commW U1.commE commT r1 hpW1 hpW2 hpE1 hpT
  obtain ⟨_, _, hmathW2, hmathE2⟩ := hPed.foldPair_spec U1.commW u2.commW U1.commE commT r2 hpW1 hpW2 hpE1 hpT
  have hW_eq1 : toMathlib U1.commW + r1.toNat • toMathlib u2.commW =
      toMathlib (Lurk.Vesta.commitBlindedAffine ck W1.W W1.rW) +
        r1.toNat • toMathlib (Lurk.Vesta.commitBlindedAffine ck W2.W W2.rW) := by
    rw [← hmathW1, ← commitBlindedAffine_vecAddScaled_toMathlib hPed W1.rW W2.rW r1 hW (hW1 ▸ hAux)]
    exact congrArg toMathlib hcommW1
  have hW_eq2 : toMathlib U1.commW + r2.toNat • toMathlib u2.commW =
      toMathlib (Lurk.Vesta.commitBlindedAffine ck W1.W W1.rW) +
        r2.toNat • toMathlib (Lurk.Vesta.commitBlindedAffine ck W2.W W2.rW) := by
    rw [← hmathW2, ← commitBlindedAffine_vecAddScaled_toMathlib hPed W1.rW W2.rW r2 hW (hW1 ▸ hAux)]
    exact congrArg toMathlib hcommW2
  have hE_eq1 : toMathlib U1.commE + r1.toNat • toMathlib commT =
      toMathlib (Lurk.Vesta.commitBlindedAffine ck W1.E W1.rE) +
        r1.toNat • toMathlib (Lurk.Vesta.commitBlindedAffine ck T rT) := by
    rw [← hmathE1, ← commitBlindedAffine_vecAddScaled_toMathlib hPed W1.rE rT r1 hE (hE1 ▸ hCons)]
    exact congrArg toMathlib hcommE1
  have hE_eq2 : toMathlib U1.commE + r2.toNat • toMathlib commT =
      toMathlib (Lurk.Vesta.commitBlindedAffine ck W1.E W1.rE) +
        r2.toNat • toMathlib (Lurk.Vesta.commitBlindedAffine ck T rT) := by
    rw [← hmathE2, ← commitBlindedAffine_vecAddScaled_toMathlib hPed W1.rE rT r2 hE (hE1 ▸ hCons)]
    exact congrArg toMathlib hcommE2
  obtain ⟨hmW1, hmW2⟩ := pedersen_extract_two_challenges (F := PallasFp) hPed.order_dvd h12 hW_eq1 hW_eq2
  obtain ⟨hmE1, hmT⟩ := pedersen_extract_two_challenges (F := PallasFp) hPed.order_dvd h12 hE_eq1 hE_eq2
  have hcW1 : U1.commW = Lurk.Vesta.commitBlindedAffine ck W1.W W1.rW :=
    toMathlib_injective hpW1 (hPed.commitBlindedAffine_isOnCurve W1.W W1.rW (hW1 ▸ hAux)) hmW1
  have hcW2 : u2.commW = Lurk.Vesta.commitBlindedAffine ck W2.W W2.rW :=
    toMathlib_injective hpW2 (hPed.commitBlindedAffine_isOnCurve W2.W W2.rW (hW2 ▸ hAux)) hmW2
  have hcE1 : U1.commE = Lurk.Vesta.commitBlindedAffine ck W1.E W1.rE :=
    toMathlib_injective hpE1 (hPed.commitBlindedAffine_isOnCurve W1.E W1.rE (hE1 ▸ hCons)) hmE1
  have hcT : commT = Lurk.Vesta.commitBlindedAffine ck T rT :=
    toMathlib_injective hpT (hPed.commitBlindedAffine_isOnCurve T rT (hT ▸ hCons)) hmT
  refine ⟨(isSatRelaxed_eq_true_iff hPed ..).mpr ⟨hck, hSat1, hcW1, hcE1⟩,
    (isSat_eq_true_iff ..).mpr ⟨hAux, hSat2, hcW2⟩, hTeq, hcT⟩

end Vesta

/-! ## Section 5: Padded Satisfaction Predicates (`AUD-40`) & `U_slack` Non-Vacuity

Spartan + ZK-IPA opens length-`shape.ipaKeySize` Pedersen commitments (`K = 2^k ≥ max numAux numCons`),
leaving slack generators `ck.gens[numAux..K)` unconstrained by the R1CS matrices (mirroring
`microsoft/Nova`'s `S.pad()`). The predicates `Pallas/Vesta.isSatPadded` and
`Pallas/Vesta.isSatRelaxedPadded` formalize length-`ipaKeySize` commitment openings paired with
`SatConstraints` / `SatRelaxedConstraints` on the `extract 0 shape.numAux` and
`extract 0 shape.numCons` prefixes. -/

section PaddedSatisfaction

private theorem nextPow2_ge_r1cs (n : Nat) : n ≤ nextPow2 n := by
  unfold nextPow2
  split_ifs with h
  · exact h
  · have hlt : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by decide) (n - 1)
    omega

/-- `shape.numAux ≤ shape.ipaKeySize` unconditionally. -/
theorem R1CSShape.numAux_le_ipaKeySize {F : Type} (shape : R1CSShape F) :
    shape.numAux ≤ shape.ipaKeySize := by
  unfold R1CSShape.ipaKeySize R1CSShape.paddedVarsHalf
  exact le_trans (le_trans (le_max_left _ _) (nextPow2_ge_r1cs _)) (le_max_right _ _)

/-- `shape.numCons ≤ shape.ipaKeySize` unconditionally. -/
theorem R1CSShape.numCons_le_ipaKeySize {F : Type} (shape : R1CSShape F) :
    shape.numCons ≤ shape.ipaKeySize := by
  unfold R1CSShape.ipaKeySize R1CSShape.paddedCons
  exact le_trans (le_trans (le_max_left _ _) (nextPow2_ge_r1cs _)) (le_max_left _ _)

/-- `shape.minGenerators ≤ shape.ipaKeySize` unconditionally. -/
theorem R1CSShape.minGenerators_le_ipaKeySize {F : Type} (shape : R1CSShape F) :
    shape.minGenerators ≤ shape.ipaKeySize :=
  max_le shape.numAux_le_ipaKeySize shape.numCons_le_ipaKeySize

/-- `vecAddScaled` commutes with taking a prefix `extract 0 n` when both inputs have size `≥ n`. -/
theorem vecAddScaled_extract_zero {F : Type} [FieldModel F] (a b : Array F) (r : F) {n : Nat}
    (ha : n ≤ a.size) (hb : n ≤ b.size) :
    (vecAddScaled a b r).extract 0 n = vecAddScaled (a.extract 0 n) (b.extract 0 n) r := by
  have hszL : ((vecAddScaled a b r).extract 0 n).size = n := by
    simp only [Array.size_extract, vecAddScaled_size]; omega
  have hszR : (vecAddScaled (a.extract 0 n) (b.extract 0 n) r).size = n := by
    simp only [vecAddScaled_size, Array.size_extract]; omega
  apply Array.ext
  · rw [hszL, hszR]
  · intro i hi1 hi2
    have hi : i < n := hszL ▸ hi1
    rw [Array.getElem_extract, vecAddScaled_getElem, vecAddScaled_getElem]
    simp only [Nat.zero_add]
    rw [getD_of_lt a 0 (by omega), getD_of_lt b 0 (by omega),
      getD_of_lt (a.extract 0 n) 0 (by simp only [Array.size_extract]; omega),
      getD_of_lt (b.extract 0 n) 0 (by simp only [Array.size_extract]; omega),
      Array.getElem_extract, Array.getElem_extract]
    simp only [Nat.zero_add]

private theorem extract_append_replicate_zero {F : Type} [Zero F] (v : Array F) (pad : Nat) :
    (v ++ Array.replicate pad (0 : F)).extract 0 v.size = v := by
  apply Array.ext
  · simp only [Array.size_extract, Array.size_append, Array.size_replicate]; omega
  · intro i hi1 hi2
    rw [Array.getElem_extract]
    simp only [Nat.zero_add]
    rw [Array.getElem_append_left hi2]

private theorem sum_range_append_replicate_zero {F G : Type} [FieldModel F] [AddCommMonoid G]
    (gen : Nat → G) (v : Array F) (pad : Nat) :
    ∑ i ∈ Finset.range (v ++ Array.replicate pad (0 : F)).size,
      (FieldModel.toNat ((v ++ Array.replicate pad (0 : F)).getD i 0)) • gen i =
    ∑ i ∈ Finset.range v.size, (FieldModel.toNat (v.getD i 0)) • gen i := by
  rw [Array.size_append, Array.size_replicate, Finset.sum_range_add]
  have hhead :
      ∑ i ∈ Finset.range v.size,
        (FieldModel.toNat ((v ++ Array.replicate pad (0 : F)).getD i 0)) • gen i =
      ∑ i ∈ Finset.range v.size, (FieldModel.toNat (v.getD i 0)) • gen i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiv : i < v.size := Finset.mem_range.mp hi
    rw [getD_of_lt _ 0 (by simp only [Array.size_append, Array.size_replicate]; omega),
      getD_of_lt v 0 hiv, Array.getElem_append_left hiv]
  have htail :
      ∑ i ∈ Finset.range pad,
        (FieldModel.toNat ((v ++ Array.replicate pad (0 : F)).getD (v.size + i) 0)) •
          gen (v.size + i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hip : i < pad := Finset.mem_range.mp hi
    rw [getD_of_lt _ 0 (by simp only [Array.size_append, Array.size_replicate]; omega),
      Array.getElem_append_right (Nat.le_add_right _ _)]
    have hsub : v.size + i - v.size = i := by omega
    simp only [hsub, Array.getElem_replicate, FieldModel.toNat_zero, zero_smul]
  rw [hhead, htail, add_zero]

private theorem sum_range_single_one {F G : Type} [FieldModel F] [AddCommMonoid G]
    (gen : Nat → G) (n k : Nat) (hk : k < n) :
    let w : Array F := (Array.replicate n (0 : F)).set k 1 (by simp [hk])
    ∑ i ∈ Finset.range w.size, (FieldModel.toNat (w.getD i 0)) • gen i = gen k := by
  intro w
  have hwsz : w.size = n := by simp [w]
  rw [hwsz, Finset.sum_eq_single k]
  · rw [getD_of_lt w 0 (hwsz.symm ▸ hk)]
    simp only [w, Array.getElem_set_self, FieldModel.toNat_one, one_smul]
  · intro i hi hne
    have hin : i < n := Finset.mem_range.mp hi
    rw [getD_of_lt w 0 (hwsz.symm ▸ hin)]
    dsimp only [w]
    rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (Ne.symm hne),
      Array.getElem_replicate, FieldModel.toNat_zero, zero_smul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hk) hnot

namespace Pallas

/-- Padded standard R1CS satisfaction on Pallas (`AUD-40`): length-`shape.ipaKeySize` Pedersen
opening `wit.W` whose `extract 0 shape.numAux` prefix satisfies `shape.SatConstraints`. -/
def isSatPadded (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (inst : R1CSInstance) (wit : R1CSWitness VestaFp) : Prop :=
  shape.ipaKeySize ≤ ck.gens.size ∧
  wit.W.size = shape.ipaKeySize ∧
  shape.SatConstraints (wit.W.extract 0 shape.numAux) inst.x ∧
  inst.commW = Lurk.Pallas.commitBlindedAffine ck wit.W wit.rW

/-- Padded relaxed R1CS satisfaction on Pallas (`AUD-40`): length-`shape.ipaKeySize` Pedersen
openings `(wit.W, wit.E)` whose `extract 0 shape.numAux` and `extract 0 shape.numCons` prefixes
satisfy `shape.SatRelaxedConstraints`. -/
def isSatRelaxedPadded (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (inst : RelaxedR1CSInstance) (wit : RelaxedR1CSWitness VestaFp) : Prop :=
  shape.ipaKeySize ≤ ck.gens.size ∧
  wit.W.size = shape.ipaKeySize ∧
  wit.E.size = shape.ipaKeySize ∧
  shape.SatRelaxedConstraints (wit.W.extract 0 shape.numAux) (wit.E.extract 0 shape.numCons)
    inst.u inst.x ∧
  inst.commW = Lurk.Pallas.commitBlindedAffine ck wit.W wit.rW ∧
  inst.commE = Lurk.Pallas.commitBlindedAffine ck wit.E wit.rE

/-- Appending trailing zeros preserves `Lurk.Pallas.commitBlindedAffine`. -/
theorem commitBlindedAffine_append_replicate_zero {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (v : Array VestaFp) (pad : Nat) (r : VestaFp)
    (hle : v.size + pad ≤ ck.gens.size) :
    Lurk.Pallas.commitBlindedAffine ck (v ++ Array.replicate pad 0) r =
      Lurk.Pallas.commitBlindedAffine ck v r := by
  have hsz : (v ++ Array.replicate pad 0).size ≤ ck.gens.size := by
    simp only [Array.size_append, Array.size_replicate]; exact hle
  have hvck : v.size ≤ ck.gens.size := le_trans (Nat.le_add_right _ _) hle
  apply toMathlib_injective (hPed.commitBlindedAffine_isOnCurve _ r hsz)
    (hPed.commitBlindedAffine_isOnCurve v r hvck)
  rw [hPed.commitBlindedAffine_toMathlib _ r hsz, hPed.commitBlindedAffine_toMathlib v r hvck]
  have hsum := sum_range_append_replicate_zero (F := VestaFp)
    (fun i => toMathlib (ck.gens.getD i Lurk.Pallas.Affine.inf)) v pad
  exact congrArg (· + r.toNat • toMathlib ck.h) hsum

/-- Any unpadded satisfying Pallas R1CS witness lifts to a padded witness of length
`shape.ipaKeySize` by appending trailing zeros. -/
theorem isSat_to_isSatPadded {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (hck : shape.ipaKeySize ≤ ck.gens.size)
    {inst : R1CSInstance} {wit : R1CSWitness VestaFp}
    (hsat : isSat shape ck inst wit = true) :
    isSatPadded shape ck inst
      { W := wit.W ++ Array.replicate (shape.ipaKeySize - wit.W.size) 0, rW := wit.rW } := by
  obtain ⟨_, hsatC, hcw⟩ := (isSat_eq_true_iff shape ck inst wit).mp hsat
  have hW : wit.W.size = shape.numAux := hsatC.2.1
  have hWle : wit.W.size ≤ shape.ipaKeySize := hW ▸ shape.numAux_le_ipaKeySize
  have hsz : (wit.W ++ Array.replicate (shape.ipaKeySize - wit.W.size) 0).size = shape.ipaKeySize := by
    simp only [Array.size_append, Array.size_replicate]; omega
  refine ⟨hck, hsz, ?_, ?_⟩
  · rw [← hW, extract_append_replicate_zero]
    exact hsatC
  · rw [commitBlindedAffine_append_replicate_zero hPed wit.W (shape.ipaKeySize - wit.W.size) wit.rW
      (by omega)]
    exact hcw

/-- Any unpadded satisfying Pallas Relaxed R1CS witness lifts to a padded witness of length
`shape.ipaKeySize` by appending trailing zeros to `W` and `E`. -/
theorem isSatRelaxed_to_isSatRelaxedPadded {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (hck : shape.ipaKeySize ≤ ck.gens.size)
    {inst : RelaxedR1CSInstance} {wit : RelaxedR1CSWitness VestaFp}
    (hsat : isSatRelaxed shape ck inst wit = true) :
    isSatRelaxedPadded shape ck inst
      { W := wit.W ++ Array.replicate (shape.ipaKeySize - wit.W.size) 0
        E := wit.E ++ Array.replicate (shape.ipaKeySize - wit.E.size) 0
        rW := wit.rW
        rE := wit.rE } := by
  obtain ⟨_, hsatC, hcw, hce⟩ := (isSatRelaxed_eq_true_iff hPed shape inst wit).mp hsat
  have hW : wit.W.size = shape.numAux := hsatC.2.1
  have hE : wit.E.size = shape.numCons := hsatC.2.2.1
  have hWle : wit.W.size ≤ shape.ipaKeySize := hW ▸ shape.numAux_le_ipaKeySize
  have hEle : wit.E.size ≤ shape.ipaKeySize := hE ▸ shape.numCons_le_ipaKeySize
  have hWsz : (wit.W ++ Array.replicate (shape.ipaKeySize - wit.W.size) 0).size = shape.ipaKeySize := by
    simp only [Array.size_append, Array.size_replicate]; omega
  have hEsz : (wit.E ++ Array.replicate (shape.ipaKeySize - wit.E.size) 0).size = shape.ipaKeySize := by
    simp only [Array.size_append, Array.size_replicate]; omega
  refine ⟨hck, hWsz, hEsz, ?_, ?_, ?_⟩
  · rw [← hW, ← hE, extract_append_replicate_zero, extract_append_replicate_zero]
    exact hsatC
  · rw [commitBlindedAffine_append_replicate_zero hPed wit.W (shape.ipaKeySize - wit.W.size) wit.rW
      (by omega)]
    exact hcw
  · rw [commitBlindedAffine_append_replicate_zero hPed wit.E (shape.ipaKeySize - wit.E.size) wit.rE
      (by omega)]
    exact hce

/-- **Machine-checked non-vacuity lemma for `U_slack` on Pallas (`AUD-40`)**:
whenever `shape.numAux < shape.ipaKeySize ≤ ck.gens.size`, `shape.isWellFormed = true`, and
`shape.numPub = 2`, the slack instance `U_slack = { commW := ck.gens[shape.numAux], commE := .inf,
u := 0, x := #[0, 0] }` admits a concrete `Pallas.isSatRelaxedPadded` witness (opening `commW` on
slack generator `shape.numAux` with all-zero `numAux` prefix), whereas unpadded `Pallas.isSatRelaxed`
cannot open `ck.gens[shape.numAux]` over `ck.gens[0..numAux)` without breaking discrete log. -/
theorem isSatRelaxedPadded_slack_nonvacuous {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (hwf : shape.isWellFormed = true) (hPub : shape.numPub = 2)
    (hSlack : shape.numAux < shape.ipaKeySize)
    (hck : shape.ipaKeySize ≤ ck.gens.size) :
    let U_slack : RelaxedR1CSInstance :=
      { commW := ck.gens[shape.numAux]'(lt_of_lt_of_le hSlack hck)
        commE := Lurk.Pallas.Affine.inf
        u := 0
        x := #[0, 0] }
    ∃ W_slack : RelaxedR1CSWitness VestaFp,
      isSatRelaxedPadded shape ck U_slack W_slack := by
  intro U_slack
  let wPad : Array VestaFp :=
    (Array.replicate shape.ipaKeySize (0 : VestaFp)).set shape.numAux 1 (by simp [hSlack])
  let ePad : Array VestaFp := Array.replicate shape.ipaKeySize (0 : VestaFp)
  refine ⟨{ W := wPad, E := ePad, rW := 0, rE := 0 }, hck, ?_, ?_, ?_, ?_, ?_⟩
  · simp [wPad]
  · simp [ePad]
  · have hWext : wPad.extract 0 shape.numAux = Array.replicate shape.numAux (0 : VestaFp) := by
      apply Array.ext
      · simp [wPad, Nat.le_of_lt hSlack]
      · intro i hi1 hi2
        have hin : i < shape.numAux := by simpa using hi2
        rw [Array.getElem_extract, Array.getElem_replicate]
        simp only [Nat.zero_add, wPad]
        rw [Array.getElem_set_ne (by simp [hSlack]) (by simp; omega) (by omega),
          Array.getElem_replicate]
    have hEext : ePad.extract 0 shape.numCons = Array.replicate shape.numCons (0 : VestaFp) := by
      have hCle : shape.numCons ≤ shape.ipaKeySize := shape.numCons_le_ipaKeySize
      apply Array.ext
      · simp [ePad, hCle]
      · intro i hi1 hi2
        rw [Array.getElem_extract, Array.getElem_replicate]
        simp
    have hXrep : (#[(0 : VestaFp), 0]) = Array.replicate shape.numPub (0 : VestaFp) := by
      rw [hPub]; rfl
    dsimp only [U_slack]
    rw [hWext, hEext, hXrep]
    exact satRelaxedConstraints_default shape hwf
  · have hwsz : wPad.size ≤ ck.gens.size := by simp [wPad, hck]
    apply toMathlib_injective (hPed.gens_onCurve shape.numAux (lt_of_lt_of_le hSlack hck))
      (hPed.commitBlindedAffine_isOnCurve wPad 0 hwsz)
    rw [hPed.commitBlindedAffine_toMathlib wPad 0 hwsz]
    have hsum := sum_range_single_one (F := VestaFp)
      (fun i => toMathlib (ck.gens.getD i Lurk.Pallas.Affine.inf))
      shape.ipaKeySize shape.numAux hSlack
    have hz0 : (0 : VestaFp).toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
    change toMathlib (ck.gens[shape.numAux]'(lt_of_lt_of_le hSlack hck)) =
      (∑ i ∈ Finset.range wPad.size,
        (FieldModel.toNat (wPad.getD i 0)) • toMathlib (ck.gens.getD i Lurk.Pallas.Affine.inf)) +
      (0 : VestaFp).toNat • toMathlib ck.h
    rw [hsum, hz0, zero_nsmul, add_zero, getD_of_lt ck.gens _ (lt_of_lt_of_le hSlack hck)]
  · exact (commitBlindedAffine_replicate_zero_zero hPed hck).symm

end Pallas

namespace Vesta

/-- Padded standard R1CS satisfaction on Vesta (`AUD-40`): length-`shape.ipaKeySize` Pedersen
opening `wit.W` whose `extract 0 shape.numAux` prefix satisfies `shape.SatConstraints`. -/
def isSatPadded (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (inst : R1CSInstance) (wit : R1CSWitness PallasFp) : Prop :=
  shape.ipaKeySize ≤ ck.gens.size ∧
  wit.W.size = shape.ipaKeySize ∧
  shape.SatConstraints (wit.W.extract 0 shape.numAux) inst.x ∧
  inst.commW = Lurk.Vesta.commitBlindedAffine ck wit.W wit.rW

/-- Padded relaxed R1CS satisfaction on Vesta (`AUD-40`): length-`shape.ipaKeySize` Pedersen
openings `(wit.W, wit.E)` whose `extract 0 shape.numAux` and `extract 0 shape.numCons` prefixes
satisfy `shape.SatRelaxedConstraints`. -/
def isSatRelaxedPadded (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (inst : RelaxedR1CSInstance) (wit : RelaxedR1CSWitness PallasFp) : Prop :=
  shape.ipaKeySize ≤ ck.gens.size ∧
  wit.W.size = shape.ipaKeySize ∧
  wit.E.size = shape.ipaKeySize ∧
  shape.SatRelaxedConstraints (wit.W.extract 0 shape.numAux) (wit.E.extract 0 shape.numCons)
    inst.u inst.x ∧
  inst.commW = Lurk.Vesta.commitBlindedAffine ck wit.W wit.rW ∧
  inst.commE = Lurk.Vesta.commitBlindedAffine ck wit.E wit.rE

/-- Appending trailing zeros preserves `Lurk.Vesta.commitBlindedAffine`. -/
theorem commitBlindedAffine_append_replicate_zero {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (v : Array PallasFp) (pad : Nat) (r : PallasFp)
    (hle : v.size + pad ≤ ck.gens.size) :
    Lurk.Vesta.commitBlindedAffine ck (v ++ Array.replicate pad 0) r =
      Lurk.Vesta.commitBlindedAffine ck v r := by
  have hsz : (v ++ Array.replicate pad 0).size ≤ ck.gens.size := by
    simp only [Array.size_append, Array.size_replicate]; exact hle
  have hvck : v.size ≤ ck.gens.size := le_trans (Nat.le_add_right _ _) hle
  apply toMathlib_injective (hPed.commitBlindedAffine_isOnCurve _ r hsz)
    (hPed.commitBlindedAffine_isOnCurve v r hvck)
  rw [hPed.commitBlindedAffine_toMathlib _ r hsz, hPed.commitBlindedAffine_toMathlib v r hvck]
  have hsum := sum_range_append_replicate_zero (F := PallasFp)
    (fun i => toMathlib (ck.gens.getD i Lurk.Vesta.Affine.inf)) v pad
  exact congrArg (· + r.toNat • toMathlib ck.h) hsum

/-- Any unpadded satisfying Vesta R1CS witness lifts to a padded witness of length
`shape.ipaKeySize` by appending trailing zeros. -/
theorem isSat_to_isSatPadded {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (hck : shape.ipaKeySize ≤ ck.gens.size)
    {inst : R1CSInstance} {wit : R1CSWitness PallasFp}
    (hsat : isSat shape ck inst wit = true) :
    isSatPadded shape ck inst
      { W := wit.W ++ Array.replicate (shape.ipaKeySize - wit.W.size) 0, rW := wit.rW } := by
  obtain ⟨_, hsatC, hcw⟩ := (isSat_eq_true_iff shape ck inst wit).mp hsat
  have hW : wit.W.size = shape.numAux := hsatC.2.1
  have hWle : wit.W.size ≤ shape.ipaKeySize := hW ▸ shape.numAux_le_ipaKeySize
  have hsz : (wit.W ++ Array.replicate (shape.ipaKeySize - wit.W.size) 0).size = shape.ipaKeySize := by
    simp only [Array.size_append, Array.size_replicate]; omega
  refine ⟨hck, hsz, ?_, ?_⟩
  · rw [← hW, extract_append_replicate_zero]
    exact hsatC
  · rw [commitBlindedAffine_append_replicate_zero hPed wit.W (shape.ipaKeySize - wit.W.size) wit.rW
      (by omega)]
    exact hcw

/-- Any unpadded satisfying Vesta Relaxed R1CS witness lifts to a padded witness of length
`shape.ipaKeySize` by appending trailing zeros to `W` and `E`. -/
theorem isSatRelaxed_to_isSatRelaxedPadded {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (hck : shape.ipaKeySize ≤ ck.gens.size)
    {inst : RelaxedR1CSInstance} {wit : RelaxedR1CSWitness PallasFp}
    (hsat : isSatRelaxed shape ck inst wit = true) :
    isSatRelaxedPadded shape ck inst
      { W := wit.W ++ Array.replicate (shape.ipaKeySize - wit.W.size) 0
        E := wit.E ++ Array.replicate (shape.ipaKeySize - wit.E.size) 0
        rW := wit.rW
        rE := wit.rE } := by
  obtain ⟨_, hsatC, hcw, hce⟩ := (isSatRelaxed_eq_true_iff hPed shape inst wit).mp hsat
  have hW : wit.W.size = shape.numAux := hsatC.2.1
  have hE : wit.E.size = shape.numCons := hsatC.2.2.1
  have hWle : wit.W.size ≤ shape.ipaKeySize := hW ▸ shape.numAux_le_ipaKeySize
  have hEle : wit.E.size ≤ shape.ipaKeySize := hE ▸ shape.numCons_le_ipaKeySize
  have hWsz : (wit.W ++ Array.replicate (shape.ipaKeySize - wit.W.size) 0).size = shape.ipaKeySize := by
    simp only [Array.size_append, Array.size_replicate]; omega
  have hEsz : (wit.E ++ Array.replicate (shape.ipaKeySize - wit.E.size) 0).size = shape.ipaKeySize := by
    simp only [Array.size_append, Array.size_replicate]; omega
  refine ⟨hck, hWsz, hEsz, ?_, ?_, ?_⟩
  · rw [← hW, ← hE, extract_append_replicate_zero, extract_append_replicate_zero]
    exact hsatC
  · rw [commitBlindedAffine_append_replicate_zero hPed wit.W (shape.ipaKeySize - wit.W.size) wit.rW
      (by omega)]
    exact hcw
  · rw [commitBlindedAffine_append_replicate_zero hPed wit.E (shape.ipaKeySize - wit.E.size) wit.rE
      (by omega)]
    exact hce

/-- **Machine-checked non-vacuity lemma for `U_slack` on Vesta (`AUD-40`)**:
whenever `shape.numAux < shape.ipaKeySize ≤ ck.gens.size`, `shape.isWellFormed = true`, and
`shape.numPub = 2`, the slack instance `U_slack = { commW := ck.gens[shape.numAux], commE := .inf,
u := 0, x := #[0, 0] }` admits a concrete `Vesta.isSatRelaxedPadded` witness. -/
theorem isSatRelaxedPadded_slack_nonvacuous {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (hwf : shape.isWellFormed = true) (hPub : shape.numPub = 2)
    (hSlack : shape.numAux < shape.ipaKeySize)
    (hck : shape.ipaKeySize ≤ ck.gens.size) :
    let U_slack : RelaxedR1CSInstance :=
      { commW := ck.gens[shape.numAux]'(lt_of_lt_of_le hSlack hck)
        commE := Lurk.Vesta.Affine.inf
        u := 0
        x := #[0, 0] }
    ∃ W_slack : RelaxedR1CSWitness PallasFp,
      isSatRelaxedPadded shape ck U_slack W_slack := by
  intro U_slack
  let wPad : Array PallasFp :=
    (Array.replicate shape.ipaKeySize (0 : PallasFp)).set shape.numAux 1 (by simp [hSlack])
  let ePad : Array PallasFp := Array.replicate shape.ipaKeySize (0 : PallasFp)
  refine ⟨{ W := wPad, E := ePad, rW := 0, rE := 0 }, hck, ?_, ?_, ?_, ?_, ?_⟩
  · simp [wPad]
  · simp [ePad]
  · have hWext : wPad.extract 0 shape.numAux = Array.replicate shape.numAux (0 : PallasFp) := by
      apply Array.ext
      · simp [wPad, Nat.le_of_lt hSlack]
      · intro i hi1 hi2
        have hin : i < shape.numAux := by simpa using hi2
        rw [Array.getElem_extract, Array.getElem_replicate]
        simp only [Nat.zero_add, wPad]
        rw [Array.getElem_set_ne (by simp [hSlack]) (by simp; omega) (by omega),
          Array.getElem_replicate]
    have hEext : ePad.extract 0 shape.numCons = Array.replicate shape.numCons (0 : PallasFp) := by
      have hCle : shape.numCons ≤ shape.ipaKeySize := shape.numCons_le_ipaKeySize
      apply Array.ext
      · simp [ePad, hCle]
      · intro i hi1 hi2
        rw [Array.getElem_extract, Array.getElem_replicate]
        simp
    have hXrep : (#[(0 : PallasFp), 0]) = Array.replicate shape.numPub (0 : PallasFp) := by
      rw [hPub]; rfl
    dsimp only [U_slack]
    rw [hWext, hEext, hXrep]
    exact satRelaxedConstraints_default shape hwf
  · have hwsz : wPad.size ≤ ck.gens.size := by simp [wPad, hck]
    apply toMathlib_injective (hPed.gens_onCurve shape.numAux (lt_of_lt_of_le hSlack hck))
      (hPed.commitBlindedAffine_isOnCurve wPad 0 hwsz)
    rw [hPed.commitBlindedAffine_toMathlib wPad 0 hwsz]
    have hsum := sum_range_single_one (F := PallasFp)
      (fun i => toMathlib (ck.gens.getD i Lurk.Vesta.Affine.inf))
      shape.ipaKeySize shape.numAux hSlack
    have hz0 : (0 : PallasFp).toNat = 0 := FieldModel.toNat_zero (F := PallasFp)
    change toMathlib (ck.gens[shape.numAux]'(lt_of_lt_of_le hSlack hck)) =
      (∑ i ∈ Finset.range wPad.size,
        (FieldModel.toNat (wPad.getD i 0)) • toMathlib (ck.gens.getD i Lurk.Vesta.Affine.inf)) +
      (0 : PallasFp).toNat • toMathlib ck.h
    rw [hsum, hz0, zero_nsmul, add_zero, getD_of_lt ck.gens _ (lt_of_lt_of_le hSlack hck)]
  · exact (commitBlindedAffine_replicate_zero_zero hPed hck).symm

end Vesta

end PaddedSatisfaction

end Lurk.Nova
