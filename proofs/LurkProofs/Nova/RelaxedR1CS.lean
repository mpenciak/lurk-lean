module

public import Lurk.Nova.RelaxedR1CS
public import LurkProofs.PastaField
public import LurkProofs.Compiler
public import LurkProofs.Gadgets.CurveGroup
public import LurkProofs.Curve.Pasta
public import LurkProofs.Curve.MSM
public import LurkProofs.Nova.CommitmentModel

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

private theorem ite_yield {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (@ite (Id (ForInStep β)) c _ (ForInStep.yield a) (ForInStep.yield b)) =
      (ForInStep.yield (if c then a else b) : Id (ForInStep β)) := by
  split_ifs <;> rfl

private theorem list_forIn_id_yield {α β : Type} (l : List α) (init : β) (f : α → β → β) :
    forIn (m := Id) l init (fun a b => ForInStep.yield (f a b)) =
      l.foldl (fun b a => f a b) init := by
  simpa [pure] using (List.forIn_pure_yield_eq_foldl (m := Id) (l := l) f init)

private theorem forIn_list_early_false {α : Type} (l : List α) (p : α → Bool) :
    (forIn (m := Id) l ((none : Option Bool), ()) fun x _ =>
        if !p x then ForInStep.done (some false, ())
        else ForInStep.yield (none, ())).1 =
      if ∀ x ∈ l, p x = true then none else some false := by
  induction l with
  | nil => simp [pure]
  | cons x xs ih =>
      cases hx : p x
      · simp only [List.forIn_cons, hx, Bool.not_false, ↓reduceIte, bind, pure, List.mem_cons]
        split_ifs with h
        · exact absurd (h x List.mem_cons_self) (by simp [hx])
        · rfl
      · simp only [List.forIn_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind,
          List.mem_cons, forall_eq_or_imp, true_and]
        exact ih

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
    intro l; induction l with
    | nil => intro arr ok; simp
    | cons x xs ih =>
        intro arr ok
        cases hpx : p x <;> dsimp only <;>
          simp only [List.foldl_cons, List.map_cons, List.mem_cons, forall_eq_or_imp,
            hpx, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, true_and]
        · have hs := ih (arr.push (f x)) false
          exact ⟨by rw [hs.1, Array.toList_push, List.append_assoc, List.singleton_append],
                 by rw [hs.2]; simp⟩
        · have hs := ih (arr.push (f x)) ok
          exact ⟨by rw [hs.1, Array.toList_push, List.append_assoc, List.singleton_append], hs.2⟩
  dsimp only [bind, pure, Id.run]; simp_rw [ite_yield]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_id_yield]; simp only [range_size_step_one]
  have h := hfold (List.range' lo (hi - lo)) (Array.emptyWithCapacity (hi - lo)) true
  refine ⟨by simpa using h.1, ?_⟩
  rw [h.2]; simp only [true_and, List.mem_range'_1]
  exact ⟨fun hall i h1 h2 => hall i ⟨h1, by omega⟩, fun hall i ⟨h1, h2⟩ => hall i h1 (by omega)⟩

private theorem range'_append_min (m a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    List.range' (min m a) (min m b - min m a) ++ List.range' (min m b) (min m c - min m b) =
      List.range' (min m a) (min m c - min m a) := by
  have h := List.range'_append (s := min m a) (m := min m b - min m a) (n := min m c - min m b) (step := 1)
  rwa [show min m a + 1 * (min m b - min m a) = min m b by omega,
       show (min m b - min m a) + (min m c - min m b) = min m c - min m a by omega] at h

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
    intro l; induction l with
    | nil => intro _ _; simp
    | cons t ts ih =>
        intro initT initOk
        cases ht : t.get.2 <;> dsimp only <;>
          simp only [List.foldl_cons, List.flatMap_cons, List.mem_cons, forall_eq_or_imp,
            ht, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, true_and]
        · have hs := ih (initT ++ t.get.1) false
          exact ⟨by rw [hs.1, Array.toList_append, List.append_assoc], by rw [hs.2]; simp⟩
        · have hs := ih (initT ++ t.get.1) initOk
          exact ⟨by rw [hs.1, Array.toList_append, List.append_assoc], hs.2⟩
  let buildTasks (k : Nat) := (List.range' 0 k).foldl
    (fun (tasks : Array (Task (Array α × Bool))) t =>
      if t * chunkSize < min m (t * chunkSize + chunkSize) then
        tasks.push (Task.spawn fun _ => g (t * chunkSize) (min m (t * chunkSize + chunkSize)))
      else tasks)
    (Array.emptyWithCapacity (numTasks - 1))
  have htasks : ∀ k,
      (buildTasks k).toList.flatMap (fun task => task.get.1.toList) =
        (List.range' 0 (min m (k * chunkSize))).map f ∧
      ((∀ task ∈ (buildTasks k).toList, task.get.2 = true) ↔
        ∀ i < min m (k * chunkSize), p i = true) := by
    intro k; induction k with
    | zero => simp [buildTasks]
    | succ k ih =>
        dsimp only [buildTasks] at ih ⊢
        rw [show List.range' 0 (k + 1) = List.range' 0 k ++ [k] by rw [← List.range'_append]; simp,
            List.foldl_append, List.foldl_cons, List.foldl_nil]
        set lo := k * chunkSize; set hi := min m (lo + chunkSize)
        have hmul : (k + 1) * chunkSize = lo + chunkSize := by simp [lo, Nat.add_mul]
        by_cases hlt : lo < hi
        · have hgi := hg lo hi (Nat.min_le_left _ _)
          have hget : (Task.spawn fun _ => g lo hi).get = g lo hi := rfl
          simp only [hlt, ↓reduceIte, Array.toList_push, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.mem_append, List.mem_singleton, hget]
          refine ⟨?_, ?_⟩
          · rw [ih.1, hgi.1, ← List.map_append, hmul]
            have h1 := range'_append_min m 0 lo (lo + chunkSize) (Nat.zero_le _) (Nat.le_add_right _ _)
            simpa [show min m lo = lo by omega, hi] using congrArg (List.map f) h1
          · rw [show (∀ task, (task ∈ (buildTasks k).toList ∨ task = Task.spawn fun _ => g lo hi) →
                task.get.2 = true) ↔ (∀ task ∈ (buildTasks k).toList, task.get.2 = true) ∧ (g lo hi).2 = true by
              constructor
              · intro h; exact ⟨fun t ht => h t (.inl ht), h _ (.inr rfl)⟩
              · rintro ⟨h1, h2⟩ t (ht | rfl); exact h1 t ht; exact h2]
            rw [ih.2, hgi.2, hmul, show min m lo = lo by omega]
            exact ⟨fun ⟨h1, h2⟩ i hi_lt => if h : i < lo then h1 i h else h2 i (by omega) hi_lt,
                   fun hall => ⟨fun i hi_lt => hall i (by omega), fun i _ h2 => hall i h2⟩⟩
        · simp only [hlt, ↓reduceIte]
          have heqmin : min m (lo + chunkSize) = min m lo := by
            have : ¬ lo < min m (lo + chunkSize) := hlt; grind
          rwa [hmul, heqmin]
  dsimp only [bind, pure, Id.run]; simp_rw [ite_yield]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', list_forIn_id_yield]
  simp only [range_size_step_one, Nat.sub_zero]
  rw [← Array.forIn_toList, list_forIn_id_yield]
  set lastLo := (numTasks - 1) * chunkSize; set lastHi := min m (lastLo + chunkSize)
  have hcover : m ≤ lastLo + chunkSize := by
    have hmul : lastLo + chunkSize = numTasks * chunkSize := by
      simp only [lastLo]; conv_rhs => rw [show numTasks = (numTasks - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    rw [hmul]
    have hdiv : numTasks * chunkSize + (m + numTasks - 1) % numTasks = m + numTasks - 1 :=
      Nat.div_add_mod (m + numTasks - 1) numTasks
    have hmod : (m + numTasks - 1) % numTasks < numTasks := Nat.mod_lt _ (by omega)
    omega
  have hlastHi : lastHi = m := Nat.min_eq_left hcover
  have hp := hfold_pair (buildTasks (numTasks - 1)).toList (Array.emptyWithCapacity m) (g lastLo lastHi).2
  have ht := htasks (numTasks - 1)
  have hglast := hg lastLo lastHi (Nat.min_le_left _ _)
  refine ⟨?_, ?_⟩
  · rw [Array.toList_append, hp.1, show (Array.emptyWithCapacity (α := α) m).toList = [] by simp,
        List.nil_append, ht.1, hglast.1, ← List.map_append]
    congr 1
    by_cases hlt : lastLo < m
    · rw [Nat.min_eq_right (Nat.le_of_lt hlt), hlastHi]
      have h := List.range'_append (s := 0) (m := lastLo) (n := m - lastLo) (step := 1)
      simp only [Nat.zero_add, Nat.one_mul] at h
      rw [h, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
    · rw [Nat.min_eq_left (Nat.le_of_not_lt hlt), show lastHi - lastLo = 0 by omega]; simp
  · rw [hp.2, ht.2, hglast.2, hlastHi]
    exact ⟨fun ⟨hlast, hprev⟩ i hi => if h : i < lastLo then hprev i (by omega) else hlast i (by omega) hi,
           fun hall => ⟨fun i _ hhi => hall i hhi, fun i hi => hall i (by omega)⟩⟩

end LoopHelpers

/-! ## Section 2: Shape Well-Formedness, Nova Variable Layout, `vecAddScaled`, and `Row.eval` -/

section ShapeAndLayout

/-- `R1CSShape.rowsInBounds rows n = true` iff every column index in every row is `< n`. -/
theorem R1CSShape.rowsInBounds_eq_true_iff {F : Type} (rows : Array (Row F)) (n : Nat) :
    R1CSShape.rowsInBounds rows n = true ↔ ∀ row ∈ rows.toList, ∀ p ∈ row.toList, p.1 < n := by
  unfold R1CSShape.rowsInBounds; dsimp only [bind, pure, Id.run]; rw [← Array.forIn_toList]
  have hrow : ∀ (row : Row F),
      (forIn (m := Id) row ((none : Option Bool), ()) fun (x : Nat × F) _ =>
        if x.1 ≥ n then ForInStep.done (some false, ()) else ForInStep.yield (none, ())).1 =
      if ∀ p ∈ row.toList, p.1 < n then none else some false := by
    intro row; rw [← Array.forIn_toList]
    have hcongr : (forIn (m := Id) row.toList ((none : Option Bool), ()) fun (x : Nat × F) _ =>
        if x.1 ≥ n then ForInStep.done (some false, ()) else ForInStep.yield (none, ())) =
      forIn (m := Id) row.toList ((none : Option Bool), ()) fun p _ =>
        if !(decide (p.1 < n)) then ForInStep.done (some false, ()) else ForInStep.yield (none, ()) := by
      congr 1; funext p _; by_cases h : p.1 < n <;> simp [h, show (p.1 ≥ n) ↔ ¬ p.1 < n by omega]
    rw [hcongr, forIn_list_early_false]; simp only [decide_eq_true_eq]
  generalize rows.toList = l; induction l with
  | nil => simp [pure]
  | cons a as ih =>
      rw [List.forIn_cons]; dsimp only [bind]; rw [hrow a]
      by_cases ha : ∀ p ∈ a.toList, p.1 < n
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]; dsimp only
        exact ih.trans ⟨fun h r hr => (List.mem_cons.mp hr).elim (· ▸ ha) (h r),
          fun h r hr => h r (List.mem_cons_of_mem _ hr)⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
        simp only [pure, Bool.false_eq_true, false_iff]
        exact fun hall => ha (hall a (List.mem_cons_self ..))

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
      · cases v <;> simp only [Lin.inRange, decide_eq_true_eq] at hl <;> simp only [Var.col] <;> omega
  | const c =>
      intro p hp
      simp only [Lin.collect, Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hacc p hp
      · simp only [oneCol]; omega
  | add a b iha ihb =>
      simp only [Lin.inRange, Bool.and_eq_true] at hl; exact ihb _ _ hl.2 (iha _ acc hl.1 hacc)
  | sub a b iha ihb =>
      simp only [Lin.inRange, Bool.and_eq_true] at hl; exact ihb _ _ hl.2 (iha _ acc hl.1 hacc)
  | neg _ ih => exact ih _ acc hl hacc
  | scale _ _ ih => exact ih _ acc hl hacc

private theorem mergeRowAux_col_lt {F : Type} [PrimeField F] (bound : Nat)
    (rest acc : List (Nat × F))
    (hacc : ∀ p ∈ acc, p.1 < bound) (hrest : ∀ p ∈ rest, p.1 < bound) :
    ∀ p ∈ mergeRowAux acc rest, p.1 < bound := by
  induction rest generalizing acc with
  | nil => intro p hp; simp only [mergeRowAux, List.mem_reverse] at hp; exact hacc p hp
  | cons hd tl ih =>
      rcases hd with ⟨j, c⟩
      have hhd := hrest (j, c) (List.mem_cons_self ..)
      have htl : ∀ p ∈ tl, p.1 < bound := fun p hp => hrest p (List.mem_cons_of_mem _ hp)
      cases acc with
      | nil =>
          simp only [mergeRowAux]; split_ifs
          · exact ih [] hacc htl
          · exact ih [(j, c)] (by simpa using hhd) htl
      | cons hd' tail =>
          rcases hd' with ⟨j', c'⟩
          have hhd' := hacc (j', c') (List.mem_cons_self ..)
          have htail : ∀ p ∈ tail, p.1 < bound := fun p hp => hacc p (List.mem_cons_of_mem _ hp)
          simp only [mergeRowAux]; split_ifs
          · exact ih tail htail htl
          · exact ih ((j', c' + c) :: tail) (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp <;> [exact hhd'; exact htail p hp]) htl
          · exact ih ((j', c') :: tail) hacc htl
          · exact ih ((j, c) :: (j', c') :: tail) (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp <;> [exact hhd; exact hacc p hp]) htl

private theorem lin_toRow_col_lt {F : Type} [PrimeField F] (numPub numAux : Nat)
    (l : Lin F) (hl : l.inRange numPub numAux = true) :
    ∀ p ∈ (l.toRow numAux).toList, p.1 < numAux + 1 + numPub := by
  unfold Lin.toRow; rw [List.toList_toArray]
  refine mergeRowAux_col_lt (numAux + 1 + numPub) _ [] (fun _ h => by cases h) fun p hp => ?_
  exact lin_collect_col_lt numPub numAux l 1 #[] hl (fun _ h => by cases h) p ((List.mergeSort_perm _ _).subset hp)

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
  have hlen : ∀ {α : Type} {xs ys : Array (Row F)} {f g : α → Row F} {ts : List α},
      xs.toList = ts.map f → ys.toList = ts.map g → xs.size = ys.size := fun hx hy => by
    have h1 := congrArg List.length hx; have h2 := congrArg List.length hy
    simp only [Array.length_toList, List.length_map] at h1 h2; omega
  have hnumVars : (R1CSShape.ofCompiled c).numVars = allocCount ops + 1 + numPub := by
    simp [R1CSShape.ofCompiled, R1CSShape.numVars, R1CS.numVars, haux, hpub]
  have hmem : ∀ {M : Array (Row F)} {proj : Lin F × Lin F × Lin F → Lin F},
      M.toList = (extractConstraints ops).map (fun t => (proj t).toRow (allocCount ops)) →
      (∀ t ∈ extractConstraints ops, (proj t).inRange numPub (allocCount ops) = true) →
      ∀ row ∈ M.toList, ∀ p ∈ row.toList, p.1 < (R1CSShape.ofCompiled c).numVars := by
    intro M proj hM hR row hrow
    rw [hM, List.mem_map] at hrow; rcases hrow with ⟨t, ht, rfl⟩
    rw [hnumVars]; exact lin_toRow_col_lt numPub (allocCount ops) (proj t) (hR t ht)
  exact ⟨hvars, by simp only [R1CSShape.ofCompiled, R1CSShape.numPub, hpub]; omega,
    by simp only [R1CSShape.ofCompiled, R1CSShape.numAux, haux]; omega, hcons,
    hlen ha hb, hlen ha hc,
    hmem ha (fun t ht => (hrange t ht).1),
    hmem hb (fun t ht => (hrange t ht).2.1),
    hmem hc (fun t ht => (hrange t ht).2.2)⟩

/-! ### Nova variable vector `z = (W, u, X)` layout & column bijection -/

/-- `R1CSShape.assemble` is definitionally identical to `Compile.lean`'s `R1CS.assemble`. -/
theorem R1CSShape.assemble_eq_r1cs_assemble {F : Type} [PrimeField F] (W X : Array F) :
    R1CSShape.assemble W X = R1CS.assemble W X := rfl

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
  if h1 : j.val < numAux then .inl ⟨j.val, h1⟩
  else if h2 : j.val = numAux then .inr (.inl ())
  else .inr (.inr ⟨j.val - (numAux + 1), by omega⟩)

theorem colToWire_wireToCol (numAux numPub : Nat) (w : Fin numAux ⊕ Unit ⊕ Fin numPub) :
    colToWire numAux numPub (wireToCol numAux numPub w) = w := by
  rcases w with i | ⟨⟨⟩ | i⟩
  · simp [wireToCol, colToWire, Var.col, i.isLt]
  · simp [wireToCol, colToWire, oneCol]
  · simp [wireToCol, colToWire, Var.col, show ¬ numAux + 1 + i.val < numAux by omega,
      show ¬ numAux + 1 + i.val = numAux by omega]

theorem wireToCol_colToWire (numAux numPub : Nat) (j : Fin (numAux + 1 + numPub)) :
    wireToCol numAux numPub (colToWire numAux numPub j) = j := by
  unfold colToWire; split_ifs with h1 h2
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
  unfold R1CSShape.assembleRelaxed; simp only [Var.col]
  rw [ArrayLemmas.array_getD_eq_getElem _ _ _ (by simp; omega),
      ArrayLemmas.array_getD_eq_getElem _ _ _ hi,
      Array.getElem_append_left (by simp; omega), Array.getElem_push_lt hi]

/-- Lookup of the relaxation scalar column `oneCol W.size` in `assembleRelaxed W u X`. -/
theorem R1CSShape.assembleRelaxed_getD_one {F : Type} [Zero F] (W : Array F) (u : F) (X : Array F) :
    (R1CSShape.assembleRelaxed W u X).getD (oneCol W.size) 0 = u := by
  unfold R1CSShape.assembleRelaxed; simp only [oneCol]
  rw [ArrayLemmas.array_getD_eq_getElem _ _ _ (by simp; omega),
      Array.getElem_append_left (by simp), Array.getElem_push_eq]

/-- Lookup of a public input variable in `assembleRelaxed W u X`. -/
theorem R1CSShape.assembleRelaxed_getD_pub {F : Type} [Zero F] (W : Array F) (u : F) (X : Array F)
    (i : Nat) :
    (R1CSShape.assembleRelaxed W u X).getD (Var.pub i |>.col W.size) 0 = X.getD i 0 := by
  unfold R1CSShape.assembleRelaxed; simp only [Var.col]
  by_cases hi : i < X.size
  · rw [ArrayLemmas.array_getD_eq_getElem _ _ _ (by simp; omega),
        ArrayLemmas.array_getD_eq_getElem _ _ _ hi, Array.getElem_append_right (by simp)]
    simp
  · rw [ArrayLemmas.array_getD_eq_default _ _ _ (by simp; omega),
        ArrayLemmas.array_getD_eq_default _ _ _ (by omega)]

/-- Indexing `assembleRelaxed W u X` at `wireToCol` reads `W[i]`, `u`, and `X[i]` directly. -/
theorem R1CSShape.assembleRelaxed_getElem_wireToCol {F : Type} (W : Array F) (u : F) (X : Array F)
    (w : Fin W.size ⊕ Unit ⊕ Fin X.size) :
    (R1CSShape.assembleRelaxed W u X)[(wireToCol W.size X.size w).val]'(by simp) =
      match w with
      | .inl i => W[i.val]
      | .inr (.inl ()) => u
      | .inr (.inr i) => X[i.val] := by
  rcases w with i | ⟨⟨⟩ | i⟩ <;> unfold R1CSShape.assembleRelaxed wireToCol <;> simp only [Var.col, oneCol]
  · rw [Array.getElem_append_left (by simp), Array.getElem_push_lt i.isLt]
  · rw [Array.getElem_append_left (by simp), Array.getElem_push_eq]
  · rw [Array.getElem_append_right (by simp)]
    simp only [Array.size_push, Nat.add_sub_cancel_left]

end ShapeAndLayout

/-! ### `vecAddScaled`, `vecAddScaledChecked`, and `Row.eval` linearity -/

section LinearAlgebra

variable {F : Type} [FieldModel F]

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
      rw [R1CSShape.evalRowLoop]; simp only [hk, ↓reduceDIte]
      rw [List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hk), rowListEval_nil, add_zero]
  | succ n ih =>
      have hk : k < row.size := by omega
      rw [R1CSShape.evalRowLoop]; simp only [hk, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons (by simpa using hk), show row.toList[k] = row[k] from rfl, rowListEval_cons]
      rcases hrowk : row[k] with ⟨j, c⟩; dsimp only; rw [ih (k + 1) _ (by omega)]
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
          · simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte]
            by_cases hcm1 : c = -1
            · simp [hcm1, sub_eq_add_neg]
            · simp only [beq_false_of_ne hcm1, Bool.false_eq_true, ↓reduceIte]
              by_cases hv : z[j] = 0 <;> simp [hv, bne_iff_ne]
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
      rw [R1CSShape.evalRowDualLoop]; simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = [] := List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hk)
      simp [hdrop]
  | succ n ih =>
      have hk : k < row.size := by omega
      rw [R1CSShape.evalRowDualLoop]; simp only [hk, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons (by simpa using hk), show row.toList[k] = row[k] from rfl,
          rowListEval_cons, rowListEval_cons]
      rcases hrowk : row[k] with ⟨j, c⟩; dsimp only
      have h1 : ∀ (z : Array F) (acc : F),
          (if hj : j < z.size then acc + z[j] else acc) = acc + 1 * z.getD j 0 := fun z acc => by
        by_cases hj : j < z.size <;> simp [Array.getD, hj]
      have hm1 : ∀ (z : Array F) (acc : F),
          (if hj : j < z.size then acc - z[j] else acc) = acc + (-1) * z.getD j 0 := fun z acc => by
        by_cases hj : j < z.size <;> simp [Array.getD, hj, sub_eq_add_neg]
      have hc : ∀ (z : Array F) (acc : F),
          (if hj : j < z.size then if (z[j] != 0) = true then acc + c * z[j] else acc else acc) =
            acc + c * z.getD j 0 := fun z acc => by
        by_cases hj : j < z.size
        · by_cases hv : z[j] = 0 <;> simp [Array.getD, hj, hv, bne_iff_ne]
        · simp [Array.getD, hj]
      by_cases hc1 : c = 1
      · simp only [hc1, beq_self_eq_true, ↓reduceIte]
        rw [ih (k + 1) _ _ (by omega), h1, h1]; simp [add_assoc]
      · simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte]
        by_cases hcm1 : c = -1
        · simp only [hcm1, beq_self_eq_true, ↓reduceIte]
          rw [ih (k + 1) _ _ (by omega), hm1, hm1]; simp [add_assoc]
        · simp only [beq_false_of_ne hcm1, Bool.false_eq_true, ↓reduceIte]
          rw [ih (k + 1) _ _ (by omega), hc, hc]; simp [add_assoc]

/-- `R1CSShape.evalRowDualFast` agrees identically with `(row.eval z1, row.eval z2)`. -/
theorem R1CSShape.evalRowDualFast_eq_eval (row : Row F) (z1 z2 : Array F) :
    R1CSShape.evalRowDualFast row z1 z2 = (row.eval z1, row.eval z2) := by
  unfold R1CSShape.evalRowDualFast
  rw [R1CSShape.evalRowDualLoop_eq, List.drop_zero, zero_add, zero_add, Row.eval_eq_list, Row.eval_eq_list]

/-- List specification of parallel sparse matrix-vector multiplication `R1CSShape.mulVec`. -/
theorem R1CSShape.mulVec_toList (M : Array (Row F)) (z : Array F) :
    (R1CSShape.mulVec M z).toList =
      (List.range' 0 M.size).map fun i => (M.getD i #[]).eval z := by
  unfold R1CSShape.mulVec
  rw [Lurk.Util.parallelMap_eq_ofFn, Array.toList_ofFn]
  apply List.ext_getElem
  · simp
  · intro i h1 _; have hi : i < M.size := by simpa using h1
    simp [hi, R1CSShape.evalRowFast_eq_eval, Array.getD]

@[simp] theorem R1CSShape.mulVec_size (M : Array (Row F)) (z : Array F) :
    (R1CSShape.mulVec M z).size = M.size := by
  simpa using congrArg List.length (R1CSShape.mulVec_toList M z)

theorem R1CSShape.mulVec_getElem (M : Array (Row F)) (z : Array F) {i : Nat}
    (hi : i < (R1CSShape.mulVec M z).size) :
    (R1CSShape.mulVec M z)[i] = (M[i]'(by simpa using hi)).eval z := by
  have hi' : i < M.size := by simpa using hi
  have h := congrArg (fun l => l[i]?) (R1CSShape.mulVec_toList M z)
  simp [hi', Array.getD] at h; exact h

end LinearAlgebra

/-! ## Section 3: Polymorphic Relaxed R1CS Algebra (Completeness & 3-Challenge Extraction) -/

section PolymorphicAlgebra

variable {F : Type} [FieldModel F]

instance (shape : R1CSShape F) (z : Array F) (i : Nat) : Decidable (shape.RowSat z i) :=
  inferInstanceAs (Decidable (_ = _))

instance (shape : R1CSShape F) (z E : Array F) (u : F) (i : Nat) :
    Decidable (shape.RowSatRelaxed z E u i) :=
  inferInstanceAs (Decidable (_ = _))

private theorem evalRow_ite_eq {evalFn : Row F → Array F → F}
    (heval : ∀ r z, evalFn r z = r.eval z) (M : Array (Row F)) (z : Array F) (i : Nat) :
    (if h : i < M.size then evalFn M[i] z else 0) = (M.getD i #[]).eval z := by
  by_cases h : i < M.size <;> simp [Array.getD, h, heval]

private theorem evalRowDual_ite_eq {evalFn : Row F → Array F → Array F → F × F}
    (heval : ∀ r z1 z2, evalFn r z1 z2 = (r.eval z1, r.eval z2))
    (M : Array (Row F)) (z1 z2 : Array F) (i : Nat) :
    (if h : i < M.size then evalFn M[i] z1 z2 else (0, 0)) =
      ((M.getD i #[]).eval z1, (M.getD i #[]).eval z2) := by
  by_cases h : i < M.size <;> simp [Array.getD, h, heval]

/-- Generic `SatConstraints` equivalence for any parallel row evaluator agreeing with `Row.eval`. -/
private theorem isSatConstraints_iff_of_eval
    (evalFn : Row F → Array F → F) (heval : ∀ r z, evalFn r z = r.eval z)
    (eqFn : F → F → Bool) (heq : ∀ a b, eqFn a b = true ↔ a = b)
    (shape : R1CSShape F) (W X : Array F) :
    (if !shape.isWellFormed then false
     else if W.size != shape.numAux || X.size != shape.numPub then false
     else
       let z := R1CSShape.assemble W X
       Lurk.Util.parallelAll shape.numCons 512 16 256 fun i =>
         let az := if ha : i < shape.r1cs.a.size then evalFn shape.r1cs.a[i] z else 0
         let bz := if hb : i < shape.r1cs.b.size then evalFn shape.r1cs.b[i] z else 0
         let cz := if hc : i < shape.r1cs.c.size then evalFn shape.r1cs.c[i] z else 0
         eqFn (az * bz) cz) = true ↔ shape.SatConstraints W X := by
  unfold R1CSShape.SatConstraints
  by_cases hwf : shape.isWellFormed = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hsz : W.size = shape.numAux ∧ X.size = shape.numPub
    · simp only [hsz.1, hsz.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        true_and, Lurk.Util.parallelAll_eq_true_iff]
      refine forall₂_congr fun i _ => ?_
      simp only [evalRow_ite_eq heval, heq]; rfl
    · have hszb : (W.size != shape.numAux || X.size != shape.numPub) = true := by
        by_cases hW : W.size = shape.numAux <;> simp [hW, bne_iff_ne]
        exact fun h => hsz ⟨hW, h⟩
      simp only [hszb, ↓reduceIte, Bool.false_eq_true, false_iff]
      exact fun ⟨h1, h2, _⟩ => hsz ⟨h1, h2⟩
  · simp [hwf]

/-- Generic `SatRelaxedConstraints` equivalence for any parallel row evaluator agreeing with `Row.eval`. -/
private theorem isSatRelaxedConstraints_iff_of_eval
    (evalFn : Row F → Array F → F) (heval : ∀ r z, evalFn r z = r.eval z)
    (eqFn : F → F → Bool) (heq : ∀ a b, eqFn a b = true ↔ a = b)
    (shape : R1CSShape F) (W E : Array F) (u : F) (X : Array F) :
    (if !shape.isWellFormed then false
     else if W.size != shape.numAux || E.size != shape.numCons || X.size != shape.numPub then false
     else
       let z := R1CSShape.assembleRelaxed W u X
       Lurk.Util.parallelAll shape.numCons 512 16 256 fun i =>
         let az := if ha : i < shape.r1cs.a.size then evalFn shape.r1cs.a[i] z else 0
         let bz := if hb : i < shape.r1cs.b.size then evalFn shape.r1cs.b[i] z else 0
         let cz := if hc : i < shape.r1cs.c.size then evalFn shape.r1cs.c[i] z else 0
         let ei := if he : i < E.size then E[i] else 0
         eqFn (az * bz) (u * cz + ei)) = true ↔ shape.SatRelaxedConstraints W E u X := by
  unfold R1CSShape.SatRelaxedConstraints
  by_cases hwf : shape.isWellFormed = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hsz : W.size = shape.numAux ∧ E.size = shape.numCons ∧ X.size = shape.numPub
    · simp only [hsz.1, hsz.2.1, hsz.2.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, true_and, Lurk.Util.parallelAll_eq_true_iff]
      refine forall₂_congr fun i hi => ?_
      unfold R1CSShape.RowSatRelaxed
      simp only [evalRow_ite_eq heval, heq, hi, ↓reduceDIte,
        ArrayLemmas.array_getD_eq_getElem E i 0 (hsz.2.1.symm ▸ hi)]
    · have hszb : (W.size != shape.numAux || E.size != shape.numCons || X.size != shape.numPub) = true := by
        by_cases hW : W.size = shape.numAux
        · by_cases hE : E.size = shape.numCons
          · simp [hW, hE, bne_iff_ne.mpr fun h => hsz ⟨hW, hE, h⟩]
          · simp [hW, bne_iff_ne.mpr hE]
        · simp [bne_iff_ne.mpr hW]
      simp only [hszb, ↓reduceIte, Bool.false_eq_true, false_iff]
      exact fun ⟨h1, h2, h3, _⟩ => hsz ⟨h1, h2, h3⟩
  · simp [hwf]

/-- Exact equivalence between parallel `isSatConstraints` and algebraic `SatConstraints`. -/
theorem isSatConstraints_eq_true_iff (shape : R1CSShape F) (W X : Array F) :
    isSatConstraints shape W X = true ↔ shape.SatConstraints W X := by
  unfold isSatConstraints
  exact isSatConstraints_iff_of_eval R1CSShape.evalRowFast R1CSShape.evalRowFast_eq_eval
    (· == ·) (fun _ _ => beq_iff_eq) shape W X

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
  unfold isSatRelaxedConstraints
  exact isSatRelaxedConstraints_iff_of_eval R1CSShape.evalRowFast R1CSShape.evalRowFast_eq_eval
    (· == ·) (fun _ _ => beq_iff_eq) shape W E u X

/-- Exact list specification of parallel `computeCrossTermGeneral`. -/
theorem computeCrossTermGeneral_toList (shape : R1CSShape F) (u1 u2 : F) (z1 z2 : Array F) :
    (computeCrossTermGeneral shape u1 u2 z1 z2).toList =
      (List.range' 0 shape.numCons).map (shape.CrossTermAt u1 u2 z1 z2) := by
  unfold computeCrossTermGeneral
  rw [Lurk.Util.parallelMap_eq_ofFn, Array.toList_ofFn]
  apply List.ext_getElem
  · simp
  · intro i _ _; simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range',
      Nat.zero_add, Nat.one_mul, evalRowDual_ite_eq R1CSShape.evalRowDualFast_eq_eval]; rfl

/-- Exact list specification of parallel `computeCrossTerm`. -/
theorem computeCrossTerm_toList (shape : R1CSShape F) (u1 : F) (z1 z2 : Array F) :
    (computeCrossTerm shape u1 z1 z2).toList =
      (List.range' 0 shape.numCons).map (shape.CrossTermAt u1 1 z1 z2) := by
  unfold computeCrossTerm
  rw [Lurk.Util.parallelMap_eq_ofFn, Array.toList_ofFn]
  apply List.ext_getElem
  · simp
  · intro i _ _; simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range',
      Nat.zero_add, Nat.one_mul, evalRowDual_ite_eq R1CSShape.evalRowDualFast_eq_eval]
    simp [R1CSShape.CrossTermAt]

theorem computeCrossTerm_eq_general (shape : R1CSShape F) (u1 : F) (z1 z2 : Array F) :
    computeCrossTerm shape u1 z1 z2 = computeCrossTermGeneral shape u1 1 z1 z2 :=
  Array.toList_inj.mp (by rw [computeCrossTerm_toList, computeCrossTermGeneral_toList])

@[simp] theorem computeCrossTerm_size (shape : R1CSShape F) (u1 : F) (z1 z2 : Array F) :
    (computeCrossTerm shape u1 z1 z2).size = shape.numCons := by
  simpa using congrArg List.length (computeCrossTerm_toList shape u1 z1 z2)

theorem computeCrossTerm_getElem (shape : R1CSShape F) (u1 : F) (z1 z2 : Array F) {i : Nat}
    (hi : i < (computeCrossTerm shape u1 z1 z2).size) :
    (computeCrossTerm shape u1 z1 z2)[i] = shape.CrossTermAt u1 1 z1 z2 i := by
  have hi' : i < shape.numCons := by simpa using hi
  have h := congrArg (fun l => l[i]?) (computeCrossTerm_toList shape u1 z1 z2)
  simp [hi'] at h; exact h

theorem computeCrossTerm_getD (shape : R1CSShape F) (u1 : F) (z1 z2 : Array F) {i : Nat}
    (hi : i < shape.numCons) :
    (computeCrossTerm shape u1 z1 z2).getD i 0 = shape.CrossTermAt u1 1 z1 z2 i := by
  rw [ArrayLemmas.array_getD_eq_getElem _ _ _ (by simpa using hi), computeCrossTerm_getElem]

/-- When `u1 = 0` and `z1` is all-zero, `computeCrossTerm shape 0 z1 z2` is identically the zero
vector `Array.replicate shape.numCons 0` (justifying `commitT`'s zero-`U1` fast path). -/
theorem computeCrossTerm_zero_left (shape : R1CSShape F) {z1 : Array F} (z2 : Array F)
    (hz1 : ∀ j (hj : j < z1.size), z1[j] = 0) :
    computeCrossTerm shape 0 z1 z2 = Array.replicate shape.numCons 0 := by
  apply Array.ext
  · simp
  · intro i _ _
    simp [computeCrossTerm_getElem, R1CSShape.CrossTermAt, Row.eval_zero_of_forall _ hz1]

/-- Unwrapping `RelaxedR1CSWitness.fold` (both sequential and `Task.spawn` branches coincide). -/
theorem RelaxedR1CSWitness.fold_eq (U1 : RelaxedR1CSWitness F) (u2 : R1CSWitness F)
    (T : Array F) (rT r : F) :
    U1.fold u2 T rT r =
      { W := vecAddScaled U1.W u2.W r
        E := vecAddScaled U1.E T r
        rW := U1.rW + r * u2.rW
        rE := U1.rE + r * rT } := by
  unfold RelaxedR1CSWitness.fold; split_ifs <;> rfl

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
      (RelaxedR1CSWitness.default shape).W (RelaxedR1CSWitness.default shape).E
      0 (Array.replicate shape.numPub 0) :=
  shape.satRelaxedConstraints_default hwf

theorem isSatRelaxedConstraints_default (shape : R1CSShape F) (hwf : shape.isWellFormed = true) :
    isSatRelaxedConstraints shape
      (RelaxedR1CSWitness.default shape).W (RelaxedR1CSWitness.default shape).E
      0 (Array.replicate shape.numPub 0) = true :=
  (isSatRelaxedConstraints_eq_true_iff ..).mpr (satRelaxedConstraints_default shape hwf)

/-- Standard R1CS satisfaction is equivalent to relaxed R1CS satisfaction with `E = 0` and `u = 1`. -/
theorem satRelaxedConstraints_fromR1CS_iff (shape : R1CSShape F) (W X : Array F) :
    shape.SatConstraints W X ↔
      shape.SatRelaxedConstraints W (Array.replicate shape.numCons 0) 1 X :=
  ⟨shape.satRelaxedConstraints_fromR1CS, fun ⟨hwf, hW, _, hX, hrows⟩ =>
    ⟨hwf, hW, hX, fun i hi => by
      simpa [R1CSShape.RowSatRelaxed, R1CSShape.RowSat, R1CSShape.assemble, hi] using hrows i hi⟩⟩

/-! ### Core Nova quadratic folding identity, completeness, and 3-challenge extraction -/

/-- Fundamental quadratic polynomial identity for Nova folding at row `i`. -/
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
  dsimp only; rw [Row.eval_vecAddScaled, Row.eval_vecAddScaled, Row.eval_vecAddScaled, vecAddScaled_getD]
  unfold R1CSShape.CrossTermAt; ring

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
  dsimp only
  refine ⟨hwf, by simp [hW1, hW2], by simp [hE1], by simp [hX1, hX2], fun i hi => ?_⟩
  unfold R1CSShape.RowSatRelaxed
  rw [R1CSShape.assembleRelaxed_vecAddScaled_one u1 r (hW1.trans hW2.symm) (hX1.trans hX2.symm)]
  apply sub_eq_zero.mp; rw [row_fold_quadratic_identity]
  rw [sub_eq_zero.mpr (hrows1 i hi), sub_eq_zero.mpr (hrows2 i hi), computeCrossTerm_getD shape u1 _ _ hi]
  ring

/-- Folding completeness stated directly on `isSatRelaxedConstraints` and `RelaxedR1CSWitness.fold`. -/
theorem isSatRelaxedConstraints_fold (shape : R1CSShape F)
    {W1 : RelaxedR1CSWitness F} {W2 : R1CSWitness F} {X1 X2 : Array F} {u1 rT r : F}
    (h1 : isSatRelaxedConstraints shape W1.W W1.E u1 X1 = true)
    (h2 : isSatConstraints shape W2.W X2 = true) :
    let T := computeCrossTerm shape u1 (R1CSShape.assembleRelaxed W1.W u1 X1) (R1CSShape.assemble W2.W X2)
    let W' := W1.fold W2 T rT r
    isSatRelaxedConstraints shape W'.W W'.E (u1 + r) (vecAddScaled X1 X2 r) = true := by
  dsimp only; rw [RelaxedR1CSWitness.fold_eq, isSatRelaxedConstraints_eq_true_iff]
  exact satRelaxedConstraints_fold shape
    ((isSatRelaxedConstraints_eq_true_iff ..).mp h1) ((isSatConstraints_eq_true_iff ..).mp h2) r

/-- **3-point Vandermonde lemma over a field**: a quadratic polynomial `c₀ + r · c₁ + r² · c₂`
vanishing at 3 pairwise distinct field points `r₁, r₂, r₃` has all coefficients zero. -/
theorem quadratic_zero_of_three_roots {c0 c1 c2 r1 r2 r3 : F}
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (heq1 : c0 + r1 * c1 + r1 ^ 2 * c2 = 0)
    (heq2 : c0 + r2 * c1 + r2 ^ 2 * c2 = 0)
    (heq3 : c0 + r3 * c1 + r3 ^ 2 * c2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 :=
  quad_zero_of_three_roots h12 h13 h23 (by simpa [sq] using heq1)
    (by simpa [sq] using heq2) (by simpa [sq] using heq3)

/-- **3-challenge Vandermonde extraction soundness (polymorphic over `[FieldModel F]`)**:
extracts `(W1, E1, u1, X1)` relaxed satisfaction, `(W2, X2)` standard satisfaction, and `T`. -/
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
  have hrow : ∀ i < shape.numCons,
      shape.RowSatRelaxed (R1CSShape.assembleRelaxed W1 u1 X1) E1 u1 i ∧
      shape.RowSat (R1CSShape.assemble W2 X2) i ∧
      T.getD i 0 = shape.CrossTermAt u1 1 (R1CSShape.assembleRelaxed W1 u1 X1) (R1CSShape.assemble W2 X2) i := by
    intro i hi
    set z1 := R1CSShape.assembleRelaxed W1 u1 X1
    set z2 := R1CSShape.assemble W2 X2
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
      rw [R1CSShape.assembleRelaxed_vecAddScaled_one u1 r (hW1.trans hW2.symm) (hX1.trans hX2.symm)] at hri
      rw [← row_fold_quadratic_identity shape z1 z2 E1 T u1 r i]
      exact sub_eq_zero.mpr hri
    obtain ⟨hc0, hc1, hc2⟩ := quadratic_zero_of_three_roots h12 h13 h23
      (hpoly r1 hsat1) (hpoly r2 hsat2) (hpoly r3 hsat3)
    exact ⟨sub_eq_zero.mp hc0, sub_eq_zero.mp hc2, (sub_eq_zero.mp hc1).symm⟩
  refine ⟨⟨hsat1.1, hW1, hE1, hX1, fun i hi => (hrow i hi).1⟩,
    ⟨hsat1.1, hW2, hX2, fun i hi => (hrow i hi).2.1⟩, ?_⟩
  apply Array.ext
  · simp [hT]
  · intro i hi1 _
    rw [computeCrossTerm_getElem]
    simpa [Array.getD, hi1] using (hrow i (hT ▸ hi1)).2.2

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
  obtain ⟨h1, h2, hTeq⟩ := extract_of_three_challenges shape hW1 hW2 hE1 hT hX1 hX2 h12 h13 h23 hsat1 hsat2 hsat3
  exact ⟨(isSatRelaxedConstraints_eq_true_iff ..).mpr h1, (isSatConstraints_eq_true_iff ..).mpr h2, hTeq⟩

end PolymorphicAlgebra

/-! ## Section 4: Unboxed 4-Limb Fast-Path Equivalence (`Pallas` / `VestaFp` and `Vesta` / `PallasFp`) -/

section ConcreteFastPaths

private theorem uint64_or_eq_zero_iff (a b : UInt64) :
    a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hbv : a.toBitVec ||| b.toBitVec = 0 := congrArg UInt64.toBitVec h
    have h0 : ∀ x y : BitVec 64, x ||| y = 0 → x = 0 := fun x y hxy =>
      BitVec.eq_of_getLsbD_eq fun i => by
        have hi := congrArg (·.getLsbD i) hxy; simp only [BitVec.getLsbD_or] at hi ⊢
        cases hx : x.getLsbD i <;> simp_all
    exact ⟨UInt64.toBitVec_inj.mp (h0 _ _ hbv),
           UInt64.toBitVec_inj.mp (h0 _ _ (by rwa [BitVec.or_comm]))⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem limbs4_eq_bool_iff (a b : Limbs4) :
    (a.l0 == b.l0 && a.l1 == b.l1 && a.l2 == b.l2 && a.l3 == b.l3) = true ↔ a = b := by
  cases a; cases b; simp [Bool.and_eq_true, beq_iff_eq, and_assoc]

private theorem limbs4_or_ne_zero_iff (v : Limbs4) :
    ((v.l0 ||| v.l1 ||| v.l2 ||| v.l3) != 0) = true ↔ v ≠ Limbs4.zero := by
  cases v; simp only [bne_iff_ne, ne_eq, Limbs4.zero, Limbs4.mk.injEq, uint64_or_eq_zero_iff]; tauto

/-- Generic unboxed 4-limb single-entry step specification, shared by `VestaFp` and `PallasFp`. -/
private theorem limbs4_rowStep_eq {F : Type} [FieldModel F]
    (val : F → Limbs4) (modL : Limbs4) (negInv : UInt64) (rMod : Limbs4) (negOne : F)
    (hext : ∀ {a b : F}, val a = val b → a = b)
    (h1 : val 1 = rMod) (hm1 : negOne = -1) (h0 : val 0 = Limbs4.zero)
    (hadd : ∀ a b : F, Limbs4.addMod modL (val a) (val b) = val (a + b))
    (hsub : ∀ a b : F, Limbs4.subMod modL (val a) (val b) = val (a - b))
    (hmul : ∀ a b : F, Limbs4.montMul modL negInv (val a) (val b) = val (a * b))
    (acc c v : F) :
    (if ((val c).l0 == rMod.l0 && (val c).l1 == rMod.l1 &&
          (val c).l2 == rMod.l2 && (val c).l3 == rMod.l3) = true then
        Limbs4.addMod modL (val acc) (val v)
      else if ((val c).l0 == (val negOne).l0 && (val c).l1 == (val negOne).l1 &&
          (val c).l2 == (val negOne).l2 && (val c).l3 == (val negOne).l3) = true then
        Limbs4.subMod modL (val acc) (val v)
      else if (((val v).l0 ||| (val v).l1 ||| (val v).l2 ||| (val v).l3) != 0) = true then
        Limbs4.addMod modL (val acc) (Limbs4.montMul modL negInv (val c) (val v))
      else val acc) = val (acc + c * v) := by
  split_ifs with hb1 hb2 hnz
  · rw [hext (((limbs4_eq_bool_iff _ _).mp hb1).trans h1.symm), one_mul, hadd]
  · rw [hext ((limbs4_eq_bool_iff _ _).mp hb2), hm1, hsub]; congr 1; ring
  · rw [hmul, hadd]
  · have hv0 : v = 0 := hext (by
      by_contra hne; exact hnz ((limbs4_or_ne_zero_iff (val v)).mpr (h0 ▸ hne)))
    simp [hv0]

/-- Generic unboxed 4-limb dual-entry step helpers for `evalRowDual{Vesta,Pallas}Loop`. -/
private theorem limbs4_dualStep_add {F : Type} [FieldModel F]
    (val : F → Limbs4) (modL : Limbs4)
    (hadd : ∀ a b : F, Limbs4.addMod modL (val a) (val b) = val (a + b))
    (j : Nat) (z : Array F) (acc : F) :
    (if hj : j < z.size then Limbs4.addMod modL (val acc) (val z[j]) else val acc) =
      val (acc + 1 * z.getD j 0) := by
  by_cases hj : j < z.size <;> simp [Array.getD, hj, hadd]

private theorem limbs4_dualStep_sub {F : Type} [FieldModel F]
    (val : F → Limbs4) (modL : Limbs4) (negOne : F) (hm1 : negOne = -1)
    (hsub : ∀ a b : F, Limbs4.subMod modL (val a) (val b) = val (a - b))
    (j : Nat) (z : Array F) (acc : F) :
    (if hj : j < z.size then Limbs4.subMod modL (val acc) (val z[j]) else val acc) =
      val (acc + negOne * z.getD j 0) := by
  by_cases hj : j < z.size
  · simp only [hj, ↓reduceDIte, ArrayLemmas.array_getD_eq_getElem z j 0 hj, hm1, hsub]
    congr 1; ring
  · simp [Array.getD, hj]

private theorem limbs4_dualStep_mul {F : Type} [FieldModel F]
    (val : F → Limbs4) (modL : Limbs4) (negInv : UInt64)
    (hext : ∀ {a b : F}, val a = val b → a = b) (h0 : val 0 = Limbs4.zero)
    (hadd : ∀ a b : F, Limbs4.addMod modL (val a) (val b) = val (a + b))
    (hmul : ∀ a b : F, Limbs4.montMul modL negInv (val a) (val b) = val (a * b))
    (j : Nat) (c : F) (z : Array F) (acc : F) :
    (if hj : j < z.size then
      let v := val z[j]
      if ((v.l0 ||| v.l1 ||| v.l2 ||| v.l3) != 0) = true then
        Limbs4.addMod modL (val acc) (Limbs4.montMul modL negInv (val c) v)
      else val acc
    else val acc) = val (acc + c * z.getD j 0) := by
  by_cases hj : j < z.size
  · simp only [hj, ↓reduceDIte, ArrayLemmas.array_getD_eq_getElem z j 0 hj]
    split_ifs with hnz
    · rw [hmul, hadd]
    · have hv0 : z[j] = 0 := hext (by
        by_contra hne; exact hnz ((limbs4_or_ne_zero_iff (val z[j])).mpr (h0 ▸ hne)))
      simp [hv0]
  · simp [Array.getD, hj]

/-- Generic `computeCrossTermFast = computeCrossTerm` given dual row evaluation agreement. -/
private theorem computeCrossTerm_of_evalDual {F : Type} [FieldModel F]
    (evalDual : Row F → Array F → Array F → F × F)
    (heval : ∀ r z1 z2, evalDual r z1 z2 = (r.eval z1, r.eval z2))
    (shape : R1CSShape F) (u1 : F) (z1 z2 : Array F) :
    (Lurk.Util.parallelMap shape.numCons 512 16 256 fun i =>
      let (az1, az2) := if ha : i < shape.r1cs.a.size then evalDual shape.r1cs.a[i] z1 z2 else (0, 0)
      let (bz1, bz2) := if hb : i < shape.r1cs.b.size then evalDual shape.r1cs.b[i] z1 z2 else (0, 0)
      let (cz1, cz2) := if hc : i < shape.r1cs.c.size then evalDual shape.r1cs.c[i] z1 z2 else (0, 0)
      az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1) = computeCrossTerm shape u1 z1 z2 := by
  apply Array.toList_inj.mp
  rw [computeCrossTerm_toList, Lurk.Util.parallelMap_eq_ofFn, Array.toList_ofFn]
  apply List.ext_getElem
  · simp
  · intro i _ _; simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range',
      Nat.zero_add, Nat.one_mul, evalRowDual_ite_eq heval]; simp [R1CSShape.CrossTermAt]

/-- Generic `isSatConstraintsFast = isSatConstraints` given row evaluation agreement. -/
private theorem isSatConstraints_of_eval {F : Type} [FieldModel F]
    (evalFn : Row F → Array F → F) (heval : ∀ r z, evalFn r z = r.eval z)
    (eqFn : F → F → Bool) (heq : ∀ a b, eqFn a b = true ↔ a = b)
    (shape : R1CSShape F) (W X : Array F) :
    (if !shape.isWellFormed then false
     else if W.size != shape.numAux || X.size != shape.numPub then false
     else
       let z := R1CSShape.assemble W X
       Lurk.Util.parallelAll shape.numCons 512 16 256 fun i =>
         let az := if ha : i < shape.r1cs.a.size then evalFn shape.r1cs.a[i] z else 0
         let bz := if hb : i < shape.r1cs.b.size then evalFn shape.r1cs.b[i] z else 0
         let cz := if hc : i < shape.r1cs.c.size then evalFn shape.r1cs.c[i] z else 0
         eqFn (az * bz) cz) = isSatConstraints shape W X :=
  Bool.eq_iff_iff.mpr ((isSatConstraints_iff_of_eval evalFn heval eqFn heq shape W X).trans
    (isSatConstraints_eq_true_iff shape W X).symm)

/-- Generic `isSatRelaxedConstraintsFast = isSatRelaxedConstraints` given row evaluation agreement. -/
private theorem isSatRelaxedConstraints_of_eval {F : Type} [FieldModel F]
    (evalFn : Row F → Array F → F) (heval : ∀ r z, evalFn r z = r.eval z)
    (eqFn : F → F → Bool) (heq : ∀ a b, eqFn a b = true ↔ a = b)
    (shape : R1CSShape F) (W E : Array F) (u : F) (X : Array F) :
    (if !shape.isWellFormed then false
     else if W.size != shape.numAux || E.size != shape.numCons || X.size != shape.numPub then false
     else
       let z := R1CSShape.assembleRelaxed W u X
       Lurk.Util.parallelAll shape.numCons 512 16 256 fun i =>
         let az := if ha : i < shape.r1cs.a.size then evalFn shape.r1cs.a[i] z else 0
         let bz := if hb : i < shape.r1cs.b.size then evalFn shape.r1cs.b[i] z else 0
         let cz := if hc : i < shape.r1cs.c.size then evalFn shape.r1cs.c[i] z else 0
         let ei := if he : i < E.size then E[i] else 0
         eqFn (az * bz) (u * cz + ei)) = isSatRelaxedConstraints shape W E u X :=
  Bool.eq_iff_iff.mpr ((isSatRelaxedConstraints_iff_of_eval evalFn heval eqFn heq shape W E u X).trans
    (isSatRelaxedConstraints_eq_true_iff shape W E u X).symm)

/-! ### `Lurk.Nova.Pallas` (`VestaFp`) unboxed kernels -/

namespace Pallas

/-- `toVestaFp` is a left inverse to `.val` on canonical `VestaFp` elements. -/
@[simp] theorem toVestaFp_val (x : VestaFp) : toVestaFp x.val = x := by
  unfold toVestaFp
  simp [(Limbs4.lt_iff x.val Pasta.qLimbs).mpr (Pasta.qLimbs_toNat.symm ▸ x.isLt)]

/-- Unboxed 4-limb `evalRowVestaLoop` agrees exactly with `rowListEval` over `VestaFp`. -/
theorem evalRowVestaLoop_eq (row : Row VestaFp) (z : Array VestaFp) (k : Nat) (acc : VestaFp) :
    evalRowVestaLoop row z (-VestaFp.one).val k acc.val.l0 acc.val.l1 acc.val.l2 acc.val.l3 =
      acc + rowListEval (row.toList.drop k) z := by
  generalize hn : row.size - k = n
  induction n generalizing k acc with
  | zero =>
      have hk : ¬ k < row.size := by omega
      rw [evalRowVestaLoop]; simp only [hk, ↓reduceDIte]
      rw [List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hk), rowListEval_nil, add_zero]
      exact toVestaFp_val acc
  | succ n ih =>
      have hk : k < row.size := by omega
      rw [evalRowVestaLoop]; simp only [hk, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons (by simpa using hk), show row.toList[k] = row[k] from rfl, rowListEval_cons]
      by_cases hj : row[k].1 < z.size
      · simp only [hj, ↓reduceDIte]
        have hstep := limbs4_rowStep_eq VestaFp.val Pasta.qLimbs Pasta.qNegInv Pasta.qRMod (-VestaFp.one)
          VestaFp.ext rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) acc row[k].2 z[row[k].1]
        rw [hstep, ih (k + 1) _ (by omega), ArrayLemmas.array_getD_eq_getElem z _ 0 hj, add_assoc]
      · simp only [hj, ↓reduceDIte]
        rw [ih (k + 1) acc (by omega), ArrayLemmas.array_getD_eq_default z _ 0 (by omega), mul_zero, zero_add]

/-- Corollary: starting `evalRowVestaLoop` at `k = 0` with zero accumulator computes `row.eval z`. -/
theorem evalRowVestaLoop_zero_eq_eval (row : Row VestaFp) (z : Array VestaFp) :
    evalRowVestaLoop row z (-VestaFp.one).val 0 0 0 0 0 = row.eval z := by
  have h := evalRowVestaLoop_eq row z 0 0
  rwa [List.drop_zero, zero_add, ← Row.eval_eq_list] at h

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
      rw [evalRowDualVestaLoop]; simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = [] := List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hk)
      rw [hdrop, rowListEval_nil, rowListEval_nil, add_zero, add_zero, toVestaFp_val, toVestaFp_val]
  | succ n ih =>
      have hk : k < row.size := by omega
      rw [evalRowDualVestaLoop]; simp only [hk, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons (by simpa using hk), show row.toList[k] = row[k] from rfl,
          rowListEval_cons, rowListEval_cons]
      set j := row[k].1; set c := row[k].2
      cases hb1 : (c.val.l0 == Pasta.qRMod.l0 && c.val.l1 == Pasta.qRMod.l1 &&
          c.val.l2 == Pasta.qRMod.l2 && c.val.l3 == Pasta.qRMod.l3)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hb2 : (c.val.l0 == (-VestaFp.one).val.l0 && c.val.l1 == (-VestaFp.one).val.l1 &&
            c.val.l2 == (-VestaFp.one).val.l2 && c.val.l3 == (-VestaFp.one).val.l3)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [limbs4_dualStep_mul VestaFp.val Pasta.qLimbs Pasta.qNegInv VestaFp.ext rfl (fun _ _ => rfl) (fun _ _ => rfl) j c z1 acc1,
              limbs4_dualStep_mul VestaFp.val Pasta.qLimbs Pasta.qNegInv VestaFp.ext rfl (fun _ _ => rfl) (fun _ _ => rfl) j c z2 acc2,
              ih (k + 1) _ _ (by omega)]; simp only [add_assoc]
        · simp only [↓reduceIte]
          have hc : c = -VestaFp.one := VestaFp.ext ((limbs4_eq_bool_iff c.val (-VestaFp.one).val).mp hb2)
          rw [limbs4_dualStep_sub VestaFp.val Pasta.qLimbs (-VestaFp.one) rfl (fun _ _ => rfl) j z1 acc1,
              limbs4_dualStep_sub VestaFp.val Pasta.qLimbs (-VestaFp.one) rfl (fun _ _ => rfl) j z2 acc2,
              ih (k + 1) _ _ (by omega), hc]; simp only [add_assoc]
      · simp only [↓reduceIte]
        have hc : c = 1 := VestaFp.ext ((limbs4_eq_bool_iff c.val Pasta.qRMod).mp hb1)
        rw [limbs4_dualStep_add VestaFp.val Pasta.qLimbs (fun _ _ => rfl) j z1 acc1,
            limbs4_dualStep_add VestaFp.val Pasta.qLimbs (fun _ _ => rfl) j z2 acc2,
            ih (k + 1) _ _ (by omega), hc]; simp only [add_assoc]

/-- Corollary: starting `evalRowDualVestaLoop` at `k = 0` with zero accumulators computes
`(row.eval z1, row.eval z2)`. -/
theorem evalRowDualVestaLoop_zero_eq_eval (row : Row VestaFp) (z1 z2 : Array VestaFp) :
    evalRowDualVestaLoop row z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0 =
      (row.eval z1, row.eval z2) := by
  have h := evalRowDualVestaLoop_eq row z1 z2 0 0 0
  rwa [List.drop_zero, zero_add, zero_add, ← Row.eval_eq_list, ← Row.eval_eq_list] at h

/-- `Pallas.computeCrossTermFast` agrees identically with `computeCrossTerm`. -/
theorem computeCrossTermFast_eq (shape : R1CSShape VestaFp) (u1 : VestaFp)
    (z1 z2 : Array VestaFp) :
    computeCrossTermFast shape u1 z1 z2 = computeCrossTerm shape u1 z1 z2 :=
  computeCrossTerm_of_evalDual
    (fun r a b => evalRowDualVestaLoop r a b (-VestaFp.one).val 0 0 0 0 0 0 0 0 0)
    evalRowDualVestaLoop_zero_eq_eval shape u1 z1 z2

/-- Fused `Pallas.computeCrossTermAndSatFast` returns `(computeCrossTerm shape u1 z1 z2, isSat2)`
where `isSat2 = true ↔ ∀ i < shape.numCons, shape.RowSat z2 i`. -/
theorem computeCrossTermAndSatFast_spec (shape : R1CSShape VestaFp) (u1 : VestaFp)
    (z1 z2 : Array VestaFp) :
    (computeCrossTermAndSatFast shape u1 z1 z2).1 = computeCrossTerm shape u1 z1 z2 ∧
    ((computeCrossTermAndSatFast shape u1 z1 z2).2 = true ↔
      ∀ i < shape.numCons, shape.RowSat z2 i) := by
  have heval : ∀ (M : Array (Row VestaFp)) (i : Nat),
      (if h : i < M.size then
        evalRowDualVestaLoop M[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
       else (VestaFp.zero, VestaFp.zero)) = ((M.getD i #[]).eval z1, (M.getD i #[]).eval z2) :=
    fun M i => evalRowDual_ite_eq evalRowDualVestaLoop_zero_eq_eval M z1 z2 i
  have hrow : ∀ i,
      (let (az1, az2) := if ha : i < shape.r1cs.a.size then
          evalRowDualVestaLoop shape.r1cs.a[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
          else (VestaFp.zero, VestaFp.zero)
       let (bz1, bz2) := if hb : i < shape.r1cs.b.size then
          evalRowDualVestaLoop shape.r1cs.b[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
          else (VestaFp.zero, VestaFp.zero)
       let (cz1, cz2) := if hc : i < shape.r1cs.c.size then
          evalRowDualVestaLoop shape.r1cs.c[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0
          else (VestaFp.zero, VestaFp.zero)
       (az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1, az2 * bz2 != cz2)) =
      (shape.CrossTermAt u1 1 z1 z2 i, !decide (shape.RowSat z2 i)) := by
    intro i; dsimp only; rw [heval shape.r1cs.a i, heval shape.r1cs.b i, heval shape.r1cs.c i]
    refine Prod.ext (by simp [R1CSShape.CrossTermAt]) ?_
    by_cases heq : shape.RowSat z2 i
    · have h' : (shape.r1cs.a.getD i #[]).eval z2 * (shape.r1cs.b.getD i #[]).eval z2 =
          (shape.r1cs.c.getD i #[]).eval z2 := heq
      simp only [h', bne_self_eq_false, decide_eq_true heq, Bool.not_true]
    · have h' : (shape.r1cs.a.getD i #[]).eval z2 * (shape.r1cs.b.getD i #[]).eval z2 ≠
          (shape.r1cs.c.getD i #[]).eval z2 := heq
      simp only [bne_iff_ne.mpr h', decide_eq_false heq, Bool.not_false]
  have hrange : ∀ lo hi,
      let res := Id.run do
        let mut chunk := Array.emptyWithCapacity (hi - lo); let mut ok := true
        for i in [lo:hi] do
          let (az1, az2) := if ha : i < shape.r1cs.a.size then
            evalRowDualVestaLoop shape.r1cs.a[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0 else (VestaFp.zero, VestaFp.zero)
          let (bz1, bz2) := if hb : i < shape.r1cs.b.size then
            evalRowDualVestaLoop shape.r1cs.b[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0 else (VestaFp.zero, VestaFp.zero)
          let (cz1, cz2) := if hc : i < shape.r1cs.c.size then
            evalRowDualVestaLoop shape.r1cs.c[i] z1 z2 (-VestaFp.one).val 0 0 0 0 0 0 0 0 0 else (VestaFp.zero, VestaFp.zero)
          if az2 * bz2 != cz2 then ok := false
          chunk := chunk.push (az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1)
        return (chunk, ok)
      res.1.toList = (List.range' lo (hi - lo)).map (shape.CrossTermAt u1 1 z1 z2) ∧
        (res.2 = true ↔ ∀ i, lo ≤ i → i < hi → decide (shape.RowSat z2 i) = true) := fun lo hi => by
    dsimp only [bind, pure, Id.run]
    have h1 := fun i => congrArg Prod.fst (hrow i)
    have h2 := fun i => congrArg Prod.snd (hrow i)
    dsimp only at h1 h2; simp_rw [h1, h2]
    exact range_push_and_bool lo hi (shape.CrossTermAt u1 1 z1 z2) (fun i => decide (shape.RowSat z2 i))
  suffices hspec :
      (computeCrossTermAndSatFast shape u1 z1 z2).1.toList =
        (List.range' 0 shape.numCons).map (shape.CrossTermAt u1 1 z1 z2) ∧
      ((computeCrossTermAndSatFast shape u1 z1 z2).2 = true ↔
        ∀ i < shape.numCons, decide (shape.RowSat z2 i) = true) by
    exact ⟨Array.toList_inj.mp (hspec.1.trans (computeCrossTerm_toList shape u1 z1 z2).symm),
      hspec.2.trans (by simp only [decide_eq_true_eq])⟩
  unfold computeCrossTermAndSatFast; dsimp only [Id.run, pure]
  split_ifs with hlt
  · have h0 := hrange 0 shape.numCons
    exact ⟨h0.1, h0.2.trans (by simp only [Nat.zero_le, forall_true_left])⟩
  · exact parallelChunkMapAll_spec shape.numCons (min 16 ((shape.numCons + 255) / 256)) (by omega)
      _ (shape.CrossTermAt u1 1 z1 z2) (fun i => decide (shape.RowSat z2 i)) (fun lo hi _ => hrange lo hi)

/-- `Pallas.isSatConstraintsFast` agrees identically with `isSatConstraints`. -/
theorem isSatConstraintsFast_eq (shape : R1CSShape VestaFp) (W X : Array VestaFp) :
    isSatConstraintsFast shape W X = isSatConstraints shape W X := by
  unfold isSatConstraintsFast; dsimp only
  exact isSatConstraints_of_eval (fun r z => evalRowVestaLoop r z (-VestaFp.one).val 0 0 0 0 0)
    evalRowVestaLoop_zero_eq_eval (· == ·) (fun _ _ => beq_iff_eq) shape W X

/-- `Pallas.isSatRelaxedConstraintsFast` agrees identically with `isSatRelaxedConstraints`. -/
theorem isSatRelaxedConstraintsFast_eq (shape : R1CSShape VestaFp) (W E : Array VestaFp)
    (u : VestaFp) (X : Array VestaFp) :
    isSatRelaxedConstraintsFast shape W E u X = isSatRelaxedConstraints shape W E u X := by
  unfold isSatRelaxedConstraintsFast; dsimp only
  exact isSatRelaxedConstraints_of_eval (fun r z => evalRowVestaLoop r z (-VestaFp.one).val 0 0 0 0 0)
    evalRowVestaLoop_zero_eq_eval (· == ·) (fun _ _ => beq_iff_eq) shape W E u X

end Pallas

/-! ### `Lurk.Nova.Vesta` (`PallasFp`) unboxed kernels -/

namespace Vesta

/-- `toPallasFp` is a left inverse to `.val` on canonical `PallasFp` elements. -/
@[simp] theorem toPallasFp_val (x : PallasFp) : toPallasFp x.val = x := by
  unfold toPallasFp
  simp [(Limbs4.lt_iff x.val Pasta.pLimbs).mpr (Pasta.pLimbs_toNat.symm ▸ x.isLt)]

/-- Unboxed 4-limb `evalRowPallasLoop` agrees exactly with `rowListEval` over `PallasFp`. -/
theorem evalRowPallasLoop_eq (row : Row PallasFp) (z : Array PallasFp) (k : Nat) (acc : PallasFp) :
    evalRowPallasLoop row z (-PallasFp.one).val k acc.val.l0 acc.val.l1 acc.val.l2 acc.val.l3 =
      acc + rowListEval (row.toList.drop k) z := by
  generalize hn : row.size - k = n
  induction n generalizing k acc with
  | zero =>
      have hk : ¬ k < row.size := by omega
      rw [evalRowPallasLoop]; simp only [hk, ↓reduceDIte]
      rw [List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hk), rowListEval_nil, add_zero]
      exact toPallasFp_val acc
  | succ n ih =>
      have hk : k < row.size := by omega
      rw [evalRowPallasLoop]; simp only [hk, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons (by simpa using hk), show row.toList[k] = row[k] from rfl, rowListEval_cons]
      by_cases hj : row[k].1 < z.size
      · simp only [hj, ↓reduceDIte]
        have hstep := limbs4_rowStep_eq PallasFp.val Pasta.pLimbs Pasta.pNegInv Pasta.pRMod (-PallasFp.one)
          PallasFp.ext rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) acc row[k].2 z[row[k].1]
        rw [hstep, ih (k + 1) _ (by omega), ArrayLemmas.array_getD_eq_getElem z _ 0 hj, add_assoc]
      · simp only [hj, ↓reduceDIte]
        rw [ih (k + 1) acc (by omega), ArrayLemmas.array_getD_eq_default z _ 0 (by omega), mul_zero, zero_add]

/-- Corollary: starting `evalRowPallasLoop` at `k = 0` with zero accumulator computes `row.eval z`. -/
theorem evalRowPallasLoop_zero_eq_eval (row : Row PallasFp) (z : Array PallasFp) :
    evalRowPallasLoop row z (-PallasFp.one).val 0 0 0 0 0 = row.eval z := by
  have h := evalRowPallasLoop_eq row z 0 0
  rwa [List.drop_zero, zero_add, ← Row.eval_eq_list] at h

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
      rw [evalRowDualPallasLoop]; simp only [hk, ↓reduceDIte]
      have hdrop : row.toList.drop k = [] := List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hk)
      rw [hdrop, rowListEval_nil, rowListEval_nil, add_zero, add_zero, toPallasFp_val, toPallasFp_val]
  | succ n ih =>
      have hk : k < row.size := by omega
      rw [evalRowDualPallasLoop]; simp only [hk, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons (by simpa using hk), show row.toList[k] = row[k] from rfl,
          rowListEval_cons, rowListEval_cons]
      set j := row[k].1; set c := row[k].2
      cases hb1 : (c.val.l0 == Pasta.pRMod.l0 && c.val.l1 == Pasta.pRMod.l1 &&
          c.val.l2 == Pasta.pRMod.l2 && c.val.l3 == Pasta.pRMod.l3)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hb2 : (c.val.l0 == (-PallasFp.one).val.l0 && c.val.l1 == (-PallasFp.one).val.l1 &&
            c.val.l2 == (-PallasFp.one).val.l2 && c.val.l3 == (-PallasFp.one).val.l3)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [limbs4_dualStep_mul PallasFp.val Pasta.pLimbs Pasta.pNegInv PallasFp.ext rfl (fun _ _ => rfl) (fun _ _ => rfl) j c z1 acc1,
              limbs4_dualStep_mul PallasFp.val Pasta.pLimbs Pasta.pNegInv PallasFp.ext rfl (fun _ _ => rfl) (fun _ _ => rfl) j c z2 acc2,
              ih (k + 1) _ _ (by omega)]; simp only [add_assoc]
        · simp only [↓reduceIte]
          have hc : c = -PallasFp.one := PallasFp.ext ((limbs4_eq_bool_iff c.val (-PallasFp.one).val).mp hb2)
          rw [limbs4_dualStep_sub PallasFp.val Pasta.pLimbs (-PallasFp.one) rfl (fun _ _ => rfl) j z1 acc1,
              limbs4_dualStep_sub PallasFp.val Pasta.pLimbs (-PallasFp.one) rfl (fun _ _ => rfl) j z2 acc2,
              ih (k + 1) _ _ (by omega), hc]; simp only [add_assoc]
      · simp only [↓reduceIte]
        have hc : c = 1 := PallasFp.ext ((limbs4_eq_bool_iff c.val Pasta.pRMod).mp hb1)
        rw [limbs4_dualStep_add PallasFp.val Pasta.pLimbs (fun _ _ => rfl) j z1 acc1,
            limbs4_dualStep_add PallasFp.val Pasta.pLimbs (fun _ _ => rfl) j z2 acc2,
            ih (k + 1) _ _ (by omega), hc]; simp only [add_assoc]

/-- Corollary: starting `evalRowDualPallasLoop` at `k = 0` with zero accumulators computes
`(row.eval z1, row.eval z2)`. -/
theorem evalRowDualPallasLoop_zero_eq_eval (row : Row PallasFp) (z1 z2 : Array PallasFp) :
    evalRowDualPallasLoop row z1 z2 (-PallasFp.one).val 0 0 0 0 0 0 0 0 0 =
      (row.eval z1, row.eval z2) := by
  have h := evalRowDualPallasLoop_eq row z1 z2 0 0 0
  rwa [List.drop_zero, zero_add, zero_add, ← Row.eval_eq_list, ← Row.eval_eq_list] at h

/-- `Vesta.computeCrossTermFast` agrees identically with `computeCrossTerm`. -/
theorem computeCrossTermFast_eq (shape : R1CSShape PallasFp) (u1 : PallasFp)
    (z1 z2 : Array PallasFp) :
    computeCrossTermFast shape u1 z1 z2 = computeCrossTerm shape u1 z1 z2 :=
  computeCrossTerm_of_evalDual
    (fun r a b => evalRowDualPallasLoop r a b (-PallasFp.one).val 0 0 0 0 0 0 0 0 0)
    evalRowDualPallasLoop_zero_eq_eval shape u1 z1 z2

/-- `Vesta.isSatConstraintsFast` agrees identically with `isSatConstraints`. -/
theorem isSatConstraintsFast_eq (shape : R1CSShape PallasFp) (W X : Array PallasFp) :
    isSatConstraintsFast shape W X = isSatConstraints shape W X := by
  unfold isSatConstraintsFast; dsimp only
  exact isSatConstraints_of_eval (fun r z => evalRowPallasLoop r z (-PallasFp.one).val 0 0 0 0 0)
    evalRowPallasLoop_zero_eq_eval (· == ·) (fun _ _ => beq_iff_eq) shape W X

/-- `Vesta.isSatRelaxedConstraintsFast` agrees identically with `isSatRelaxedConstraints`. -/
theorem isSatRelaxedConstraintsFast_eq (shape : R1CSShape PallasFp) (W E : Array PallasFp)
    (u : PallasFp) (X : Array PallasFp) :
    isSatRelaxedConstraintsFast shape W E u X = isSatRelaxedConstraints shape W E u X := by
  unfold isSatRelaxedConstraintsFast; dsimp only
  exact isSatRelaxedConstraints_of_eval (fun r z => evalRowPallasLoop r z (-PallasFp.one).val 0 0 0 0 0)
    evalRowPallasLoop_zero_eq_eval (· == ·) (fun _ _ => beq_iff_eq) shape W E u X

end Vesta

end ConcreteFastPaths

/-! ## Section 5: Pasta Transcript, `deriveU?`, & `LawfulCommitmentCurve` Instances -/

section PastaTranscriptAndDeriveU

private theorem canonicalLimbs4_ne_zero {p : Nat} [Fact (Nat.Prime p)]
    (modL r2L : Limbs4) (negInv : UInt64)
    (hp2 : 2 < p) (hmod : modL.toNat = p) (hmodLt : modL.toNat < 2 ^ 255)
    (hr2Lt : r2L.toNat < p) (hr2 : r2L.toNat = 2 ^ 256 * 2 ^ 256 % p)
    (hneg : negInv.toNat * modL.l0.toNat % 2 ^ 64 = 2 ^ 64 - 1)
    {l : Limbs4} (hlt : l.toNat < p) (hnz : l ≠ Limbs4.zero) :
    ((Limbs4.montMul modL negInv l r2L).toNat : ZMod p) * (2 ^ 256 : ZMod p)⁻¹ ≠ 0 := by
  have hmul := Limbs4.montMul_toZMod hmodLt (hmod ▸ hr2Lt) hneg (a := l)
  rw [hmod] at hmul
  have hR : (2 ^ 256 : ZMod p) ≠ 0 := pow_ne_zero _ fun h2 => by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)); omega
  have hr2z : (r2L.toNat : ZMod p) = (2 ^ 256 : ZMod p) * (2 ^ 256 : ZMod p) := by
    rw [hr2, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have heq : ((Limbs4.montMul modL negInv l r2L).toNat : ZMod p) * (2 ^ 256 : ZMod p)⁻¹ =
      (l.toNat : ZMod p) := by
    have h1 := congrArg (· * ((2 ^ 256 : ZMod p)⁻¹ * (2 ^ 256 : ZMod p)⁻¹)) hmul
    rw [hr2z] at h1
    have hL : ((Limbs4.montMul modL negInv l r2L).toNat : ZMod p) * (2 ^ 256 : ZMod p) *
        ((2 ^ 256 : ZMod p)⁻¹ * (2 ^ 256 : ZMod p)⁻¹) =
        ((Limbs4.montMul modL negInv l r2L).toNat : ZMod p) * (2 ^ 256 : ZMod p)⁻¹ := by
      rw [mul_assoc, ← mul_assoc (2 ^ 256 : ZMod p), mul_inv_cancel₀ hR, one_mul]
    have hR' : (l.toNat : ZMod p) * ((2 ^ 256 : ZMod p) * (2 ^ 256 : ZMod p)) *
        ((2 ^ 256 : ZMod p)⁻¹ * (2 ^ 256 : ZMod p)⁻¹) = (l.toNat : ZMod p) := by
      calc _ = (l.toNat : ZMod p) * (((2 ^ 256 : ZMod p) * (2 ^ 256 : ZMod p)⁻¹) *
                ((2 ^ 256 : ZMod p) * (2 ^ 256 : ZMod p)⁻¹)) := by ring
           _ = (l.toNat : ZMod p) := by rw [mul_inv_cancel₀ hR, one_mul, mul_one]
    rwa [hL, hR'] at h1
  rw [heq]; intro hz
  exact hnz (Limbs4.toNat_injective (by
    simpa [Limbs4.toNat_zero] using Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff l.toNat p).mp hz) hlt))

private theorem sampleFromBase_nonZero_ne_zero {F : Type} [Zero F]
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F) (hfb : fallback ≠ 0)
    (hof : ∀ l, Limbs4.lt l modLimbs = true → limbs4IsZero l = false → ofCanonical l ≠ 0)
    (baseSt : Sha256.State) (ctr : UInt64) (rem : Nat) :
    (sampleFromBase modLimbs ofCanonical fallback true baseSt ctr rem).1 ≠ 0 := by
  induction rem generalizing ctr with
  | zero => exact hfb
  | succ rem ih =>
      unfold sampleFromBase; dsimp only; split_ifs with h
      · simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h
        exact hof _ h.1 h.2
      · exact ih (ctr + 1)

theorem squeezeNonZeroVesta_ne_zero (tr : ByteTranscript) (label : String) :
    (ByteTranscript.squeezeNonZeroVesta tr label).1 ≠ 0 := by
  refine sampleFromBase_nonZero_ne_zero Pasta.qLimbs vestaOfCanonicalLimbs4 VestaFp.one
    (by decide) (fun l hlt hnz h0 => ?_) _ 0 transcriptSqueezeMaxAttempts
  have hltq : l.toNat < Pasta.q := Pasta.qLimbs_toNat ▸ (Limbs4.lt_iff l Pasta.qLimbs).mp hlt
  have hlne : l ≠ Limbs4.zero := fun h => by
    have : limbs4IsZero l = true := by rw [h]; decide
    rw [this] at hnz; cases hnz
  have hz : (vestaOfCanonicalLimbs4 l).toZMod = 0 := by rw [h0]; exact VestaFp.toZMod_zero
  rw [VestaFp.toZMod_eq] at hz
  exact canonicalLimbs4_ne_zero Pasta.qLimbs Pasta.qR2Mod Pasta.qNegInv
    Pasta.two_lt_q_fact.out Pasta.qLimbs_toNat Pasta.qLimbs_lt
    Pasta.qR2Mod_lt Pasta.qR2Mod_toNat (by decide) hltq hlne hz

theorem squeezeNonZeroPallas_ne_zero (tr : ByteTranscript) (label : String) :
    (ByteTranscript.squeezeNonZeroPallas tr label).1 ≠ 0 := by
  refine sampleFromBase_nonZero_ne_zero Pasta.pLimbs pallasOfCanonicalLimbs4 PallasFp.one
    (by decide) (fun l hlt hnz h0 => ?_) _ 0 transcriptSqueezeMaxAttempts
  have hltp : l.toNat < Pasta.p := Pasta.pLimbs_toNat ▸ (Limbs4.lt_iff l Pasta.pLimbs).mp hlt
  have hlne : l ≠ Limbs4.zero := fun h => by
    have : limbs4IsZero l = true := by rw [h]; decide
    rw [this] at hnz; cases hnz
  have hz : (pallasOfCanonicalLimbs4 l).toZMod = 0 := by rw [h0]; exact PallasFp.toZMod_zero
  rw [PallasFp.toZMod_eq] at hz
  exact canonicalLimbs4_ne_zero Pasta.pLimbs Pasta.pR2Mod Pasta.pNegInv
    Pasta.two_lt_p_fact.out Pasta.pLimbs_toNat Pasta.pLimbs_lt
    Pasta.pR2Mod_lt Pasta.pR2Mod_toNat (by decide) hltp hlne hz

private theorem foldl_push_size_tr {α γ : Type} (l : List α) (init : Array γ × UInt64)
    (step : Array γ × UInt64 → Array γ × UInt64)
    (hstep : ∀ st, (step st).1.size = st.1.size + 1) :
    (l.foldl (fun st _ => step st) init).1.size = init.1.size + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons _ tl ih => simp only [List.foldl_cons, List.length_cons]; rw [ih (step init), hstep init]; omega

/-- `sampleArrayFromBase` always returns an array of size `n`. -/
theorem sampleArrayFromBase_size {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (baseSt : Sha256.State) (initCtr : UInt64) (n : Nat) :
    (sampleArrayFromBase modLimbs ofCanonical fallback baseSt initCtr n).1.size = n := by
  unfold sampleArrayFromBase; dsimp only [Id.run]
  let step : Array F × UInt64 → Array F × UInt64 := fun st =>
    let r := sampleFromBase modLimbs ofCanonical fallback false baseSt st.2 transcriptSqueezeMaxAttempts
    (st.1.push r.1, r.2)
  have hfor :
      forIn (m := Id) [:n] (Array.mkEmpty n, initCtr) (fun _ st => pure (ForInStep.yield (step st))) =
      pure ((List.range' 0 n).foldl (fun st _ => step st) (Array.mkEmpty n, initCtr)) := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']; simp [Std.Legacy.Range.size]
  change ((do
    let __s ← forIn (m := Id) [:n] (Array.mkEmpty n, initCtr) (fun _ st => pure (ForInStep.yield (step st)))
    pure (__s.1, __s.2)).1.size = n)
  rw [hfor]
  change ((List.range' 0 n).foldl (fun st _ => step st) (Array.mkEmpty n, initCtr)).1.size = n
  rw [foldl_push_size_tr (List.range' 0 n) (Array.mkEmpty n, initCtr) step (fun _ => by simp [step])]
  simp

/-- `ByteTranscript.squeezeArrayWith` always returns an array of length `n`. -/
theorem ByteTranscript.squeezeArrayWith_size {F : Type}
    (modLimbs : Limbs4) (ofCanonical : Limbs4 → F) (fallback : F)
    (tr : ByteTranscript) (label : String) (n : Nat) :
    (ByteTranscript.squeezeArrayWith modLimbs ofCanonical fallback tr label n).1.size = n :=
  sampleArrayFromBase_size modLimbs ofCanonical fallback _ 0 n

/-- `ByteTranscript.squeezeVestaArray` always returns an array of length `n`. -/
theorem ByteTranscript.squeezeVestaArray_size (tr : ByteTranscript) (label : String) (n : Nat) :
    (ByteTranscript.squeezeVestaArray tr label n).1.size = n :=
  ByteTranscript.squeezeArrayWith_size _ _ _ tr label n

/-- `ByteTranscript.squeezePallasArray` always returns an array of length `n`. -/
theorem ByteTranscript.squeezePallasArray_size (tr : ByteTranscript) (label : String) (n : Nat) :
    (ByteTranscript.squeezePallasArray tr label n).1.size = n :=
  ByteTranscript.squeezeArrayWith_size _ _ _ tr label n

private theorem forIn_option_early_prop {α : Type} (l : List Nat) (P : α → Prop)
    (step : Nat → Option (Option α) × Unit → Id (ForInStep (Option (Option α) × Unit)))
    (hstep : ∀ i ∈ l, ∀ s r, step i s = .done (some (some r), ()) → P r)
    (hnoNone : ∀ i ∈ l, ∀ s, step i s ≠ .done (some none, ()))
    (hnoYield : ∀ i ∈ l, ∀ s x, step i s ≠ .yield (some x, ())) :
    ∀ p, (forIn (m := Id) l ((none : Option (Option α)), ()) step).1 = some (some p) → P p := by
  induction l with
  | nil => intro _ hp; simp at hp
  | cons i is ih =>
      intro p hp; rw [List.forIn_cons] at hp
      cases hs : step i ((none : Option (Option α)), ()) with
      | done st =>
          rcases st with ⟨_ | _ | q, _⟩
          · simp [hs, bind] at hp
          · exact absurd hs (hnoNone i (List.mem_cons_self ..) _)
          · simp only [hs, bind] at hp; cases hp; exact hstep i (List.mem_cons_self ..) _ _ hs
      | yield st =>
          rcases st with ⟨_ | x, _⟩
          · simp only [hs, bind] at hp
            exact ih (fun j hj => hstep j (List.mem_cons_of_mem _ hj))
              (fun j hj => hnoNone j (List.mem_cons_of_mem _ hj))
              (fun j hj => hnoYield j (List.mem_cons_of_mem _ hj)) p hp
          · exact absurd hs (hnoYield i (List.mem_cons_self ..) _ x)

private theorem forIn_let2_early_prop {α A B : Type} (a : A) (b : B)
    (r : Std.Legacy.Range) (P : α → Prop)
    (step : A → B → Nat → Option (Option α) × Unit → Id (ForInStep (Option (Option α) × Unit)))
    (g : Option (Option α) × Unit → Option α) (p : α)
    (hg : ∀ st q, g st = some q → st.1 = some (some q))
    (hstep : ∀ i s q, step a b i s = .done (some (some q), ()) → P q)
    (hnoNone : ∀ i s, step a b i s ≠ .done (some none, ()))
    (hnoYield : ∀ i s x, step a b i s ≠ .yield (some x, ()))
    (h : (let x := a; let y := b;
          have __r := forIn (m := Id) r ((none : Option (Option α)), ()) (step x y);
          g __r) = some p) : P p := by
  dsimp only at h; have h1 := hg _ p h; rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1
  exact forIn_option_early_prop _ P (step a b) (fun i _ => hstep i)
    (fun i _ => hnoNone i) (fun i _ => hnoYield i) p h1

section HashToCurveMeta
open Lean Elab Tactic Meta

local elab "apply_forIn_let2 " hId:ident Pterm:term : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName hId.getId
  let some (_, lhs, rhs) := decl.type.eq? | throwError "expected equality"
  let some (_, pTerm) := rhs.app2? ``Option.some | throwError "expected some p"
  let .letE n1 t1 a body1 _ := lhs | throwError "expected let1"
  let .letE n2 t2 b body2 _ := body1 | throwError "expected let2"
  let .letE n3 t3 forInExpr matchBody _ := body2 | throwError "expected let3"
  let stepFn := Expr.lam n1 t1 (Expr.lam n2 t2 forInExpr.appArg! .default) .default
  let gFn := Expr.lam n3 t3 matchBody .default
  let pf ← mkAppM ``forIn_let2_early_prop #[a, b, forInExpr.appFn!.appFn!.appArg!, ← elabTerm Pterm none, stepFn, gFn, pTerm]
  let mvars ← (← getMainGoal).apply pf
  let mh := mvars.getLast!
  mh.withContext do
    if ← isDefEq decl.type (← mh.getType) then mh.assign decl.toExpr
    else throwError "hash loop hypothesis type mismatch"
  replaceMainGoal mvars.dropLast

local macro "solve_hashToCurve " h:ident P:term : tactic => `(tactic| (
  simp (config := { zeta := false }) only [Id.run, bind] at $h:ident
  apply_forIn_let2 $h:ident $P
  · intro st q hst; rcases st with ⟨_ | _ | r, _⟩ <;> simp [pure] at hst
    exact congrArg (fun x => some (some x)) hst
  · intro _ _ q hq; extract_lets x rhs at hq; clear_value x rhs; split at hq
    · extract_lets p' at hq; clear_value p'; split_ifs at hq with hon
      · simp only [pure] at hq
        injection hq with hq; injection hq with hq _; injection hq with hq; injection hq with hq
        exact hq ▸ hon
    · simp only [pure] at hq; cases hq
  · intro _ _ hcon; extract_lets x rhs at hcon; clear_value x rhs; split at hcon
    · extract_lets p' at hcon; clear_value p'; split_ifs at hcon; simp only [pure] at hcon; cases hcon
    · simp only [pure] at hcon; cases hcon
  · intro _ _ _ hcon; extract_lets x' rhs at hcon; clear_value x' rhs; split at hcon
    · extract_lets p' at hcon; clear_value p'; split_ifs at hcon; simp only [pure] at hcon; cases hcon
    · simp only [pure] at hcon; cases hcon))

theorem pallas_hashToCurveWithParams_isOnCurve (params : PoseidonParams PallasFp 3) (tag idx : Nat)
    {p : Lurk.Pallas.Affine} (h : Lurk.Pallas.hashToCurveWithParams params tag idx = some p) :
    p.isOnCurve = true := by
  unfold Lurk.Pallas.hashToCurveWithParams at h
  solve_hashToCurve h (fun q : Lurk.Pallas.Affine => q.isOnCurve = true)

theorem vesta_hashToCurveWithParams_isOnCurve (params : PoseidonParams VestaFp 3) (tag idx : Nat)
    {p : Lurk.Vesta.Affine} (h : Lurk.Vesta.hashToCurveWithParams params tag idx = some p) :
    p.isOnCurve = true := by
  unfold Lurk.Vesta.hashToCurveWithParams at h
  solve_hashToCurve h (fun q : Lurk.Vesta.Affine => q.isOnCurve = true)

end HashToCurveMeta

theorem Pallas.IPA.deriveU_isOnCurve_of_isSome (h : Pallas.IPA.deriveU?.isSome = true) :
    Pallas.IPA.deriveU? = some Pallas.IPA.deriveU ∧ Pallas.IPA.deriveU.isOnCurve = true := by
  obtain ⟨U, hd⟩ := Option.isSome_iff_exists.mp h
  have hu : Pallas.IPA.deriveU = U := by rw [Pallas.IPA.deriveU, hd]; rfl
  exact hu ▸ ⟨hd, pallas_hashToCurveWithParams_isOnCurve _ _ _ hd⟩

theorem Vesta.IPA.deriveU_isOnCurve_of_isSome (h : Vesta.IPA.deriveU?.isSome = true) :
    Vesta.IPA.deriveU? = some Vesta.IPA.deriveU ∧ Vesta.IPA.deriveU.isOnCurve = true := by
  obtain ⟨U, hd⟩ := Option.isSome_iff_exists.mp h
  have hu : Vesta.IPA.deriveU = U := by rw [Vesta.IPA.deriveU, hd]; rfl
  exact hu ▸ ⟨hd, vesta_hashToCurveWithParams_isOnCurve _ _ _ hd⟩

private theorem onCurve_affine_of_eq {F : Type} [FieldModel F] {b x y : F}
    (h : y * y = x * x * x + b) : onCurve b (⟨x, y, 0⟩ : CurvePoint F) :=
  ⟨Or.inl rfl, fun _ => h, fun h1 => absurd h1 zero_ne_one⟩

private theorem assembleRelaxed_all_zero_of {F : Type} [FieldModel F]
    {W X : Array F} {u : F} (hu : u = 0)
    (hX : ∀ j (hj : j < X.size), X[j] = 0) (hW : ∀ j (hj : j < W.size), W[j] = 0) :
    ∀ j (hj : j < (R1CSShape.assembleRelaxed W u X).size), (R1CSShape.assembleRelaxed W u X)[j] = 0 := by
  intro j hj; unfold R1CSShape.assembleRelaxed at hj ⊢
  by_cases h1 : j < W.size
  · rw [Array.getElem_append_left (by simp; omega), Array.getElem_push_lt h1]; exact hW j h1
  · by_cases h2 : j = W.size
    · subst h2; rw [Array.getElem_append_left (by simp)]; simp [Array.getElem_push, hu]
    · rw [Array.getElem_append_right (by simp; omega)]; simp only [Array.size_push]
      exact hX _ (by simp at hj; omega)

theorem R1CSShape.numAux_le_ipaKeySize {F : Type} (shape : R1CSShape F) :
    shape.numAux ≤ shape.ipaKeySize := ArrayLemmas.numAux_le_ipaKeySize shape

theorem R1CSShape.numCons_le_ipaKeySize {F : Type} (shape : R1CSShape F) :
    shape.numCons ≤ shape.ipaKeySize := ArrayLemmas.numCons_le_ipaKeySize shape

theorem R1CSShape.minGenerators_le_ipaKeySize {F : Type} (shape : R1CSShape F) :
    shape.minGenerators ≤ shape.ipaKeySize := ArrayLemmas.minGenerators_le_ipaKeySize shape

end PastaTranscriptAndDeriveU

/-! ### Unified Generic Theorems for Both Pasta Halves (`Pallas` & `Vesta`) -/

section PastaCycleUnified

private theorem isSat_task_iff {F Comm : Type} [FieldModel F] [BEq Comm] [LawfulBEq Comm]
    (shape : R1CSShape F) (gensSize : Nat) (commW expectedComm : Comm)
    (W X : Array F) (isSatFast : R1CSShape F → Array F → Array F → Bool)
    (hfast : isSatFast shape W X = isSatConstraints shape W X) :
    (if !(shape.numAux ≤ gensSize && shape.isWellFormed &&
          W.size == shape.numAux && X.size == shape.numPub) then false
     else
       let tSat := Task.spawn fun _ => isSatFast shape W X
       let okW := commW == expectedComm
       tSat.get && okW) = true ↔
      shape.numAux ≤ gensSize ∧ shape.SatConstraints W X ∧ commW = expectedComm := by
  by_cases hpre : (shape.numAux ≤ gensSize && shape.isWellFormed &&
      W.size == shape.numAux && X.size == shape.numPub) = true
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hget : (Task.spawn fun _ => isSatFast shape W X).get = isSatFast shape W X := rfl
    rw [hget, hfast]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre ⊢
    rw [isSatConstraints_eq_true_iff]; tauto
  · have hpref : (!(shape.numAux ≤ gensSize && shape.isWellFormed &&
        W.size == shape.numAux && X.size == shape.numPub)) = true := by
      cases h : (shape.numAux ≤ gensSize && shape.isWellFormed &&
        W.size == shape.numAux && X.size == shape.numPub) <;> simp_all
    simp only [hpref, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨hck, ⟨hwf, hW, hX, _⟩, _⟩; exact hpre (by simp [hck, hwf, hW, hX])

private theorem isSatRelaxed_task_iff {F Comm : Type} [FieldModel F] [BEq Comm] [LawfulBEq Comm]
    (shape : R1CSShape F) (gensSize : Nat) (commW expectedW commE expectedE : Comm)
    (W E : Array F) (u : F) (X : Array F)
    (isSatFast : R1CSShape F → Array F → Array F → F → Array F → Bool)
    (hfast : isSatFast shape W E u X = isSatRelaxedConstraints shape W E u X) :
    (if !(shape.minGenerators ≤ gensSize && shape.isWellFormed &&
          W.size == shape.numAux && E.size == shape.numCons && X.size == shape.numPub) then false
     else
       let tSat := Task.spawn fun _ => isSatFast shape W E u X
       let tW := Task.spawn fun _ => commW == expectedW
       let okE := commE == expectedE
       tSat.get && tW.get && okE) = true ↔
      shape.minGenerators ≤ gensSize ∧
      shape.SatRelaxedConstraints W E u X ∧
      commW = expectedW ∧ commE = expectedE := by
  by_cases hpre : (shape.minGenerators ≤ gensSize && shape.isWellFormed &&
      W.size == shape.numAux && E.size == shape.numCons && X.size == shape.numPub) = true
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h1 : (Task.spawn fun _ => isSatFast shape W E u X).get = isSatFast shape W E u X := rfl
    have h2 : (Task.spawn fun _ => commW == expectedW).get = (commW == expectedW) := rfl
    rw [h1, h2, hfast]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre ⊢
    rw [isSatRelaxedConstraints_eq_true_iff]; tauto
  · have hpref : (!(shape.minGenerators ≤ gensSize && shape.isWellFormed &&
        W.size == shape.numAux && E.size == shape.numCons && X.size == shape.numPub)) = true := by
      cases h : (shape.minGenerators ≤ gensSize && shape.isWellFormed &&
        W.size == shape.numAux && E.size == shape.numCons && X.size == shape.numPub) <;> simp_all
    simp only [hpref, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨hck, ⟨hwf, hW, hE, hX, _⟩, _, _⟩; exact hpre (by simp [hck, hwf, hW, hE, hX])

private theorem commitT_spec_generic
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (shape : R1CSShape F) (U1 : RelInst) (W1 : RelaxedR1CSWitness F)
    (U2 : StdInst) (W2 : R1CSWitness F) (rT : F)
    (fastCross : R1CSShape F → F → Array F → Array F → Array F)
    (hfast : ∀ z1 z2, fastCross shape (C.rnifsOps.instU U1) z1 z2 =
      computeCrossTerm shape (C.rnifsOps.instU U1) z1 z2)
    (hck : shape.numCons ≤ (C.ckGens ck).size) :
    let z1 := R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1)
    let z2 := R1CSShape.assemble W2.W (C.stdX U2)
    let res : Array F × Comm :=
      if C.rnifsOps.instU U1 == 0 && (C.rnifsOps.instX U1).all (· == 0) && W1.W.all (· == 0) then
        (Array.replicate shape.numCons 0,
         C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul (C.ckH ck) rT))
      else
        let T := fastCross shape (C.rnifsOps.instU U1) z1 z2
        (T, C.commitBlindedAffine ck T rT)
    res.1 = computeCrossTerm shape (C.rnifsOps.instU U1) z1 z2 ∧
    res.2 = C.commitBlindedAffine ck res.1 rT := by
  dsimp only
  by_cases hzero : (C.rnifsOps.instU U1 == 0 && (C.rnifsOps.instX U1).all (· == 0) &&
      W1.W.all (· == 0)) = true
  · simp only [hzero, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hzero
    obtain ⟨⟨hu, hX⟩, hW⟩ := hzero
    have hz1 := assembleRelaxed_all_zero_of hu
      ((array_all_beq_zero_iff _).mp hX) ((array_all_beq_zero_iff _).mp hW)
    have hT : Array.replicate shape.numCons (0 : F) =
        computeCrossTerm shape (C.rnifsOps.instU U1)
          (R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1))
          (R1CSShape.assemble W2.W (C.stdX U2)) := by
      rw [hu] at hz1 ⊢; exact (computeCrossTerm_zero_left shape _ hz1).symm
    exact ⟨hT, (CommitmentModel.commitBlindedAffine_all_zero hKey rT (by simpa using hck)
      fun _ _ => by simp).symm⟩
  · simp only [hzero]; exact ⟨hfast _ _, rfl⟩

private theorem commitTChecked_iff_generic
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (shape : R1CSShape F) (ck : CK) (U1 : RelInst) (W1 : RelaxedR1CSWitness F)
    (U2 : StdInst) (W2 : R1CSWitness F) (rT : F)
    (fastCross : R1CSShape F → F → Array F → Array F → Array F)
    (hfast : ∀ z1 z2, fastCross shape (C.rnifsOps.instU U1) z1 z2 =
      computeCrossTerm shape (C.rnifsOps.instU U1) z1 z2)
    (e1 e2 e3 e4 e5 e6 : String) (res : Array F × Comm) :
    (do
      if !shape.isWellFormed then throw e1
      if shape.numCons > (C.ckGens ck).size then throw e2
      if W1.W.size != shape.numAux then throw e3
      if W2.W.size != shape.numAux then throw e4
      if (C.rnifsOps.instX U1).size != shape.numPub then throw e5
      if (C.stdX U2).size != shape.numPub then throw e6
      if C.rnifsOps.instU U1 == 0 && (C.rnifsOps.instX U1).all (· == 0) && W1.W.all (· == 0) then
        pure (Array.replicate shape.numCons 0,
              C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul (C.ckH ck) rT))
      else
        let z1 := R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1)
        let z2 := R1CSShape.assemble W2.W (C.stdX U2)
        let T := fastCross shape (C.rnifsOps.instU U1) z1 z2
        let commT ← C.rnifsOps.commitBlindedAffineChecked ck T rT
        pure (T, commT)) = .ok res ↔
      shape.isWellFormed = true ∧ shape.numCons ≤ (C.ckGens ck).size ∧
      W1.W.size = shape.numAux ∧ W2.W.size = shape.numAux ∧
      (C.rnifsOps.instX U1).size = shape.numPub ∧ (C.stdX U2).size = shape.numPub ∧
      res = (if C.rnifsOps.instU U1 == 0 && (C.rnifsOps.instX U1).all (· == 0) && W1.W.all (· == 0) then
          (Array.replicate shape.numCons 0,
           C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul (C.ckH ck) rT))
        else
          let z1 := R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1)
          let z2 := R1CSShape.assemble W2.W (C.stdX U2)
          let T := fastCross shape (C.rnifsOps.instU U1) z1 z2
          (T, C.commitBlindedAffine ck T rT)) := by
  cases hwf : shape.isWellFormed
  · simp [throw, throwThe, MonadExceptOf.throw, except_error_bind]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hck : shape.numCons ≤ (C.ckGens ck).size
    · simp only [show ¬ shape.numCons > (C.ckGens ck).size by omega, ↓reduceIte, hck, true_and]
      by_cases hW1 : W1.W.size = shape.numAux
      · simp only [hW1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
        by_cases hW2 : W2.W.size = shape.numAux
        · simp only [hW2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
          by_cases hX1 : (C.rnifsOps.instX U1).size = shape.numPub
          · simp only [hX1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
            by_cases hX2 : (C.stdX U2).size = shape.numPub
            · simp only [hX2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
              split_ifs
              · simp [bind, Except.bind, pure, Except.pure, eq_comm]
              · have hTsz : (fastCross shape (C.rnifsOps.instU U1)
                    (R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1))
                    (R1CSShape.assemble W2.W (C.stdX U2))).size ≤ (C.ckGens ck).size := by
                  rw [hfast, computeCrossTerm_size]; exact hck
                rw [(C.commitBlindedAffineChecked_iff ..).mpr ⟨hTsz, rfl⟩]
                simp [bind, Except.bind, pure, Except.pure, eq_comm]
            · simp [bne_iff_ne.mpr hX2, hX2, throw, throwThe, MonadExceptOf.throw, except_error_bind]
          · simp [bne_iff_ne.mpr hX1, hX1, throw, throwThe, MonadExceptOf.throw, except_error_bind]
        · simp [bne_iff_ne.mpr hW2, hW2, throw, throwThe, MonadExceptOf.throw, except_error_bind]
      · simp [bne_iff_ne.mpr hW1, hW1, throw, throwThe, MonadExceptOf.throw, except_error_bind]
    · simp [show shape.numCons > (C.ckGens ck).size by omega, hck,
        throw, throwThe, MonadExceptOf.throw, except_error_bind]

private theorem fold_commitRelaxedWitness_generic
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (W1 : RelaxedR1CSWitness F) (u1 : F) (X1 : Array F)
    (W2 : R1CSWitness F) (X2 : Array F) (T : Array F) (rT r : F)
    (hW : W1.W.size = W2.W.size) (hE : W1.E.size = T.size)
    (hWle : W1.W.size ≤ (C.ckGens ck).size) (hEle : W1.E.size ≤ (C.ckGens ck).size) :
    let U1 := C.rnifsOps.mkInst (C.commitBlindedAffine ck W1.W W1.rW)
        (C.commitBlindedAffine ck W1.E W1.rE) u1 X1
    let u2 := C.mkStdInst (C.commitBlindedAffine ck W2.W W2.rW) X2
    let W' := W1.fold W2 T rT r
    C.relFold U1 u2 (C.commitBlindedAffine ck T rT) r =
      C.rnifsOps.mkInst (C.commitBlindedAffine ck W'.W W'.rW)
        (C.commitBlindedAffine ck W'.E W'.rE) (u1 + r) (vecAddScaled X1 X2 r) := by
  intro U1 u2 W'
  have ⟨hcW, hcE⟩ := CommitmentModel.fold_preserves_commitments (C := C) hKey
    (U1 := U1) (u2 := u2) (W1 := W1) (w2 := W2) (T := T)
    (commT := C.commitBlindedAffine ck T rT) (rT := rT) (r := r)
    hW hE hWle hEle (C.relCommW_mk ..) (C.relCommE_mk ..) (C.stdCommW_mk ..) rfl
  have hrf := CommitmentModel.relFold_spec (C := C) U1 u2 (C.commitBlindedAffine ck T rT) r
    (by rw [C.relCommW_mk]; exact hKey.commitBlindedAffine_isOnCurve W1.W W1.rW hWle)
    (by rw [C.relCommE_mk]; exact hKey.commitBlindedAffine_isOnCurve W1.E W1.rE hEle)
    (by rw [C.stdCommW_mk]; exact hKey.commitBlindedAffine_isOnCurve W2.W W2.rW (hW ▸ hWle))
    (hKey.commitBlindedAffine_isOnCurve T rT (hE ▸ hEle))
  exact C.relInst_ext (hcW.trans (C.relCommW_mk ..).symm) (hcE.trans (C.relCommE_mk ..).symm)
    (by rw [hrf.2.2.2.2.1, C.relU_mk, C.relU_mk])
    (by rw [hrf.2.2.2.2.2, C.relX_mk, C.stdX_mk, C.relX_mk])

private theorem extract_unpadded_generic
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck) (shape : R1CSShape F)
    {U1 : RelInst} {W1 : RelaxedR1CSWitness F} {u2 : StdInst} {W2 : R1CSWitness F}
    {T : Array F} {commT : Comm} {rT r1 r2 r3 : F}
    (hpW1 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true)
    (hpE1 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true)
    (hpW2 : C.ipaOps.affineIsOnCurve (C.stdCommW u2) = true)
    (hpT : C.ipaOps.affineIsOnCurve commT = true)
    (hW1 : W1.W.size = shape.numAux) (hW2 : W2.W.size = shape.numAux)
    (hE1 : W1.E.size = shape.numCons) (hT : T.size = shape.numCons)
    (hX1 : (C.rnifsOps.instX U1).size = shape.numPub) (hX2 : (C.stdX u2).size = shape.numPub)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (hsat1 : C.isSatRelaxed shape ck (C.relFold U1 u2 commT r1) (W1.fold W2 T rT r1) = true)
    (hsat2 : C.isSatRelaxed shape ck (C.relFold U1 u2 commT r2) (W1.fold W2 T rT r2) = true)
    (hsat3 : C.isSatRelaxed shape ck (C.relFold U1 u2 commT r3) (W1.fold W2 T rT r3) = true) :
    C.isSatRelaxed shape ck U1 W1 = true ∧
    C.isSat shape ck u2 W2 = true ∧
    T = computeCrossTerm shape (C.rnifsOps.instU U1)
          (R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1))
          (R1CSShape.assemble W2.W (C.stdX u2)) ∧
    commT = C.commitBlindedAffine ck T rT := by
  obtain ⟨hs1, hs2, hTrows, hcT⟩ := CommitmentModel.extract_std_of_three_challenges_folded hKey
    shape shape.numAux shape.numCons hpW1 hpE1 hpW2 hpT hW1 hW2 hE1 hT hX1 hX2 h12 h13 h23
    ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hKey ..).mp hsat1)
    ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hKey ..).mp hsat2)
    ((CommitmentModel.isSatRelaxed_iff_satRelaxedAt hKey ..).mp hsat3)
  refine ⟨(CommitmentModel.isSatRelaxed_iff_satRelaxedAt hKey ..).mpr hs1,
    (CommitmentModel.isSat_iff_satAt (C := C) ..).mpr hs2, ?_, hcT⟩
  apply Array.ext
  · rw [hT, computeCrossTerm_size]
  · intro i hi1 hi2
    have hr := hTrows i (hT ▸ hi1)
    rw [extract_zero_of_size_eq T hT, extract_zero_of_size_eq W1.W hW1,
        extract_zero_of_size_eq W2.W hW2, ArrayLemmas.array_getD_eq_getElem T i 0 hi1] at hr
    rw [hr, computeCrossTerm_getElem shape (C.rnifsOps.instU U1) _ _ hi2]

private theorem isSatRelaxed_fold_generic
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck) (shape : R1CSShape F)
    {U1 : RelInst} {W1 : RelaxedR1CSWitness F} {u2 : StdInst} {W2 : R1CSWitness F}
    {T : Array F} {commT : Comm} {rT r : F}
    (h1 : C.isSatRelaxed shape ck U1 W1 = true) (h2 : C.isSat shape ck u2 W2 = true)
    (hTspec : shape.numCons ≤ (C.ckGens ck).size →
      T = computeCrossTerm shape (C.rnifsOps.instU U1)
        (R1CSShape.assembleRelaxed W1.W (C.rnifsOps.instU U1) (C.rnifsOps.instX U1))
        (R1CSShape.assemble W2.W (C.stdX u2)) ∧
      commT = C.commitBlindedAffine ck T rT) :
    shape.isWellFormed = true ∧ shape.numCons ≤ (C.ckGens ck).size ∧
    W1.W.size = shape.numAux ∧ W2.W.size = shape.numAux ∧
    W1.E.size = T.size ∧ (C.rnifsOps.instX U1).size = shape.numPub ∧
    (C.stdX u2).size = shape.numPub ∧
    C.isSatRelaxed shape ck (C.relFold U1 u2 commT r) (W1.fold W2 T rT r) = true := by
  rw [CommitmentModel.isSatRelaxed_iff_constraints hKey] at h1
  rw [C.isSat_iff_constraints] at h2
  obtain ⟨hck, hsat1, hcW1, hcE1⟩ := h1
  obtain ⟨_, hsat2, hcW2⟩ := h2
  have ⟨hwf, hW1, hE1, hX1, _⟩ := hsat1
  have ⟨_, hW2, hX2, _⟩ := hsat2
  have hAux : shape.numAux ≤ (C.ckGens ck).size := le_trans (Nat.le_max_left _ _) hck
  have hCons : shape.numCons ≤ (C.ckGens ck).size := le_trans (Nat.le_max_right _ _) hck
  obtain ⟨hT1, hT2⟩ := hTspec hCons
  have hT_sz : T.size = shape.numCons := by rw [hT1, computeCrossTerm_size]
  have hcomms := CommitmentModel.fold_preserves_commitments hKey (r := r) (hW1.trans hW2.symm)
    (hE1.trans hT_sz.symm) (hW1 ▸ hAux) (hE1 ▸ hCons) hcW1 hcE1 hcW2 hT2
  have hrf := CommitmentModel.relFold_spec (C := C) U1 u2 commT r
    (hcW1 ▸ hKey.commitBlindedAffine_isOnCurve W1.W W1.rW (hW1 ▸ hAux))
    (hcE1 ▸ hKey.commitBlindedAffine_isOnCurve W1.E W1.rE (hE1 ▸ hCons))
    (hcW2 ▸ hKey.commitBlindedAffine_isOnCurve W2.W W2.rW (hW2 ▸ hAux))
    (hT2 ▸ hKey.commitBlindedAffine_isOnCurve T rT (hT_sz ▸ hCons))
  refine ⟨hwf, hCons, hW1, hW2, hE1.trans hT_sz.symm, hX1, hX2, ?_⟩
  rw [CommitmentModel.isSatRelaxed_iff_constraints hKey]
  refine ⟨hck, ?_, hcomms.1, hcomms.2⟩
  rw [RelaxedR1CSWitness.fold_eq, hrf.2.2.2.2.1, hrf.2.2.2.2.2, hT1]
  exact satRelaxedConstraints_fold shape hsat1 hsat2 r

private theorem isSat_to_padded_generic
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck) (shape : R1CSShape F)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) {inst : StdInst} {wit : R1CSWitness F}
    (hsat : C.isSat shape ck inst wit = true) :
    CommitmentModel.SatAt (C := C) shape.ipaKeySize shape ck inst
      { W := wit.W ++ Array.replicate (shape.ipaKeySize - wit.W.size) 0, rW := wit.rW } := by
  have h1 := (CommitmentModel.isSat_iff_satAt (C := C) ..).mp hsat
  simpa [h1.2.2.1] using CommitmentModel.SatAt.lift hKey h1 shape.numAux_le_ipaKeySize hck

private theorem isSatRelaxed_to_padded_generic
    {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck) (shape : R1CSShape F)
    (hck : shape.ipaKeySize ≤ (C.ckGens ck).size) {inst : RelInst} {wit : RelaxedR1CSWitness F}
    (hsat : C.isSatRelaxed shape ck inst wit = true) :
    CommitmentModel.SatRelaxedAt (C := C) shape.ipaKeySize shape.ipaKeySize shape ck inst
      { W := wit.W ++ Array.replicate (shape.ipaKeySize - wit.W.size) 0
        E := wit.E ++ Array.replicate (shape.ipaKeySize - wit.E.size) 0
        rW := wit.rW, rE := wit.rE } := by
  have h1 := (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hKey ..).mp hsat
  simpa [h1.2.2.2.1, h1.2.2.2.2.1] using CommitmentModel.SatRelaxedAt.lift hKey h1
    shape.numAux_le_ipaKeySize shape.numCons_le_ipaKeySize (by rw [max_self]; exact hck)

end PastaCycleUnified

/-! ### `Lurk.Nova.Pallas` `LawfulCommitmentCurve` Instance & Thin Specializations -/

namespace Pallas

/-- Mathlib short Weierstrass group for the Pallas curve `y² = x³ + 5` over `PallasFp`. -/
abbrev PallasCurve := ShortWeierstrassPoint Lurk.Pallas.b

theorem pallas_three_lt_p : 3 < FieldModel.modulus PallasFp := by
  change 3 < Pasta.p; norm_num [Pasta.p]

theorem pallas_b_ne_zero : Lurk.Pallas.b ≠ (0 : PallasFp) := by decide

private theorem pallasFp_sqr_eq_mul (x : PallasFp) : x.sqr = x * x :=
  PallasFp.toZMod_injective (by rw [PallasFp.toZMod_sqr, PallasFp.toZMod_mul, sq])

/-- Any `Lurk.Pallas.Affine` point passing `isOnCurve` satisfies `onCurve Lurk.Pallas.b`. -/
theorem onCurve_toCurvePoint {p : Lurk.Pallas.Affine} (h : p.isOnCurve = true) :
    onCurve Lurk.Pallas.b p.toCurvePoint := by
  unfold Lurk.Pallas.Affine.isOnCurve at h; unfold Lurk.Pallas.Affine.toCurvePoint
  cases hinf : p.isInf
  · simp only [hinf, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h ⊢
    rw [pallasFp_sqr_eq_mul, pallasFp_sqr_eq_mul] at h; exact onCurve_affine_of_eq h
  · simp only [↓reduceIte]; exact onCurve_inf Lurk.Pallas.b

/-- Canonical embedding of `Lurk.Pallas.Affine` into Mathlib's `PallasCurve`. -/
noncomputable def toMathlib (p : Lurk.Pallas.Affine) : PallasCurve :=
  toWeierstrassOrZero pallas_three_lt_p pallas_b_ne_zero p.toCurvePoint p.isOnCurve onCurve_toCurvePoint

/-- `Pallas.toMathlib` agrees with `Lurk.Pallas.Affine.toWeierstrass` on every on-curve point. -/
theorem toMathlib_eq_toWeierstrass {p : Lurk.Pallas.Affine} (hp : p.isOnCurve = true) :
    toMathlib p = p.toWeierstrass hp := by
  unfold toMathlib toWeierstrassOrZero Lurk.Pallas.Affine.toWeierstrass; simp only [hp, ↓reduceDIte]

@[simp] theorem isOnCurve_inf : Lurk.Pallas.Affine.inf.isOnCurve = true := by
  simp [Lurk.Pallas.Affine.isOnCurve, Lurk.Pallas.Affine.inf]

@[simp] theorem toMathlib_inf : toMathlib Lurk.Pallas.Affine.inf = 0 := by
  rw [toMathlib_eq_toWeierstrass isOnCurve_inf, Lurk.Pallas.Affine.toWeierstrass_inf]

/-- `toMathlib` is injective on canonical on-curve `Lurk.Pallas.Affine` points. -/
theorem toMathlib_injective {p q : Lurk.Pallas.Affine}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) (h : toMathlib p = toMathlib q) : p = q := by
  rw [toMathlib_eq_toWeierstrass hp, toMathlib_eq_toWeierstrass hq] at h
  exact Lurk.Pallas.Affine.toWeierstrass_injective hp hq h

/-- `Lurk.Pallas.Affine.scalarMul` followed by `toAffine` stays on curve. -/
theorem scalarMul_toAffine_isOnCurve (P : Lurk.Pallas.Affine) (r : VestaFp)
    (hP : P.isOnCurve = true) : (P.scalarMul r).toAffine.isOnCurve = true :=
  Lurk.Pallas.Jacobian.isOnCurve_toAffine (Lurk.Pallas.Affine.isOnCurve_scalarMul hP r)

/-- `Lurk.Pallas.Affine.scalarMul` followed by `toAffine` computes `r.toNat • toMathlib P`. -/
theorem scalarMul_toAffine_toMathlib (P : Lurk.Pallas.Affine) (r : VestaFp)
    (hP : P.isOnCurve = true) :
    toMathlib (P.scalarMul r).toAffine = r.toNat • toMathlib P := by
  have hjac := Lurk.Pallas.Affine.isOnCurve_scalarMul hP r
  rw [toMathlib_eq_toWeierstrass (Lurk.Pallas.Jacobian.isOnCurve_toAffine hjac),
      toMathlib_eq_toWeierstrass hP, Lurk.Pallas.Jacobian.toWeierstrass_toAffine _ hjac]
  exact Lurk.Pallas.Affine.toWeierstrass_scalarMul hP r

theorem commitChecked_eq_commit_of_le (ck : Lurk.Pallas.GeneratorParams)
    (vals : Array VestaFp) (hlen : vals.size ≤ ck.gens.size) :
    Lurk.Pallas.commitChecked ck vals = .ok (Lurk.Pallas.commit ck vals) := by
  unfold Lurk.Pallas.commitChecked Lurk.Pallas.commit
  simp only [show ¬ vals.size > ck.gens.size by omega, ↓reduceIte]
  by_cases hpack : ck.packedBases.size = ck.gens.size * 64
  · simp only [beq_iff_eq.mpr hpack, ↓reduceIte]; unfold Lurk.Pallas.msmPrepackedChecked
    simp [show (ck.packedBases.size % 64 != 0) = false by rw [hpack, Nat.mul_mod_left]; rfl,
      show ¬ vals.size > ck.packedBases.size / 64 by rw [hpack, Nat.mul_div_cancel _ (by omega)]; omega]; rfl
  · simp only [beq_false_of_ne hpack, Bool.false_eq_true, ↓reduceIte]
    unfold Lurk.Pallas.msmChecked; simp [show ¬ vals.size > ck.gens.size by omega]; rfl

theorem commitBlindedAffineChecked_eq_ok_iff (ck : Lurk.Pallas.GeneratorParams)
    (v : Array VestaFp) (r : VestaFp) (res : Lurk.Pallas.Affine) :
    Lurk.Pallas.commitBlindedAffineChecked ck v r = .ok res ↔
      v.size ≤ ck.gens.size ∧ res = Lurk.Pallas.commitBlindedAffine ck v r := by
  unfold Lurk.Pallas.commitBlindedAffineChecked Lurk.Pallas.commitBlindedChecked
    Lurk.Pallas.commitBlindedAffine Lurk.Pallas.commitBlinded
  by_cases hle : v.size ≤ ck.gens.size
  · rw [commitChecked_eq_commit_of_le ck v hle]
    simp [hle, bind, Except.bind, pure, Except.pure, eq_comm]
  · unfold Lurk.Pallas.commitChecked
    simp [show v.size > ck.gens.size by omega, hle, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem commitBlindedAffine_zero_eq (ck : Lurk.Pallas.GeneratorParams)
    (vals : Array VestaFp) (hh : ck.h.isOnCurve = true) :
    Lurk.Pallas.commitBlindedAffine ck vals 0 = (Lurk.Pallas.commit ck vals).toAffine := by
  have haff : (ck.h.scalarMul 0).toAffine = Lurk.Pallas.Affine.inf :=
    toMathlib_injective (scalarMul_toAffine_isOnCurve ck.h 0 hh) isOnCurve_inf (by
      rw [scalarMul_toAffine_toMathlib ck.h 0 hh, toMathlib_inf,
          show (0 : VestaFp).toNat = 0 from FieldModel.toNat_zero (F := VestaFp), zero_smul])
  have hinf : (ck.h.scalarMul 0).isInf = true := by
    have hi : (ck.h.scalarMul 0).toAffine.isInf = true := by rw [haff]; rfl
    unfold Lurk.Pallas.Jacobian.toAffine at hi; by_cases h : (ck.h.scalarMul 0).isInf = true <;> simp_all
  unfold Lurk.Pallas.commitBlindedAffine Lurk.Pallas.commitBlinded Lurk.Pallas.Jacobian.add
  simp [hinf]

/-- Full algebraic + commitment specification of `Pallas.isSat`. -/
theorem isSat_eq_true_iff (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (inst : R1CSInstance) (wit : R1CSWitness VestaFp) :
    isSat shape ck inst wit = true ↔
      shape.numAux ≤ ck.gens.size ∧ shape.SatConstraints wit.W inst.x ∧
      inst.commW = Lurk.Pallas.commitBlindedAffine ck wit.W wit.rW := by
  unfold isSat
  exact isSat_task_iff shape ck.gens.size inst.commW (Lurk.Pallas.commitBlindedAffine ck wit.W wit.rW)
    wit.W inst.x isSatConstraintsFast (isSatConstraintsFast_eq shape wit.W inst.x)

theorem isSatRelaxed_eq_true_iff_raw (shape : R1CSShape VestaFp)
    (ck : Lurk.Pallas.GeneratorParams) (inst : RelaxedR1CSInstance)
    (wit : RelaxedR1CSWitness VestaFp) :
    isSatRelaxed shape ck inst wit = true ↔
      shape.minGenerators ≤ ck.gens.size ∧
      shape.SatRelaxedConstraints wit.W wit.E inst.u inst.x ∧
      inst.commW = Lurk.Pallas.commitBlindedAffine ck wit.W wit.rW ∧
      inst.commE =
        (if wit.E.all (· == 0) then (ck.h.scalarMul wit.rE).toAffine
         else Lurk.Pallas.commitBlindedAffine ck wit.E wit.rE) := by
  unfold isSatRelaxed
  exact isSatRelaxed_task_iff shape ck.gens.size inst.commW (Lurk.Pallas.commitBlindedAffine ck wit.W wit.rW)
    inst.commE _ wit.W wit.E inst.u inst.x isSatRelaxedConstraintsFast
    (isSatRelaxedConstraintsFast_eq shape wit.W wit.E inst.u inst.x)

/-- Unconditional `LawfulCommitmentCurve` instance for Pallas (`VestaFp`, `PallasCurve`). -/
noncomputable instance instLawfulCommitmentCurvePallas :
    LawfulCommitmentCurve VestaFp Lurk.Pallas.Affine Lurk.Pallas.Jacobian
      Lurk.Pallas.GeneratorParams R1CSInstance RelaxedR1CSInstance PallasCurve where
  side := "Pallas"; ipaOps := Pallas.IPA.ops; rnifsOps := Pallas.relaxedNIFSOps; spartanOps := Pallas.RelaxedR1CSSNARK.ops
  spartanOps_ipaOps := rfl; rnifsOps_affineInf := rfl; rnifsOps_affineIsOnCurve := rfl
  rnifsOps_affineToJac := rfl; rnifsOps_affineScalarMul := rfl; rnifsOps_jacAdd := rfl
  rnifsOps_jacToAffine := rfl; rnifsOps_batchToAffine := rfl; rnifsOps_absorbScalar := rfl
  rnifsOps_absorbScalarArray := rfl; rnifsOps_absorbPoint := rfl; rnifsOps_squeezeNonZero := rfl
  spartanOps_instCommW := rfl; spartanOps_instCommE := rfl; spartanOps_instU := rfl
  spartanOps_instX := rfl; spartanOps_ckGensSize := rfl
  ckGens := (·.gens); ckGens_size := fun _ => rfl; ckH := (·.h); rnifsOps_ckH := rfl
  commit := Lurk.Pallas.commit; commitChecked := Lurk.Pallas.commitChecked
  commitBlindedAffine := Lurk.Pallas.commitBlindedAffine
  commitBlindedAffineChecked_iff := commitBlindedAffineChecked_eq_ok_iff
  commitChecked_eq_commit := commitChecked_eq_commit_of_le
  commitBlindedAffine_zero_eq := commitBlindedAffine_zero_eq
  stdCommW := R1CSInstance.commW; stdX := R1CSInstance.x; mkStdInst := R1CSInstance.mk
  stdInst_ext := fun {a b} h1 h2 => by cases a; cases b; cases h1; cases h2; rfl
  stdCommW_mk := fun _ _ => rfl; stdX_mk := fun _ _ => rfl
  relInst_ext := fun {a b} h1 h2 h3 h4 => by cases a; cases b; cases h1; cases h2; cases h3; cases h4; rfl
  relCommW_mk := fun _ _ _ _ => rfl; relCommE_mk := fun _ _ _ _ => rfl
  relU_mk := fun _ _ _ _ => rfl; relX_mk := fun _ _ _ _ => rfl
  defaultInst_eq := fun _ => rfl; relFromR1CS := RelaxedR1CSInstance.fromR1CS
  relFromR1CS_eq := fun _ => rfl; relFold := RelaxedR1CSInstance.fold; relFold_eq := fun _ _ _ _ => rfl
  isSat := isSat; isSat_iff_constraints := isSat_eq_true_iff
  isSatRelaxed := isSatRelaxed; isSatRelaxed_iff_raw := isSatRelaxed_eq_true_iff_raw
  isOnJac := (·.isOnCurve = true); toG := toMathlib; toGJ := fun J => toMathlib J.toAffine
  inf_onCurve := isOnCurve_inf; inf_toG := toMathlib_inf; toG_injective := toMathlib_injective
  isOnJac_iff_toAffine := fun J => ⟨Lurk.Pallas.Jacobian.isOnCurve_toAffine, fun ha => by
    have hc := (Lurk.Pallas.Affine.isOnCurve_iff_onCurve J.toAffine).mp ha
    rw [Lurk.Pallas.Jacobian.toCurvePoint_toAffine] at hc
    exact (Lurk.Pallas.Jacobian.isOnCurve_iff J).mpr (Lurk.jacOnCurve_iff_onCurve_toCurvePoint.mpr hc.2)⟩
  affineToJac_onCurve := fun _ => Lurk.Pallas.Jacobian.isOnCurve_ofAffine
  affineToJac_toAffine := fun _ => Lurk.Pallas.Jacobian.toAffine_ofAffine
  affineToJac_toG := fun P hP => congrArg toMathlib (Lurk.Pallas.Jacobian.toAffine_ofAffine hP)
  jacToAffine_onCurve := fun _ => Lurk.Pallas.Jacobian.isOnCurve_toAffine
  jacToAffine_toG := fun _ _ => rfl
  jacAdd_onCurve := fun _ _ => Lurk.Pallas.Jacobian.isOnCurve_add
  jacAdd_toG := fun J1 J2 h1 h2 => by
    change toMathlib (J1.add J2).toAffine = toMathlib J1.toAffine + toMathlib J2.toAffine
    have h12 := Lurk.Pallas.Jacobian.isOnCurve_add h1 h2
    rw [toMathlib_eq_toWeierstrass (Lurk.Pallas.Jacobian.isOnCurve_toAffine h12),
      toMathlib_eq_toWeierstrass (Lurk.Pallas.Jacobian.isOnCurve_toAffine h1),
      toMathlib_eq_toWeierstrass (Lurk.Pallas.Jacobian.isOnCurve_toAffine h2),
      Lurk.Pallas.Jacobian.toWeierstrass_toAffine _ h12,
      Lurk.Pallas.Jacobian.toWeierstrass_toAffine _ h1,
      Lurk.Pallas.Jacobian.toWeierstrass_toAffine _ h2, Lurk.Pallas.Jacobian.toWeierstrass_add h1 h2]
  jacEq_iff := fun J1 J2 h1 h2 => by
    change J1.eq J2 = true ↔ toMathlib J1.toAffine = toMathlib J2.toAffine
    rw [Lurk.Pallas.Jacobian.eq_iff_toWeierstrass h1 h2,
      toMathlib_eq_toWeierstrass (Lurk.Pallas.Jacobian.isOnCurve_toAffine h1),
      toMathlib_eq_toWeierstrass (Lurk.Pallas.Jacobian.isOnCurve_toAffine h2),
      Lurk.Pallas.Jacobian.toWeierstrass_toAffine _ h1, Lurk.Pallas.Jacobian.toWeierstrass_toAffine _ h2]
  affineScalarMul_onCurve := fun _ s hP => Lurk.Pallas.Affine.isOnCurve_scalarMul hP s
  affineScalarMul_toG := scalarMul_toAffine_toMathlib
  batchToAffine_size := Lurk.Pallas.batchToAffine_size; batchToAffine_getElem := Lurk.Pallas.batchToAffine_getElem
  msm_onCurve := Lurk.Pallas.msm_isOnCurve
  msm_toG := fun bs ss hUS hb => by
    have hm := Lurk.Pallas.msm_isOnCurve bs ss hUS hb
    change toMathlib (Lurk.Pallas.msm bs ss).toAffine = _
    rw [toMathlib_eq_toWeierstrass (Lurk.Pallas.Jacobian.isOnCurve_toAffine hm),
        Lurk.Pallas.Jacobian.toWeierstrass_toAffine _ hm, Lurk.Pallas.msm_toWeierstrass bs ss hUS hb]
    exact Finset.sum_congr rfl fun i _ => by
      rw [toMathlib_eq_toWeierstrass (hb i.val (lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))]; rfl
  squeezeNonZero_ne_zero := squeezeNonZeroVesta_ne_zero
  squeezeArray_size := ByteTranscript.squeezeVestaArray_size
  deriveU? := Pallas.IPA.deriveU?
  deriveU_onCurve := fun _ h => pallas_hashToCurveWithParams_isOnCurve _ _ _ h
  spartanOps_ipaProve := rfl; spartanOps_ipaVerify := rfl

abbrev PedersenHomomorphic (ck : Lurk.Pallas.GeneratorParams) : Prop :=
  LawfulCommitmentKey (C := instLawfulCommitmentCurvePallas) ck

abbrev isSatPadded (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (inst : R1CSInstance) (wit : R1CSWitness VestaFp) : Prop :=
  CommitmentModel.SatAt (C := instLawfulCommitmentCurvePallas) shape.ipaKeySize shape ck inst wit

abbrev isSatRelaxedPadded (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (inst : RelaxedR1CSInstance) (wit : RelaxedR1CSWitness VestaFp) : Prop :=
  CommitmentModel.SatRelaxedAt (C := instLawfulCommitmentCurvePallas)
    shape.ipaKeySize shape.ipaKeySize shape ck inst wit

theorem commitWitnessChecked_eq_ok_iff (ck : Lurk.Pallas.GeneratorParams)
    (w : R1CSWitness VestaFp) (x : Array VestaFp) (inst : R1CSInstance) :
    commitWitnessChecked ck w x = .ok inst ↔
      w.W.size ≤ ck.gens.size ∧ inst = commitWitness ck w x := by
  unfold commitWitnessChecked commitWitness
  simp only [except_bind_eq_ok_iff, commitBlindedAffineChecked_eq_ok_iff, pure, Except.pure, Except.ok.injEq]
  exact ⟨fun ⟨_, ⟨h, rfl⟩, h2⟩ => ⟨h, h2.symm⟩, fun ⟨h, h2⟩ => ⟨_, ⟨h, rfl⟩, h2.symm⟩⟩

theorem commitRelaxedWitnessChecked_eq_ok_iff (ck : Lurk.Pallas.GeneratorParams)
    (w : RelaxedR1CSWitness VestaFp) (u : VestaFp) (x : Array VestaFp)
    (inst : RelaxedR1CSInstance) :
    commitRelaxedWitnessChecked ck w u x = .ok inst ↔
      w.W.size ≤ ck.gens.size ∧ w.E.size ≤ ck.gens.size ∧ inst = commitRelaxedWitness ck w u x := by
  unfold commitRelaxedWitnessChecked commitRelaxedWitness
  simp only [except_bind_eq_ok_iff, commitBlindedAffineChecked_eq_ok_iff, pure, Except.pure, Except.ok.injEq]
  exact ⟨fun ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, h3⟩ => ⟨h1, h2, h3.symm⟩,
    fun ⟨h1, h2, h3⟩ => ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, h3.symm⟩⟩

theorem RelaxedR1CSInstance.foldChecked_eq_ok_iff (U1 : RelaxedR1CSInstance)
    (u2 : R1CSInstance) (commT : Lurk.Pallas.Affine) (r : VestaFp) (res : RelaxedR1CSInstance) :
    U1.foldChecked u2 commT r = .ok res ↔ U1.x.size = u2.x.size ∧ res = U1.fold u2 commT r := by
  unfold RelaxedR1CSInstance.foldChecked
  by_cases h : U1.x.size = u2.x.size
  · simp [h, pure, Except.pure, eq_comm]
  · simp [bne_iff_ne.mpr h, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem commitBlindedAffine_all_zero {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) {v : Array VestaFp} (r : VestaFp)
    (hle : v.size ≤ ck.gens.size) (hz : v.all (· == VestaFp.zero) = true) :
    Lurk.Pallas.commitBlindedAffine ck v r = (ck.h.scalarMul r).toAffine :=
  CommitmentModel.commitBlindedAffine_all_zero hPed r hle ((array_all_beq_zero_iff v).mp hz)

theorem commitBlindedAffine_replicate_zero_zero {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) {n : Nat} (hle : n ≤ ck.gens.size) :
    Lurk.Pallas.commitBlindedAffine ck (Array.replicate n VestaFp.zero) VestaFp.zero =
      Lurk.Pallas.Affine.inf :=
  CommitmentModel.commitBlindedAffine_replicate_zero_zero hPed hle

theorem commitBlindedAffine_vecAddScaled_toMathlib {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) {a b : Array VestaFp} (rA rB r : VestaFp)
    (hab : a.size = b.size) (hle : a.size ≤ ck.gens.size) :
    toMathlib (Lurk.Pallas.commitBlindedAffine ck (vecAddScaled a b r) (rA + r * rB)) =
      toMathlib (Lurk.Pallas.commitBlindedAffine ck a rA) +
        r.toNat • toMathlib (Lurk.Pallas.commitBlindedAffine ck b rB) :=
  CommitmentModel.commitBlindedAffine_vecAddScaled_toG hPed rA rB r hab hle

theorem commitBlindedAffine_append_replicate_zero {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (v : Array VestaFp) (pad : Nat) (r : VestaFp)
    (hle : v.size + pad ≤ ck.gens.size) :
    Lurk.Pallas.commitBlindedAffine ck (v ++ Array.replicate pad 0) r =
      Lurk.Pallas.commitBlindedAffine ck v r :=
  CommitmentModel.commitBlindedAffine_append_replicate_zero hPed v pad r hle

theorem commitT_eq_spec {ck : Lurk.Pallas.GeneratorParams} (hPed : PedersenHomomorphic ck)
    (shape : R1CSShape VestaFp) (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness VestaFp)
    (U2 : R1CSInstance) (W2 : R1CSWitness VestaFp) (rT : VestaFp)
    (hck : shape.numCons ≤ ck.gens.size) :
    let res := commitT shape ck U1 W1 U2 W2 rT
    let z1 := R1CSShape.assembleRelaxed W1.W U1.u U1.x
    let z2 := R1CSShape.assemble W2.W U2.x
    res.1 = computeCrossTerm shape U1.u z1 z2 ∧ res.2 = Lurk.Pallas.commitBlindedAffine ck res.1 rT :=
  commitT_spec_generic hPed shape U1 W1 U2 W2 rT computeCrossTermFast
    (fun z1 z2 => computeCrossTermFast_eq shape U1.u z1 z2) hck

theorem commitTChecked_eq_ok_iff (shape : R1CSShape VestaFp) (ck : Lurk.Pallas.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness VestaFp)
    (U2 : R1CSInstance) (W2 : R1CSWitness VestaFp) (rT : VestaFp)
    (res : Array VestaFp × Lurk.Pallas.Affine) :
    commitTChecked shape ck U1 W1 U2 W2 rT = .ok res ↔
      shape.isWellFormed = true ∧ shape.numCons ≤ ck.gens.size ∧
      W1.W.size = shape.numAux ∧ W2.W.size = shape.numAux ∧
      U1.x.size = shape.numPub ∧ U2.x.size = shape.numPub ∧
      res = commitT shape ck U1 W1 U2 W2 rT :=
  commitTChecked_iff_generic (C := instLawfulCommitmentCurvePallas) shape ck U1 W1 U2 W2 rT
    computeCrossTermFast (fun z1 z2 => computeCrossTermFast_eq shape U1.u z1 z2) _ _ _ _ _ _ res

theorem isSatRelaxed_eq_true_iff {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (inst : RelaxedR1CSInstance) (wit : RelaxedR1CSWitness VestaFp) :
    isSatRelaxed shape ck inst wit = true ↔
      shape.minGenerators ≤ ck.gens.size ∧
      shape.SatRelaxedConstraints wit.W wit.E inst.u inst.x ∧
      inst.commW = Lurk.Pallas.commitBlindedAffine ck wit.W wit.rW ∧
      inst.commE = Lurk.Pallas.commitBlindedAffine ck wit.E wit.rE :=
  CommitmentModel.isSatRelaxed_iff_constraints hPed shape inst wit

theorem isSatRelaxed_default {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size) :
    isSatRelaxed shape ck (RelaxedR1CSInstance.default shape.numPub)
      (RelaxedR1CSWitness.default shape) = true :=
  (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mpr
    (CommitmentModel.SatRelaxedAt.default hPed shape hwf hck)

theorem isSatRelaxed_fromR1CS {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    {inst : R1CSInstance} {wit : R1CSWitness VestaFp}
    (hck : shape.minGenerators ≤ ck.gens.size) (hsat : isSat shape ck inst wit = true) :
    isSatRelaxed shape ck (RelaxedR1CSInstance.fromR1CS inst)
      (RelaxedR1CSWitness.fromR1CS shape wit) = true :=
  (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mpr
    (CommitmentModel.SatRelaxedAt.fromR1CS hPed shape
      ((CommitmentModel.isSat_iff_satAt (C := instLawfulCommitmentCurvePallas) ..).mp hsat) hck)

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
    U'.commE = Lurk.Pallas.commitBlindedAffine ck W'.E W'.rE :=
  CommitmentModel.fold_preserves_commitments hPed hW hE hWle hEle hcW1 hcE1 hcW2 hcT

theorem fold_commitRelaxedWitness_commitWitness {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (W1 : RelaxedR1CSWitness VestaFp) (u1 : VestaFp)
    (X1 : Array VestaFp) (W2 : R1CSWitness VestaFp) (X2 : Array VestaFp)
    (T : Array VestaFp) (rT r : VestaFp) (hW : W1.W.size = W2.W.size)
    (hE : W1.E.size = T.size) (hWle : W1.W.size ≤ ck.gens.size) (hEle : W1.E.size ≤ ck.gens.size) :
    (commitRelaxedWitness ck W1 u1 X1).fold (commitWitness ck W2 X2)
        (Lurk.Pallas.commitBlindedAffine ck T rT) r =
      commitRelaxedWitness ck (W1.fold W2 T rT r) (u1 + r) (vecAddScaled X1 X2 r) :=
  fold_commitRelaxedWitness_generic hPed W1 u1 X1 W2 X2 T rT r hW hE hWle hEle

theorem isSatRelaxed_fold {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    {U1 : RelaxedR1CSInstance} {W1 : RelaxedR1CSWitness VestaFp}
    {u2 : R1CSInstance} {W2 : R1CSWitness VestaFp}
    (h1 : isSatRelaxed shape ck U1 W1 = true) (h2 : isSat shape ck u2 W2 = true) (rT r : VestaFp) :
    let (T, commT) := commitT shape ck U1 W1 u2 W2 rT
    commitTChecked shape ck U1 W1 u2 W2 rT = .ok (T, commT) ∧
    U1.foldChecked u2 commT r = .ok (U1.fold u2 commT r) ∧
    W1.foldChecked W2 T rT r = .ok (W1.fold W2 T rT r) ∧
    isSatRelaxed shape ck (U1.fold u2 commT r) (W1.fold W2 T rT r) = true := by
  obtain ⟨hwf, hCons, hW1, hW2, hET, hX1, hX2, hsat⟩ := isSatRelaxed_fold_generic hPed shape h1 h2
    (r := r) (fun h => commitT_eq_spec hPed shape U1 W1 u2 W2 rT h)
  exact ⟨(commitTChecked_eq_ok_iff ..).mpr ⟨hwf, hCons, hW1, hW2, hX1, hX2, rfl⟩,
    (RelaxedR1CSInstance.foldChecked_eq_ok_iff ..).mpr ⟨hX1.trans hX2.symm, rfl⟩,
    (RelaxedR1CSWitness.foldChecked_eq_ok_iff ..).mpr ⟨hW1.trans hW2.symm, hET, rfl⟩, hsat⟩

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
    isSatRelaxed shape ck U1 W1 = true ∧ isSat shape ck u2 W2 = true ∧
    T = computeCrossTerm shape U1.u (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
          (R1CSShape.assemble W2.W u2.x) ∧
    commT = Lurk.Pallas.commitBlindedAffine ck T rT :=
  extract_unpadded_generic hPed shape hpW1 hpE1 hpW2 hpT hW1 hW2 hE1 hT hX1 hX2 h12 h13 h23 hsat1 hsat2 hsat3

theorem isSat_to_isSatPadded {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (hck : shape.ipaKeySize ≤ ck.gens.size) {inst : R1CSInstance} {wit : R1CSWitness VestaFp}
    (hsat : isSat shape ck inst wit = true) :
    isSatPadded shape ck inst
      { W := wit.W ++ Array.replicate (shape.ipaKeySize - wit.W.size) 0, rW := wit.rW } :=
  isSat_to_padded_generic hPed shape hck hsat

theorem isSatRelaxed_to_isSatRelaxedPadded {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (hck : shape.ipaKeySize ≤ ck.gens.size)
    {inst : RelaxedR1CSInstance} {wit : RelaxedR1CSWitness VestaFp}
    (hsat : isSatRelaxed shape ck inst wit = true) :
    isSatRelaxedPadded shape ck inst
      { W := wit.W ++ Array.replicate (shape.ipaKeySize - wit.W.size) 0
        E := wit.E ++ Array.replicate (shape.ipaKeySize - wit.E.size) 0
        rW := wit.rW, rE := wit.rE } :=
  isSatRelaxed_to_padded_generic hPed shape hck hsat

theorem isSatRelaxedPadded_slack_nonvacuous {ck : Lurk.Pallas.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape VestaFp)
    (hwf : shape.isWellFormed = true) (hPub : shape.numPub = 2)
    (hSlack : shape.numAux < shape.ipaKeySize) (hck : shape.ipaKeySize ≤ ck.gens.size) :
    let U_slack : RelaxedR1CSInstance :=
      { commW := ck.gens[shape.numAux]'(lt_of_lt_of_le hSlack hck)
        commE := Lurk.Pallas.Affine.inf, u := 0, x := #[0, 0] }
    ∃ W_slack : RelaxedR1CSWitness VestaFp, isSatRelaxedPadded shape ck U_slack W_slack :=
  CommitmentModel.SatRelaxedAt.slack_nonvacuous hPed shape shape.ipaKeySize shape.ipaKeySize
    hwf hPub hSlack shape.numCons_le_ipaKeySize (by rw [max_self]; exact hck)

end Pallas

/-! ### `Lurk.Nova.Vesta` `LawfulCommitmentCurve` Instance & Thin Specializations -/

namespace Vesta

/-- Mathlib short Weierstrass group for the Vesta curve `y² = x³ + 5` over `VestaFp`. -/
abbrev VestaCurve := ShortWeierstrassPoint Lurk.Vesta.b

theorem vesta_three_lt_q : 3 < FieldModel.modulus VestaFp := by
  change 3 < Pasta.q; norm_num [Pasta.q]

theorem vesta_b_ne_zero : Lurk.Vesta.b ≠ (0 : VestaFp) := by decide

private theorem vestaFp_sqr_eq_mul (x : VestaFp) : x.sqr = x * x :=
  VestaFp.toZMod_injective (by rw [VestaFp.toZMod_sqr, VestaFp.toZMod_mul, sq])

/-- Any `Lurk.Vesta.Affine` point passing `isOnCurve` satisfies `onCurve Lurk.Vesta.b`. -/
theorem onCurve_toCurvePoint {p : Lurk.Vesta.Affine} (h : p.isOnCurve = true) :
    onCurve Lurk.Vesta.b p.toCurvePoint := by
  unfold Lurk.Vesta.Affine.isOnCurve at h; unfold Lurk.Vesta.Affine.toCurvePoint
  cases hinf : p.isInf
  · simp only [hinf, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h ⊢
    rw [vestaFp_sqr_eq_mul, vestaFp_sqr_eq_mul] at h; exact onCurve_affine_of_eq h
  · simp only [↓reduceIte]; exact onCurve_inf Lurk.Vesta.b

/-- Canonical embedding of `Lurk.Vesta.Affine` into Mathlib's `VestaCurve`. -/
noncomputable def toMathlib (p : Lurk.Vesta.Affine) : VestaCurve :=
  toWeierstrassOrZero vesta_three_lt_q vesta_b_ne_zero p.toCurvePoint p.isOnCurve onCurve_toCurvePoint

/-- `Vesta.toMathlib` agrees with `Lurk.Vesta.Affine.toWeierstrass` on every on-curve point. -/
theorem toMathlib_eq_toWeierstrass {p : Lurk.Vesta.Affine} (hp : p.isOnCurve = true) :
    toMathlib p = p.toWeierstrass hp := by
  unfold toMathlib toWeierstrassOrZero Lurk.Vesta.Affine.toWeierstrass; simp only [hp, ↓reduceDIte]

@[simp] theorem isOnCurve_inf : Lurk.Vesta.Affine.inf.isOnCurve = true := by
  simp [Lurk.Vesta.Affine.isOnCurve, Lurk.Vesta.Affine.inf]

@[simp] theorem toMathlib_inf : toMathlib Lurk.Vesta.Affine.inf = 0 := by
  rw [toMathlib_eq_toWeierstrass isOnCurve_inf, Lurk.Vesta.Affine.toWeierstrass_inf]

/-- `toMathlib` is injective on canonical on-curve `Lurk.Vesta.Affine` points. -/
theorem toMathlib_injective {p q : Lurk.Vesta.Affine}
    (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) (h : toMathlib p = toMathlib q) : p = q := by
  rw [toMathlib_eq_toWeierstrass hp, toMathlib_eq_toWeierstrass hq] at h
  exact Lurk.Vesta.Affine.toWeierstrass_injective hp hq h

/-- `Lurk.Vesta.Affine.scalarMul` followed by `toAffine` stays on curve. -/
theorem scalarMul_toAffine_isOnCurve (P : Lurk.Vesta.Affine) (r : PallasFp)
    (hP : P.isOnCurve = true) : (P.scalarMul r).toAffine.isOnCurve = true :=
  Lurk.Vesta.Jacobian.isOnCurve_toAffine (Lurk.Vesta.Affine.isOnCurve_scalarMul hP r)

/-- `Lurk.Vesta.Affine.scalarMul` followed by `toAffine` computes `r.toNat • toMathlib P`. -/
theorem scalarMul_toAffine_toMathlib (P : Lurk.Vesta.Affine) (r : PallasFp)
    (hP : P.isOnCurve = true) :
    toMathlib (P.scalarMul r).toAffine = r.toNat • toMathlib P := by
  have hjac := Lurk.Vesta.Affine.isOnCurve_scalarMul hP r
  rw [toMathlib_eq_toWeierstrass (Lurk.Vesta.Jacobian.isOnCurve_toAffine hjac),
      toMathlib_eq_toWeierstrass hP, Lurk.Vesta.Jacobian.toWeierstrass_toAffine _ hjac]
  exact Lurk.Vesta.Affine.toWeierstrass_scalarMul hP r

theorem commitChecked_eq_commit_of_le (ck : Lurk.Vesta.GeneratorParams)
    (vals : Array PallasFp) (hlen : vals.size ≤ ck.gens.size) :
    Lurk.Vesta.commitChecked ck vals = .ok (Lurk.Vesta.commit ck vals) := by
  unfold Lurk.Vesta.commitChecked Lurk.Vesta.commit
  simp only [show ¬ vals.size > ck.gens.size by omega, ↓reduceIte]
  by_cases hpack : ck.packedBases.size = ck.gens.size * 64
  · simp only [beq_iff_eq.mpr hpack, ↓reduceIte]; unfold Lurk.Vesta.msmPrepackedChecked
    simp [show (ck.packedBases.size % 64 != 0) = false by rw [hpack, Nat.mul_mod_left]; rfl,
      show ¬ vals.size > ck.packedBases.size / 64 by rw [hpack, Nat.mul_div_cancel _ (by omega)]; omega]; rfl
  · simp only [beq_false_of_ne hpack, Bool.false_eq_true, ↓reduceIte]
    unfold Lurk.Vesta.msmChecked; simp [show ¬ vals.size > ck.gens.size by omega]; rfl

theorem commitBlindedAffineChecked_eq_ok_iff (ck : Lurk.Vesta.GeneratorParams)
    (v : Array PallasFp) (r : PallasFp) (res : Lurk.Vesta.Affine) :
    Lurk.Vesta.commitBlindedAffineChecked ck v r = .ok res ↔
      v.size ≤ ck.gens.size ∧ res = Lurk.Vesta.commitBlindedAffine ck v r := by
  unfold Lurk.Vesta.commitBlindedAffineChecked Lurk.Vesta.commitBlindedChecked
    Lurk.Vesta.commitBlindedAffine Lurk.Vesta.commitBlinded
  by_cases hle : v.size ≤ ck.gens.size
  · rw [commitChecked_eq_commit_of_le ck v hle]
    simp [hle, bind, Except.bind, pure, Except.pure, eq_comm]
  · unfold Lurk.Vesta.commitChecked
    simp [show v.size > ck.gens.size by omega, hle, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem commitBlindedAffine_zero_eq (ck : Lurk.Vesta.GeneratorParams)
    (vals : Array PallasFp) (hh : ck.h.isOnCurve = true) :
    Lurk.Vesta.commitBlindedAffine ck vals 0 = (Lurk.Vesta.commit ck vals).toAffine := by
  have haff : (ck.h.scalarMul 0).toAffine = Lurk.Vesta.Affine.inf :=
    toMathlib_injective (scalarMul_toAffine_isOnCurve ck.h 0 hh) isOnCurve_inf (by
      rw [scalarMul_toAffine_toMathlib ck.h 0 hh, toMathlib_inf,
          show (0 : PallasFp).toNat = 0 from FieldModel.toNat_zero (F := PallasFp), zero_smul])
  have hinf : (ck.h.scalarMul 0).isInf = true := by
    have hi : (ck.h.scalarMul 0).toAffine.isInf = true := by rw [haff]; rfl
    unfold Lurk.Vesta.Jacobian.toAffine at hi; by_cases h : (ck.h.scalarMul 0).isInf = true <;> simp_all
  unfold Lurk.Vesta.commitBlindedAffine Lurk.Vesta.commitBlinded Lurk.Vesta.Jacobian.add
  simp [hinf]

/-- Full algebraic + commitment specification of `Vesta.isSat`. -/
theorem isSat_eq_true_iff (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (inst : R1CSInstance) (wit : R1CSWitness PallasFp) :
    isSat shape ck inst wit = true ↔
      shape.numAux ≤ ck.gens.size ∧ shape.SatConstraints wit.W inst.x ∧
      inst.commW = Lurk.Vesta.commitBlindedAffine ck wit.W wit.rW := by
  unfold isSat
  exact isSat_task_iff shape ck.gens.size inst.commW (Lurk.Vesta.commitBlindedAffine ck wit.W wit.rW)
    wit.W inst.x isSatConstraintsFast (isSatConstraintsFast_eq shape wit.W inst.x)

theorem isSatRelaxed_eq_true_iff_raw (shape : R1CSShape PallasFp)
    (ck : Lurk.Vesta.GeneratorParams) (inst : RelaxedR1CSInstance)
    (wit : RelaxedR1CSWitness PallasFp) :
    isSatRelaxed shape ck inst wit = true ↔
      shape.minGenerators ≤ ck.gens.size ∧
      shape.SatRelaxedConstraints wit.W wit.E inst.u inst.x ∧
      inst.commW = Lurk.Vesta.commitBlindedAffine ck wit.W wit.rW ∧
      inst.commE =
        (if wit.E.all (· == 0) then (ck.h.scalarMul wit.rE).toAffine
         else Lurk.Vesta.commitBlindedAffine ck wit.E wit.rE) := by
  unfold isSatRelaxed
  exact isSatRelaxed_task_iff shape ck.gens.size inst.commW (Lurk.Vesta.commitBlindedAffine ck wit.W wit.rW)
    inst.commE _ wit.W wit.E inst.u inst.x isSatRelaxedConstraintsFast
    (isSatRelaxedConstraintsFast_eq shape wit.W wit.E inst.u inst.x)

/-- Unconditional `LawfulCommitmentCurve` instance for Vesta (`PallasFp`, `VestaCurve`). -/
noncomputable instance instLawfulCommitmentCurveVesta :
    LawfulCommitmentCurve PallasFp Lurk.Vesta.Affine Lurk.Vesta.Jacobian
      Lurk.Vesta.GeneratorParams R1CSInstance RelaxedR1CSInstance VestaCurve where
  side := "Vesta"; ipaOps := Vesta.IPA.ops; rnifsOps := Vesta.relaxedNIFSOps; spartanOps := Vesta.RelaxedR1CSSNARK.ops
  spartanOps_ipaOps := rfl; rnifsOps_affineInf := rfl; rnifsOps_affineIsOnCurve := rfl
  rnifsOps_affineToJac := rfl; rnifsOps_affineScalarMul := rfl; rnifsOps_jacAdd := rfl
  rnifsOps_jacToAffine := rfl; rnifsOps_batchToAffine := rfl; rnifsOps_absorbScalar := rfl
  rnifsOps_absorbScalarArray := rfl; rnifsOps_absorbPoint := rfl; rnifsOps_squeezeNonZero := rfl
  spartanOps_instCommW := rfl; spartanOps_instCommE := rfl; spartanOps_instU := rfl
  spartanOps_instX := rfl; spartanOps_ckGensSize := rfl
  ckGens := (·.gens); ckGens_size := fun _ => rfl; ckH := (·.h); rnifsOps_ckH := rfl
  commit := Lurk.Vesta.commit; commitChecked := Lurk.Vesta.commitChecked
  commitBlindedAffine := Lurk.Vesta.commitBlindedAffine
  commitBlindedAffineChecked_iff := commitBlindedAffineChecked_eq_ok_iff
  commitChecked_eq_commit := commitChecked_eq_commit_of_le
  commitBlindedAffine_zero_eq := commitBlindedAffine_zero_eq
  stdCommW := R1CSInstance.commW; stdX := R1CSInstance.x; mkStdInst := R1CSInstance.mk
  stdInst_ext := fun {a b} h1 h2 => by cases a; cases b; cases h1; cases h2; rfl
  stdCommW_mk := fun _ _ => rfl; stdX_mk := fun _ _ => rfl
  relInst_ext := fun {a b} h1 h2 h3 h4 => by cases a; cases b; cases h1; cases h2; cases h3; cases h4; rfl
  relCommW_mk := fun _ _ _ _ => rfl; relCommE_mk := fun _ _ _ _ => rfl
  relU_mk := fun _ _ _ _ => rfl; relX_mk := fun _ _ _ _ => rfl
  defaultInst_eq := fun _ => rfl; relFromR1CS := RelaxedR1CSInstance.fromR1CS
  relFromR1CS_eq := fun _ => rfl; relFold := RelaxedR1CSInstance.fold; relFold_eq := fun _ _ _ _ => rfl
  isSat := isSat; isSat_iff_constraints := isSat_eq_true_iff
  isSatRelaxed := isSatRelaxed; isSatRelaxed_iff_raw := isSatRelaxed_eq_true_iff_raw
  isOnJac := (·.isOnCurve = true); toG := toMathlib; toGJ := fun J => toMathlib J.toAffine
  inf_onCurve := isOnCurve_inf; inf_toG := toMathlib_inf; toG_injective := toMathlib_injective
  isOnJac_iff_toAffine := fun J => ⟨Lurk.Vesta.Jacobian.isOnCurve_toAffine, fun ha => by
    have hc := (Lurk.Vesta.Affine.isOnCurve_iff_onCurve J.toAffine).mp ha
    rw [Lurk.Vesta.Jacobian.toCurvePoint_toAffine] at hc
    exact (Lurk.Vesta.Jacobian.isOnCurve_iff J).mpr (Lurk.jacOnCurve_iff_onCurve_toCurvePoint.mpr hc.2)⟩
  affineToJac_onCurve := fun _ => Lurk.Vesta.Jacobian.isOnCurve_ofAffine
  affineToJac_toAffine := fun _ => Lurk.Vesta.Jacobian.toAffine_ofAffine
  affineToJac_toG := fun P hP => congrArg toMathlib (Lurk.Vesta.Jacobian.toAffine_ofAffine hP)
  jacToAffine_onCurve := fun _ => Lurk.Vesta.Jacobian.isOnCurve_toAffine
  jacToAffine_toG := fun _ _ => rfl
  jacAdd_onCurve := fun _ _ => Lurk.Vesta.Jacobian.isOnCurve_add
  jacAdd_toG := fun J1 J2 h1 h2 => by
    change toMathlib (J1.add J2).toAffine = toMathlib J1.toAffine + toMathlib J2.toAffine
    have h12 := Lurk.Vesta.Jacobian.isOnCurve_add h1 h2
    rw [toMathlib_eq_toWeierstrass (Lurk.Vesta.Jacobian.isOnCurve_toAffine h12),
      toMathlib_eq_toWeierstrass (Lurk.Vesta.Jacobian.isOnCurve_toAffine h1),
      toMathlib_eq_toWeierstrass (Lurk.Vesta.Jacobian.isOnCurve_toAffine h2),
      Lurk.Vesta.Jacobian.toWeierstrass_toAffine _ h12,
      Lurk.Vesta.Jacobian.toWeierstrass_toAffine _ h1,
      Lurk.Vesta.Jacobian.toWeierstrass_toAffine _ h2, Lurk.Vesta.Jacobian.toWeierstrass_add h1 h2]
  jacEq_iff := fun J1 J2 h1 h2 => by
    change J1.eq J2 = true ↔ toMathlib J1.toAffine = toMathlib J2.toAffine
    rw [Lurk.Vesta.Jacobian.eq_iff_toWeierstrass h1 h2,
      toMathlib_eq_toWeierstrass (Lurk.Vesta.Jacobian.isOnCurve_toAffine h1),
      toMathlib_eq_toWeierstrass (Lurk.Vesta.Jacobian.isOnCurve_toAffine h2),
      Lurk.Vesta.Jacobian.toWeierstrass_toAffine _ h1, Lurk.Vesta.Jacobian.toWeierstrass_toAffine _ h2]
  affineScalarMul_onCurve := fun _ s hP => Lurk.Vesta.Affine.isOnCurve_scalarMul hP s
  affineScalarMul_toG := scalarMul_toAffine_toMathlib
  batchToAffine_size := Lurk.Vesta.batchToAffine_size; batchToAffine_getElem := Lurk.Vesta.batchToAffine_getElem
  msm_onCurve := Lurk.Vesta.msm_isOnCurve
  msm_toG := fun bs ss hUS hb => by
    have hm := Lurk.Vesta.msm_isOnCurve bs ss hUS hb
    change toMathlib (Lurk.Vesta.msm bs ss).toAffine = _
    rw [toMathlib_eq_toWeierstrass (Lurk.Vesta.Jacobian.isOnCurve_toAffine hm),
        Lurk.Vesta.Jacobian.toWeierstrass_toAffine _ hm, Lurk.Vesta.msm_toWeierstrass bs ss hUS hb]
    exact Finset.sum_congr rfl fun i _ => by
      rw [toMathlib_eq_toWeierstrass (hb i.val (lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))]; rfl
  squeezeNonZero_ne_zero := squeezeNonZeroPallas_ne_zero
  squeezeArray_size := ByteTranscript.squeezePallasArray_size
  deriveU? := Vesta.IPA.deriveU?
  deriveU_onCurve := fun _ h => vesta_hashToCurveWithParams_isOnCurve _ _ _ h
  spartanOps_ipaProve := rfl; spartanOps_ipaVerify := rfl

abbrev PedersenHomomorphic (ck : Lurk.Vesta.GeneratorParams) : Prop :=
  LawfulCommitmentKey (C := instLawfulCommitmentCurveVesta) ck

abbrev isSatPadded (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (inst : R1CSInstance) (wit : R1CSWitness PallasFp) : Prop :=
  CommitmentModel.SatAt (C := instLawfulCommitmentCurveVesta) shape.ipaKeySize shape ck inst wit

abbrev isSatRelaxedPadded (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (inst : RelaxedR1CSInstance) (wit : RelaxedR1CSWitness PallasFp) : Prop :=
  CommitmentModel.SatRelaxedAt (C := instLawfulCommitmentCurveVesta)
    shape.ipaKeySize shape.ipaKeySize shape ck inst wit

theorem commitWitnessChecked_eq_ok_iff (ck : Lurk.Vesta.GeneratorParams)
    (w : R1CSWitness PallasFp) (x : Array PallasFp) (inst : R1CSInstance) :
    commitWitnessChecked ck w x = .ok inst ↔
      w.W.size ≤ ck.gens.size ∧ inst = commitWitness ck w x := by
  unfold commitWitnessChecked commitWitness
  simp only [except_bind_eq_ok_iff, commitBlindedAffineChecked_eq_ok_iff, pure, Except.pure, Except.ok.injEq]
  exact ⟨fun ⟨_, ⟨h, rfl⟩, h2⟩ => ⟨h, h2.symm⟩, fun ⟨h, h2⟩ => ⟨_, ⟨h, rfl⟩, h2.symm⟩⟩

theorem commitRelaxedWitnessChecked_eq_ok_iff (ck : Lurk.Vesta.GeneratorParams)
    (w : RelaxedR1CSWitness PallasFp) (u : PallasFp) (x : Array PallasFp)
    (inst : RelaxedR1CSInstance) :
    commitRelaxedWitnessChecked ck w u x = .ok inst ↔
      w.W.size ≤ ck.gens.size ∧ w.E.size ≤ ck.gens.size ∧ inst = commitRelaxedWitness ck w u x := by
  unfold commitRelaxedWitnessChecked commitRelaxedWitness
  simp only [except_bind_eq_ok_iff, commitBlindedAffineChecked_eq_ok_iff, pure, Except.pure, Except.ok.injEq]
  exact ⟨fun ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, h3⟩ => ⟨h1, h2, h3.symm⟩,
    fun ⟨h1, h2, h3⟩ => ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, h3.symm⟩⟩

theorem RelaxedR1CSInstance.foldChecked_eq_ok_iff (U1 : RelaxedR1CSInstance)
    (u2 : R1CSInstance) (commT : Lurk.Vesta.Affine) (r : PallasFp) (res : RelaxedR1CSInstance) :
    U1.foldChecked u2 commT r = .ok res ↔ U1.x.size = u2.x.size ∧ res = U1.fold u2 commT r := by
  unfold RelaxedR1CSInstance.foldChecked
  by_cases h : U1.x.size = u2.x.size
  · simp [h, pure, Except.pure, eq_comm]
  · simp [bne_iff_ne.mpr h, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem commitBlindedAffine_all_zero {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) {v : Array PallasFp} (r : PallasFp)
    (hle : v.size ≤ ck.gens.size) (hz : v.all (· == PallasFp.zero) = true) :
    Lurk.Vesta.commitBlindedAffine ck v r = (ck.h.scalarMul r).toAffine :=
  CommitmentModel.commitBlindedAffine_all_zero hPed r hle ((array_all_beq_zero_iff v).mp hz)

theorem commitBlindedAffine_replicate_zero_zero {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) {n : Nat} (hle : n ≤ ck.gens.size) :
    Lurk.Vesta.commitBlindedAffine ck (Array.replicate n PallasFp.zero) PallasFp.zero =
      Lurk.Vesta.Affine.inf :=
  CommitmentModel.commitBlindedAffine_replicate_zero_zero hPed hle

theorem commitBlindedAffine_vecAddScaled_toMathlib {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) {a b : Array PallasFp} (rA rB r : PallasFp)
    (hab : a.size = b.size) (hle : a.size ≤ ck.gens.size) :
    toMathlib (Lurk.Vesta.commitBlindedAffine ck (vecAddScaled a b r) (rA + r * rB)) =
      toMathlib (Lurk.Vesta.commitBlindedAffine ck a rA) +
        r.toNat • toMathlib (Lurk.Vesta.commitBlindedAffine ck b rB) :=
  CommitmentModel.commitBlindedAffine_vecAddScaled_toG hPed rA rB r hab hle

theorem commitBlindedAffine_append_replicate_zero {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (v : Array PallasFp) (pad : Nat) (r : PallasFp)
    (hle : v.size + pad ≤ ck.gens.size) :
    Lurk.Vesta.commitBlindedAffine ck (v ++ Array.replicate pad 0) r =
      Lurk.Vesta.commitBlindedAffine ck v r :=
  CommitmentModel.commitBlindedAffine_append_replicate_zero hPed v pad r hle

theorem commitT_eq_spec {ck : Lurk.Vesta.GeneratorParams} (hPed : PedersenHomomorphic ck)
    (shape : R1CSShape PallasFp) (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness PallasFp)
    (U2 : R1CSInstance) (W2 : R1CSWitness PallasFp) (rT : PallasFp)
    (hck : shape.numCons ≤ ck.gens.size) :
    let res := commitT shape ck U1 W1 U2 W2 rT
    let z1 := R1CSShape.assembleRelaxed W1.W U1.u U1.x
    let z2 := R1CSShape.assemble W2.W U2.x
    res.1 = computeCrossTerm shape U1.u z1 z2 ∧ res.2 = Lurk.Vesta.commitBlindedAffine ck res.1 rT :=
  commitT_spec_generic hPed shape U1 W1 U2 W2 rT computeCrossTermFast
    (fun z1 z2 => computeCrossTermFast_eq shape U1.u z1 z2) hck

theorem commitTChecked_eq_ok_iff (shape : R1CSShape PallasFp) (ck : Lurk.Vesta.GeneratorParams)
    (U1 : RelaxedR1CSInstance) (W1 : RelaxedR1CSWitness PallasFp)
    (U2 : R1CSInstance) (W2 : R1CSWitness PallasFp) (rT : PallasFp)
    (res : Array PallasFp × Lurk.Vesta.Affine) :
    commitTChecked shape ck U1 W1 U2 W2 rT = .ok res ↔
      shape.isWellFormed = true ∧ shape.numCons ≤ ck.gens.size ∧
      W1.W.size = shape.numAux ∧ W2.W.size = shape.numAux ∧
      U1.x.size = shape.numPub ∧ U2.x.size = shape.numPub ∧
      res = commitT shape ck U1 W1 U2 W2 rT :=
  commitTChecked_iff_generic (C := instLawfulCommitmentCurveVesta) shape ck U1 W1 U2 W2 rT
    computeCrossTermFast (fun z1 z2 => computeCrossTermFast_eq shape U1.u z1 z2) _ _ _ _ _ _ res

theorem isSatRelaxed_eq_true_iff {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (inst : RelaxedR1CSInstance) (wit : RelaxedR1CSWitness PallasFp) :
    isSatRelaxed shape ck inst wit = true ↔
      shape.minGenerators ≤ ck.gens.size ∧
      shape.SatRelaxedConstraints wit.W wit.E inst.u inst.x ∧
      inst.commW = Lurk.Vesta.commitBlindedAffine ck wit.W wit.rW ∧
      inst.commE = Lurk.Vesta.commitBlindedAffine ck wit.E wit.rE :=
  CommitmentModel.isSatRelaxed_iff_constraints hPed shape inst wit

theorem isSatRelaxed_default {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (hwf : shape.isWellFormed = true) (hck : shape.minGenerators ≤ ck.gens.size) :
    isSatRelaxed shape ck (RelaxedR1CSInstance.default shape.numPub)
      (RelaxedR1CSWitness.default shape) = true :=
  (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mpr
    (CommitmentModel.SatRelaxedAt.default hPed shape hwf hck)

theorem isSatRelaxed_fromR1CS {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    {inst : R1CSInstance} {wit : R1CSWitness PallasFp}
    (hck : shape.minGenerators ≤ ck.gens.size) (hsat : isSat shape ck inst wit = true) :
    isSatRelaxed shape ck (RelaxedR1CSInstance.fromR1CS inst)
      (RelaxedR1CSWitness.fromR1CS shape wit) = true :=
  (CommitmentModel.isSatRelaxed_iff_satRelaxedAt hPed ..).mpr
    (CommitmentModel.SatRelaxedAt.fromR1CS hPed shape
      ((CommitmentModel.isSat_iff_satAt (C := instLawfulCommitmentCurveVesta) ..).mp hsat) hck)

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
    U'.commE = Lurk.Vesta.commitBlindedAffine ck W'.E W'.rE :=
  CommitmentModel.fold_preserves_commitments hPed hW hE hWle hEle hcW1 hcE1 hcW2 hcT

theorem fold_commitRelaxedWitness_commitWitness {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (W1 : RelaxedR1CSWitness PallasFp) (u1 : PallasFp)
    (X1 : Array PallasFp) (W2 : R1CSWitness PallasFp) (X2 : Array PallasFp)
    (T : Array PallasFp) (rT r : PallasFp) (hW : W1.W.size = W2.W.size)
    (hE : W1.E.size = T.size) (hWle : W1.W.size ≤ ck.gens.size) (hEle : W1.E.size ≤ ck.gens.size) :
    (commitRelaxedWitness ck W1 u1 X1).fold (commitWitness ck W2 X2)
        (Lurk.Vesta.commitBlindedAffine ck T rT) r =
      commitRelaxedWitness ck (W1.fold W2 T rT r) (u1 + r) (vecAddScaled X1 X2 r) :=
  fold_commitRelaxedWitness_generic hPed W1 u1 X1 W2 X2 T rT r hW hE hWle hEle

theorem isSatRelaxed_fold {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    {U1 : RelaxedR1CSInstance} {W1 : RelaxedR1CSWitness PallasFp}
    {u2 : R1CSInstance} {W2 : R1CSWitness PallasFp}
    (h1 : isSatRelaxed shape ck U1 W1 = true) (h2 : isSat shape ck u2 W2 = true) (rT r : PallasFp) :
    let (T, commT) := commitT shape ck U1 W1 u2 W2 rT
    commitTChecked shape ck U1 W1 u2 W2 rT = .ok (T, commT) ∧
    U1.foldChecked u2 commT r = .ok (U1.fold u2 commT r) ∧
    W1.foldChecked W2 T rT r = .ok (W1.fold W2 T rT r) ∧
    isSatRelaxed shape ck (U1.fold u2 commT r) (W1.fold W2 T rT r) = true := by
  obtain ⟨hwf, hCons, hW1, hW2, hET, hX1, hX2, hsat⟩ := isSatRelaxed_fold_generic hPed shape h1 h2
    (r := r) (fun h => commitT_eq_spec hPed shape U1 W1 u2 W2 rT h)
  exact ⟨(commitTChecked_eq_ok_iff ..).mpr ⟨hwf, hCons, hW1, hW2, hX1, hX2, rfl⟩,
    (RelaxedR1CSInstance.foldChecked_eq_ok_iff ..).mpr ⟨hX1.trans hX2.symm, rfl⟩,
    (RelaxedR1CSWitness.foldChecked_eq_ok_iff ..).mpr ⟨hW1.trans hW2.symm, hET, rfl⟩, hsat⟩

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
    isSatRelaxed shape ck U1 W1 = true ∧ isSat shape ck u2 W2 = true ∧
    T = computeCrossTerm shape U1.u (R1CSShape.assembleRelaxed W1.W U1.u U1.x)
          (R1CSShape.assemble W2.W u2.x) ∧
    commT = Lurk.Vesta.commitBlindedAffine ck T rT :=
  extract_unpadded_generic hPed shape hpW1 hpE1 hpW2 hpT hW1 hW2 hE1 hT hX1 hX2 h12 h13 h23 hsat1 hsat2 hsat3

theorem isSat_to_isSatPadded {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (hck : shape.ipaKeySize ≤ ck.gens.size) {inst : R1CSInstance} {wit : R1CSWitness PallasFp}
    (hsat : isSat shape ck inst wit = true) :
    isSatPadded shape ck inst
      { W := wit.W ++ Array.replicate (shape.ipaKeySize - wit.W.size) 0, rW := wit.rW } :=
  isSat_to_padded_generic hPed shape hck hsat

theorem isSatRelaxed_to_isSatRelaxedPadded {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (hck : shape.ipaKeySize ≤ ck.gens.size)
    {inst : RelaxedR1CSInstance} {wit : RelaxedR1CSWitness PallasFp}
    (hsat : isSatRelaxed shape ck inst wit = true) :
    isSatRelaxedPadded shape ck inst
      { W := wit.W ++ Array.replicate (shape.ipaKeySize - wit.W.size) 0
        E := wit.E ++ Array.replicate (shape.ipaKeySize - wit.E.size) 0
        rW := wit.rW, rE := wit.rE } :=
  isSatRelaxed_to_padded_generic hPed shape hck hsat

theorem isSatRelaxedPadded_slack_nonvacuous {ck : Lurk.Vesta.GeneratorParams}
    (hPed : PedersenHomomorphic ck) (shape : R1CSShape PallasFp)
    (hwf : shape.isWellFormed = true) (hPub : shape.numPub = 2)
    (hSlack : shape.numAux < shape.ipaKeySize) (hck : shape.ipaKeySize ≤ ck.gens.size) :
    let U_slack : RelaxedR1CSInstance :=
      { commW := ck.gens[shape.numAux]'(lt_of_lt_of_le hSlack hck)
        commE := Lurk.Vesta.Affine.inf, u := 0, x := #[0, 0] }
    ∃ W_slack : RelaxedR1CSWitness PallasFp, isSatRelaxedPadded shape ck U_slack W_slack :=
  CommitmentModel.SatRelaxedAt.slack_nonvacuous hPed shape shape.ipaKeySize shape.ipaKeySize
    hwf hPub hSlack shape.numCons_le_ipaKeySize (by rw [max_self]; exact hck)

end Vesta

end Lurk.Nova
