module

public import LurkProofs.Field
public import LurkProofs.Witness
public import Lurk.Circuit.Compile
public import Lurk.Circuit.Semantics
public import Lurk.Circuit.Spec

/-!
# Compiler verification and end-to-end R1CS soundness/completeness (Gaps 1 & 2 / TODO B4 & B5)

Verifies:
1. **Zero-constraint compaction (B8)**: `Lin.eval_compact` and `Lin.eval_compactIfLarge` prove that
   `Lin.compact` preserves `Lin.eval` under every assignment over a `FieldModel`.
2. **Sparse-row compilation (B5)**: `Row.eval_toRow` proves that for any in-range linear combination
   `l`, `(l.toRow aux.size).eval (R1CS.assemble aux pub) = l.eval (Env.ofArrays pub aux)`.
3. **`compileOps` structural correctness**: `compileOpsLoop_spec` and `compileOps_spec` prove that
   whenever `compileOps numPub ops = .ok c`, `c.shape.numPub = numPub`,
   `c.shape.numAux = allocCount ops`, `c.witness.toList = extractWitness ops`, and every row in
   `c.shape.{a,b,c}` is the `Lin.toRow` compilation of the corresponding in-range `enforce` op.
4. **End-to-end Gap 1 (B4) & Gap 2 (B5) theorems**:
   - `compileOps_witgen_honest`: for causal operations, `c.witgen h pub` produces an `Honest`
     assignment of exact size `c.shape.numAux`.
   - `compileOps_isSat_iff_constraintsHold`: `c.shape.isSat (R1CS.assemble aux pub) = true ↔
     ConstraintsHold (Env.ofArrays pub aux) ops`.
   - `Circuit.compile_sound_isSat`: lifts gadget `Sound` from `R1CS.isSat` to `S.post`.
   - `Circuit.compile_complete_isSat`: lifts gadget `Complete` + causality to `c.isSat h pub = true`.
-/

@[expose] public section

namespace Lurk

/-! ## Zero-constraint `Lin.compact` soundness (B8) -/

section Compact

variable {F : Type} [FieldModel F]

/-- Evaluate a single flattened `(Option Var × F)` term under `env`. -/
def termEval (env : Env F) : Option Var × F → F
  | (none, c) => c
  | (some v, c) => c * env.get v

/-- Sum of evaluated flattened terms under `env`. -/
def termsEval (env : Env F) : List (Option Var × F) → F
  | [] => 0
  | t :: ts => termEval env t + termsEval env ts

@[simp] theorem termsEval_nil (env : Env F) : termsEval env [] = 0 := rfl

@[simp] theorem termsEval_cons (env : Env F) (t : Option Var × F) (ts : List (Option Var × F)) :
    termsEval env (t :: ts) = termEval env t + termsEval env ts := rfl

theorem termsEval_append (env : Env F) (l₁ l₂ : List (Option Var × F)) :
    termsEval env (l₁ ++ l₂) = termsEval env l₁ + termsEval env l₂ := by
  induction l₁ with
  | nil => simp
  | cons t ts ih => simp [ih, add_assoc]

theorem termsEval_perm (env : Env F) {l₁ l₂ : List (Option Var × F)} (h : l₁.Perm l₂) :
    termsEval env l₁ = termsEval env l₂ := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [termsEval_cons]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem termsEval_flattenTerms (env : Env F) (l : Lin F) (coef : F)
    (acc : List (Option Var × F)) :
    termsEval env (l.flattenTerms coef acc) = coef * l.eval env + termsEval env acc := by
  induction l generalizing coef acc with
  | var v => simp [Lin.flattenTerms, termEval]
  | const c => simp [Lin.flattenTerms, termEval]
  | add a b iha ihb =>
      simp only [Lin.flattenTerms, Lin.eval]
      rw [iha coef _, ihb coef acc]
      ring
  | sub a b iha ihb =>
      simp only [Lin.flattenTerms, Lin.eval]
      rw [iha coef _, ihb (-coef) acc]
      ring
  | neg a iha =>
      simp only [Lin.flattenTerms, Lin.eval]
      rw [iha (-coef) acc]
      ring
  | scale c a iha =>
      simp only [Lin.flattenTerms, Lin.eval]
      rw [iha (coef * c) acc]
      ring

private theorem termEval_add (env : Env F) (k : Option Var) (c₁ c₂ : F) :
    termEval env (k, c₁ + c₂) = termEval env (k, c₁) + termEval env (k, c₂) := by
  cases k <;> simp [termEval, add_mul]

private theorem termEval_zero (env : Env F) (k : Option Var) :
    termEval env (k, (0 : F)) = 0 := by
  cases k <;> simp [termEval]

theorem termsEval_mergeSortedAux (env : Env F) (rest acc : List (Option Var × F)) :
    termsEval env (Lin.mergeSortedAux acc rest) = termsEval env acc + termsEval env rest := by
  induction rest generalizing acc with
  | nil => simp [Lin.mergeSortedAux]
  | cons hd tl ih =>
      rcases hd with ⟨k, c⟩
      cases acc with
      | nil =>
          simp only [Lin.mergeSortedAux]
          by_cases hc : c = 0
          · simp only [hc, ↓reduceIte, ih, termsEval_nil, termsEval_cons, termEval_zero, zero_add]
          · simp only [hc, ↓reduceIte, ih, termsEval_nil, termsEval_cons, add_zero, zero_add]
      | cons hd' tail =>
          rcases hd' with ⟨k', c'⟩
          simp only [Lin.mergeSortedAux]
          by_cases hk : k = k'
          · subst hk
            simp only [↓reduceIte]
            by_cases hs : c' + c = 0
            · simp only [hs, ↓reduceIte, ih, termsEval_cons]
              have hzero : termEval env (k, c') + termEval env (k, c) = 0 := by
                rw [← termEval_add, hs, termEval_zero]
              linear_combination -hzero
            · simp only [hs, ↓reduceIte, ih, termsEval_cons, termEval_add]
              ring
          · simp only [hk, ↓reduceIte]
            by_cases hc : c = 0
            · simp only [hc, ↓reduceIte, ih, termsEval_cons, termEval_zero, zero_add]
            · simp only [hc, ↓reduceIte, ih, termsEval_cons]
              ring

theorem eval_termToLin (env : Env F) (t : Option Var × F) :
    (Lin.termToLin t).eval env = termEval env t := by
  rcases t with ⟨k, c⟩
  cases k with
  | none => rfl
  | some v =>
      simp only [Lin.termToLin, termEval]
      by_cases hc : c = 1
      · simp [hc]
      · simp [hc]

theorem eval_ofTerms (env : Env F) (ts : List (Option Var × F)) :
    (Lin.ofTerms ts).eval env = termsEval env ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      cases ts with
      | nil => simp [Lin.ofTerms, eval_termToLin]
      | cons t' ts' =>
          simp only [Lin.ofTerms, Lin.eval_add, eval_termToLin, termsEval_cons]
          rw [ih]
          rfl

/-- Zero-constraint `Lin.compact` preserves `Lin.eval` under every assignment. -/
@[simp, lurk_circuit, grind =] theorem Lin.eval_compact (env : Env F) (l : Lin F) :
    l.compact.eval env = l.eval env := by
  unfold Lin.compact
  rw [eval_ofTerms, termsEval_mergeSortedAux]
  simp only [termsEval_nil, zero_add]
  rw [termsEval_perm env (List.mergeSort_perm _ _), termsEval_flattenTerms]
  simp

/-- `Lin.compactIfLarge` preserves `Lin.eval` under every assignment. -/
@[simp, lurk_circuit, grind =] theorem Lin.eval_compactIfLarge (env : Env F) (threshold : Nat)
    (l : Lin F) :
    (l.compactIfLarge threshold).eval env = l.eval env := by
  unfold Lin.compactIfLarge
  split_ifs
  · rfl
  · exact Lin.eval_compact env l

end Compact

section CompactStructural

variable {F : Type}

/-- Every variable appearing in `l` satisfies predicate `P`. -/
def Lin.varPred (P : Var → Prop) : Lin F → Prop
  | .var v => P v
  | .const _ => True
  | .add a b => a.varPred P ∧ b.varPred P
  | .sub a b => a.varPred P ∧ b.varPred P
  | .neg a => a.varPred P
  | .scale _ a => a.varPred P

@[simp] theorem Lin.varPred_var (P : Var → Prop) (v : Var) :
    (Lin.var v : Lin F).varPred P ↔ P v := Iff.rfl

@[simp] theorem Lin.varPred_const (P : Var → Prop) (c : F) :
    (Lin.const c).varPred P ↔ True := Iff.rfl

@[simp] theorem Lin.varPred_add (P : Var → Prop) (a b : Lin F) :
    (a + b).varPred P ↔ a.varPred P ∧ b.varPred P := Iff.rfl

@[simp] theorem Lin.varPred_sub (P : Var → Prop) (a b : Lin F) :
    (a - b).varPred P ↔ a.varPred P ∧ b.varPred P := Iff.rfl

@[simp] theorem Lin.varPred_neg (P : Var → Prop) (a : Lin F) :
    (-a).varPred P ↔ a.varPred P := Iff.rfl

@[simp] theorem Lin.varPred_scale (P : Var → Prop) (c : F) (a : Lin F) :
    (Lin.scale c a).varPred P ↔ a.varPred P := Iff.rfl

variable [PrimeField F]

/-- Every term key in a flattened term list satisfies predicate `P` on its variable (if any). -/
private def termVarPred (P : Var → Prop) : Option Var × F → Prop
  | (none, _) => True
  | (some v, _) => P v

private theorem flattenTerms_varPred (P : Var → Prop) (l : Lin F) (coef : F)
    (acc : List (Option Var × F))
    (hl : l.varPred P) (hacc : ∀ t ∈ acc, termVarPred P t) :
    ∀ t ∈ l.flattenTerms coef acc, termVarPred P t := by
  induction l generalizing coef acc with
  | var v =>
      intro t ht
      simp only [Lin.flattenTerms, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hl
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

private theorem mergeSortedAux_varPred (P : Var → Prop) (rest acc : List (Option Var × F))
    (hacc : ∀ t ∈ acc, termVarPred P t) (hrest : ∀ t ∈ rest, termVarPred P t) :
    ∀ t ∈ Lin.mergeSortedAux acc rest, termVarPred P t := by
  induction rest generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
      rcases hd with ⟨key, c⟩
      have hhd : termVarPred P (key, c) := hrest (key, c) (List.mem_cons_self ..)
      have htl : ∀ t ∈ tl, termVarPred P t := fun t ht => hrest t (List.mem_cons_of_mem _ ht)
      cases acc with
      | nil =>
          simp only [Lin.mergeSortedAux]
          split_ifs
          · exact ih [] hacc htl
          · exact ih [(key, c)] (by simpa using hhd) htl
      | cons hd' tail =>
          rcases hd' with ⟨key', c'⟩
          have hhd' : termVarPred P (key', c') := hacc (key', c') (List.mem_cons_self ..)
          have htail : ∀ t ∈ tail, termVarPred P t :=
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
              | some _ => exact hhd'
            · exact htail t ht
          · exact ih ((key', c') :: tail) hacc htl
          · refine ih ((key, c) :: (key', c') :: tail) ?_ htl
            intro t ht
            simp only [List.mem_cons] at ht
            rcases ht with rfl | ht
            · exact hhd
            · exact hacc t (List.mem_cons.mpr ht)

private theorem termToLin_varPred (P : Var → Prop) (t : Option Var × F) (ht : termVarPred P t) :
    (Lin.termToLin t).varPred P := by
  rcases t with ⟨key, c⟩
  cases key with
  | none => trivial
  | some v =>
      simp only [Lin.termToLin]
      split_ifs <;> exact ht

private theorem ofTerms_varPred (P : Var → Prop) (ts : List (Option Var × F))
    (hts : ∀ t ∈ ts, termVarPred P t) :
    (Lin.ofTerms ts).varPred P := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
      have ht := termToLin_varPred P t (hts t (List.mem_cons_self ..))
      cases ts with
      | nil => exact ht
      | cons t' ts' =>
          exact ⟨ht, ih fun x hx => hts x (List.mem_cons_of_mem _ hx)⟩

/-- `Lin.compact` preserves any variable predicate `P : Var → Prop` over any `[PrimeField F]`. -/
theorem Lin.varPred_compact (P : Var → Prop) {l : Lin F} (hl : l.varPred P) :
    l.compact.varPred P := by
  unfold Lin.compact
  apply ofTerms_varPred
  apply mergeSortedAux_varPred
  · intro t ht; cases ht
  · intro t ht
    have hmem := (List.mergeSort_perm _ _).subset ht
    exact flattenTerms_varPred P l 1 [] hl (fun _ h => by cases h) t hmem

/-- `Lin.compactIfLarge` preserves any variable predicate `P : Var → Prop` over any
`[PrimeField F]`. -/
theorem Lin.varPred_compactIfLarge (P : Var → Prop) (threshold : Nat) {l : Lin F}
    (hl : l.varPred P) :
    (l.compactIfLarge threshold).varPred P := by
  unfold Lin.compactIfLarge
  split_ifs
  · exact hl
  · exact Lin.varPred_compact P hl

omit [PrimeField F] in
private theorem lin_auxBelow_iff_varPred (k : Nat) (l : Lin F) :
    l.auxBelow k ↔ l.varPred (fun v => match v with | .pub _ => True | .aux i => i < k) := by
  induction l with
  | var v => cases v <;> rfl
  | const _ => rfl
  | add _ _ iha ihb => exact and_congr iha ihb
  | sub _ _ iha ihb => exact and_congr iha ihb
  | neg _ iha => exact iha
  | scale _ _ iha => exact iha

/-- `Lin.compact` preserves `Lin.auxBelow k` over any `[PrimeField F]`, so compaction preserves
circuit causality without requiring `FieldModel`. -/
theorem Lin.auxBelow_compact (k : Nat) {l : Lin F} (hl : l.auxBelow k) :
    l.compact.auxBelow k :=
  (lin_auxBelow_iff_varPred k l.compact).mpr
    (Lin.varPred_compact _ ((lin_auxBelow_iff_varPred k l).mp hl))

/-- `Lin.compactIfLarge` preserves `Lin.auxBelow k` over any `[PrimeField F]`. -/
theorem Lin.auxBelow_compactIfLarge (k threshold : Nat) {l : Lin F} (hl : l.auxBelow k) :
    (l.compactIfLarge threshold).auxBelow k := by
  unfold Lin.compactIfLarge
  split_ifs
  · exact hl
  · exact Lin.auxBelow_compact k hl

end CompactStructural

/-! ## Assembled variable vector lookups -/

section Assemble

variable {F : Type} [PrimeField F]

private theorem array_getD_lt {α : Type} (a : Array α) (i : Nat) (d : α) (hi : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, hi]

private theorem array_getD_ge {α : Type} (a : Array α) (i : Nat) (d : α) (hi : a.size ≤ i) :
    a.getD i d = d := by
  have hnot : ¬ i < a.size := Nat.not_lt.mpr hi
  simp [Array.getD, hnot]

theorem R1CS.assemble_size (aux pub : Array F) :
    (R1CS.assemble aux pub).size = aux.size + 1 + pub.size := by
  simp [R1CS.assemble]

/-- Column of an in-range auxiliary variable reads `aux.getD i 0`. -/
theorem R1CS.assemble_getD_aux (aux pub : Array F) {i : Nat} (hi : i < aux.size) :
    (R1CS.assemble aux pub).getD (Var.aux i |>.col aux.size) 0 = aux.getD i 0 := by
  unfold R1CS.assemble
  simp only [Var.col]
  have hlt1 : i < (aux.push 1).size := by simp; omega
  have hlt2 : i < (aux.push 1 ++ pub).size := by simp; omega
  rw [array_getD_lt _ _ _ hlt2, array_getD_lt _ _ _ hi,
    Array.getElem_append_left hlt1, Array.getElem_push_lt hi]

/-- The constant-one column `oneCol aux.size` reads `1`. -/
theorem R1CS.assemble_getD_one (aux pub : Array F) :
    (R1CS.assemble aux pub).getD (oneCol aux.size) 0 = 1 := by
  unfold R1CS.assemble
  simp only [oneCol]
  have hlt1 : aux.size < (aux.push 1).size := by simp
  have hlt2 : aux.size < (aux.push 1 ++ pub).size := by simp; omega
  rw [array_getD_lt _ _ _ hlt2, Array.getElem_append_left hlt1, Array.getElem_push_eq]

/-- Column of a public input reads `pub.getD i 0` (even when `i ≥ pub.size`, both return `0`). -/
theorem R1CS.assemble_getD_pub (aux pub : Array F) (i : Nat) :
    (R1CS.assemble aux pub).getD (Var.pub i |>.col aux.size) 0 = pub.getD i 0 := by
  unfold R1CS.assemble
  simp only [Var.col]
  by_cases hi : i < pub.size
  · have hlt : aux.size + 1 + i < (aux.push 1 ++ pub).size := by simp; omega
    have hge : (aux.push 1).size ≤ aux.size + 1 + i := by simp
    rw [array_getD_lt _ _ _ hlt, array_getD_lt _ _ _ hi, Array.getElem_append_right hge]
    simp
  · have hge_pub : pub.size ≤ i := Nat.not_lt.mp hi
    have hge_z : (aux.push 1 ++ pub).size ≤ aux.size + 1 + i := by simp; omega
    rw [array_getD_ge _ _ _ hge_z, array_getD_ge _ _ _ hge_pub]

end Assemble

/-! ## Row evaluation and `Lin.toRow` correctness (B5) -/

section RowEval

variable {F : Type} [FieldModel F]

/-- List-based row dot product, equal to `Row.eval` on the underlying list. -/
def rowListEval (l : List (Nat × F)) (z : Array F) : F :=
  l.foldl (init := (0 : F)) fun acc p => acc + p.2 * z.getD p.1 0

private theorem foldl_row_shift (z : Array F) (l : List (Nat × F)) (init : F) :
    l.foldl (fun acc (p : Nat × F) => acc + p.2 * z.getD p.1 0) init =
      init + rowListEval l z := by
  induction l generalizing init with
  | nil => simp [rowListEval]
  | cons p tl ih =>
      simp only [rowListEval, List.foldl_cons, zero_add]
      rw [ih (init + p.2 * z.getD p.1 0), ih (p.2 * z.getD p.1 0), add_assoc]

theorem Row.eval_eq_list (row : Row F) (z : Array F) :
    row.eval z = rowListEval row.toList z := by
  unfold Row.eval rowListEval
  rw [← Array.foldl_toList]

@[simp] theorem rowListEval_nil (z : Array F) : rowListEval ([] : List (Nat × F)) z = 0 := rfl

@[simp] theorem rowListEval_cons (p : Nat × F) (tl : List (Nat × F)) (z : Array F) :
    rowListEval (p :: tl) z = p.2 * z.getD p.1 0 + rowListEval tl z := by
  unfold rowListEval
  simp only [List.foldl_cons, zero_add]
  exact foldl_row_shift z tl (p.2 * z.getD p.1 0)

theorem rowListEval_append (l₁ l₂ : List (Nat × F)) (z : Array F) :
    rowListEval (l₁ ++ l₂) z = rowListEval l₁ z + rowListEval l₂ z := by
  induction l₁ with
  | nil => simp
  | cons p tl ih => simp [ih, add_assoc]

/-- `rowListEval` is invariant under arbitrary permutations of the term list. -/
theorem rowListEval_perm {l₁ l₂ : List (Nat × F)} (h : l₁.Perm l₂) (z : Array F) :
    rowListEval l₁ z = rowListEval l₂ z := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [rowListEval_cons]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem rowListEval_reverse (l : List (Nat × F)) (z : Array F) :
    rowListEval l.reverse z = rowListEval l z :=
  rowListEval_perm (List.reverse_perm l) z

@[simp] theorem Row.eval_empty (z : Array F) : Row.eval (#[] : Row F) z = 0 := by
  rw [Row.eval_eq_list]; rfl

theorem Row.eval_push (row : Row F) (p : Nat × F) (z : Array F) :
    Row.eval (row.push p) z = row.eval z + p.2 * z.getD p.1 0 := by
  rw [Row.eval_eq_list, Row.eval_eq_list, Array.toList_push, rowListEval_append]
  simp

/-- `Lin.collect` appends terms whose dot product with `R1CS.assemble aux pub` equals
`coef * l.eval (Env.ofArrays pub aux)`. -/
theorem Row.eval_collect (aux pub : Array F) (l : Lin F) (coef : F) (acc : Row F)
    (hr : l.inRange pub.size aux.size = true) :
    (l.collect aux.size coef acc).eval (R1CS.assemble aux pub) =
      acc.eval (R1CS.assemble aux pub) + coef * l.eval (Env.ofArrays pub aux) := by
  induction l generalizing coef acc with
  | var v =>
      cases v with
      | aux i =>
          simp only [Lin.inRange, decide_eq_true_eq] at hr
          simp only [Lin.collect, Lin.eval, Env.get, Env.ofArrays]
          rw [Row.eval_push, R1CS.assemble_getD_aux aux pub hr]
      | pub i =>
          simp only [Lin.collect, Lin.eval, Env.get, Env.ofArrays]
          rw [Row.eval_push, R1CS.assemble_getD_pub aux pub i]
  | const c =>
      simp only [Lin.collect, Lin.eval]
      rw [Row.eval_push, R1CS.assemble_getD_one aux pub]
      ring
  | add a b iha ihb =>
      simp only [Lin.inRange, Bool.and_eq_true] at hr
      simp only [Lin.collect, Lin.eval]
      rw [ihb coef _ hr.2, iha coef acc hr.1]
      ring
  | sub a b iha ihb =>
      simp only [Lin.inRange, Bool.and_eq_true] at hr
      simp only [Lin.collect, Lin.eval]
      rw [ihb (-coef) _ hr.2, iha coef acc hr.1]
      ring
  | neg a iha =>
      simp only [Lin.inRange] at hr
      simp only [Lin.collect, Lin.eval]
      rw [iha (-coef) acc hr]
      ring
  | scale c a iha =>
      simp only [Lin.inRange] at hr
      simp only [Lin.collect, Lin.eval]
      rw [iha (coef * c) acc hr]
      ring

/-- `mergeRowAux` preserves the total row dot product while coalescing duplicate columns and
dropping zero coefficients. -/
theorem rowListEval_mergeRowAux (rest acc : List (Nat × F)) (z : Array F) :
    rowListEval (mergeRowAux acc rest) z = rowListEval acc z + rowListEval rest z := by
  induction rest generalizing acc with
  | nil => simp [mergeRowAux, rowListEval_reverse]
  | cons hd tl ih =>
      rcases hd with ⟨j, c⟩
      cases acc with
      | nil =>
          simp only [mergeRowAux]
          by_cases hc : c = 0
          · simp [hc, ih]
          · simp [hc, ih]
      | cons hd' tail =>
          rcases hd' with ⟨j', c'⟩
          simp only [mergeRowAux]
          by_cases hj : j = j'
          · subst hj
            simp only [↓reduceIte]
            by_cases hs : c' + c = 0
            · simp only [hs, ↓reduceIte, ih, rowListEval_cons]
              have hzero : (c' + c) * z.getD j 0 = 0 := by rw [hs, zero_mul]
              linear_combination -hzero
            · simp only [hs, ↓reduceIte, ih, rowListEval_cons]
              ring
          · simp only [hj, ↓reduceIte]
            by_cases hc : c = 0
            · simp [hc, ih]
            · simp only [hc, ↓reduceIte, ih, rowListEval_cons]
              ring

/-- **B5 core theorem**: compiling an in-range linear combination with `Lin.toRow` produces a sparse
row whose dot product with `R1CS.assemble aux pub` equals `l.eval (Env.ofArrays pub aux)`. -/
theorem Row.eval_toRow (aux pub : Array F) (l : Lin F)
    (hr : l.inRange pub.size aux.size = true) :
    (l.toRow aux.size).eval (R1CS.assemble aux pub) = l.eval (Env.ofArrays pub aux) := by
  unfold Lin.toRow
  rw [Row.eval_eq_list, List.toList_toArray, rowListEval_mergeRowAux]
  simp only [rowListEval_nil, zero_add]
  rw [rowListEval_perm (List.mergeSort_perm _ _) _, ← Row.eval_eq_list,
    Row.eval_collect aux pub l 1 #[] hr]
  simp

end RowEval

/-! ## Extracting constraints and verifying `compileOps` -/

section CompileOps

variable {F H : Type}

/-- Extract the triples `(a, b, c)` of every `enforce` operation in order. -/
def extractConstraints : List (Op F H) → List (Lin F × Lin F × Lin F)
  | [] => []
  | .enforce a b c _ :: ops => (a, b, c) :: extractConstraints ops
  | .alloc _ :: ops => extractConstraints ops
  | .allocN _ _ :: ops => extractConstraints ops
  | .enter _ :: ops => extractConstraints ops
  | .exit :: ops => extractConstraints ops
  | .fail _ :: ops => extractConstraints ops

@[simp] theorem extractConstraints_nil :
    extractConstraints ([] : List (Op F H)) = [] := rfl

@[simp] theorem extractConstraints_append (as bs : List (Op F H)) :
    extractConstraints (as ++ bs) = extractConstraints as ++ extractConstraints bs := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [extractConstraints, ih]

/-- Predicate asserting that an operation list contains no `.fail` marker (proved automatically
whenever `compileOps` succeeds). -/
def NoFail : List (Op F H) → Prop
  | [] => True
  | .fail _ :: _ => False
  | .alloc _ :: ops => NoFail ops
  | .allocN _ _ :: ops => NoFail ops
  | .enforce .. :: ops => NoFail ops
  | .enter _ :: ops => NoFail ops
  | .exit :: ops => NoFail ops

@[simp] theorem noFail_nil : NoFail ([] : List (Op F H)) := trivial
@[simp] theorem noFail_alloc (gen : H → Env F → F) (ops : List (Op F H)) :
    NoFail (.alloc gen :: ops) ↔ NoFail ops := Iff.rfl
@[simp] theorem noFail_allocN (n : Nat) (gen : H → Env F → Vector F n) (ops : List (Op F H)) :
    NoFail (.allocN n gen :: ops) ↔ NoFail ops := Iff.rfl
@[simp] theorem noFail_enforce (a b c : Lin F) (l : String) (ops : List (Op F H)) :
    NoFail (.enforce a b c l :: ops) ↔ NoFail ops := Iff.rfl
@[simp] theorem noFail_enter (s : String) (ops : List (Op F H)) :
    NoFail (.enter s :: ops) ↔ NoFail ops := Iff.rfl
@[simp] theorem noFail_exit (ops : List (Op F H)) :
    NoFail (.exit :: ops) ↔ NoFail ops := Iff.rfl
@[simp] theorem noFail_fail (msg : String) (ops : List (Op F H)) :
    NoFail (.fail msg :: ops) ↔ False := Iff.rfl

variable [PrimeField F]

/-- `ConstraintsHold` is equivalent to every extracted triple `(a, b, c)` satisfying
`a.eval env * b.eval env = c.eval env`, provided no `.fail` marker is present (`NoFail ops`). -/
theorem constraintsHold_iff_extractConstraints (env : Env F) {ops : List (Op F H)}
    (hnf : NoFail ops) :
    ConstraintsHold env ops ↔
      ∀ t ∈ extractConstraints ops, t.1.eval env * t.2.1.eval env = t.2.2.eval env := by
  induction ops with
  | nil => simp [extractConstraints]
  | cons op ops ih =>
      cases op <;> simp_all [extractConstraints]

/-- Decidable `R1CS.holdsAt` equals `true` iff the `i`-th row equation holds. -/
theorem R1CS.holdsAt_eq_true_iff (s : R1CS F) (z : Array F) (i : Nat) :
    s.holdsAt z i = true ↔
      (s.a.getD i #[]).eval z * (s.b.getD i #[]).eval z = (s.c.getD i #[]).eval z := by
  simp [R1CS.holdsAt]

/-- `R1CS.isSat s z = true` iff `z.size = s.numVars` and every constraint `i < s.numConstraints`
holds at `z`. -/
theorem R1CS.isSat_eq_true_iff (s : R1CS F) (z : Array F) :
    s.isSat z = true ↔
      z.size = s.numVars ∧
        ∀ i, i < s.numConstraints →
          (s.a.getD i #[]).eval z * (s.b.getD i #[]).eval z = (s.c.getD i #[]).eval z := by
  simp [R1CS.isSat, List.all_eq_true, List.mem_range, R1CS.holdsAt_eq_true_iff]

/-- Structural invariant of `compileOpsLoop`: succeeding on `ops` appends `extractWitness ops` to
`witness`, appends the `toRow`-compiled rows of `extractConstraints ops` to `a`, `b`, `c`, and
certifies `inRange` for every constraint linear combination. -/
theorem compileOpsLoop_spec (numPub numAux : Nat) (st st' : CompileState F H)
    (ops : List (Op F H))
    (hloop : compileOpsLoop numPub numAux st ops = .ok st') :
    st'.witness.toList = st.witness.toList ++ extractWitness ops ∧
    st'.a.toList = st.a.toList ++ (extractConstraints ops).map (fun t => t.1.toRow numAux) ∧
    st'.b.toList = st.b.toList ++ (extractConstraints ops).map (fun t => t.2.1.toRow numAux) ∧
    st'.c.toList = st.c.toList ++ (extractConstraints ops).map (fun t => t.2.2.toRow numAux) ∧
    (∀ t ∈ extractConstraints ops,
      t.1.inRange numPub numAux = true ∧
      t.2.1.inRange numPub numAux = true ∧
      t.2.2.inRange numPub numAux = true) ∧
    NoFail ops := by
  induction ops generalizing st with
  | nil =>
      simp only [compileOpsLoop, Except.ok.injEq] at hloop
      subst hloop
      simp [extractWitness, extractConstraints]
  | cons op ops ih =>
      simp only [compileOpsLoop, bind, Except.bind] at hloop
      cases hstep : compileStep numPub numAux st op with
      | error e =>
          rw [hstep] at hloop
          cases hloop
      | ok st₁ =>
          rw [hstep] at hloop
          obtain ⟨hwit, ha, hb, hc, hrange, hnf⟩ := ih st₁ hloop
          cases op with
          | alloc gen =>
              simp only [compileStep, Except.ok.injEq] at hstep
              subst hstep
              refine ⟨by simpa [extractWitness, List.append_assoc] using hwit,
                by simpa [extractConstraints] using ha,
                by simpa [extractConstraints] using hb,
                by simpa [extractConstraints] using hc, hrange, hnf⟩
          | allocN n gen =>
              simp only [compileStep, Except.ok.injEq] at hstep
              subst hstep
              refine ⟨by simpa [extractWitness, List.append_assoc] using hwit,
                by simpa [extractConstraints] using ha,
                by simpa [extractConstraints] using hb,
                by simpa [extractConstraints] using hc, hrange, hnf⟩
          | enforce la lb lc label =>
              simp only [compileStep] at hstep
              by_cases hok :
                  (la.inRange numPub numAux && lb.inRange numPub numAux &&
                    lc.inRange numPub numAux) = true
              · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Except.ok.injEq] at hstep
                subst hstep
                simp only [Bool.and_eq_true] at hok
                refine ⟨?_, ?_, ?_, ?_, ?_, hnf⟩
                · simpa [extractWitness] using hwit
                · simpa [extractConstraints, List.append_assoc] using ha
                · simpa [extractConstraints, List.append_assoc] using hb
                · simpa [extractConstraints, List.append_assoc] using hc
                · intro t ht
                  simp only [extractConstraints, List.mem_cons] at ht
                  rcases ht with rfl | ht
                  · exact ⟨hok.1.1, hok.1.2, hok.2⟩
                  · exact hrange t ht
              · have hfalse :
                    (la.inRange numPub numAux && lb.inRange numPub numAux &&
                      lc.inRange numPub numAux) = false :=
                  Bool.eq_false_iff.mpr hok
                simp [hfalse] at hstep
          | enter name =>
              simp only [compileStep] at hstep
              split at hstep
              · cases hstep
              · simp only [Except.ok.injEq] at hstep
                subst hstep
                refine ⟨by simpa [extractWitness] using hwit,
                  by simpa [extractConstraints] using ha,
                  by simpa [extractConstraints] using hb,
                  by simpa [extractConstraints] using hc, hrange, hnf⟩
          | exit =>
              simp only [compileStep] at hstep
              cases hback : st.outer.back? with
              | none => simp [hback] at hstep
              | some parent =>
                  simp only [hback, Except.ok.injEq] at hstep
                  subst hstep
                  refine ⟨by simpa [extractWitness] using hwit,
                    by simpa [extractConstraints] using ha,
                    by simpa [extractConstraints] using hb,
                    by simpa [extractConstraints] using hc, hrange, hnf⟩
          | fail msg =>
              simp [compileStep] at hstep

/-- Full structural specification of `compileOps` on success. -/
theorem compileOps_spec {numPub : Nat} {ops : List (Op F H)} {c : Compiled F H}
    (hcomp : compileOps numPub ops = .ok c) :
    c.shape.numPub = numPub ∧
    c.shape.numAux = allocCount ops ∧
    c.witness.toList = extractWitness ops ∧
    c.shape.a.toList = (extractConstraints ops).map (fun t => t.1.toRow (allocCount ops)) ∧
    c.shape.b.toList = (extractConstraints ops).map (fun t => t.2.1.toRow (allocCount ops)) ∧
    c.shape.c.toList = (extractConstraints ops).map (fun t => t.2.2.toRow (allocCount ops)) ∧
    (∀ t ∈ extractConstraints ops,
      t.1.inRange numPub (allocCount ops) = true ∧
      t.2.1.inRange numPub (allocCount ops) = true ∧
      t.2.2.inRange numPub (allocCount ops) = true) ∧
    NoFail ops := by
  unfold compileOps at hcomp
  simp only [bind, Except.bind, pure, Except.pure] at hcomp
  cases hloop : compileOpsLoop numPub (allocCount ops) {} ops with
  | error e =>
      rw [hloop] at hcomp
      cases hcomp
  | ok st =>
      rw [hloop] at hcomp
      by_cases hempty : st.outer.isEmpty = true
      · simp only [hempty, ↓reduceIte, Except.ok.injEq] at hcomp
        subst hcomp
        obtain ⟨hwit, ha, hb, hc, hrange, hnf⟩ :=
          compileOpsLoop_spec numPub (allocCount ops) {} st ops hloop
        refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, hrange, hnf⟩
        · simpa using hwit
        · simpa using ha
        · simpa using hb
        · simpa using hc
      · simp [hempty, throw] at hcomp

/-- When `compileOps` succeeds, `Compiled.witgen` produces an array of size `c.shape.numAux`. -/
theorem compileOps_witgen_size {numPub : Nat} {ops : List (Op F H)} {c : Compiled F H}
    (hcomp : compileOps numPub ops = .ok c) (h : H) (pub : Array F) :
    (c.witgen h pub).size = c.shape.numAux := by
  obtain ⟨_, haux, hwit, _⟩ := compileOps_spec hcomp
  rw [Compiled.witgen_size, hwit, ← allocCount_eq_witStepsAllocCount, haux]

/-- **Gap 1 (B4) end-to-end theorem**: when `compileOps numPub ops = .ok c` and `ops` is causally
ordered (`OpsCausal 0 ops`), running `c.witgen h pub` produces an `Honest` assignment for `ops`. -/
theorem compileOps_witgen_honest {numPub : Nat} {ops : List (Op F H)} {c : Compiled F H}
    (hcomp : compileOps numPub ops = .ok c) (hcausal : OpsCausal 0 ops)
    (h : H) (pub : Array F) :
    Honest h (Env.ofArrays pub (c.witgen h pub)) 0 ops := by
  obtain ⟨_, _, hwit, _⟩ := compileOps_spec hcomp
  exact Compiled.witgen_honest_of_extract c ops h pub hwit hcausal

end CompileOps

/-! ## End-to-end `R1CS.isSat` equivalence and lifting of `Sound`/`Complete` -/

section EndToEnd

variable {F H : Type} [FieldModel F]

private theorem array_getD_eq_of_toList_map {α β : Type} (arr : Array β) (xs : List α) (f : α → β)
    (d : β) (heq : arr.toList = xs.map f) {i : Nat} (hi : i < xs.length) :
    arr.getD i d = f xs[i] := by
  have hsz : arr.size = xs.length := by
    rw [← Array.length_toList, heq, List.length_map]
  have hi' : i < arr.size := hsz ▸ hi
  rw [array_getD_lt _ _ _ hi']
  have h1 : arr[i] = arr.toList[i]'(by simpa using hi') := rfl
  rw [h1]
  simp only [heq, List.getElem_map]

/-- **Gap 2 (B5) end-to-end theorem**: whenever `compileOps numPub ops = .ok c`, an assembled
variable vector `R1CS.assemble aux pub` of matching dimensions satisfies the compiled R1CS shape
iff `Env.ofArrays pub aux` satisfies `ConstraintsHold` on `ops`. -/
theorem compileOps_isSat_iff_constraintsHold {numPub : Nat} {ops : List (Op F H)}
    {c : Compiled F H} (hcomp : compileOps numPub ops = .ok c)
    {aux pub : Array F} (haux : aux.size = c.shape.numAux) (hpub : pub.size = numPub) :
    c.shape.isSat (R1CS.assemble aux pub) = true ↔
      ConstraintsHold (Env.ofArrays pub aux) ops := by
  obtain ⟨hnumPub, hnumAux, _, ha, hb, hc, hrange, hnf⟩ := compileOps_spec hcomp
  have haux' : aux.size = allocCount ops := haux.trans hnumAux
  have hz : (R1CS.assemble aux pub).size = c.shape.numVars := by
    rw [R1CS.assemble_size, R1CS.numVars, haux, hpub, hnumPub]
  have hlen : c.shape.numConstraints = (extractConstraints ops).length := by
    unfold R1CS.numConstraints
    rw [← Array.length_toList, ha, List.length_map]
  rw [R1CS.isSat_eq_true_iff, constraintsHold_iff_extractConstraints (Env.ofArrays pub aux) hnf, hlen]
  constructor
  · rintro ⟨_, hsat⟩ t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    have hsat_i := hsat i hi
    have hr := hrange _ (List.getElem_mem hi)
    have hga := array_getD_eq_of_toList_map c.shape.a (extractConstraints ops)
      (fun t => t.1.toRow (allocCount ops)) #[] ha hi
    have hgb := array_getD_eq_of_toList_map c.shape.b (extractConstraints ops)
      (fun t => t.2.1.toRow (allocCount ops)) #[] hb hi
    have hgc := array_getD_eq_of_toList_map c.shape.c (extractConstraints ops)
      (fun t => t.2.2.toRow (allocCount ops)) #[] hc hi
    rw [hga, hgb, hgc, ← haux'] at hsat_i
    rw [Row.eval_toRow aux pub _ (hpub ▸ haux' ▸ hr.1),
      Row.eval_toRow aux pub _ (hpub ▸ haux' ▸ hr.2.1),
      Row.eval_toRow aux pub _ (hpub ▸ haux' ▸ hr.2.2)] at hsat_i
    exact hsat_i
  · intro hhold
    refine ⟨hz, fun i hi => ?_⟩
    have hr := hrange _ (List.getElem_mem hi)
    have hga := array_getD_eq_of_toList_map c.shape.a (extractConstraints ops)
      (fun t => t.1.toRow (allocCount ops)) #[] ha hi
    have hgb := array_getD_eq_of_toList_map c.shape.b (extractConstraints ops)
      (fun t => t.2.1.toRow (allocCount ops)) #[] hb hi
    have hgc := array_getD_eq_of_toList_map c.shape.c (extractConstraints ops)
      (fun t => t.2.2.toRow (allocCount ops)) #[] hc hi
    rw [hga, hgb, hgc, ← haux']
    rw [Row.eval_toRow aux pub _ (hpub ▸ haux' ▸ hr.1),
      Row.eval_toRow aux pub _ (hpub ▸ haux' ▸ hr.2.1),
      Row.eval_toRow aux pub _ (hpub ▸ haux' ▸ hr.2.2)]
    exact hhold _ (List.getElem_mem hi)

/-- **End-to-end Soundness**: if a gadget is `Sound` for `S` and compiles to `c`, then any witness
`aux` and public inputs `pub` satisfying the compiled R1CS (`c.shape.isSat (R1CS.assemble aux pub)`)
and `S.pre` must satisfy `S.post` on the gadget's evaluated input and output wires. -/
theorem Circuit.compile_sound_isSat {In Out : Type → Type} [Shape In] [Shape Out]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (hsound : Sound main S) {numPub : Nat} {x : In (Lin F)} {c : Compiled F H}
    (hcomp : (main x).compile numPub = .ok c)
    {aux pub : Array F} (haux : aux.size = c.shape.numAux) (hpub : pub.size = numPub)
    (hpre : S.pre (evalShape (Env.ofArrays pub aux) x))
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    S.post (evalShape (Env.ofArrays pub aux) x)
      (evalShape (Env.ofArrays pub aux) ((main x).output 0)) := by
  have hhold := (compileOps_isSat_iff_constraintsHold hcomp haux hpub).mp hsat
  exact hsound 0 (Env.ofArrays pub aux) x hpre hhold

/-- **End-to-end Completeness (closing Gaps 1 & 2 together)**: if a gadget is `Complete` for `S`,
its operations are causally ordered (`OpsCausal 0 ((main x).ops 0)`), and it compiles to `c`, then
running the executable witness generator `c.witgen h pub` yields an assembled assignment
`c.assignment h pub` that satisfies the compiled R1CS (`c.isSat h pub = true`). -/
theorem Circuit.compile_complete_isSat {In Out : Type → Type} [Shape In]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (hcomp_spec : Complete main S) {numPub : Nat} {x : In (Lin F)} {c : Compiled F H}
    (hcomp : (main x).compile numPub = .ok c)
    (hcausal : OpsCausal 0 ((main x).ops 0))
    {h : H} {pub : Array F} (hpub : pub.size = numPub)
    (hpre : S.pre (evalShape (Env.ofArrays pub (c.witgen h pub)) x))
    (hadv : S.advice h (evalShape (Env.ofArrays pub (c.witgen h pub)) x)) :
    c.isSat h pub = true := by
  unfold Compiled.isSat Compiled.assignment
  have haux : (c.witgen h pub).size = c.shape.numAux := compileOps_witgen_size hcomp h pub
  rw [compileOps_isSat_iff_constraintsHold hcomp haux hpub]
  have hhonest : Honest h (Env.ofArrays pub (c.witgen h pub)) 0 ((main x).ops 0) :=
    compileOps_witgen_honest hcomp hcausal h pub
  exact hcomp_spec 0 h (Env.ofArrays pub (c.witgen h pub)) x hpre hadv hhonest

/-- **End-to-end Soundness for `AssertSpec`**: lifts an assertion gadget's `AssertSpec.Sound`
directly from `c.shape.isSat (R1CS.assemble aux pub) = true` to `A.prop`. -/
theorem AssertSpec.compile_sound_isSat {In : Type → Type} [Shape In]
    {main : In (Lin F) → Circuit F H Unit} {A : AssertSpec F H In}
    (hsound : A.Sound main) {numPub : Nat} {x : In (Lin F)} {c : Compiled F H}
    (hcomp : (main x).compile numPub = .ok c)
    {aux pub : Array F} (haux : aux.size = c.shape.numAux) (hpub : pub.size = numPub)
    (hpre : A.pre (evalShape (Env.ofArrays pub aux) x))
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    A.prop (evalShape (Env.ofArrays pub aux) x) := by
  have hhold := (compileOps_isSat_iff_constraintsHold hcomp haux hpub).mp hsat
  exact hsound 0 (Env.ofArrays pub aux) x hpre hhold

/-- **End-to-end Completeness for `AssertSpec`**: lifts `AssertSpec.Complete` + causality to
`c.isSat h pub = true`. -/
theorem AssertSpec.compile_complete_isSat {In : Type → Type} [Shape In]
    {main : In (Lin F) → Circuit F H Unit} {A : AssertSpec F H In}
    (hcomp_spec : A.Complete main) {numPub : Nat} {x : In (Lin F)} {c : Compiled F H}
    (hcomp : (main x).compile numPub = .ok c)
    (hcausal : OpsCausal 0 ((main x).ops 0))
    {h : H} {pub : Array F} (hpub : pub.size = numPub)
    (hpre : A.pre (evalShape (Env.ofArrays pub (c.witgen h pub)) x))
    (hprop : A.prop (evalShape (Env.ofArrays pub (c.witgen h pub)) x))
    (hadv : A.advice h (evalShape (Env.ofArrays pub (c.witgen h pub)) x)) :
    c.isSat h pub = true := by
  unfold Compiled.isSat Compiled.assignment
  have haux : (c.witgen h pub).size = c.shape.numAux := compileOps_witgen_size hcomp h pub
  rw [compileOps_isSat_iff_constraintsHold hcomp haux hpub]
  have hhonest : Honest h (Env.ofArrays pub (c.witgen h pub)) 0 ((main x).ops 0) :=
    compileOps_witgen_honest hcomp hcausal h pub
  exact hcomp_spec 0 h (Env.ofArrays pub (c.witgen h pub)) x hpre hprop hadv hhonest

/-- **End-to-end Soundness from `Verified`**: lifts a `Verified` gadget's soundness from
`c.shape.isSat (R1CS.assemble aux pub) = true` to `S.post`. -/
theorem Verified.compile_sound_isSat {In Out : Type → Type} [Shape In] [Shape Out]
    [AllWires In] [AllWires Out]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (hv : Verified main S) {numPub : Nat} {x : In (Lin F)} {c : Compiled F H}
    (hcomp : (main x).compile numPub = .ok c)
    {aux pub : Array F} (haux : aux.size = c.shape.numAux) (hpub : pub.size = numPub)
    (hpre : S.pre (evalShape (Env.ofArrays pub aux) x))
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    S.post (evalShape (Env.ofArrays pub aux) x)
      (evalShape (Env.ofArrays pub aux) ((main x).output 0)) :=
  Circuit.compile_sound_isSat hv.implements.sound hcomp haux hpub hpre hsat

/-- **End-to-end Completeness from `Verified`**: given a `Verified` gadget and initial input wires
with no forward auxiliary references (`AllWires.all (Lin.auxBelow 0) x`), executable witness
generation `c.witgen h pub` satisfies the compiled R1CS (`c.isSat h pub = true`). -/
theorem Verified.compile_complete_isSat {In Out : Type → Type} [Shape In] [Shape Out]
    [AllWires In] [AllWires Out]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (hv : Verified main S) {numPub : Nat} {x : In (Lin F)} {c : Compiled F H}
    (hcomp : (main x).compile numPub = .ok c)
    (hx : AllWires.all (Lin.auxBelow 0) x)
    {h : H} {pub : Array F} (hpub : pub.size = numPub)
    (hpre : S.pre (evalShape (Env.ofArrays pub (c.witgen h pub)) x))
    (hadv : S.advice h (evalShape (Env.ofArrays pub (c.witgen h pub)) x)) :
    c.isSat h pub = true :=
  Circuit.compile_complete_isSat hv.implements.complete hcomp (hv.causal 0 x hx).1 hpub hpre hadv

/-- **End-to-end Soundness from `AssertSpec.Verified`**: lifts a `Verified` assertion gadget's
soundness from `c.shape.isSat (R1CS.assemble aux pub) = true` to `A.prop`. -/
theorem AssertSpec.Verified.compile_sound_isSat {In : Type → Type} [Shape In] [AllWires In]
    {main : In (Lin F) → Circuit F H Unit} {A : AssertSpec F H In}
    (hv : A.Verified main) {numPub : Nat} {x : In (Lin F)} {c : Compiled F H}
    (hcomp : (main x).compile numPub = .ok c)
    {aux pub : Array F} (haux : aux.size = c.shape.numAux) (hpub : pub.size = numPub)
    (hpre : A.pre (evalShape (Env.ofArrays pub aux) x))
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    A.prop (evalShape (Env.ofArrays pub aux) x) :=
  AssertSpec.compile_sound_isSat hv.implements.sound hcomp haux hpub hpre hsat

/-- **End-to-end Completeness from `AssertSpec.Verified`**: given a `Verified` assertion gadget
and initial input wires with no forward auxiliary references (`AllWires.all (Lin.auxBelow 0) x`),
executable witness generation `c.witgen h pub` satisfies the compiled R1CS (`c.isSat h pub = true`). -/
theorem AssertSpec.Verified.compile_complete_isSat {In : Type → Type} [Shape In] [AllWires In]
    {main : In (Lin F) → Circuit F H Unit} {A : AssertSpec F H In}
    (hv : A.Verified main) {numPub : Nat} {x : In (Lin F)} {c : Compiled F H}
    (hcomp : (main x).compile numPub = .ok c)
    (hx : AllWires.all (Lin.auxBelow 0) x)
    {h : H} {pub : Array F} (hpub : pub.size = numPub)
    (hpre : A.pre (evalShape (Env.ofArrays pub (c.witgen h pub)) x))
    (hprop : A.prop (evalShape (Env.ofArrays pub (c.witgen h pub)) x))
    (hadv : A.advice h (evalShape (Env.ofArrays pub (c.witgen h pub)) x)) :
    c.isSat h pub = true :=
  AssertSpec.compile_complete_isSat hv.implements.complete hcomp (hv.causal 0 x hx).1
    hpub hpre hprop hadv

end EndToEnd

end Lurk
