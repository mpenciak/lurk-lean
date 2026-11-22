module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import LurkProofs.Field
public import Lurk.Circuit.Spec

/-!
# Loop, fold, and `Lin` sum automation lemmas

Complements `Lurk.Circuit.Semantics` (`forList`/`forVec`/`mapList`/`mapVec`/`foldList`/`foldVec`)
with reusable lemmas for:

1. `Lin.eval` distributing over `List.foldl`, `Array.foldl`, `Vector.foldl`, `Lin.sum`, and
   `Lin.sumVec`, plus a bridge to `Finset.sum` over `Finset.range k`.
2. `ForIn` (`for x in xs do body x`) over `List`, `Array`, and `Vector` in `Circuit F H` —
   index-free soundness and completeness lemmas matching `constraintsHold_forList_mem` and
   `constraintsHold_forList_of_honest`.
3. Standard `List.foldlM` invariant-preserving soundness and completeness in `Circuit F H`.
-/

@[expose] public section

namespace Lurk

/-! ## `Lin.eval` over folds and sums -/

section LinFold

variable {F : Type} [FieldModel F]

/-- `Lin.eval` commutes with additive `List.foldl`. -/
theorem Lin.eval_foldl_add {α : Type} (env : Env F) (f : α → Lin F) (init : Lin F) (xs : List α) :
    (xs.foldl (fun acc a => acc + f a) init).eval env =
      xs.foldl (fun acc a => acc + (f a).eval env) (init.eval env) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a as ih =>
      simp only [List.foldl_cons]
      rw [ih (init + f a), Lin.eval_add]

/-- Additive `List.foldl` over `F` equals `init + (xs.map g).sum`. -/
theorem list_foldl_add_eq_sum {α : Type} (g : α → F) (init : F) (xs : List α) :
    xs.foldl (fun acc a => acc + g a) init = init + (xs.map g).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (init + g a), add_assoc]

/-- Evaluating an additive `List.foldl` of linear combinations equals `init.eval env + ∑ f(a)`. -/
theorem Lin.eval_foldl_add_eq_sum {α : Type} (env : Env F) (f : α → Lin F)
    (init : Lin F) (xs : List α) :
    (xs.foldl (fun acc a => acc + f a) init).eval env =
      init.eval env + (xs.map (fun a => (f a).eval env)).sum := by
  rw [Lin.eval_foldl_add, list_foldl_add_eq_sum]

/-- Evaluating a zero-initialized additive `List.foldl` of linear combinations. -/
theorem Lin.eval_foldl_add_zero {α : Type} (env : Env F) (f : α → Lin F) (xs : List α) :
    (xs.foldl (fun acc a => acc + f a) 0).eval env =
      (xs.map (fun a => (f a).eval env)).sum := by
  rw [Lin.eval_foldl_add_eq_sum, Lin.eval_zero, zero_add]

/-- `Lin.eval` commutes with additive `Array.foldl`. -/
theorem Lin.eval_array_foldl_add {α : Type} (env : Env F) (f : α → Lin F)
    (init : Lin F) (xs : Array α) :
    (xs.foldl (fun acc a => acc + f a) init).eval env =
      init.eval env + (xs.toList.map (fun a => (f a).eval env)).sum := by
  rw [← Array.foldl_toList, Lin.eval_foldl_add_eq_sum]

/-- `Lin.eval` commutes with additive `Vector.foldl`. -/
theorem Lin.eval_vector_foldl_add {α : Type} {k : Nat} (env : Env F) (f : α → Lin F)
    (init : Lin F) (xs : Vector α k) :
    (xs.foldl (fun acc a => acc + f a) init).eval env =
      init.eval env + (xs.toList.map (fun a => (f a).eval env)).sum := by
  simpa [Vector.foldl, Vector.toList] using Lin.eval_array_foldl_add env f init xs.toArray

/-- `Lin.eval` of `Lin.sum` equals the `List.sum` of evaluated wires. -/
theorem Lin.eval_sum_eq_list_sum (env : Env F) (xs : List (Lin F)) :
    (Lin.sum xs).eval env = (xs.map (Lin.eval env)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- `Lin.eval` of `Lin.sumVec` equals the `List.sum` of evaluated wires. -/
theorem Lin.eval_sumVec_eq_list_sum {k : Nat} (env : Env F) (xs : Vector (Lin F) k) :
    (Lin.sumVec xs).eval env = (xs.toList.map (Lin.eval env)).sum := by
  simpa [Lin.sumVec] using Lin.eval_sum_eq_list_sum env xs.toList

/-- Bridge from `(List.range k).foldl (fun acc i => acc + f i) 0` to `∑ i ∈ Finset.range k, f i`. -/
theorem list_range_foldl_add_eq_finset_sum (f : Nat → F) (k : Nat) :
    (List.range k).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.sum_range_succ]

/-- Evaluating a `List.range k` additive `Lin` fold directly as a `Finset.sum`. -/
theorem Lin.eval_foldl_range_add (env : Env F) (f : Nat → Lin F) (k : Nat) :
    ((List.range k).foldl (fun acc i => acc + f i) 0).eval env =
      ∑ i ∈ Finset.range k, (f i).eval env := by
  rw [Lin.eval_foldl_add, Lin.eval_zero, list_range_foldl_add_eq_finset_sum]

end LinFold

/-! ## `ForIn` (`for x in xs do body x`) over `List`, `Array`, and `Vector` -/

section ForInCircuit

variable {F H α : Type}

/-- Every `for x in xs do body x` loop over a `List` produces the exact same `ops` and `output`
as `Circuit.forList xs body` (modulo `PUnit.unit`). -/
theorem Circuit.ops_forIn_list_yield (xs : List α) (body : α → Circuit F H Unit) (n : Nat) :
    (forIn xs PUnit.unit fun x _ => do body x; pure (ForInStep.yield PUnit.unit)).ops n =
      (Circuit.forList xs body).ops n := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
      rw [List.forIn_cons]
      simp only [Circuit.ops_bind, Circuit.ops_pure, List.append_nil, Circuit.output_bind,
        Circuit.output_pure, Circuit.size_bind, Circuit.size_pure, Nat.add_zero,
        Circuit.ops_forList_cons]
      rw [ih]

theorem Circuit.ops_forIn_array_yield (xs : Array α) (body : α → Circuit F H Unit) (n : Nat) :
    (forIn xs PUnit.unit fun x _ => do body x; pure (ForInStep.yield PUnit.unit)).ops n =
      (Circuit.forList xs.toList body).ops n := by
  rw [← Array.forIn_toList]
  exact Circuit.ops_forIn_list_yield xs.toList body n

theorem Circuit.ops_forIn_vector_yield {k : Nat} (xs : Vector α k)
    (body : α → Circuit F H Unit) (n : Nat) :
    (forIn xs PUnit.unit fun x _ => do body x; pure (ForInStep.yield PUnit.unit)).ops n =
      (Circuit.forVec xs body).ops n := by
  have hvec : (forIn xs PUnit.unit fun x _ => do body x; pure (ForInStep.yield PUnit.unit)) =
      (forIn xs.toArray PUnit.unit fun x _ => do body x; pure (ForInStep.yield PUnit.unit)) := rfl
  rw [hvec, Circuit.ops_forIn_array_yield]
  rfl

variable [PrimeField F]

/-- Index-free soundness for `for x in xs do body x` on a `List`. -/
theorem Circuit.constraintsHold_forIn_list_mem (env : Env F) (n : Nat)
    (xs : List α) (body : α → Circuit F H Unit)
    (hc : ConstraintsHold env
      ((forIn xs PUnit.unit fun x _ => do body x; pure (ForInStep.yield PUnit.unit)).ops n)) :
    ∀ x ∈ xs, ∃ m, ConstraintsHold env ((body x).ops m) := by
  rw [Circuit.ops_forIn_list_yield] at hc
  exact Circuit.constraintsHold_forList_mem env n xs body hc

/-- Index-free completeness for `for x in xs do body x` on a `List`. -/
theorem Circuit.constraintsHold_forIn_list_of_honest (h : H) (env : Env F) (n : Nat)
    (xs : List α) (body : α → Circuit F H Unit)
    (hh : Honest h env n
      ((forIn xs PUnit.unit fun x _ => do body x; pure (ForInStep.yield PUnit.unit)).ops n))
    (hcomp : ∀ x ∈ xs, ∀ m, Honest h env m ((body x).ops m) → ConstraintsHold env ((body x).ops m)) :
    ConstraintsHold env
      ((forIn xs PUnit.unit fun x _ => do body x; pure (ForInStep.yield PUnit.unit)).ops n) := by
  rw [Circuit.ops_forIn_list_yield] at hh ⊢
  exact Circuit.constraintsHold_forList_of_honest h env n xs body hh hcomp

/-- Index-free soundness for `for x in xs do body x` on a `Vector`. -/
theorem Circuit.constraintsHold_forIn_vector_get (env : Env F) (n : Nat)
    {k : Nat} (xs : Vector α k) (body : α → Circuit F H Unit)
    (hc : ConstraintsHold env
      ((forIn xs PUnit.unit fun x _ => do body x; pure (ForInStep.yield PUnit.unit)).ops n)) :
    ∀ (i : Nat) (hi : i < k), ∃ m, ConstraintsHold env ((body xs[i]).ops m) := by
  rw [Circuit.ops_forIn_vector_yield] at hc
  exact Circuit.constraintsHold_forVec_get env n xs body hc

/-- Index-free completeness for `for x in xs do body x` on a `Vector`. -/
theorem Circuit.constraintsHold_forIn_vector_of_honest (h : H) (env : Env F) (n : Nat)
    {k : Nat} (xs : Vector α k) (body : α → Circuit F H Unit)
    (hh : Honest h env n
      ((forIn xs PUnit.unit fun x _ => do body x; pure (ForInStep.yield PUnit.unit)).ops n))
    (hcomp : ∀ (i : Nat) (hi : i < k), ∀ m,
      Honest h env m ((body xs[i]).ops m) → ConstraintsHold env ((body xs[i]).ops m)) :
    ConstraintsHold env
      ((forIn xs PUnit.unit fun x _ => do body x; pure (ForInStep.yield PUnit.unit)).ops n) := by
  rw [Circuit.ops_forIn_vector_yield] at hh ⊢
  exact Circuit.constraintsHold_forVec_of_honest h env n xs body hh hcomp

end ForInCircuit

/-! ## Standard `List.foldlM` in `Circuit F H` -/

section FoldlMCircuit

variable {F H α β : Type}

/-- `List.foldlM` in `Circuit F H` agrees with `Circuit.foldList`. -/
theorem Circuit.foldlM_eq_foldList (f : β → α → Circuit F H β) (init : β) (xs : List α) :
    xs.foldlM f init = Circuit.foldList init xs f := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldlM_cons, Circuit.foldList]
      congr 1
      funext b
      exact ih b

variable [PrimeField F]

/-- Invariant-preserving soundness for standard `List.foldlM` in `Circuit F H`. -/
theorem Circuit.foldlM_sound (env : Env F) (n : Nat)
    (xs : List α) (init : β) (f : β → α → Circuit F H β)
    (P : List α → β → Prop)
    (hinit : P [] init)
    (hc : ConstraintsHold env ((xs.foldlM f init).ops n))
    (hstep : ∀ (done : List α) (x : α) (acc : β) (m : Nat),
      x ∈ xs →
      P done acc →
      ConstraintsHold env ((f acc x).ops m) →
      P (done ++ [x]) ((f acc x).output m)) :
    P xs ((xs.foldlM f init).output n) := by
  rw [Circuit.foldlM_eq_foldList] at hc ⊢
  exact Circuit.foldList_sound env n xs init f P hinit hc hstep

/-- Invariant-preserving completeness for standard `List.foldlM` in `Circuit F H`. -/
theorem Circuit.foldlM_complete (h : H) (env : Env F) (n : Nat)
    (xs : List α) (init : β) (f : β → α → Circuit F H β)
    (P : List α → β → Prop)
    (hinit : P [] init)
    (hh : Honest h env n ((xs.foldlM f init).ops n))
    (hstep_complete : ∀ (done : List α) (x : α) (acc : β) (m : Nat),
      x ∈ xs →
      P done acc →
      Honest h env m ((f acc x).ops m) →
      ConstraintsHold env ((f acc x).ops m))
    (hstep_sound : ∀ (done : List α) (x : α) (acc : β) (m : Nat),
      x ∈ xs →
      P done acc →
      ConstraintsHold env ((f acc x).ops m) →
      P (done ++ [x]) ((f acc x).output m)) :
    ConstraintsHold env ((xs.foldlM f init).ops n) := by
  rw [Circuit.foldlM_eq_foldList] at hh ⊢
  exact Circuit.foldList_complete h env n xs init f P hinit hh hstep_complete hstep_sound

end FoldlMCircuit

end Lurk
