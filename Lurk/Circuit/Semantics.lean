module

public import Lurk.Circuit.Basic

/-!
# What a circuit means

Two predicates on a list of operations give a circuit its meaning:

* `ConstraintsHold env ops`: the assignment `env` satisfies every constraint in `ops`.
* `Honest h env n ops`: `env` gives each variable allocated in `ops` the value its own generator
  computes from the advice `h`. The first allocation in `ops` is variable `n`.

Soundness of a gadget is a statement about `ConstraintsHold` alone. Completeness says that `Honest`
implies `ConstraintsHold`. Both are defined in `Lurk.Circuit.Spec`.

This file provides `LawfulMonad (Circuit F H)`, `@[simp]` lemmas rewriting `output`/`ops`/`size`/
`ConstraintsHold`/`Honest` through builder primitives (`alloc`, `allocN`, `enforce`, `scope`,
`materialize`, `materializeIfLarge`), and index-free compositional lifting lemmas for the
collection combinators (`forList`, `forVec`, `mapList`, `mapVec`, `foldList`, `foldVec`). Nothing
in this file needs Mathlib.
-/

@[expose] public section

namespace Lurk

variable {F H α β : Type}

/-! ## Allocation counts -/

@[simp] theorem allocCount_nil : allocCount ([] : List (Op F H)) = 0 := rfl

@[simp] theorem allocCount_cons (op : Op F H) (ops : List (Op F H)) :
    allocCount (op :: ops) = op.allocCount + allocCount ops := rfl

@[simp] theorem allocCount_append (as bs : List (Op F H)) :
    allocCount (as ++ bs) = allocCount as + allocCount bs := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih, Nat.add_assoc]

@[simp] theorem Op.allocCount_alloc (gen : H → Env F → F) : (Op.alloc gen).allocCount = 1 := rfl
@[simp] theorem Op.allocCount_allocN (n : Nat) (gen : H → Env F → Vector F n) :
    (Op.allocN n gen).allocCount = n := rfl
@[simp] theorem Op.allocCount_enforce (a b c : Lin F) (l : String) :
    (Op.enforce a b c l : Op F H).allocCount = 0 := rfl
@[simp] theorem Op.allocCount_enter (s : String) : (Op.enter s : Op F H).allocCount = 0 := rfl
@[simp] theorem Op.allocCount_exit : (Op.exit : Op F H).allocCount = 0 := rfl
@[simp] theorem Op.allocCount_fail (msg : String) : (Op.fail msg : Op F H).allocCount = 0 := rfl

/-! ## Satisfaction of constraints -/

/-- The assignment `env` satisfies every constraint in the list (and no `.fail` op is present). -/
def ConstraintsHold [PrimeField F] (env : Env F) : List (Op F H) → Prop
  | [] => True
  | .enforce a b c _ :: ops => a.eval env * b.eval env = c.eval env ∧ ConstraintsHold env ops
  | .alloc _ :: ops => ConstraintsHold env ops
  | .allocN _ _ :: ops => ConstraintsHold env ops
  | .enter _ :: ops => ConstraintsHold env ops
  | .exit :: ops => ConstraintsHold env ops
  | .fail _ :: _ => False

section ConstraintsHold
variable [PrimeField F] (env : Env F)

@[simp] theorem constraintsHold_nil : ConstraintsHold env ([] : List (Op F H)) := trivial

@[simp] theorem constraintsHold_enforce (a b c : Lin F) (l : String) (ops : List (Op F H)) :
    ConstraintsHold env (.enforce a b c l :: ops) ↔
      a.eval env * b.eval env = c.eval env ∧ ConstraintsHold env ops := Iff.rfl

@[simp] theorem constraintsHold_alloc (gen : H → Env F → F) (ops : List (Op F H)) :
    ConstraintsHold env (.alloc gen :: ops) ↔ ConstraintsHold env ops := Iff.rfl

@[simp] theorem constraintsHold_allocN (n : Nat) (gen : H → Env F → Vector F n)
    (ops : List (Op F H)) :
    ConstraintsHold env (.allocN n gen :: ops) ↔ ConstraintsHold env ops := Iff.rfl

@[simp] theorem constraintsHold_enter (s : String) (ops : List (Op F H)) :
    ConstraintsHold env (.enter s :: ops) ↔ ConstraintsHold env ops := Iff.rfl

@[simp] theorem constraintsHold_exit (ops : List (Op F H)) :
    ConstraintsHold env (.exit :: ops) ↔ ConstraintsHold env ops := Iff.rfl

@[simp] theorem constraintsHold_fail (msg : String) (ops : List (Op F H)) :
    ConstraintsHold env (.fail msg :: ops) ↔ False := Iff.rfl

@[simp] theorem constraintsHold_append (as bs : List (Op F H)) :
    ConstraintsHold env (as ++ bs) ↔ ConstraintsHold env as ∧ ConstraintsHold env bs := by
  induction as with
  | nil => simp
  | cons a as ih => cases a <;> simp [ih, and_assoc]

end ConstraintsHold

/-! ## Honest witnesses -/

/-- The assignment `env` gives every variable allocated in the list the value that the variable's
generator computes from the advice `h`. The first allocation in the list is variable `n`. -/
def Honest (h : H) (env : Env F) : Nat → List (Op F H) → Prop
  | _, [] => True
  | n, .alloc gen :: ops => env.aux n = gen h env ∧ Honest h env (n + 1) ops
  | n, .allocN k gen :: ops =>
      (∀ i (hi : i < k), env.aux (n + i) = (gen h env)[i]) ∧ Honest h env (n + k) ops
  | n, .enforce .. :: ops => Honest h env n ops
  | n, .enter _ :: ops => Honest h env n ops
  | n, .exit :: ops => Honest h env n ops
  | n, .fail _ :: ops => Honest h env n ops

section Honest
variable (h : H) (env : Env F) (n : Nat)

@[simp] theorem honest_nil : Honest h env n ([] : List (Op F H)) := by
  unfold Honest; trivial

@[simp] theorem honest_alloc (gen : H → Env F → F) (ops : List (Op F H)) :
    Honest h env n (.alloc gen :: ops) ↔ env.aux n = gen h env ∧ Honest h env (n + 1) ops := by
  rw [Honest]

@[simp] theorem honest_allocN (k : Nat) (gen : H → Env F → Vector F k) (ops : List (Op F H)) :
    Honest h env n (.allocN k gen :: ops) ↔
      (∀ i (hi : i < k), env.aux (n + i) = (gen h env)[i]) ∧ Honest h env (n + k) ops := by
  rw [Honest]

@[simp] theorem honest_enforce (a b c : Lin F) (l : String) (ops : List (Op F H)) :
    Honest h env n (.enforce a b c l :: ops) ↔ Honest h env n ops := by
  rw [Honest]

@[simp] theorem honest_enter (s : String) (ops : List (Op F H)) :
    Honest h env n (.enter s :: ops) ↔ Honest h env n ops := by
  rw [Honest]

@[simp] theorem honest_exit (ops : List (Op F H)) :
    Honest h env n (.exit :: ops) ↔ Honest h env n ops := by
  rw [Honest]

@[simp] theorem honest_fail (msg : String) (ops : List (Op F H)) :
    Honest h env n (.fail msg :: ops) ↔ Honest h env n ops := by
  rw [Honest]

@[simp] theorem honest_append (as bs : List (Op F H)) :
    Honest h env n (as ++ bs) ↔ Honest h env n as ∧ Honest h env (n + allocCount as) bs := by
  induction as generalizing n with
  | nil => simp
  | cons a as ih => cases a <;> simp [ih, and_assoc, Nat.add_assoc]

end Honest

/-! ## The builder's combinators -/

namespace Circuit

variable (n : Nat)

@[simp] theorem output_pure (a : α) : (pure a : Circuit F H α).output n = a := rfl
@[simp] theorem ops_pure (a : α) : (pure a : Circuit F H α).ops n = [] := rfl

@[simp] theorem output_bind (c : Circuit F H α) (f : α → Circuit F H β) :
    (c >>= f).output n = (f (c.output n)).output (n + c.size n) := rfl

@[simp] theorem ops_bind (c : Circuit F H α) (f : α → Circuit F H β) :
    (c >>= f).ops n = c.ops n ++ (f (c.output n)).ops (n + c.size n) := rfl

@[simp] theorem size_pure (a : α) : (pure a : Circuit F H α).size n = 0 := rfl

@[simp] theorem size_bind (c : Circuit F H α) (f : α → Circuit F H β) :
    (c >>= f).size n = c.size n + (f (c.output n)).size (n + c.size n) := by
  simp [size]

theorem allocCount_ops (c : Circuit F H α) :
    allocCount (c.ops n) = c.size n := rfl

@[simp] theorem constraintsHold_bind [PrimeField F] (env : Env F) (c : Circuit F H α)
    (f : α → Circuit F H β) :
    ConstraintsHold env ((c >>= f).ops n) ↔
      ConstraintsHold env (c.ops n) ∧ ConstraintsHold env ((f (c.output n)).ops (n + c.size n)) := by
  simp [ops_bind]

@[simp] theorem honest_bind (h : H) (env : Env F) (c : Circuit F H α) (f : α → Circuit F H β) :
    Honest h env n ((c >>= f).ops n) ↔
      Honest h env n (c.ops n) ∧ Honest h env (n + c.size n) ((f (c.output n)).ops (n + c.size n)) := by
  simp [ops_bind, size]

@[simp] theorem output_fmap (f : α → β) (c : Circuit F H α) :
    (f <$> c).output n = f (c.output n) := rfl

@[simp] theorem ops_fmap (f : α → β) (c : Circuit F H α) :
    (f <$> c).ops n = c.ops n := by
  change c.ops n ++ [] = c.ops n
  simp

@[simp] theorem size_fmap (f : α → β) (c : Circuit F H α) :
    (f <$> c).size n = c.size n := by
  simp [size]

@[simp] theorem output_seqR (c : Circuit F H α) (d : Circuit F H β) :
    (c *> d).output n = d.output (n + c.size n) := rfl

@[simp] theorem ops_seqR (c : Circuit F H α) (d : Circuit F H β) :
    (c *> d).ops n = c.ops n ++ d.ops (n + c.size n) := rfl

@[simp] theorem size_seqR (c : Circuit F H α) (d : Circuit F H β) :
    (c *> d).size n = c.size n + d.size (n + c.size n) := by
  simp [size]

@[simp] theorem output_seqLeft (c : Circuit F H α) (d : Circuit F H β) :
    (c <* d).output n = c.output n := rfl

@[simp] theorem ops_seqLeft (c : Circuit F H α) (d : Circuit F H β) :
    (c <* d).ops n = c.ops n ++ d.ops (n + c.size n) := by
  change c.ops n ++ (d.ops (n + c.size n) ++ []) = _
  simp

@[simp] theorem size_seqLeft (c : Circuit F H α) (d : Circuit F H β) :
    (c <* d).size n = c.size n + d.size (n + c.size n) := by
  simp [size]

@[ext] theorem ext {c₁ c₂ : Circuit F H α}
    (h : ∀ n, c₁.output n = c₂.output n ∧ c₁.ops n = c₂.ops n) : c₁ = c₂ := by
  funext n
  have ⟨h1, h2⟩ := h n
  exact Prod.ext h1 h2

instance : LawfulMonad (Circuit F H) :=
  LawfulMonad.mk' (Circuit F H)
    (id_map := fun c => by
      funext n
      change (let r := c n; (r.1, r.2 ++ [])) = c n
      simp)
    (pure_bind := fun a f => by
      funext n
      change (let r := (a, ([] : List (Op F H))); let s := f r.1 (n + allocCount r.2); (s.1, r.2 ++ s.2)) = f a n
      simp)
    (bind_assoc := fun c f g => by
      funext n
      dsimp [Bind.bind, Circuit.bind]
      simp [Nat.add_assoc, List.append_assoc])

end Circuit

section Primitives
variable (n : Nat)

@[simp] theorem output_alloc (gen : H → Env F → F) :
    (alloc gen).output n = .var (.aux n) := rfl
@[simp] theorem ops_alloc (gen : H → Env F → F) : (alloc gen).ops n = [.alloc gen] := rfl
@[simp] theorem size_alloc (gen : H → Env F → F) : (alloc gen).size n = 1 := rfl

@[simp] theorem output_allocN (k : Nat) (gen : H → Env F → Vector F k) :
    (allocN k gen).output n = Vector.ofFn fun i : Fin k => .var (.aux (n + i)) := rfl
@[simp] theorem ops_allocN (k : Nat) (gen : H → Env F → Vector F k) :
    (allocN k gen).ops n = [.allocN k gen] := rfl
@[simp] theorem size_allocN (k : Nat) (gen : H → Env F → Vector F k) :
    (allocN k gen).size n = k := rfl

/-- Under `Honest`, the `i`-th wire returned by `allocN` evaluates to the `i`-th generated value. -/
theorem eval_allocN_get_of_honest [PrimeField F] (h : H) (env : Env F) (k : Nat)
    (gen : H → Env F → Vector F k)
    (hh : Honest h env n ((allocN k gen).ops n)) (i : Nat) (hi : i < k) :
    (((allocN k gen).output n)[i]).eval env = (gen h env)[i] := by
  simp at hh
  simpa using hh i hi

@[simp] theorem output_enforce (a b c : Lin F) (l : String) :
    (enforce a b c l : Circuit F H Unit).output n = () := rfl
@[simp] theorem ops_enforce (a b c : Lin F) (l : String) :
    (enforce a b c l : Circuit F H Unit).ops n = [.enforce a b c l] := rfl
@[simp] theorem size_enforce (a b c : Lin F) (l : String) :
    (enforce a b c l : Circuit F H Unit).size n = 0 := rfl

@[simp] theorem output_fail (msg : String) :
    (fail msg : Circuit F H Unit).output n = () := rfl
@[simp] theorem ops_fail (msg : String) :
    (fail msg : Circuit F H Unit).ops n = [.fail msg] := rfl
@[simp] theorem size_fail (msg : String) :
    (fail msg : Circuit F H Unit).size n = 0 := rfl

@[simp] theorem guard_true (msg : String) :
    (guard true msg : Circuit F H Unit) = pure () := rfl
@[simp] theorem guard_false (msg : String) :
    (guard false msg : Circuit F H Unit) = fail msg := rfl

@[simp] theorem output_scope (s : String) (c : Circuit F H α) :
    (scope s c).output n = c.output n := rfl
@[simp] theorem ops_scope (s : String) (c : Circuit F H α) :
    (scope s c).ops n = .enter s :: (c.ops n ++ [.exit]) := rfl
@[simp] theorem size_scope (s : String) (c : Circuit F H α) :
    (scope s c).size n = c.size n := by
  simp [Circuit.size]

@[simp] theorem output_materialize [PrimeField F] (x : Lin F) (l : String) :
    (materialize (H := H) x l).output n = .var (.aux n) := rfl

@[simp] theorem ops_materialize [PrimeField F] (x : Lin F) (l : String) :
    (materialize (H := H) x l).ops n =
      [.alloc (fun _ env => x.eval env), .enforce x 1 (.var (.aux n)) l] := rfl

@[simp] theorem size_materialize [PrimeField F] (x : Lin F) (l : String) :
    (materialize (H := H) x l).size n = 1 := rfl

theorem materializeIfLarge_of_le [PrimeField F] {threshold : Nat} {x : Lin F} {l : String}
    (h : x.size ≤ threshold) :
    materializeIfLarge (H := H) threshold x l = pure x := by
  simp [materializeIfLarge, h]

theorem materializeIfLarge_of_gt [PrimeField F] {threshold : Nat} {x : Lin F} {l : String}
    (h : threshold < x.size) :
    materializeIfLarge (H := H) threshold x l = materialize x l := by
  have hnot : ¬ x.size ≤ threshold := Nat.not_le.mpr h
  simp [materializeIfLarge, hnot]

end Primitives

/-! ## Collection combinator lemmas -/

namespace Circuit

/-! ### `forList`, `forVec`, `forFin` -/

@[simp] theorem output_forList (xs : List α) (f : α → Circuit F H Unit) (n : Nat) :
    (forList xs f).output n = () := rfl

@[simp] theorem ops_forList_nil (f : α → Circuit F H Unit) (n : Nat) :
    (forList [] f).ops n = [] := rfl

@[simp] theorem ops_forList_cons (x : α) (xs : List α) (f : α → Circuit F H Unit) (n : Nat) :
    (forList (x :: xs) f).ops n = (f x).ops n ++ (forList xs f).ops (n + (f x).size n) := rfl

@[simp] theorem output_forVec {k : Nat} (xs : Vector α k) (f : α → Circuit F H Unit) (n : Nat) :
    (forVec xs f).output n = () := rfl

@[simp] theorem ops_forVec {k : Nat} (xs : Vector α k) (f : α → Circuit F H Unit) (n : Nat) :
    (forVec xs f).ops n = (forList xs.toList f).ops n := rfl

@[simp] theorem output_forFin (k : Nat) (f : Fin k → Circuit F H Unit) (n : Nat) :
    (forFin k f).output n = () := rfl

@[simp] theorem ops_forFin (k : Nat) (f : Fin k → Circuit F H Unit) (n : Nat) :
    (forFin k f).ops n = (forList (List.finRange k) f).ops n := rfl

/-- Compositional soundness helper for `forList`: every element's constraints hold at some
allocation index, so child `Sound` lemmas apply without tracking index offsets. -/
theorem constraintsHold_forList_mem [PrimeField F] (env : Env F) (n : Nat)
    (xs : List α) (f : α → Circuit F H Unit)
    (hc : ConstraintsHold env ((forList xs f).ops n)) :
    ∀ x ∈ xs, ∃ m, ConstraintsHold env ((f x).ops m) := by
  induction xs generalizing n with
  | nil => intro _ hx; cases hx
  | cons x xs ih =>
    simp only [ops_forList_cons, constraintsHold_append] at hc
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨n, hc.1⟩
    · exact ih (n + (f x).size n) hc.2 y hy

/-- Compositional completeness helper for `forList`. -/
theorem constraintsHold_forList_of_honest [PrimeField F] (h : H) (env : Env F) (n : Nat)
    (xs : List α) (f : α → Circuit F H Unit)
    (hh : Honest h env n ((forList xs f).ops n))
    (hcomp : ∀ x ∈ xs, ∀ m, Honest h env m ((f x).ops m) → ConstraintsHold env ((f x).ops m)) :
    ConstraintsHold env ((forList xs f).ops n) := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [ops_forList_cons, honest_append, constraintsHold_append] at hh ⊢
    exact ⟨hcomp x (by simp) n hh.1,
      ih (n + (f x).size n) hh.2 (fun y hy => hcomp y (by simp [hy]))⟩

/-- Compositional soundness helper for `forVec`, indexed by `i < k`. -/
theorem constraintsHold_forVec_get [PrimeField F] (env : Env F) (n : Nat)
    {k : Nat} (xs : Vector α k) (f : α → Circuit F H Unit)
    (hc : ConstraintsHold env ((forVec xs f).ops n)) :
    ∀ (i : Nat) (hi : i < k), ∃ m, ConstraintsHold env ((f xs[i]).ops m) := by
  intro i hi
  have hmem : xs[i] ∈ xs.toList := by
    have : xs.toList[i]'(by simp [hi]) = xs[i] := by simp
    rw [← this]
    exact List.getElem_mem _
  exact constraintsHold_forList_mem env n xs.toList f hc xs[i] hmem

/-- Compositional completeness helper for `forVec`. -/
theorem constraintsHold_forVec_of_honest [PrimeField F] (h : H) (env : Env F) (n : Nat)
    {k : Nat} (xs : Vector α k) (f : α → Circuit F H Unit)
    (hh : Honest h env n ((forVec xs f).ops n))
    (hcomp : ∀ (i : Nat) (hi : i < k), ∀ m,
      Honest h env m ((f xs[i]).ops m) → ConstraintsHold env ((f xs[i]).ops m)) :
    ConstraintsHold env ((forVec xs f).ops n) := by
  apply constraintsHold_forList_of_honest h env n xs.toList f hh
  intro x hx m hm
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hik : i < k := by simpa using hi
  have hget : xs.toList[i] = xs[i] := by simp
  rw [hget] at hm ⊢
  exact hcomp i hik m hm

/-! ### `mapList` and `mapVec` -/

@[simp] theorem output_mapList_nil (f : α → Circuit F H β) (n : Nat) :
    (mapList [] f).output n = [] := rfl

@[simp] theorem ops_mapList_nil (f : α → Circuit F H β) (n : Nat) :
    (mapList [] f).ops n = [] := rfl

@[simp] theorem output_mapList_cons (x : α) (xs : List α) (f : α → Circuit F H β) (n : Nat) :
    (mapList (x :: xs) f).output n =
      (f x).output n :: (mapList xs f).output (n + (f x).size n) := rfl

@[simp] theorem ops_mapList_cons (x : α) (xs : List α) (f : α → Circuit F H β) (n : Nat) :
    (mapList (x :: xs) f).ops n =
      (f x).ops n ++ (mapList xs f).ops (n + (f x).size n) := by
  change (f x).ops n ++ ((mapList xs f).ops (n + (f x).size n) ++ []) = _
  simp

@[simp] theorem ops_mapVec {k : Nat} (xs : Vector α k) (f : α → Circuit F H β) (n : Nat) :
    (mapVec xs f).ops n = (mapList xs.toList f).ops n := rfl

@[simp] theorem toList_output_mapVec {k : Nat} (xs : Vector α k) (f : α → Circuit F H β) (n : Nat) :
    ((mapVec xs f).output n).toList = (mapList xs.toList f).output n := by
  simp [mapVec, Circuit.output]

/-- Compositional soundness helper for `mapList`, indexed by `i < xs.length`. -/
theorem output_mapList_get [PrimeField F] (env : Env F) (n : Nat)
    (xs : List α) (f : α → Circuit F H β) (R : α → β → Prop)
    (hc : ConstraintsHold env ((mapList xs f).ops n))
    (hsound : ∀ x ∈ xs, ∀ m, ConstraintsHold env ((f x).ops m) → R x ((f x).output m))
    (i : Nat) (hi : i < xs.length) :
    R xs[i] (((mapList xs f).output n)[i]'(by rw [length_output_mapList]; exact hi)) := by
  induction xs generalizing n i with
  | nil => cases hi
  | cons x xs ih =>
    simp only [ops_mapList_cons, constraintsHold_append] at hc
    cases i with
    | zero =>
      simpa [output_mapList_cons] using hsound x (by simp) n hc.1
    | succ j =>
      have hj : j < xs.length := Nat.lt_of_succ_lt_succ hi
      simpa [output_mapList_cons] using
        ih (n + (f x).size n) hc.2 (fun y hy => hsound y (by simp [hy])) j hj

/-- Compositional completeness helper for `mapList`. -/
theorem constraintsHold_mapList_of_honest [PrimeField F] (h : H) (env : Env F) (n : Nat)
    (xs : List α) (f : α → Circuit F H β)
    (hh : Honest h env n ((mapList xs f).ops n))
    (hcomp : ∀ x ∈ xs, ∀ m, Honest h env m ((f x).ops m) → ConstraintsHold env ((f x).ops m)) :
    ConstraintsHold env ((mapList xs f).ops n) := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [ops_mapList_cons, honest_append, constraintsHold_append] at hh ⊢
    exact ⟨hcomp x (by simp) n hh.1,
      ih (n + (f x).size n) hh.2 (fun y hy => hcomp y (by simp [hy]))⟩

/-- Compositional soundness helper for `mapVec`, indexed by `i < k`. -/
theorem output_mapVec_get [PrimeField F] (env : Env F) (n : Nat)
    {k : Nat} (xs : Vector α k) (f : α → Circuit F H β) (R : α → β → Prop)
    (hc : ConstraintsHold env ((mapVec xs f).ops n))
    (hsound : ∀ (i : Nat) (hi : i < k), ∀ m,
      ConstraintsHold env ((f xs[i]).ops m) → R xs[i] ((f xs[i]).output m))
    (i : Nat) (hi : i < k) :
    R xs[i] ((mapVec xs f).output n)[i] := by
  have hiL : i < xs.toList.length := by simpa using hi
  have hget := output_mapList_get env n xs.toList f R hc (fun x hx m hm => by
    rw [List.mem_iff_getElem] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hjk : j < k := by simpa using hj
    have hxj : xs.toList[j] = xs[j] := by simp
    rw [hxj] at hm ⊢
    exact hsound j hjk m hm) i hiL
  have h1 : xs.toList[i] = xs[i] := by simp
  have h2 : (((mapList xs.toList f).output n)[i]'(by rw [length_output_mapList]; exact hiL)) =
      ((mapVec xs f).output n)[i] := by
    simp [mapVec, Circuit.output]
  rwa [h1, h2] at hget

/-- Compositional completeness helper for `mapVec`. -/
theorem constraintsHold_mapVec_of_honest [PrimeField F] (h : H) (env : Env F) (n : Nat)
    {k : Nat} (xs : Vector α k) (f : α → Circuit F H β)
    (hh : Honest h env n ((mapVec xs f).ops n))
    (hcomp : ∀ (i : Nat) (hi : i < k), ∀ m,
      Honest h env m ((f xs[i]).ops m) → ConstraintsHold env ((f xs[i]).ops m)) :
    ConstraintsHold env ((mapVec xs f).ops n) := by
  apply constraintsHold_mapList_of_honest h env n xs.toList f hh
  intro x hx m hm
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hik : i < k := by simpa using hi
  have hget : xs.toList[i] = xs[i] := by simp
  rw [hget] at hm ⊢
  exact hcomp i hik m hm

/-! ### `foldList`, `foldVec`, `foldFin` -/

@[simp] theorem output_foldList_nil (init : β) (f : β → α → Circuit F H β) (n : Nat) :
    (foldList init [] f).output n = init := rfl

@[simp] theorem ops_foldList_nil (init : β) (f : β → α → Circuit F H β) (n : Nat) :
    (foldList init [] f).ops n = [] := rfl

@[simp] theorem output_foldList_cons (init : β) (x : α) (xs : List α)
    (f : β → α → Circuit F H β) (n : Nat) :
    (foldList init (x :: xs) f).output n =
      (foldList ((f init x).output n) xs f).output (n + (f init x).size n) := rfl

@[simp] theorem ops_foldList_cons (init : β) (x : α) (xs : List α)
    (f : β → α → Circuit F H β) (n : Nat) :
    (foldList init (x :: xs) f).ops n =
      (f init x).ops n ++ (foldList ((f init x).output n) xs f).ops (n + (f init x).size n) := rfl

@[simp] theorem output_foldVec {k : Nat} (init : β) (xs : Vector α k)
    (f : β → α → Circuit F H β) (n : Nat) :
    (foldVec init xs f).output n = (foldList init xs.toList f).output n := rfl

@[simp] theorem ops_foldVec {k : Nat} (init : β) (xs : Vector α k)
    (f : β → α → Circuit F H β) (n : Nat) :
    (foldVec init xs f).ops n = (foldList init xs.toList f).ops n := rfl

@[simp] theorem output_foldFin (k : Nat) (init : β) (f : β → Fin k → Circuit F H β) (n : Nat) :
    (foldFin k init f).output n = (foldList init (List.finRange k) f).output n := rfl

@[simp] theorem ops_foldFin (k : Nat) (init : β) (f : β → Fin k → Circuit F H β) (n : Nat) :
    (foldFin k init f).ops n = (foldList init (List.finRange k) f).ops n := rfl

/-- Invariant-preserving soundness for `foldList`. `P done acc` relates the processed prefix `done`
to the current accumulator `acc`. -/
theorem foldList_sound [PrimeField F] (env : Env F) (n : Nat)
    (xs : List α) (init : β) (f : β → α → Circuit F H β)
    (P : List α → β → Prop)
    (hinit : P [] init)
    (hc : ConstraintsHold env ((foldList init xs f).ops n))
    (hstep : ∀ (done : List α) (x : α) (acc : β) (m : Nat),
      x ∈ xs →
      P done acc →
      ConstraintsHold env ((f acc x).ops m) →
      P (done ++ [x]) ((f acc x).output m)) :
    P xs ((foldList init xs f).output n) := by
  induction xs generalizing n init P with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [ops_foldList_cons, constraintsHold_append, output_foldList_cons] at hc ⊢
    have h1 : P [x] ((f init x).output n) := hstep [] x init n (by simp) hinit hc.1
    exact ih (n + (f init x).size n) ((f init x).output n) (fun done acc => P (x :: done) acc)
      h1 hc.2 (fun done y acc m hy hp hcm => hstep (x :: done) y acc m (by simp [hy]) hp hcm)

/-- Invariant-preserving completeness for `foldList`. Each step may assume both `Honest` and the
invariant `P` established by earlier steps (via `hstep_sound`). -/
theorem foldList_complete [PrimeField F] (h : H) (env : Env F) (n : Nat)
    (xs : List α) (init : β) (f : β → α → Circuit F H β)
    (P : List α → β → Prop)
    (hinit : P [] init)
    (hh : Honest h env n ((foldList init xs f).ops n))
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
    ConstraintsHold env ((foldList init xs f).ops n) := by
  induction xs generalizing n init P with
  | nil => simp
  | cons x xs ih =>
    simp only [ops_foldList_cons, honest_append, constraintsHold_append] at hh ⊢
    have hc1 : ConstraintsHold env ((f init x).ops n) :=
      hstep_complete [] x init n (by simp) hinit hh.1
    have h1 : P [x] ((f init x).output n) :=
      hstep_sound [] x init n (by simp) hinit hc1
    exact ⟨hc1, ih (n + (f init x).size n) ((f init x).output n)
      (fun done acc => P (x :: done) acc) h1 hh.2
      (fun done y acc m hy hp hhm => hstep_complete (x :: done) y acc m (by simp [hy]) hp hhm)
      (fun done y acc m hy hp hcm => hstep_sound (x :: done) y acc m (by simp [hy]) hp hcm)⟩

/-- Invariant-preserving soundness for `foldVec`. -/
theorem foldVec_sound [PrimeField F] (env : Env F) (n : Nat)
    {k : Nat} (xs : Vector α k) (init : β) (f : β → α → Circuit F H β)
    (P : List α → β → Prop)
    (hinit : P [] init)
    (hc : ConstraintsHold env ((foldVec init xs f).ops n))
    (hstep : ∀ (done : List α) (x : α) (acc : β) (m : Nat),
      x ∈ xs.toList →
      P done acc →
      ConstraintsHold env ((f acc x).ops m) →
      P (done ++ [x]) ((f acc x).output m)) :
    P xs.toList ((foldVec init xs f).output n) :=
  foldList_sound env n xs.toList init f P hinit hc hstep

/-- Invariant-preserving completeness for `foldVec`. -/
theorem foldVec_complete [PrimeField F] (h : H) (env : Env F) (n : Nat)
    {k : Nat} (xs : Vector α k) (init : β) (f : β → α → Circuit F H β)
    (P : List α → β → Prop)
    (hinit : P [] init)
    (hh : Honest h env n ((foldVec init xs f).ops n))
    (hstep_complete : ∀ (done : List α) (x : α) (acc : β) (m : Nat),
      x ∈ xs.toList →
      P done acc →
      Honest h env m ((f acc x).ops m) →
      ConstraintsHold env ((f acc x).ops m))
    (hstep_sound : ∀ (done : List α) (x : α) (acc : β) (m : Nat),
      x ∈ xs.toList →
      P done acc →
      ConstraintsHold env ((f acc x).ops m) →
      P (done ++ [x]) ((f acc x).output m)) :
    ConstraintsHold env ((foldVec init xs f).ops n) :=
  foldList_complete h env n xs.toList init f P hinit hh hstep_complete hstep_sound

end Circuit

end Lurk
