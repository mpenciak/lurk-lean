import Lurk.Circuit.Basic

/-!
# What a circuit means

Two predicates on a list of operations give a circuit its meaning:

* `ConstraintsHold env ops`: the assignment `env` satisfies every constraint in `ops`.
* `Honest h env n ops`: `env` gives each variable allocated in `ops` the value its own generator
  computes from the advice `h`. The first allocation in `ops` is variable `n`.

Soundness of a gadget is a statement about `ConstraintsHold` alone. Completeness says that `Honest`
implies `ConstraintsHold`. Both are defined in `Lurk.Circuit.Spec`.

The lemmas here rewrite both predicates through the builder's combinators. They are tagged `simp`
so that `simp` reduces a statement about a composed circuit to statements about its parts. Nothing
in this file needs Mathlib.
-/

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

/-! ## Satisfaction of constraints -/

/-- The assignment `env` satisfies every constraint in the list. -/
def ConstraintsHold [PrimeField F] (env : Env F) : List (Op F H) → Prop
  | [] => True
  | .enforce a b c _ :: ops => a.eval env * b.eval env = c.eval env ∧ ConstraintsHold env ops
  | .alloc _ :: ops => ConstraintsHold env ops
  | .allocN _ _ :: ops => ConstraintsHold env ops
  | .enter _ :: ops => ConstraintsHold env ops
  | .exit :: ops => ConstraintsHold env ops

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

@[simp] theorem output_enforce (a b c : Lin F) (l : String) :
    (enforce a b c l : Circuit F H Unit).output n = () := rfl
@[simp] theorem ops_enforce (a b c : Lin F) (l : String) :
    (enforce a b c l : Circuit F H Unit).ops n = [.enforce a b c l] := rfl
@[simp] theorem size_enforce (a b c : Lin F) (l : String) :
    (enforce a b c l : Circuit F H Unit).size n = 0 := rfl

@[simp] theorem output_scope (s : String) (c : Circuit F H α) :
    (scope s c).output n = c.output n := rfl
@[simp] theorem ops_scope (s : String) (c : Circuit F H α) :
    (scope s c).ops n = .enter s :: (c.ops n ++ [.exit]) := rfl
@[simp] theorem size_scope (s : String) (c : Circuit F H α) :
    (scope s c).size n = c.size n := by
  simp [Circuit.size]

end Primitives

end Lurk
