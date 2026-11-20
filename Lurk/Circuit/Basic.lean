import Lurk.Circuit.Lin

/-!
# The circuit builder

A circuit is data: a flat list of operations, built once (docs/decisions.md, D7). `Circuit F H α` is the
monad that builds it. `F` is the field and `H` is the type of advice, the prover-side data that
witness generators may read (docs/decisions.md, D6).

The builder never sees a witness value, so the list of operations cannot depend on one. Every run of
the same circuit therefore has the same shape, which is what Nova requires.
-/

namespace Lurk

/-- One operation of a circuit.

Scopes are recorded as matching `enter` and `exit` markers in a flat list. The semantics ignore the
markers; the compiler uses them to name constraints and to report sizes. -/
inductive Op (F H : Type) where
  /-- Allocate one auxiliary variable, with the function that computes its value. -/
  | alloc (gen : H → Env F → F)
  /-- Allocate `n` auxiliary variables whose values are computed together. -/
  | allocN (n : Nat) (gen : H → Env F → Vector F n)
  /-- The rank-1 constraint `a * b = c`. The label is for diagnostics only. -/
  | enforce (a b c : Lin F) (label : String)
  /-- Open a named scope. -/
  | enter (name : String)
  /-- Close the innermost open scope. -/
  | exit

variable {F H α β : Type}

/-- The number of auxiliary variables an operation allocates. -/
def Op.allocCount : Op F H → Nat
  | .alloc _ => 1
  | .allocN n _ => n
  | .enforce .. | .enter _ | .exit => 0

/-- The number of auxiliary variables a list of operations allocates. -/
def allocCount : List (Op F H) → Nat
  | [] => 0
  | op :: ops => op.allocCount + allocCount ops

/-- A circuit under construction. Given the index of the next free auxiliary variable, it returns a
result and the operations it adds. The next free index after it is the input index plus the
`allocCount` of those operations, so there is no separate counter that could disagree. -/
def Circuit (F H α : Type) := Nat → α × List (Op F H)

namespace Circuit

/-- The result of a circuit that starts allocating at index `n`. -/
def output (c : Circuit F H α) (n : Nat) : α := (c n).1

/-- The operations of a circuit that starts allocating at index `n`. -/
def ops (c : Circuit F H α) (n : Nat) : List (Op F H) := (c n).2

/-- The number of auxiliary variables a circuit allocates when it starts at index `n`. -/
def size (c : Circuit F H α) (n : Nat) : Nat := allocCount (c.ops n)

protected def pure (a : α) : Circuit F H α := fun _ => (a, [])

protected def bind (c : Circuit F H α) (f : α → Circuit F H β) : Circuit F H β := fun n =>
  let r := c n
  let s := f r.1 (n + allocCount r.2)
  (s.1, r.2 ++ s.2)

instance : Monad (Circuit F H) where
  pure := Circuit.pure
  bind := Circuit.bind

end Circuit

/-! ## Primitive operations -/

/-- Allocate one auxiliary variable. `gen` computes its value from the advice and from the values of
variables allocated earlier. -/
def alloc (gen : H → Env F → F) : Circuit F H (Lin F) := fun n =>
  (.var (.aux n), [.alloc gen])

/-- Allocate `k` auxiliary variables whose values `gen` computes together. -/
def allocN (k : Nat) (gen : H → Env F → Vector F k) : Circuit F H (Vector (Lin F) k) := fun n =>
  (Vector.ofFn fun i : Fin k => .var (.aux (n + i)), [.allocN k gen])

/-- Add the rank-1 constraint `a * b = c`. -/
def enforce (a b c : Lin F) (label : String := "") : Circuit F H Unit := fun _ =>
  ((), [.enforce a b c label])

/-- Run `c` inside a named scope. A scope is the unit of naming, of size reporting and of proof. -/
def scope (name : String) (c : Circuit F H α) : Circuit F H α := fun n =>
  let r := c n
  (r.1, .enter name :: (r.2 ++ [.exit]))

end Lurk
