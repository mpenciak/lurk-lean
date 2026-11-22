module

public import Lurk.Circuit.Lin

/-!
# The circuit builder

A circuit is data: a flat list of operations, built once (docs/decisions.md, D7). `Circuit F H α` is the
monad that builds it. `F` is the field and `H` is the type of advice, the prover-side data that
witness generators may read (docs/decisions.md, D6).

The builder never sees a witness value, so the list of operations cannot depend on one. Every run of
the same circuit therefore has the same shape, which is what Nova requires.

Core primitives:
- `alloc` / `allocN`: allocate witness variables with total witness-generator closures.
- `enforce`: emit a single rank-1 constraint `a * b = c` with an optional diagnostic label.
- `scope`: mark a named gadget boundary for error paths and per-scope metrics.
- `materialize` / `materializeIfLarge`: allocate a fresh wire equal to a linear combination (B8).
- `Circuit.forList` / `forVec` / `forFin`, `mapList` / `mapVec`, `foldList` / `foldVec` / `foldFin`:
  structurally recursive collection combinators with compositional proof lemmas in
  `Lurk.Circuit.Semantics`.
-/

@[expose] public section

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
  /-- Reject invalid compile-time parameters (`compile` returns `.error msg`, `ConstraintsHold` is `False`). -/
  | fail (msg : String)

variable {F H α β : Type}

/-- The number of auxiliary variables an operation allocates. -/
def Op.allocCount : Op F H → Nat
  | .alloc _ => 1
  | .allocN n _ => n
  | .enforce .. | .enter _ | .exit | .fail _ => 0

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

/-! ## Collection combinators -/

/-- Run a `Unit`-returning circuit `f` on each element of `xs`, in order. -/
def forList : List α → (α → Circuit F H Unit) → Circuit F H Unit
  | [], _ => pure ()
  | x :: xs, f => do
    f x
    forList xs f

/-- Run a `Unit`-returning circuit `f` on each element of a fixed-length vector, in order. -/
def forVec {k : Nat} (xs : Vector α k) (f : α → Circuit F H Unit) : Circuit F H Unit :=
  forList xs.toList f

/-- Run a `Unit`-returning circuit `f` for each index `0, …, k - 1`. -/
def forFin (k : Nat) (f : Fin k → Circuit F H Unit) : Circuit F H Unit :=
  forList (List.finRange k) f

/-- Map a circuit `f` over a list, returning the outputs in order. -/
def mapList : List α → (α → Circuit F H β) → Circuit F H (List β)
  | [], _ => pure []
  | x :: xs, f => do
    let y ← f x
    let ys ← mapList xs f
    pure (y :: ys)

theorem length_output_mapList (xs : List α) (f : α → Circuit F H β) (n : Nat) :
    ((mapList xs f).output n).length = xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    show ((mapList xs f).output (n + (f x).size n)).length + 1 = xs.length + 1
    rw [ih]

/-- Map a circuit `f` over a fixed-length vector, preserving its length. -/
def mapVec {k : Nat} (xs : Vector α k) (f : α → Circuit F H β) : Circuit F H (Vector β k) :=
  fun n =>
    let r := mapList xs.toList f n
    (⟨r.1.toArray, by
      have h := length_output_mapList xs.toList f n
      simpa [Circuit.output, r] using h⟩, r.2)

/-- Left-fold a circuit `f` over a list, threading an accumulator across steps. -/
def foldList (init : β) : List α → (β → α → Circuit F H β) → Circuit F H β
  | [], _ => pure init
  | x :: xs, f => do
    let acc ← f init x
    foldList acc xs f

/-- Left-fold a circuit `f` over a fixed-length vector, threading an accumulator across steps. -/
def foldVec {k : Nat} (init : β) (xs : Vector α k) (f : β → α → Circuit F H β) :
    Circuit F H β :=
  foldList init xs.toList f

/-- Left-fold a circuit `f` over indices `0, …, k - 1`, threading an accumulator. -/
def foldFin (k : Nat) (init : β) (f : β → Fin k → Circuit F H β) : Circuit F H β :=
  foldList init (List.finRange k) f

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

/-- Emit a compile-time failure op (causes `compile` to fail with `msg`, `ConstraintsHold = False`). -/
def fail (msg : String) : Circuit F H Unit := fun _ =>
  ((), [.fail msg])

/-- Require compile-time condition `cond` to be `true`; otherwise fail compilation with `msg`. -/
def guard (cond : Bool) (msg : String) : Circuit F H Unit :=
  if cond then pure () else fail msg

/-- Run `c` inside a named scope. A scope is the unit of naming, of size reporting and of proof. -/
def scope (name : String) (c : Circuit F H α) : Circuit F H α := fun n =>
  let r := c n
  (r.1, .enter name :: (r.2 ++ [.exit]))

/-- Allocate a fresh auxiliary wire constrained to equal `x` (`x * 1 = v`). One constraint.

Use this when a dense linear combination is reused across many constraints and you want to reduce
total `nnz` at the cost of one constraint, or use `Lin.compact` for zero-constraint tree
normalization (docs/decisions.md, D9; docs/TODO.md, B8). -/
def materialize [PrimeField F] (x : Lin F) (label : String := "materialize") :
    Circuit F H (Lin F) := do
  let v ← alloc fun _ env => x.eval env
  enforce x 1 v label
  pure v

/-- Materialize `x` only when its `Lin` tree size exceeds `threshold`.
When `x.size ≤ threshold`, returns `x` unchanged with zero constraints and zero allocations. -/
def materializeIfLarge [PrimeField F] (threshold : Nat) (x : Lin F)
    (label : String := "materialize") : Circuit F H (Lin F) :=
  if x.size ≤ threshold then pure x else materialize x label

end Lurk
