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

end Lurk

end

/-! ## Abstract builder representation (non-exposed so importers never reduce `run` / `Array.push`) -/

public section

namespace Lurk

variable {F H α β : Type}

/-- A circuit under construction. Given the index of the next free auxiliary variable and an
operation accumulator, it returns a result, the updated accumulator, and the next free index.
`wf` ensures that the result and emitted operations depend only on the starting index `n` (the
accumulator is strictly append-only) and that the returned counter equals `n + allocCount`. -/
structure Circuit (F H α : Type) where
  run : Nat → Array (Op F H) → α × Array (Op F H) × Nat
  wf : ∀ n acc,
    let r0 := run n #[]
    let r := run n acc
    r.1 = r0.1 ∧ r.2.1 = acc ++ r0.2.1 ∧ r.2.2 = n + allocCount r0.2.1.toList

namespace Circuit

/-- The result of a circuit that starts allocating at index `n`. -/
def output (c : Circuit F H α) (n : Nat) : α := (c.run n #[]).1

/-- The operations of a circuit that starts allocating at index `n`. -/
def ops (c : Circuit F H α) (n : Nat) : List (Op F H) := (c.run n #[]).2.1.toList

/-- Single-pass extraction of both the output and the operation list of a circuit starting at `n`. -/
def build (c : Circuit F H α) (n : Nat) : α × List (Op F H) :=
  let r := c.run n #[]
  (r.1, r.2.1.toList)

protected def pure (a : α) : Circuit F H α where
  run n acc := (a, acc, n)
  wf n acc := by simp

protected def bind (c : Circuit F H α) (f : α → Circuit F H β) : Circuit F H β where
  run n acc :=
    let r := c.run n acc
    (f r.1).run r.2.2 r.2.1
  wf n acc := by
    dsimp only
    have hc := c.wf n acc
    have hc0 := c.wf n #[]
    rw [hc.1, hc.2.1, hc.2.2, hc0.2.2]
    have hf := (f (c.run n #[]).1).wf (n + allocCount (c.run n #[]).2.1.toList)
      (acc ++ (c.run n #[]).2.1)
    have hf0 := (f (c.run n #[]).1).wf (n + allocCount (c.run n #[]).2.1.toList)
      (c.run n #[]).2.1
    refine ⟨?_, ?_, ?_⟩
    · rw [hf.1, hf0.1]
    · rw [hf.2.1, hf0.2.1, Array.append_assoc]
    · rw [hf.2.2, hf0.2.1]
      simp [Nat.add_assoc]

instance : Monad (Circuit F H) where
  pure := Circuit.pure
  bind := Circuit.bind

end Circuit

end Lurk

end

@[expose] public section

namespace Lurk

variable {F H α β : Type}

namespace Circuit

/-- The number of auxiliary variables a circuit allocates when it starts at index `n`. -/
def size (c : Circuit F H α) (n : Nat) : Nat := allocCount (c.ops n)

@[simp] theorem fst_build (c : Circuit F H α) (n : Nat) : (c.build n).1 = c.output n := by rfl
@[simp] theorem snd_build (c : Circuit F H α) (n : Nat) : (c.build n).2 = c.ops n := by rfl

section MonadLemmas
variable (n : Nat)

@[simp] theorem output_pure (a : α) : (pure a : Circuit F H α).output n = a := by rfl
@[simp] theorem ops_pure (a : α) : (pure a : Circuit F H α).ops n = [] := by rfl

@[simp] theorem output_bind (c : Circuit F H α) (f : α → Circuit F H β) :
    (c >>= f).output n = (f (c.output n)).output (n + c.size n) := by
  change ((f (c.run n #[]).1).run (c.run n #[]).2.2 (c.run n #[]).2.1).1 =
    ((f (c.run n #[]).1).run (n + allocCount (c.run n #[]).2.1.toList) #[]).1
  rw [(c.wf n #[]).2.2]
  exact ((f _).wf _ _).1

@[simp] theorem ops_bind (c : Circuit F H α) (f : α → Circuit F H β) :
    (c >>= f).ops n = c.ops n ++ (f (c.output n)).ops (n + c.size n) := by
  change ((f (c.run n #[]).1).run (c.run n #[]).2.2 (c.run n #[]).2.1).2.1.toList =
    (c.run n #[]).2.1.toList ++
      ((f (c.run n #[]).1).run (n + allocCount (c.run n #[]).2.1.toList) #[]).2.1.toList
  rw [(c.wf n #[]).2.2, ((f _).wf _ _).2.1]
  simp

@[simp] theorem size_pure (a : α) : (pure a : Circuit F H α).size n = 0 := by simp [size]

@[simp] theorem size_bind (c : Circuit F H α) (f : α → Circuit F H β) :
    (c >>= f).size n = c.size n + (f (c.output n)).size (n + c.size n) := by
  simp [size]

theorem allocCount_ops (c : Circuit F H α) :
    allocCount (c.ops n) = c.size n := rfl

@[simp] theorem output_fmap (f : α → β) (c : Circuit F H α) :
    (f <$> c).output n = f (c.output n) := by
  change (c >>= fun a => pure (f a)).output n = f (c.output n)
  simp

@[simp] theorem ops_fmap (f : α → β) (c : Circuit F H α) :
    (f <$> c).ops n = c.ops n := by
  change (c >>= fun a => pure (f a)).ops n = c.ops n
  simp

@[simp] theorem size_fmap (f : α → β) (c : Circuit F H α) :
    (f <$> c).size n = c.size n := by
  simp [size]

@[simp] theorem output_seqR (c : Circuit F H α) (d : Circuit F H β) :
    (c *> d).output n = d.output (n + c.size n) := by
  change (c >>= fun _ => d).output n = d.output (n + c.size n)
  simp

@[simp] theorem ops_seqR (c : Circuit F H α) (d : Circuit F H β) :
    (c *> d).ops n = c.ops n ++ d.ops (n + c.size n) := by
  change (c >>= fun _ => d).ops n = c.ops n ++ d.ops (n + c.size n)
  simp

@[simp] theorem size_seqR (c : Circuit F H α) (d : Circuit F H β) :
    (c *> d).size n = c.size n + d.size (n + c.size n) := by
  simp [size]

@[simp] theorem output_seqLeft (c : Circuit F H α) (d : Circuit F H β) :
    (c <* d).output n = c.output n := by
  change (c >>= fun a => d >>= fun _ => pure a).output n = c.output n
  simp

@[simp] theorem ops_seqLeft (c : Circuit F H α) (d : Circuit F H β) :
    (c <* d).ops n = c.ops n ++ d.ops (n + c.size n) := by
  change (c >>= fun a => d >>= fun _ => pure a).ops n = c.ops n ++ d.ops (n + c.size n)
  simp

@[simp] theorem size_seqLeft (c : Circuit F H α) (d : Circuit F H β) :
    (c <* d).size n = c.size n + d.size (n + c.size n) := by
  simp [size]

end MonadLemmas

@[ext] theorem ext {c₁ c₂ : Circuit F H α}
    (h : ∀ n, c₁.output n = c₂.output n ∧ c₁.ops n = c₂.ops n) : c₁ = c₂ := by
  have hrun : c₁.run = c₂.run := by
    funext n acc
    have ⟨h1, h2⟩ := h n
    have hw1 := c₁.wf n acc
    have hw2 := c₂.wf n acc
    have h2' : (c₁.run n #[]).2.1 = (c₂.run n #[]).2.1 := Array.toList_inj.mp h2
    have h3 : (c₁.run n acc).2.2 = (c₂.run n acc).2.2 := by
      rw [hw1.2.2, hw2.2.2, h2']
    exact Prod.ext (hw1.1.trans (h1.trans hw2.1.symm))
      (Prod.ext (hw1.2.1.trans (by rw [h2', hw2.2.1])) h3)
  cases c₁; cases c₂
  simp only [Circuit.mk.injEq]
  exact hrun

instance : LawfulMonad (Circuit F H) :=
  LawfulMonad.mk' (Circuit F H)
    (id_map := fun c => by apply Circuit.ext; intro n; simp)
    (pure_bind := fun a f => by apply Circuit.ext; intro n; simp)
    (bind_assoc := fun c f g => by apply Circuit.ext; intro n; simp [Nat.add_assoc, List.append_assoc])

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
  | nil => simp [mapList]
  | cons x xs ih =>
    simp only [mapList, output_bind, output_pure, List.length_cons]
    rw [ih]

end Circuit

end Lurk

end

public section

namespace Lurk

variable {F H α β : Type}

namespace Circuit

/-- Map a circuit `f` over a fixed-length vector, preserving its length. -/
def mapVec {k : Nat} (xs : Vector α k) (f : α → Circuit F H β) : Circuit F H (Vector β k) where
  run n acc :=
    let r := (mapList xs.toList f).run n acc
    (⟨r.1.toArray, by
      dsimp only [r]
      have h1 : ((mapList xs.toList f).run n acc).1 = (mapList xs.toList f).output n :=
        ((mapList xs.toList f).wf n acc).1
      have hlen := length_output_mapList xs.toList f n
      simpa [h1] using hlen⟩,
     r.2.1, r.2.2)
  wf n acc := by
    dsimp only
    have h := (mapList xs.toList f).wf n acc
    refine ⟨?_, h.2.1, h.2.2⟩
    congr 1
    exact congrArg List.toArray h.1

end Circuit

/-! ## Primitive operations (non-exposed so importers never reduce `Array.push` / `run`) -/

/-- Allocate one auxiliary variable. `gen` computes its value from the advice and from the values of
variables allocated earlier. -/
def alloc (gen : H → Env F → F) : Circuit F H (Lin F) where
  run n acc := (.var (.aux n), acc.push (.alloc gen), n + 1)
  wf n acc := by simp [allocCount]

/-- Allocate `k` auxiliary variables whose values `gen` computes together. -/
def allocN (k : Nat) (gen : H → Env F → Vector F k) : Circuit F H (Vector (Lin F) k) where
  run n acc :=
    (Vector.ofFn fun i : Fin k => .var (.aux (n + i)), acc.push (.allocN k gen), n + k)
  wf n acc := by simp [allocCount]

/-- Add the rank-1 constraint `a * b = c`. -/
def enforce (a b c : Lin F) (label : String := "") : Circuit F H Unit where
  run n acc := ((), acc.push (.enforce a b c label), n)
  wf n acc := by simp [allocCount]

/-- Emit a compile-time failure op (causes `compile` to fail with `msg`, `ConstraintsHold = False`). -/
def fail (msg : String) : Circuit F H Unit where
  run n acc := ((), acc.push (.fail msg), n)
  wf n acc := by simp [allocCount]

/-- Run `c` inside a named scope. A scope is the unit of naming, of size reporting and of proof. -/
def scope (name : String) (c : Circuit F H α) : Circuit F H α where
  run n acc :=
    let r := c.run n (acc.push (.enter name))
    (r.1, r.2.1.push .exit, r.2.2)
  wf n acc := by
    dsimp only
    have h := c.wf n (acc.push (.enter name))
    have h0 := c.wf n (#[].push (.enter name))
    refine ⟨?_, ?_, ?_⟩
    · rw [h.1, h0.1]
    · apply Array.toList_inj.mp
      rw [h.2.1, h0.2.1]
      simp
    · rw [h.2.2, h0.2.1]
      simp [allocCount]

end Lurk

end

@[expose] public section

namespace Lurk

variable {F H α β : Type}

namespace Circuit

@[simp] theorem ops_mapVec {k : Nat} (xs : Vector α k) (f : α → Circuit F H β) (n : Nat) :
    (mapVec xs f).ops n = (mapList xs.toList f).ops n := by rfl

@[simp] theorem toList_output_mapVec {k : Nat} (xs : Vector α k) (f : α → Circuit F H β) (n : Nat) :
    ((mapVec xs f).output n).toList = (mapList xs.toList f).output n := by
  simp [mapVec, Circuit.output]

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

/-- Require compile-time condition `cond` to be `true`; otherwise fail compilation with `msg`. -/
def guard (cond : Bool) (msg : String) : Circuit F H Unit :=
  if cond then pure () else fail msg

/-- Allocate a fresh auxiliary wire constrained to equal `x` (`x * 1 = v`). One constraint.

Use this when a dense linear combination is reused across many constraints and you want to reduce
total `nnz` at the cost of one constraint, or use `Lin.compact` for zero-constraint tree
normalization (docs/decisions.md, D9; docs/TODO.md, B8). -/
@[specialize] def materialize [PrimeField F] (x : Lin F) (label : String := "materialize") :
    Circuit F H (Lin F) := do
  let v ← alloc fun _ env => x.eval env
  enforce x 1 v label
  pure v

/-- Materialize `x` only when its `Lin` tree size exceeds `threshold`.
When `x.size ≤ threshold`, returns `x` unchanged with zero constraints and zero allocations. -/
@[specialize] def materializeIfLarge [PrimeField F] (threshold : Nat) (x : Lin F)
    (label : String := "materialize") : Circuit F H (Lin F) :=
  if x.size ≤ threshold then pure x else materialize x label

section Primitives
variable (n : Nat)

@[simp] theorem output_alloc (gen : H → Env F → F) :
    (alloc gen).output n = .var (.aux n) := by rfl
@[simp] theorem ops_alloc (gen : H → Env F → F) : (alloc gen).ops n = [.alloc gen] := by rfl
@[simp] theorem size_alloc (gen : H → Env F → F) : (alloc gen).size n = 1 := by simp [Circuit.size]

@[simp] theorem output_allocN (k : Nat) (gen : H → Env F → Vector F k) :
    (allocN k gen).output n = Vector.ofFn fun i : Fin k => .var (.aux (n + i)) := by rfl
@[simp] theorem ops_allocN (k : Nat) (gen : H → Env F → Vector F k) :
    (allocN k gen).ops n = [.allocN k gen] := by rfl
@[simp] theorem size_allocN (k : Nat) (gen : H → Env F → Vector F k) :
    (allocN k gen).size n = k := by simp [Circuit.size]

@[simp] theorem output_enforce (a b c : Lin F) (l : String) :
    (enforce a b c l : Circuit F H Unit).output n = () := rfl
@[simp] theorem ops_enforce (a b c : Lin F) (l : String) :
    (enforce a b c l : Circuit F H Unit).ops n = [.enforce a b c l] := by rfl
@[simp] theorem size_enforce (a b c : Lin F) (l : String) :
    (enforce a b c l : Circuit F H Unit).size n = 0 := by simp [Circuit.size]

@[simp] theorem output_fail (msg : String) :
    (fail msg : Circuit F H Unit).output n = () := rfl
@[simp] theorem ops_fail (msg : String) :
    (fail msg : Circuit F H Unit).ops n = [.fail msg] := by rfl
@[simp] theorem size_fail (msg : String) :
    (fail msg : Circuit F H Unit).size n = 0 := by simp [Circuit.size]

@[simp] theorem output_scope (s : String) (c : Circuit F H α) :
    (scope s c).output n = c.output n :=
  (c.wf n (#[].push (.enter s))).1

@[simp] theorem ops_scope (s : String) (c : Circuit F H α) :
    (scope s c).ops n = .enter s :: (c.ops n ++ [.exit]) := by
  change ((c.run n (#[].push (.enter s))).2.1.push .exit).toList =
    .enter s :: ((c.run n #[]).2.1.toList ++ [.exit])
  rw [Array.toList_push, (c.wf n (#[].push (.enter s))).2.1]
  simp

@[simp] theorem size_scope (s : String) (c : Circuit F H α) :
    (scope s c).size n = c.size n := by
  simp [Circuit.size]

end Primitives

end Lurk