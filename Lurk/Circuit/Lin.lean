module

public import Lurk.Field.Basic

/-!
# Variables, assignments and linear combinations

A wire in a circuit is a linear combination of variables, `Lin F`. It is kept as an expression tree
because a tree has a structurally recursive `eval` that is easy to reason about (docs/decisions.md, D9).
The compiler turns each tree into a sparse row.

Provides:
- `Var`, `Var.lt`, `Env`, and `Env.get`.
- `Lin F` with `Add`, `Sub`, `Neg`, `Zero`, `One`, `NatCast`, and `Coe F`.
- Combinators `Lin.sum`, `Lin.dot`, `Lin.comb`, `Lin.sumVec`, and `Lin.dotVec`.
- Zero-constraint tree compaction `Lin.compact` and `Lin.compactIfLarge` (docs/TODO.md, B8).
-/

@[expose] public section

namespace Lurk

/-- A variable of the constraint system: a public input or an auxiliary (witness) variable. -/
inductive Var where
  | pub (i : Nat)
  | aux (i : Nat)
  deriving DecidableEq, Repr

/-- Strict ordering on variables: auxiliary variables precede public inputs, ordered by index. -/
def Var.lt : Var → Var → Bool
  | .aux i, .aux j => i < j
  | .aux _, .pub _ => true
  | .pub _, .aux _ => false
  | .pub i, .pub j => i < j

/-- An assignment of field elements to every variable. -/
structure Env (F : Type) where
  pub : Nat → F
  aux : Nat → F

/-- The value an assignment gives to a variable. -/
def Env.get {F : Type} (env : Env F) : Var → F
  | .pub i => env.pub i
  | .aux i => env.aux i

@[simp] theorem Env.get_pub {F : Type} (env : Env F) (i : Nat) : env.get (.pub i) = env.pub i := rfl
@[simp] theorem Env.get_aux {F : Type} (env : Env F) (i : Nat) : env.get (.aux i) = env.aux i := rfl

/-- A linear combination of variables with coefficients in `F`, as an expression tree. -/
inductive Lin (F : Type) where
  | var (v : Var)
  | const (c : F)
  | add (a b : Lin F)
  | sub (a b : Lin F)
  | neg (a : Lin F)
  | scale (c : F) (a : Lin F)

namespace Lin

variable {F : Type}

instance : Add (Lin F) := ⟨add⟩
instance : Sub (Lin F) := ⟨sub⟩
instance : Neg (Lin F) := ⟨neg⟩
instance [Zero F] : Zero (Lin F) := ⟨const 0⟩
instance [One F] : One (Lin F) := ⟨const 1⟩
instance [NatCast F] : NatCast (Lin F) := ⟨fun n => const (n : F)⟩
instance : Coe F (Lin F) := ⟨const⟩
instance [Zero F] : Inhabited (Lin F) := ⟨0⟩

/-- The value of a linear combination under an assignment. -/
@[specialize] def eval [PrimeField F] (env : Env F) : Lin F → F
  | var v => env.get v
  | const c => c
  | add a b => eval env a + eval env b
  | sub a b => eval env a - eval env b
  | neg a => - eval env a
  | scale c a => c * eval env a

/-- The number of nodes in the tree. Large values point at a combination that should be compacted
or materialized. -/
def size : Lin F → Nat
  | var _ | const _ => 1
  | add a b | sub a b => size a + size b + 1
  | neg a | scale _ a => size a + 1

/-! ## Combinators -/

/-- Sum of a list of linear combinations. -/
def sum [Zero F] : List (Lin F) → Lin F
  | [] => 0
  | x :: xs => x + sum xs

/-- Inner product `∑ cᵢ * xᵢ` of parallel lists of field coefficients and wires.
If the lists have different lengths, extra elements are ignored. -/
def dot [Zero F] : List F → List (Lin F) → Lin F
  | [], _ | _, [] => 0
  | c :: cs, x :: xs => scale c x + dot cs xs

/-- Weighted sum `∑ cᵢ * xᵢ` of coefficient-wire pairs. -/
def comb [Zero F] : List (F × Lin F) → Lin F
  | [] => 0
  | (c, x) :: rest => scale c x + comb rest

/-- Sum of a fixed-length vector of linear combinations. -/
def sumVec [Zero F] {k : Nat} (xs : Vector (Lin F) k) : Lin F :=
  sum xs.toList

/-- Inner product `∑ cᵢ * xᵢ` of a coefficient vector and a wire vector. -/
def dotVec [Zero F] {k : Nat} (cs : Vector F k) (xs : Vector (Lin F) k) : Lin F :=
  dot cs.toList xs.toList

/-! ## Zero-constraint tree compaction (B8) -/

/-- Ordering on term keys: `none` (the constant `1` term) precedes every `some v`. -/
def termKeyLe : Option Var → Option Var → Bool
  | none, _ => true
  | some _, none => false
  | some u, some v => u == v || u.lt v

/-- Flatten `coef * l` into a list of `(key, coefficient)` pairs prepended to `acc`.
`none` represents the constant `1` term; `some v` represents variable `v`. -/
def flattenTerms [PrimeField F] (coef : F) :
    Lin F → List (Option Var × F) → List (Option Var × F)
  | .var v, acc => (some v, coef) :: acc
  | .const c, acc => (none, coef * c) :: acc
  | .add a b, acc => flattenTerms coef a (flattenTerms coef b acc)
  | .sub a b, acc => flattenTerms coef a (flattenTerms (-coef) b acc)
  | .neg a, acc => flattenTerms (-coef) a acc
  | .scale c a, acc => flattenTerms (coef * c) a acc

/-- Merge adjacent entries with equal keys and drop zero coefficients (tail-recursive). -/
def mergeSortedAux [PrimeField F] (acc : List (Option Var × F)) :
    List (Option Var × F) → List (Option Var × F)
  | [] => acc
  | (k, c) :: rest =>
    match acc with
    | (k', c') :: tail =>
      if k = k' then
        let s := c' + c
        if s = 0 then mergeSortedAux tail rest else mergeSortedAux ((k', s) :: tail) rest
      else
        if c = 0 then mergeSortedAux acc rest else mergeSortedAux ((k, c) :: acc) rest
    | [] =>
      if c = 0 then mergeSortedAux [] rest else mergeSortedAux [(k, c)] rest

/-- Build a single term `(key, coef)` as a `Lin`. -/
def termToLin [PrimeField F] : Option Var × F → Lin F
  | (none, c) => .const c
  | (some v, c) => if c = 1 then .var v else .scale c (.var v)

/-- Rebuild a flat `Lin` from a list of `(key, coef)` terms. -/
def ofTerms [PrimeField F] : List (Option Var × F) → Lin F
  | [] => 0
  | [t] => termToLin t
  | t :: ts => termToLin t + ofTerms ts

/-- Normalize a linear combination into a flat sum of merged variable terms and at most one
constant term, dropping zero coefficients.

Compacting costs zero constraints and zero auxiliary variables, while keeping `Lin.size`
proportional to the number of distinct variables (`nnz`) across deep linear layers such as
Poseidon's MDS rounds (docs/decisions.md, D9; docs/TODO.md, B8). -/
def compact [PrimeField F] (l : Lin F) : Lin F :=
  let flat := l.flattenTerms 1 []
  let sorted := flat.mergeSort fun a b => termKeyLe a.1 b.1
  let merged := mergeSortedAux [] sorted
  ofTerms merged

/-- Compact `l` only when its tree size exceeds `threshold`. -/
def compactIfLarge [PrimeField F] (threshold : Nat) (l : Lin F) : Lin F :=
  if l.size ≤ threshold then l else l.compact

section Lemmas
variable [PrimeField F] (env : Env F)

@[simp] theorem eval_var (v : Var) : (var v : Lin F).eval env = env.get v := rfl
@[simp] theorem eval_const (c : F) : (const c).eval env = c := rfl
@[simp] theorem eval_add (a b : Lin F) : (a + b).eval env = a.eval env + b.eval env := rfl
@[simp] theorem eval_sub (a b : Lin F) : (a - b).eval env = a.eval env - b.eval env := rfl
@[simp] theorem eval_neg (a : Lin F) : (-a).eval env = - a.eval env := rfl
@[simp] theorem eval_scale (c : F) (a : Lin F) : (scale c a).eval env = c * a.eval env := rfl
@[simp] theorem eval_zero : (0 : Lin F).eval env = 0 := rfl
@[simp] theorem eval_one : (1 : Lin F).eval env = 1 := rfl
@[simp] theorem eval_natCast (n : Nat) : ((n : Lin F)).eval env = (n : F) := rfl

@[simp] theorem eval_sum_nil : (sum ([] : List (Lin F))).eval env = 0 := rfl
@[simp] theorem eval_sum_cons (x : Lin F) (xs : List (Lin F)) :
    (sum (x :: xs)).eval env = x.eval env + (sum xs).eval env := rfl

@[simp] theorem eval_dot_nil_left (xs : List (Lin F)) : (dot ([] : List F) xs).eval env = 0 := rfl
@[simp] theorem eval_dot_nil_right (cs : List F) : (dot cs ([] : List (Lin F))).eval env = 0 := by
  cases cs <;> rfl
@[simp] theorem eval_dot_cons (c : F) (cs : List F) (x : Lin F) (xs : List (Lin F)) :
    (dot (c :: cs) (x :: xs)).eval env = c * x.eval env + (dot cs xs).eval env := rfl

@[simp] theorem eval_comb_nil : (comb ([] : List (F × Lin F))).eval env = 0 := rfl
@[simp] theorem eval_comb_cons (c : F) (x : Lin F) (rest : List (F × Lin F)) :
    (comb ((c, x) :: rest)).eval env = c * x.eval env + (comb rest).eval env := rfl

@[simp] theorem eval_sumVec {k : Nat} (xs : Vector (Lin F) k) :
    (sumVec xs).eval env = (sum xs.toList).eval env := rfl

@[simp] theorem eval_dotVec {k : Nat} (cs : Vector F k) (xs : Vector (Lin F) k) :
    (dotVec cs xs).eval env = (dot cs.toList xs.toList).eval env := rfl

end Lemmas

section SizeLemmas

@[simp] theorem size_var (v : Var) : (var v : Lin F).size = 1 := rfl
@[simp] theorem size_const (c : F) : (const c).size = 1 := rfl
@[simp] theorem size_zero [Zero F] : (0 : Lin F).size = 1 := rfl
@[simp] theorem size_one [One F] : (1 : Lin F).size = 1 := rfl
@[simp] theorem size_natCast [NatCast F] (n : Nat) : ((n : Lin F)).size = 1 := rfl
@[simp] theorem size_add (a b : Lin F) : (a + b).size = a.size + b.size + 1 := rfl
@[simp] theorem size_sub (a b : Lin F) : (a - b).size = a.size + b.size + 1 := rfl
@[simp] theorem size_neg (a : Lin F) : (-a).size = a.size + 1 := rfl
@[simp] theorem size_scale (c : F) (a : Lin F) : (scale c a).size = a.size + 1 := rfl

end SizeLemmas

end Lin

end Lurk
