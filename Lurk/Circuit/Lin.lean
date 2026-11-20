import Lurk.Field.Basic

/-!
# Variables, assignments and linear combinations

A wire in a circuit is a linear combination of variables, `Lin F`. It is kept as an expression tree
because a tree has a structurally recursive `eval` that is easy to reason about (docs/decisions.md, D9).
The compiler turns each tree into a sparse row.
-/

namespace Lurk

/-- A variable of the constraint system: a public input or an auxiliary (witness) variable. -/
inductive Var where
  | pub (i : Nat)
  | aux (i : Nat)
  deriving DecidableEq, Repr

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
instance : Coe F (Lin F) := ⟨const⟩
instance [Zero F] : Inhabited (Lin F) := ⟨0⟩

/-- The value of a linear combination under an assignment. -/
def eval [PrimeField F] (env : Env F) : Lin F → F
  | var v => env.get v
  | const c => c
  | add a b => eval env a + eval env b
  | sub a b => eval env a - eval env b
  | neg a => - eval env a
  | scale c a => c * eval env a

/-- The number of nodes in the tree. Large values point at a combination that should be allocated. -/
def size : Lin F → Nat
  | var _ | const _ => 1
  | add a b | sub a b => size a + size b + 1
  | neg a | scale _ a => size a + 1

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

end Lemmas

end Lin

end Lurk
