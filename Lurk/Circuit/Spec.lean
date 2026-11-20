import Lurk.Circuit.Semantics

/-!
# Specifications of gadgets

A gadget is a function from input wires to a circuit that returns output wires. Its meaning is a
`Spec`: a relation between the values of its inputs and the values of its outputs. A gadget
implements a spec when it is `Sound` and `Complete` for it (docs/decisions.md, D12).

A parent gadget is proved against the specs of its children, never against their constraints. Two
gadgets that implement the same spec are therefore interchangeable in every parent's proof. That is
the refinement workflow of docs/requirements.md, R4.

This file only states the definitions. The proofs are in the proofs package.
-/

namespace Lurk

/-- A container of wires, such as a single wire or a tagged pointer. The same container holds
`Lin F` when it is part of a circuit and `F` when it is a value. -/
class Shape (T : Type → Type) where
  map : {α β : Type} → (α → β) → T α → T β

/-- The shape of a single wire. -/
abbrev Single (α : Type) : Type := α

instance : Shape Single := ⟨fun f x => f x⟩

/-- The shape of a pair of containers. -/
abbrev Both (S T : Type → Type) (α : Type) : Type := S α × T α

instance {S T : Type → Type} [Shape S] [Shape T] : Shape (Both S T) :=
  ⟨fun f x => (Shape.map f x.1, Shape.map f x.2)⟩

variable {F H : Type} {In Out : Type → Type}

/-- The values of a container of wires under an assignment. -/
def evalShape [PrimeField F] [Shape In] (env : Env F) (x : In (Lin F)) : In F :=
  Shape.map (Lin.eval env) x

@[simp] theorem evalShape_single [PrimeField F] (env : Env F) (x : Lin F) :
    evalShape (In := Single) env x = x.eval env := rfl

@[simp] theorem evalShape_both [PrimeField F] {S T : Type → Type} [Shape S] [Shape T] (env : Env F)
    (x : Both S T (Lin F)) :
    evalShape (In := Both S T) env x = (evalShape env x.1, evalShape env x.2) := rfl

/-- What a gadget is meant to do. -/
structure Spec (F H : Type) (In Out : Type → Type) where
  /-- What the gadget assumes about its input values. -/
  pre : In F → Prop := fun _ => True
  /-- What the gadget assumes about the advice. Only completeness needs this: a malicious prover is
  not bound by it. -/
  advice : H → In F → Prop := fun _ _ => True
  /-- The relation the gadget guarantees between its input values and its output values. -/
  post : In F → Out F → Prop

/-- Soundness: under any assignment that satisfies the gadget's constraints, the outputs are related
to the inputs as the spec says. The assignment is arbitrary, so this holds against any prover. -/
def Sound [PrimeField F] [Shape In] [Shape Out]
    (main : In (Lin F) → Circuit F H (Out (Lin F))) (S : Spec F H In Out) : Prop :=
  ∀ (n : Nat) (env : Env F) (x : In (Lin F)),
    S.pre (evalShape env x) →
    ConstraintsHold env ((main x).ops n) →
    S.post (evalShape env x) (evalShape env ((main x).output n))

/-- Completeness: an assignment produced by the gadget's own witness generators satisfies the
gadget's constraints. -/
def Complete [PrimeField F] [Shape In]
    (main : In (Lin F) → Circuit F H (Out (Lin F))) (S : Spec F H In Out) : Prop :=
  ∀ (n : Nat) (h : H) (env : Env F) (x : In (Lin F)),
    S.pre (evalShape env x) →
    S.advice h (evalShape env x) →
    Honest h env n ((main x).ops n) →
    ConstraintsHold env ((main x).ops n)

/-- A gadget implements a spec when it is sound and complete for it. -/
structure Implements [PrimeField F] [Shape In] [Shape Out]
    (main : In (Lin F) → Circuit F H (Out (Lin F))) (S : Spec F H In Out) : Prop where
  sound : Sound main S
  complete : Complete main S

end Lurk
