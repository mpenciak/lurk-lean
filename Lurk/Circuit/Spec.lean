module

public import Lurk.Circuit.Semantics

/-!
# Specifications of gadgets

A gadget is a function from input wires to a circuit that returns output wires. Its meaning is a
`Spec` (for value-returning gadgets) or an `AssertSpec` (for `Unit`-returning assertion gadgets
where the enforced property is concluded by `Sound` and assumed by `Complete`). A gadget implements
a spec when it is `Sound` and `Complete` for it (docs/decisions.md, D12).

A parent gadget is proved against the specs of its children, never against their constraints. Two
gadgets that implement the same spec are therefore interchangeable in every parent's proof. That is
the refinement workflow of docs/requirements.md, R4.

This file provides:
- `Shape` and standard wire containers (`Single`, `Const`, `UnitShape`, `Both`, `Pair`, `Triple`,
  `Quad`, `VecOf`, `Vec`, `ListOf`, `ArrayOf`) with `@[simp]` `evalShape` lemmas.
- `Spec`, `Sound`, `Complete`, `Implements`, spec-first dot-notation `Spec.{Sound,Complete,Implements}`,
  `Spec.ofFun`, and compositional `scope`/`weaken`/`comp` combinators.
- `AssertSpec`, `AssertSpec.ofProp`, `AssertSpec.{Sound,Complete,Implements}`, `scope`/`weaken`/
  `apply`, and `AssertSpec.toSpec`.

For a practical walkthrough of writing and verifying gadgets, see `docs/gadget-guide.md`.
This file only states the definitions and generic combinators; concrete gadget proofs live in
`proofs/LurkProofs/`.
-/

@[expose] public section

namespace Lurk

/-- A container of wires, such as a single wire or a tagged pointer. The same container holds
`Lin F` when it is part of a circuit and `F` when it is a value. -/
class Shape (T : Type → Type) where
  map : {α β : Type} → (α → β) → T α → T β

/-- The shape of a single wire. -/
abbrev Single (α : Type) : Type := α

instance : Shape Single := ⟨fun f x => f x⟩

/-- The shape of a constant (wire-free) value, such as `Unit` for assertion gadgets. -/
abbrev Const (X : Type) (_ : Type) : Type := X

instance {X : Type} : Shape (Const X) := ⟨fun _ x => x⟩

/-- The empty shape (`Unit`), used as `Out` for assertion gadgets like `assertEq` and `assertBool`. -/
abbrev UnitShape : Type → Type := Const Unit

/-- The shape of a pair of containers. -/
abbrev Both (S T : Type → Type) (α : Type) : Type := S α × T α

instance {S T : Type → Type} [Shape S] [Shape T] : Shape (Both S T) :=
  ⟨fun f x => (Shape.map f x.1, Shape.map f x.2)⟩

/-- The shape of a pair of wires (`α × α`). -/
abbrev Pair : Type → Type := Both Single Single

/-- The shape of a right-associated triple of containers (`S α × T α × U α`). -/
abbrev Triple (S T U : Type → Type) : Type → Type := Both S (Both T U)

/-- The shape of a right-associated quadruple of containers (`S α × T α × U α × V α`). -/
abbrev Quad (S T U V : Type → Type) : Type → Type := Both S (Both T (Both U V))

/-- The shape of a fixed-length vector of `k` containers of shape `S`. -/
abbrev VecOf (S : Type → Type) (k : Nat) (α : Type) : Type := Vector (S α) k

instance {S : Type → Type} [Shape S] {k : Nat} : Shape (VecOf S k) :=
  ⟨fun f v => v.map (Shape.map f)⟩

/-- The shape of a fixed-length vector of `k` wires (`Vector α k`). -/
abbrev Vec (k : Nat) : Type → Type := VecOf Single k

/-- The shape of a list of containers of shape `S`. -/
abbrev ListOf (S : Type → Type) (α : Type) : Type := List (S α)

instance {S : Type → Type} [Shape S] : Shape (ListOf S) :=
  ⟨fun f l => l.map (Shape.map f)⟩

/-- The shape of an array of containers of shape `S`. -/
abbrev ArrayOf (S : Type → Type) (α : Type) : Type := Array (S α)

instance {S : Type → Type} [Shape S] : Shape (ArrayOf S) :=
  ⟨fun f a => a.map (Shape.map f)⟩

variable {F H : Type} {In Mid Out : Type → Type}

/-- The values of a container of wires under an assignment. -/
def evalShape [PrimeField F] [Shape In] (env : Env F) (x : In (Lin F)) : In F :=
  Shape.map (Lin.eval env) x

@[simp] theorem evalShape_single [PrimeField F] (env : Env F) (x : Lin F) :
    evalShape (In := Single) env x = x.eval env := rfl

@[simp] theorem evalShape_const [PrimeField F] {X : Type} (env : Env F) (x : Const X (Lin F)) :
    evalShape (In := Const X) env x = x := rfl

@[simp] theorem evalShape_unit [PrimeField F] (env : Env F) (u : UnitShape (Lin F)) :
    evalShape (In := UnitShape) env u = u := rfl

@[simp] theorem evalShape_both [PrimeField F] {S T : Type → Type} [Shape S] [Shape T] (env : Env F)
    (x : Both S T (Lin F)) :
    evalShape (In := Both S T) env x = (evalShape env x.1, evalShape env x.2) := rfl

@[simp] theorem evalShape_vecOf [PrimeField F] {S : Type → Type} [Shape S] {k : Nat} (env : Env F)
    (v : VecOf S k (Lin F)) :
    evalShape (In := VecOf S k) env v = v.map (evalShape env) := rfl

@[simp] theorem evalShape_vec [PrimeField F] {k : Nat} (env : Env F) (v : Vec k (Lin F)) :
    evalShape (In := Vec k) env v = v.map (Lin.eval env) := rfl

@[simp] theorem evalShape_vec_get [PrimeField F] {k : Nat} (env : Env F) (v : Vec k (Lin F))
    (i : Nat) (hi : i < k) :
    (evalShape (In := Vec k) env v)[i] = v[i].eval env := by
  simp

@[simp] theorem evalShape_vec_ofFn [PrimeField F] {k : Nat} (env : Env F) (f : Fin k → Lin F) :
    evalShape (In := Vec k) env (Vector.ofFn f) = Vector.ofFn (fun i => (f i).eval env) := by
  ext i hi
  simp

@[simp] theorem evalShape_listOf [PrimeField F] {S : Type → Type} [Shape S] (env : Env F)
    (l : ListOf S (Lin F)) :
    evalShape (In := ListOf S) env l = l.map (evalShape env) := rfl

@[simp] theorem evalShape_arrayOf [PrimeField F] {S : Type → Type} [Shape S] (env : Env F)
    (a : ArrayOf S (Lin F)) :
    evalShape (In := ArrayOf S) env a = a.map (evalShape env) := rfl

/-- Under `Honest`, evaluating the vector of wires returned by `allocN` yields `gen h env`. -/
theorem evalShape_allocN_of_honest [PrimeField F] (h : H) (env : Env F) (n k : Nat)
    (gen : H → Env F → Vector F k)
    (hh : Honest h env n ((allocN k gen).ops n)) :
    evalShape (In := Vec k) env ((allocN k gen).output n) = gen h env := by
  ext i hi
  simpa using eval_allocN_get_of_honest n h env k gen hh i hi

/-! ## Gadget specifications -/

/-- What a gadget is meant to do. -/
structure Spec (F H : Type) (In Out : Type → Type) where
  /-- What the gadget assumes about its input values. -/
  pre : In F → Prop := fun _ => True
  /-- What the gadget assumes about the advice. Only completeness needs this: a malicious prover is
  not bound by it. -/
  advice : H → In F → Prop := fun _ _ => True
  /-- The relation the gadget guarantees between its input values and its output values. -/
  post : In F → Out F → Prop

/-- A spec for a functional gadget whose output is uniquely determined by `f` on its inputs. -/
def Spec.ofFun (f : In F → Out F) (pre : In F → Prop := fun _ => True)
    (advice : H → In F → Prop := fun _ _ => True) : Spec F H In Out where
  pre := pre
  advice := advice
  post x out := out = f x

@[simp] theorem Spec.ofFun_pre (f : In F → Out F) (pre : In F → Prop)
    (advice : H → In F → Prop) : (Spec.ofFun f pre advice).pre = pre := rfl

@[simp] theorem Spec.ofFun_advice (f : In F → Out F) (pre : In F → Prop)
    (advice : H → In F → Prop) : (Spec.ofFun f pre advice).advice = advice := rfl

@[simp] theorem Spec.ofFun_post (f : In F → Out F) (pre : In F → Prop)
    (advice : H → In F → Prop) : (Spec.ofFun f pre advice).post = fun x out => out = f x := rfl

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

/-! ### Spec-first dot notation (C3)

Passing `S` first lets Lean infer `In` and `Out` before elaborating `main`, so curried multi-wire
gadgets can be specified directly without wrapper functions (e.g.
`selectSpec.Implements fun (c, a, b) => select c a b`). -/

abbrev Spec.Sound [PrimeField F] [Shape In] [Shape Out]
    (S : Spec F H In Out) (main : In (Lin F) → Circuit F H (Out (Lin F))) : Prop :=
  Lurk.Sound main S

abbrev Spec.Complete [PrimeField F] [Shape In]
    (S : Spec F H In Out) (main : In (Lin F) → Circuit F H (Out (Lin F))) : Prop :=
  Lurk.Complete main S

abbrev Spec.Implements [PrimeField F] [Shape In] [Shape Out]
    (S : Spec F H In Out) (main : In (Lin F) → Circuit F H (Out (Lin F))) : Prop :=
  Lurk.Implements main S

/-! ### Compositional combinators for `Sound`, `Complete`, and `Implements` -/

theorem Sound.scope [PrimeField F] [Shape In] [Shape Out]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (hs : Sound main S) (name : String) :
    Sound (fun x => Lurk.scope name (main x)) S := by
  intro n env x hpre hc
  simp at hc ⊢
  exact hs n env x hpre hc

theorem Complete.scope [PrimeField F] [Shape In]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (hc : Complete main S) (name : String) :
    Complete (fun x => Lurk.scope name (main x)) S := by
  intro n h env x hpre hadv hh
  simp at hh ⊢
  exact hc n h env x hpre hadv hh

theorem Implements.scope [PrimeField F] [Shape In] [Shape Out]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (hi : Implements main S) (name : String) :
    Implements (fun x => Lurk.scope name (main x)) S :=
  ⟨hi.sound.scope name, hi.complete.scope name⟩

theorem Sound.weaken [PrimeField F] [Shape In] [Shape Out]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S₁ S₂ : Spec F H In Out}
    (hs : Sound main S₁)
    (hpre : ∀ x, S₂.pre x → S₁.pre x)
    (hpost : ∀ x y, S₂.pre x → S₁.post x y → S₂.post x y) :
    Sound main S₂ := by
  intro n env x hpre2 hc
  exact hpost _ _ hpre2 (hs n env x (hpre _ hpre2) hc)

theorem Complete.weaken [PrimeField F] [Shape In]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S₁ S₂ : Spec F H In Out}
    (hc : Complete main S₁)
    (hpre : ∀ x, S₂.pre x → S₁.pre x)
    (hadv : ∀ h x, S₂.pre x → S₂.advice h x → S₁.advice h x) :
    Complete main S₂ := by
  intro n h env x hpre2 hadv2 hh
  exact hc n h env x (hpre _ hpre2) (hadv h _ hpre2 hadv2) hh

theorem Implements.weaken [PrimeField F] [Shape In] [Shape Out]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S₁ S₂ : Spec F H In Out}
    (hi : Implements main S₁)
    (hpre : ∀ x, S₂.pre x → S₁.pre x)
    (hadv : ∀ h x, S₂.pre x → S₂.advice h x → S₁.advice h x)
    (hpost : ∀ x y, S₂.pre x → S₁.post x y → S₂.post x y) :
    Implements main S₂ :=
  ⟨hi.sound.weaken hpre hpost, hi.complete.weaken hpre hadv⟩

/-- Sequential composition of soundness for `g₁` followed by `g₂`. -/
theorem Sound.comp [PrimeField F] [Shape In] [Shape Mid] [Shape Out]
    {g₁ : In (Lin F) → Circuit F H (Mid (Lin F))}
    {g₂ : Mid (Lin F) → Circuit F H (Out (Lin F))}
    {S₁ : Spec F H In Mid} {S₂ : Spec F H Mid Out} {S : Spec F H In Out}
    (h₁ : Sound g₁ S₁) (h₂ : Sound g₂ S₂)
    (hpre₁ : ∀ x, S.pre x → S₁.pre x)
    (hpre₂ : ∀ x y, S.pre x → S₁.post x y → S₂.pre y)
    (hpost : ∀ x y z, S.pre x → S₁.post x y → S₂.post y z → S.post x z) :
    Sound (fun x => g₁ x >>= g₂) S := by
  intro n env x hpre hc
  simp only [Circuit.ops_bind, Circuit.output_bind, constraintsHold_append] at hc ⊢
  have hp1 := h₁ n env x (hpre₁ _ hpre) hc.1
  have hp2 := h₂ (n + (g₁ x).size n) env ((g₁ x).output n) (hpre₂ _ _ hpre hp1) hc.2
  exact hpost _ _ _ hpre hp1 hp2

/-- Sequential composition of completeness for `g₁` followed by `g₂`. -/
theorem Complete.comp [PrimeField F] [Shape In] [Shape Mid] [Shape Out]
    {g₁ : In (Lin F) → Circuit F H (Mid (Lin F))}
    {g₂ : Mid (Lin F) → Circuit F H (Out (Lin F))}
    {S₁ : Spec F H In Mid} {S₂ : Spec F H Mid Out} {S : Spec F H In Out}
    (h₁ : Implements g₁ S₁) (h₂ : Complete g₂ S₂)
    (hpre₁ : ∀ x, S.pre x → S₁.pre x)
    (hadv₁ : ∀ h x, S.pre x → S.advice h x → S₁.advice h x)
    (hpre₂ : ∀ x y, S.pre x → S₁.post x y → S₂.pre y)
    (hadv₂ : ∀ h x y, S.pre x → S.advice h x → S₁.post x y → S₂.advice h y) :
    Complete (fun x => g₁ x >>= g₂) S := by
  intro n h env x hpre hadv hh
  simp only [Circuit.ops_bind, honest_append, constraintsHold_append] at hh ⊢
  have hc1 := h₁.complete n h env x (hpre₁ _ hpre) (hadv₁ h _ hpre hadv) hh.1
  have hp1 := h₁.sound n env x (hpre₁ _ hpre) hc1
  exact ⟨hc1, h₂ (n + (g₁ x).size n) h env ((g₁ x).output n)
    (hpre₂ _ _ hpre hp1) (hadv₂ h _ _ hpre hadv hp1) hh.2⟩

/-- Sequential composition of `Implements` for `g₁` followed by `g₂`. -/
theorem Implements.comp [PrimeField F] [Shape In] [Shape Mid] [Shape Out]
    {g₁ : In (Lin F) → Circuit F H (Mid (Lin F))}
    {g₂ : Mid (Lin F) → Circuit F H (Out (Lin F))}
    {S₁ : Spec F H In Mid} {S₂ : Spec F H Mid Out} {S : Spec F H In Out}
    (h₁ : Implements g₁ S₁) (h₂ : Implements g₂ S₂)
    (hpre₁ : ∀ x, S.pre x → S₁.pre x)
    (hadv₁ : ∀ h x, S.pre x → S.advice h x → S₁.advice h x)
    (hpre₂ : ∀ x y, S.pre x → S₁.post x y → S₂.pre y)
    (hadv₂ : ∀ h x y, S.pre x → S.advice h x → S₁.post x y → S₂.advice h y)
    (hpost : ∀ x y z, S.pre x → S₁.post x y → S₂.post y z → S.post x z) :
    Implements (fun x => g₁ x >>= g₂) S :=
  ⟨h₁.sound.comp h₂.sound hpre₁ hpre₂ hpost,
   Complete.comp h₁ h₂.complete hpre₁ hadv₁ hpre₂ hadv₂⟩

/-! ## Assertion gadget specifications -/

/-- Specification of an assertion gadget (returning `Unit`, such as `assertEq`, `assertBool`, or
`assertOnCurve`).

Unlike `Spec`, the asserted property `prop` is *concluded* by `Sound` (under `pre` alone) and
*assumed* by `Complete` (together with `pre` and `advice`), because an assertion has no satisfying
witness when `prop` fails. -/
structure AssertSpec (F H : Type) (In : Type → Type) where
  /-- Input assumption shared by soundness and completeness (defaults to `True`). -/
  pre : In F → Prop := fun _ => True
  /-- Advice assumption needed only for completeness (defaults to `True`). -/
  advice : H → In F → Prop := fun _ _ => True
  /-- The property enforced on the inputs: concluded by soundness, assumed by completeness. -/
  prop : In F → Prop

/-- Construct an `AssertSpec` with an enforced property and optional `pre`/`advice`. -/
def AssertSpec.ofProp (prop : In F → Prop) (pre : In F → Prop := fun _ => True)
    (advice : H → In F → Prop := fun _ _ => True) : AssertSpec F H In where
  pre := pre
  advice := advice
  prop := prop

@[simp] theorem AssertSpec.ofProp_pre (prop : In F → Prop) (pre : In F → Prop)
    (advice : H → In F → Prop) : (AssertSpec.ofProp prop pre advice).pre = pre := rfl

@[simp] theorem AssertSpec.ofProp_advice (prop : In F → Prop) (pre : In F → Prop)
    (advice : H → In F → Prop) : (AssertSpec.ofProp prop pre advice).advice = advice := rfl

@[simp] theorem AssertSpec.ofProp_prop (prop : In F → Prop) (pre : In F → Prop)
    (advice : H → In F → Prop) : (AssertSpec.ofProp prop pre advice).prop = prop := rfl

/-- Soundness of an assertion gadget: under `S.pre`, satisfied constraints imply `S.prop`. -/
def AssertSpec.Sound [PrimeField F] [Shape In]
    (S : AssertSpec F H In) (main : In (Lin F) → Circuit F H Unit) : Prop :=
  ∀ (n : Nat) (env : Env F) (x : In (Lin F)),
    S.pre (evalShape env x) →
    ConstraintsHold env ((main x).ops n) →
    S.prop (evalShape env x)

/-- Completeness of an assertion gadget: under `S.pre`, `S.prop`, and `S.advice`, an honest
assignment satisfies the gadget's constraints. -/
def AssertSpec.Complete [PrimeField F] [Shape In]
    (S : AssertSpec F H In) (main : In (Lin F) → Circuit F H Unit) : Prop :=
  ∀ (n : Nat) (h : H) (env : Env F) (x : In (Lin F)),
    S.pre (evalShape env x) →
    S.prop (evalShape env x) →
    S.advice h (evalShape env x) →
    Honest h env n ((main x).ops n) →
    ConstraintsHold env ((main x).ops n)

/-- An assertion gadget implements an `AssertSpec` when it is sound and complete for it. -/
structure AssertSpec.Implements [PrimeField F] [Shape In]
    (S : AssertSpec F H In) (main : In (Lin F) → Circuit F H Unit) : Prop where
  sound : S.Sound main
  complete : S.Complete main

/-- Apply a child assertion gadget's `Sound` proof directly to an arbitrary index and environment. -/
theorem AssertSpec.Sound.apply [PrimeField F] [Shape In]
    {S : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (hs : S.Sound main) {n : Nat} {env : Env F} {x : In (Lin F)}
    (hpre : S.pre (evalShape env x)) (hc : ConstraintsHold env ((main x).ops n)) :
    S.prop (evalShape env x) :=
  hs n env x hpre hc

/-- Apply a child assertion gadget's `Complete` proof directly. -/
theorem AssertSpec.Complete.apply [PrimeField F] [Shape In]
    {S : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (hc : S.Complete main) {n : Nat} {h : H} {env : Env F} {x : In (Lin F)}
    (hpre : S.pre (evalShape env x)) (hprop : S.prop (evalShape env x))
    (hadv : S.advice h (evalShape env x)) (hh : Honest h env n ((main x).ops n)) :
    ConstraintsHold env ((main x).ops n) :=
  hc n h env x hpre hprop hadv hh

theorem AssertSpec.Sound.scope [PrimeField F] [Shape In]
    {S : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (hs : S.Sound main) (name : String) :
    S.Sound (fun x => Lurk.scope name (main x)) := by
  intro n env x hpre hc
  simp at hc ⊢
  exact hs n env x hpre hc

theorem AssertSpec.Complete.scope [PrimeField F] [Shape In]
    {S : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (hc : S.Complete main) (name : String) :
    S.Complete (fun x => Lurk.scope name (main x)) := by
  intro n h env x hpre hprop hadv hh
  simp at hh ⊢
  exact hc n h env x hpre hprop hadv hh

theorem AssertSpec.Implements.scope [PrimeField F] [Shape In]
    {S : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (hi : S.Implements main) (name : String) :
    S.Implements (fun x => Lurk.scope name (main x)) :=
  ⟨hi.sound.scope name, hi.complete.scope name⟩

theorem AssertSpec.Sound.weaken [PrimeField F] [Shape In]
    {S₁ S₂ : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (hs : S₁.Sound main)
    (hpre : ∀ x, S₂.pre x → S₁.pre x)
    (hprop : ∀ x, S₂.pre x → S₁.prop x → S₂.prop x) :
    S₂.Sound main := by
  intro n env x hpre2 hc
  exact hprop _ hpre2 (hs n env x (hpre _ hpre2) hc)

theorem AssertSpec.Complete.weaken [PrimeField F] [Shape In]
    {S₁ S₂ : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (hc : S₁.Complete main)
    (hpre : ∀ x, S₂.pre x → S₁.pre x)
    (hprop : ∀ x, S₂.pre x → S₂.prop x → S₁.prop x)
    (hadv : ∀ h x, S₂.pre x → S₂.prop x → S₂.advice h x → S₁.advice h x) :
    S₂.Complete main := by
  intro n h env x hpre2 hprop2 hadv2 hh
  exact hc n h env x (hpre _ hpre2) (hprop _ hpre2 hprop2) (hadv h _ hpre2 hprop2 hadv2) hh

theorem AssertSpec.Implements.weaken [PrimeField F] [Shape In]
    {S₁ S₂ : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (hi : S₁.Implements main)
    (hpre : ∀ x, S₂.pre x → S₁.pre x)
    (hprop_out : ∀ x, S₂.pre x → S₁.prop x → S₂.prop x)
    (hprop_in : ∀ x, S₂.pre x → S₂.prop x → S₁.prop x)
    (hadv : ∀ h x, S₂.pre x → S₂.prop x → S₂.advice h x → S₁.advice h x) :
    S₂.Implements main :=
  ⟨hi.sound.weaken hpre hprop_out, hi.complete.weaken hpre hprop_in hadv⟩

/-- Embed an `AssertSpec` into a regular `Spec` over `UnitShape`, placing `prop` in the
completeness-only `advice` field so soundness remains non-vacuous. -/
def AssertSpec.toSpec (S : AssertSpec F H In) : Spec F H In UnitShape where
  pre := S.pre
  advice h x := S.prop x ∧ S.advice h x
  post x _ := S.prop x

@[simp] theorem AssertSpec.toSpec_pre (S : AssertSpec F H In) :
    S.toSpec.pre = S.pre := rfl

@[simp] theorem AssertSpec.toSpec_advice (S : AssertSpec F H In) :
    S.toSpec.advice = fun h x => S.prop x ∧ S.advice h x := rfl

@[simp] theorem AssertSpec.toSpec_post (S : AssertSpec F H In) :
    S.toSpec.post = fun x _ => S.prop x := rfl

theorem AssertSpec.Implements.toSpec [PrimeField F] [Shape In]
    {S : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (hi : S.Implements main) : S.toSpec.Implements main where
  sound := fun n env x hpre hc => hi.sound n env x hpre hc
  complete := fun n h env x hpre hadv hh => hi.complete n h env x hpre hadv.1 hadv.2 hh

end Lurk
