import Lean
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import LurkProofs.Field
import Lurk.Circuit.Spec

/-!
# Proof automation for Lurk circuits

This module populates the `@[lurk_circuit]` simp set (declared in `LurkProofs.Field`) and provides
opening/closing tactics and field/circuit helper lemmas for gadget verification
(docs/TODO.md, C1 & C2):

- `circuit_simp [defs...]` (and `at ...`): simplify using `@[lurk_circuit]` plus listed defs,
  without invoking the global simp set.
- `circuit_sound [defs...]`: open a `Sound` goal (`n env x hpre hc`) and simplify with
  `@[lurk_circuit]` plus listed defs.
- `circuit_complete [defs...]`: open a `Complete` goal (`n h env x hpre hadv hh`) and simplify.
- `circuit_grind [defs...]`: simplify with `@[lurk_circuit]` at all hypotheses and goal, then
  invoke `grind`.
- `circuit_sound! [defs...]` / `circuit_complete! [defs...]`: open, simplify, and close via `grind`.
-/

namespace Lurk

/-! ## Populate `@[lurk_circuit]` with core DSL lemmas -/

attribute [lurk_circuit]
  Env.get_pub Env.get_aux
  Lin.eval_var Lin.eval_const Lin.eval_add Lin.eval_sub Lin.eval_neg Lin.eval_scale
  Lin.eval_zero Lin.eval_one
  allocCount_nil allocCount_cons allocCount_append
  Op.allocCount_alloc Op.allocCount_allocN Op.allocCount_enforce
  Op.allocCount_enter Op.allocCount_exit
  constraintsHold_nil constraintsHold_enforce constraintsHold_alloc constraintsHold_allocN
  constraintsHold_enter constraintsHold_exit constraintsHold_append
  honest_nil honest_alloc honest_allocN honest_enforce honest_enter honest_exit honest_append
  Circuit.output_pure Circuit.ops_pure Circuit.size_pure
  Circuit.output_bind Circuit.ops_bind Circuit.size_bind
  output_alloc ops_alloc size_alloc
  output_allocN ops_allocN size_allocN
  output_enforce ops_enforce size_enforce
  output_scope ops_scope size_scope
  evalShape_single evalShape_both
  FieldModel.primeField_toNat
  and_true true_and Nat.add_zero Nat.zero_add
  Vector.getElem_ofFn Fin.val_mk

/-! ## Additional circuit simplification lemmas -/

section SimpLemmas

variable {F H α β : Type}

/-- Desugared `do`-block bind (`Bind.bind`) rewrites via `Circuit.ops_bind`. -/
@[lurk_circuit] theorem Circuit.ops_bind_eq (c : Circuit F H α) (f : α → Circuit F H β) (n : Nat) :
    (Bind.bind c f).ops n = c.ops n ++ (f (c.output n)).ops (n + c.size n) := rfl

@[lurk_circuit] theorem Circuit.output_bind_eq (c : Circuit F H α) (f : α → Circuit F H β)
    (n : Nat) :
    (Bind.bind c f).output n = (f (c.output n)).output (n + c.size n) := rfl

@[lurk_circuit] theorem Circuit.size_bind_eq (c : Circuit F H α) (f : α → Circuit F H β)
    (n : Nat) :
    (Bind.bind c f).size n = c.size n + (f (c.output n)).size (n + c.size n) :=
  Circuit.size_bind n c f

/-- `SeqRight.seqRight` (an unbound statement `c; d` in `do`-notation) rewrites via `bind`. -/
@[lurk_circuit] theorem Circuit.ops_seqRight (c : Circuit F H α) (d : Unit → Circuit F H β)
    (n : Nat) :
    (SeqRight.seqRight c d).ops n = c.ops n ++ (d ()).ops (n + c.size n) := rfl

@[lurk_circuit] theorem Circuit.output_seqRight (c : Circuit F H α) (d : Unit → Circuit F H β)
    (n : Nat) :
    (SeqRight.seqRight c d).output n = (d ()).output (n + c.size n) := rfl

@[lurk_circuit] theorem Circuit.size_seqRight (c : Circuit F H α) (d : Unit → Circuit F H β)
    (n : Nat) :
    (SeqRight.seqRight c d).size n = c.size n + (d ()).size (n + c.size n) :=
  Circuit.size_bind n c (fun _ => d ())

/-- `Functor.map` (`f <$> c`) preserves `ops` and `size` and maps `output`. -/
@[lurk_circuit] theorem Circuit.ops_map (f : α → β) (c : Circuit F H α) (n : Nat) :
    (f <$> c).ops n = c.ops n := by
  change (c >>= fun a => pure (f a)).ops n = c.ops n
  simp [Circuit.ops_bind]

@[lurk_circuit] theorem Circuit.output_map (f : α → β) (c : Circuit F H α) (n : Nat) :
    (f <$> c).output n = f (c.output n) := rfl

@[lurk_circuit] theorem Circuit.size_map (f : α → β) (c : Circuit F H α) (n : Nat) :
    (f <$> c).size n = c.size n := by
  simp [Circuit.size, Circuit.ops_map]

/-- Unfold `Pure.pure` when `do`-notation emits `Pure.pure` directly. -/
@[lurk_circuit] theorem Circuit.ops_pure_eq (a : α) (n : Nat) :
    (Pure.pure a : Circuit F H α).ops n = [] := rfl

@[lurk_circuit] theorem Circuit.output_pure_eq (a : α) (n : Nat) :
    (Pure.pure a : Circuit F H α).output n = a := rfl

@[lurk_circuit] theorem Circuit.size_pure_eq (a : α) (n : Nat) :
    (Pure.pure a : Circuit F H α).size n = 0 := rfl

end SimpLemmas

/-! ## Field & R1CS algebraic helpers (for `grind` and manual proofs) -/

section FieldHelpers

variable {F : Type} [FieldModel F]

/-- An R1CS boolean constraint `b * (1 - b) = 0` holds iff `b = 0 ∨ b = 1`. -/
@[grind =] theorem bool_constraint_iff {b : F} : b * (1 - b) = 0 ↔ b = 0 ∨ b = 1 := by
  rw [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : F))]

/-- An R1CS equality constraint `(x - y) * 1 = 0` holds iff `x = y`. -/
@[grind =] theorem eq_constraint_iff {x y : F} : (x - y) * 1 = 0 ↔ x = y := by
  rw [mul_one, sub_eq_zero]

/-- In a `FieldModel`, a product is zero iff one of the factors is zero. -/
@[grind =] theorem field_mul_eq_zero {a b : F} : a * b = 0 ↔ a = 0 ∨ b = 0 :=
  mul_eq_zero

/-- Multiplicative inverse law for non-zero elements, exposed to `grind`. -/
@[grind =] theorem field_mul_inv_self {x : F} : x * x⁻¹ = if x = 0 then 0 else 1 := by
  by_cases hx : x = 0 <;> simp [hx]

@[grind =] theorem field_inv_mul_self {x : F} : x⁻¹ * x = if x = 0 then 0 else 1 := by
  by_cases hx : x = 0 <;> simp [hx]

@[grind =] theorem field_sub_eq_zero {a b : F} : a - b = 0 ↔ a = b :=
  sub_eq_zero

/-- Conditional selection constraint equation for boolean `c`. -/
theorem select_eq_of_constraint {c a b r : F} (hc : c = 0 ∨ c = 1)
    (heq : c * (a - b) = r - b) : r = if c = 0 then b else a := by
  rcases hc with rfl | rfl
  · simp only [zero_mul, ↓reduceIte] at heq ⊢
    exact sub_eq_zero.mp heq.symm
  · simp only [one_mul, one_ne_zero, ↓reduceIte] at heq ⊢
    linear_combination -heq

end FieldHelpers

/-! ## Composition helpers for `Sound` and `Complete` -/

section Composition

variable {F H : Type} [PrimeField F] {In Out : Type → Type} [Shape In]

/-- Apply a child gadget's `Sound` proof directly to an arbitrary starting index and environment. -/
theorem Sound.apply [Shape Out] {main : In (Lin F) → Circuit F H (Out (Lin F))}
    {S : Spec F H In Out}
    (hs : Sound main S) {n : Nat} {env : Env F} {x : In (Lin F)}
    (hpre : S.pre (evalShape env x)) (hc : ConstraintsHold env ((main x).ops n)) :
    S.post (evalShape env x) (evalShape env ((main x).output n)) :=
  hs n env x hpre hc

/-- Apply a child gadget's `Complete` proof directly. -/
theorem Complete.apply {main : In (Lin F) → Circuit F H (Out (Lin F))}
    {S : Spec F H In Out}
    (hc : Complete main S) {n : Nat} {h : H} {env : Env F} {x : In (Lin F)}
    (hpre : S.pre (evalShape env x)) (hadv : S.advice h (evalShape env x))
    (hh : Honest h env n ((main x).ops n)) :
    ConstraintsHold env ((main x).ops n) :=
  hc n h env x hpre hadv hh

end Composition

/-! ## Circuit proof tactics (C1 & C2) -/

section Tactics

open Lean Parser.Tactic

/-- Simplify using the dedicated `@[lurk_circuit]` simp set plus optional extra definitions/lemmas,
without touching the global simp set. -/
syntax "circuit_simp" (" [" simpArg,* "]")? (location)? : tactic

macro_rules
  | `(tactic| circuit_simp $[$loc:location]?) =>
    `(tactic| simp only [lurk_circuit] $[$loc:location]?)
  | `(tactic| circuit_simp [$args,*] $[$loc:location]?) =>
    `(tactic| simp only [lurk_circuit, $args,*] $[$loc:location]?)

set_option hygiene false in
/-- Open a `Sound main spec` goal, introducing `n`, `env`, `x`, `hpre`, `hc` and simplifying
`hpre`, `hc`, and the target with `@[lurk_circuit]` plus any listed definitions. -/
syntax "circuit_sound" (" [" simpArg,* "]")? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| circuit_sound) =>
    `(tactic| (
      intro n env x hpre hc
      try simp only [lurk_circuit] at hpre hc ⊢))
  | `(tactic| circuit_sound [$args,*]) =>
    `(tactic| (
      intro n env x hpre hc
      try simp only [lurk_circuit, $args,*] at hpre hc ⊢))

set_option hygiene false in
/-- Open a `Complete main spec` goal, introducing `n`, `h`, `env`, `x`, `hpre`, `hadv`, `hh` and
simplifying `hpre`, `hadv`, `hh`, and the target with `@[lurk_circuit]` plus any listed defs. -/
syntax "circuit_complete" (" [" simpArg,* "]")? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| circuit_complete) =>
    `(tactic| (
      intro n h env x hpre hadv hh
      try simp only [lurk_circuit] at hpre hadv hh ⊢))
  | `(tactic| circuit_complete [$args,*]) =>
    `(tactic| (
      intro n h env x hpre hadv hh
      try simp only [lurk_circuit, $args,*] at hpre hadv hh ⊢))

/-- Simplify the local context and goal with `@[lurk_circuit]` (and optional extra defs) and close
with `grind`. -/
syntax "circuit_grind" (" [" simpArg,* "]")? : tactic

macro_rules
  | `(tactic| circuit_grind) =>
    `(tactic| (
      try simp only [lurk_circuit] at *
      grind))
  | `(tactic| circuit_grind [$args,*]) =>
    `(tactic| (
      try simp only [lurk_circuit, $args,*] at *
      grind))

/-- Open a `Sound` goal with `circuit_sound` and close it with `grind`. -/
syntax "circuit_sound!" (" [" simpArg,* "]")? : tactic

macro_rules
  | `(tactic| circuit_sound!) =>
    `(tactic| (circuit_sound; grind))
  | `(tactic| circuit_sound! [$args,*]) =>
    `(tactic| (circuit_sound [$args,*]; grind))

/-- Open a `Complete` goal with `circuit_complete` and close it with `grind`. -/
syntax "circuit_complete!" (" [" simpArg,* "]")? : tactic

macro_rules
  | `(tactic| circuit_complete!) =>
    `(tactic| (circuit_complete; grind))
  | `(tactic| circuit_complete! [$args,*]) =>
    `(tactic| (circuit_complete [$args,*]; grind))

end Tactics

end Lurk
