module

public meta import Lean
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import LurkProofs.Field
public import LurkProofs.Compiler
public import LurkProofs.Shape
public import LurkProofs.CircuitWP
public import LurkProofs.Tactics.Sym
public import Lurk.Circuit.Spec

/-!
# Proof automation for Lurk circuits

This module populates the `@[lurk_circuit]` simp set (declared in `LurkProofs.Field`), provides
`circuit_simp`, core `Bind`/`SeqRight`/`scope` circuit lemmas, and `@[grind]` field/R1CS algebraic
helpers, and re-exports the single-pass `SymM`/`vcgen` verification infrastructure from
`LurkProofs.Tactics.Sym` (`lurk_sym_simp`, `sym_lift_lets`, `split_cmode`, `circuit_verify`).

## Tactics
- `circuit_simp [defs...]` (and `at ...`): simplify using `@[lurk_circuit]` plus listed defs,
  without invoking the global simp set.
-/

@[expose] public section

namespace Lurk

/-! ## Populate `@[lurk_circuit]` with core DSL lemmas -/

attribute [lurk_circuit]
  Env.get_pub Env.get_aux
  Lin.eval_var Lin.eval_const Lin.eval_add Lin.eval_sub Lin.eval_neg Lin.eval_scale
  Lin.eval_zero Lin.eval_one Lin.eval_natCast
  Lin.eval_sum_nil Lin.eval_sum_cons
  Lin.eval_dot_nil_left Lin.eval_dot_nil_right Lin.eval_dot_cons
  Lin.eval_comb_nil Lin.eval_comb_cons
  Lin.eval_sumVec Lin.eval_dotVec
  allocCount_nil allocCount_cons allocCount_append
  Op.allocCount_alloc Op.allocCount_allocN Op.allocCount_enforce
  Op.allocCount_enter Op.allocCount_exit Op.allocCount_fail
  constraintsHold_nil constraintsHold_enforce constraintsHold_alloc constraintsHold_allocN
  constraintsHold_enter constraintsHold_exit constraintsHold_fail constraintsHold_append
  honest_nil honest_alloc honest_allocN honest_enforce honest_enter honest_exit honest_fail
  honest_append
  Circuit.output_pure Circuit.ops_pure Circuit.size_pure
  Circuit.output_bind Circuit.ops_bind Circuit.size_bind
  Circuit.constraintsHold_bind Circuit.honest_bind
  Circuit.output_fmap Circuit.ops_fmap Circuit.size_fmap
  Circuit.output_seqR Circuit.ops_seqR Circuit.size_seqR
  Circuit.output_seqLeft Circuit.ops_seqLeft Circuit.size_seqLeft
  output_alloc ops_alloc size_alloc
  output_allocN ops_allocN size_allocN
  output_enforce ops_enforce size_enforce
  output_fail ops_fail size_fail
  guard_true guard_false
  output_scope ops_scope size_scope
  output_materialize ops_materialize size_materialize
  Circuit.output_forList Circuit.ops_forList_nil Circuit.ops_forList_cons
  Circuit.output_forVec Circuit.ops_forVec
  Circuit.output_forFin Circuit.ops_forFin
  Circuit.output_mapList_nil Circuit.ops_mapList_nil
  Circuit.output_mapList_cons Circuit.ops_mapList_cons
  Circuit.ops_mapVec Circuit.toList_output_mapVec
  Circuit.output_foldList_nil Circuit.ops_foldList_nil
  Circuit.output_foldList_cons Circuit.ops_foldList_cons
  Circuit.output_foldVec Circuit.ops_foldVec
  Circuit.output_foldFin Circuit.ops_foldFin
  evalShape_single evalShape_const evalShape_unit evalShape_both
  evalShape_vec evalShape_vec_get evalShape_vec_ofFn
  evalShape_listOf evalShape_arrayOf
  Spec.ofFun_pre Spec.ofFun_advice Spec.ofFun_post
  AssertSpec.ofProp_pre AssertSpec.ofProp_advice AssertSpec.ofProp_prop
  AssertSpec.toSpec_pre AssertSpec.toSpec_advice AssertSpec.toSpec_post
  FieldModel.primeField_modulus FieldModel.primeField_toNat
  and_true true_and false_and and_false and_assoc Nat.add_zero Nat.zero_add
  Bool.false_eq_true Bool.true_eq_false Bool.and_true Bool.true_and Bool.and_false Bool.false_and
  ite_true ite_false dite_true dite_false
  Vector.getElem_ofFn Fin.val_mk

attribute [lurk_circuit low] evalShape_vecOf

/-- Evaluate a `Pair` (`Both Single Single`) of wires under `evalShape`, matching even when Lean
prints the pair type as `Lin F × Lin F`. -/
@[lurk_circuit] theorem evalShape_pair {F : Type} [PrimeField F] (env : Env F)
    (a b : Lin F) :
    evalShape (In := Both Single Single) env (a, b) = (a.eval env, b.eval env) := rfl

/-! ## Additional circuit simplification lemmas -/

section SimpLemmas

variable {F H α β : Type}

/-- Desugared `do`-block bind (`Bind.bind`) rewrites via `Circuit.ops_bind`. -/
@[lurk_circuit] theorem Circuit.ops_bind_eq (c : Circuit F H α) (f : α → Circuit F H β) (n : Nat) :
    (Bind.bind c f).ops n = c.ops n ++ (f (c.output n)).ops (n + c.size n) :=
  Circuit.ops_bind n c f

@[lurk_circuit] theorem Circuit.output_bind_eq (c : Circuit F H α) (f : α → Circuit F H β)
    (n : Nat) :
    (Bind.bind c f).output n = (f (c.output n)).output (n + c.size n) :=
  Circuit.output_bind n c f

@[lurk_circuit] theorem Circuit.size_bind_eq (c : Circuit F H α) (f : α → Circuit F H β)
    (n : Nat) :
    (Bind.bind c f).size n = c.size n + (f (c.output n)).size (n + c.size n) :=
  Circuit.size_bind n c f

/-- `SeqRight.seqRight` (an unbound statement `c; d` in `do`-notation) rewrites via `bind`. -/
@[lurk_circuit] theorem Circuit.ops_seqRight (c : Circuit F H α) (d : Unit → Circuit F H β)
    (n : Nat) :
    (SeqRight.seqRight c d).ops n = c.ops n ++ (d ()).ops (n + c.size n) :=
  Circuit.ops_bind n c (fun _ => d ())

@[lurk_circuit] theorem Circuit.output_seqRight (c : Circuit F H α) (d : Unit → Circuit F H β)
    (n : Nat) :
    (SeqRight.seqRight c d).output n = (d ()).output (n + c.size n) :=
  Circuit.output_bind n c (fun _ => d ())

@[lurk_circuit] theorem Circuit.size_seqRight (c : Circuit F H α) (d : Unit → Circuit F H β)
    (n : Nat) :
    (SeqRight.seqRight c d).size n = c.size n + (d ()).size (n + c.size n) :=
  Circuit.size_bind n c (fun _ => d ())

/-- Unfold `Pure.pure` when `do`-notation emits `Pure.pure` directly. -/
@[lurk_circuit] theorem Circuit.ops_pure_eq (a : α) (n : Nat) :
    (Pure.pure a : Circuit F H α).ops n = [] := Circuit.ops_pure n a

@[lurk_circuit] theorem Circuit.output_pure_eq (a : α) (n : Nat) :
    (Pure.pure a : Circuit F H α).output n = a := Circuit.output_pure n a

@[lurk_circuit] theorem Circuit.size_pure_eq (a : α) (n : Nat) :
    (Pure.pure a : Circuit F H α).size n = 0 := Circuit.size_pure n a

/-- Direct `Honest` and `ConstraintsHold` reductions for `Bind.bind` and `SeqRight.seqRight`
so `Honest` and `ConstraintsHold` always agree on `n + c.size n` without unfolding `Circuit.size`. -/
@[lurk_circuit] theorem Circuit.constraintsHold_bind_eq [PrimeField F] (env : Env F)
    (c : Circuit F H α) (f : α → Circuit F H β) (n : Nat) :
    ConstraintsHold env ((Bind.bind c f).ops n) ↔
      ConstraintsHold env (c.ops n) ∧ ConstraintsHold env ((f (c.output n)).ops (n + c.size n)) :=
  Circuit.constraintsHold_bind n env c f

@[lurk_circuit] theorem Circuit.honest_bind_eq (h : H) (env : Env F)
    (c : Circuit F H α) (f : α → Circuit F H β) (n : Nat) :
    Honest h env n ((Bind.bind c f).ops n) ↔
      Honest h env n (c.ops n) ∧ Honest h env (n + c.size n) ((f (c.output n)).ops (n + c.size n)) :=
  Circuit.honest_bind n h env c f

@[lurk_circuit] theorem Circuit.constraintsHold_seqRight [PrimeField F] (env : Env F)
    (c : Circuit F H α) (d : Unit → Circuit F H β) (n : Nat) :
    ConstraintsHold env ((SeqRight.seqRight c d).ops n) ↔
      ConstraintsHold env (c.ops n) ∧ ConstraintsHold env ((d ()).ops (n + c.size n)) :=
  Circuit.constraintsHold_bind n env c (fun _ => d ())

@[lurk_circuit] theorem Circuit.honest_seqRight (h : H) (env : Env F)
    (c : Circuit F H α) (d : Unit → Circuit F H β) (n : Nat) :
    Honest h env n ((SeqRight.seqRight c d).ops n) ↔
      Honest h env n (c.ops n) ∧ Honest h env (n + c.size n) ((d ()).ops (n + c.size n)) :=
  Circuit.honest_bind n h env c (fun _ => d ())

/-- Direct `ConstraintsHold` and `Honest` reductions through `scope`. -/
theorem constraintsHold_scope [PrimeField F] (env : Env F) (s : String) (c : Circuit F H α)
    (n : Nat) :
    ConstraintsHold env ((scope s c).ops n) ↔ ConstraintsHold env (c.ops n) := by
  simp [ops_scope]

theorem honest_scope (h : H) (env : Env F) (n : Nat) (s : String) (c : Circuit F H α) :
    Honest h env n ((scope s c).ops n) ↔ Honest h env n (c.ops n) := by
  simp [ops_scope]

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

/-- Two boolean field elements whose sum is also boolean have zero product (provided `(2 : F) ≠ 0`,
which rules out `1 + 1 = 0` in characteristic 2). -/
@[grind →] theorem isBool_mul_zero_of_sum_isBool {a b : F}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hs : a + b = 0 ∨ a + b = 1)
    (h2 : (2 : F) ≠ 0) : a * b = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp
  · simp
  · simp
  · rcases hs with h0 | h1
    · exfalso
      apply h2
      rw [← one_add_one_eq_two]
      exact h0
    · exfalso
      simp at h1

/-- Two boolean field elements whose sum is `1` have zero product (holds in every field,
including characteristic 2). -/
@[grind →] theorem isBool_mul_zero_of_sum_eq_one {a b : F}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hs : a + b = 1) : a * b = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp
  · simp
  · simp
  · exfalso
    simp at hs

end FieldHelpers

end Lurk

end

public meta section

namespace Lurk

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

end Tactics

end Lurk
