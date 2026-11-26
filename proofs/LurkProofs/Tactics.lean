module

public meta import Lean
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import LurkProofs.Field
public import LurkProofs.Shape
public import LurkProofs.CircuitWP
public import LurkProofs.Tactics.Loops
public import LurkProofs.Tactics.Causality
public import LurkProofs.Tactics.Sym
public import Lurk.Circuit.Spec

/-!
# Proof automation for Lurk circuits

This module populates the `@[lurk_circuit]` simp set (declared in `LurkProofs.Field`) and provides
opening, splitting, compositional stepping, and closing tactics plus field/circuit helper lemmas
for gadget verification (docs/TODO.md, C1 & C2):

## Tactics
- `circuit_simp [defs...]` (and `at ...`): simplify using `@[lurk_circuit]` plus listed defs,
  without invoking the global simp set.
- `circuit_sound [defs...]`: open a `Sound`, `Spec.Sound`, or `AssertSpec.Sound` goal
  (`n env x hpre hc`) and simplify with `@[lurk_circuit]` plus listed defs.
- `circuit_complete [defs...]`: open a `Complete` / `Spec.Complete` goal (`n h env x hpre hadv hh`)
  or an `AssertSpec.Complete` goal (`n h env x hpre hprop hadv hh`) and simplify.
- `circuit_implements [defs...]`: split an `Implements` / `Spec.Implements` /
  `AssertSpec.Implements` goal into `Sound` + `Complete` and open both.
- `circuit_grind [defs...]`: simplify with `@[lurk_circuit]` at all hypotheses and goal, then
  invoke `grind`.
- `circuit_sound! [defs...]` / `circuit_complete! [defs...]` / `circuit_implements! [defs...]`:
  open, simplify, and close via `grind`.
- `circuit_split`: recursively split `And` hypotheses in context and unpack small concrete
  `allocN` universal hypotheses (`∀ i < k, env.aux (n + i) = ...`, `k ≤ 16`) into per-index
  equations simplified with `@[lurk_circuit]`.
- `circuit_use t [with defs...]`: automatically find the matching `ConstraintsHold` or `Honest`
  hypothesis for a child theorem `t` (`Sound`, `Complete`, `Implements`, or `AssertSpec.*`),
  handling implicit `{F H}`, tuple-shaped (`Both`) inputs, and allocation offsets automatically,
  auto-discharging trivial/grindable `pre`/`prop`/`advice`, and introducing the child's
  postcondition (and `ConstraintsHold` for `Implements` on `Honest`).
- `circuit_step t [with defs...]`: step through the head of an unflattened `do`-block
  (`child x >>= f` or `child x; f`) using `t` (`Sound`, `Implements`, or `AssertSpec.*`),
  generalizing the child's output wire and allocation offset `n + size` so offset arithmetic
  never accumulates.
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

/-- Direct `ConstraintsHold` and `Honest` reductions through `scope` (handy for non-flattening
stepping proofs). -/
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

/-- Conditional selection constraint equation for boolean `c`. -/
theorem select_eq_of_constraint {c a b r : F} (hc : c = 0 ∨ c = 1)
    (heq : c * (a - b) = r - b) : r = if c = 0 then b else a := by
  rcases hc with rfl | rfl
  · simp only [zero_mul, ↓reduceIte] at heq ⊢
    exact sub_eq_zero.mp heq.symm
  · simp only [one_mul, one_ne_zero, ↓reduceIte] at heq ⊢
    linear_combination -heq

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

/-! ## Composition & offset-free `bind` stepping helpers -/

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

/-- From an `Implements` witness and `Honest` for a child gadget, obtain BOTH that its constraints
hold AND that its postcondition holds on its output. -/
theorem Implements.ofHonest [Shape Out] {main : In (Lin F) → Circuit F H (Out (Lin F))}
    {S : Spec F H In Out} (hi : Implements main S)
    {n : Nat} {h : H} {env : Env F} {x : In (Lin F)}
    (hpre : S.pre (evalShape env x)) (hadv : S.advice h (evalShape env x))
    (hh : Honest h env n ((main x).ops n)) :
    ConstraintsHold env ((main x).ops n) ∧
      S.post (evalShape env x) (evalShape env ((main x).output n)) :=
  let hc := hi.complete n h env x hpre hadv hh
  ⟨hc, hi.sound n env x hpre hc⟩

/-- Step through `let out ← main x; f out` in a `Sound` proof using `hs : Sound main S`,
generalizing `out` and the next allocation offset `m := n + (main x).size n`. -/
theorem bind_sound_step [Shape Out] {main : In (Lin F) → Circuit F H (Out (Lin F))}
    {S : Spec F H In Out}
    (hs : Sound main S)
    {β : Type} {f : Out (Lin F) → Circuit F H β} {P : β → Prop}
    {n : Nat} {env : Env F} {x : In (Lin F)}
    (hc : ConstraintsHold env ((main x >>= f).ops n))
    (hpre : S.pre (evalShape env x))
    (hcont : ∀ (out : Out (Lin F)) (m : Nat),
      S.post (evalShape env x) (evalShape env out) →
      ConstraintsHold env ((f out).ops m) →
      P ((f out).output m)) :
    P ((main x >>= f).output n) := by
  simp only [Circuit.ops_bind, constraintsHold_append, Circuit.output_bind] at hc ⊢
  exact hcont ((main x).output n) (n + (main x).size n) (hs n env x hpre hc.1) hc.2

/-- Step through `let out ← main x; f out` in a `Complete` proof using `hi : Implements main S`,
proving the child's constraints, deriving its postcondition, and generalizing `out` and `m`. -/
theorem bind_complete_step [Shape Out] {main : In (Lin F) → Circuit F H (Out (Lin F))}
    {S : Spec F H In Out}
    (hi : Implements main S)
    {β : Type} {f : Out (Lin F) → Circuit F H β}
    {n : Nat} {h : H} {env : Env F} {x : In (Lin F)}
    (hh : Honest h env n ((main x >>= f).ops n))
    (hpre : S.pre (evalShape env x))
    (hadv : S.advice h (evalShape env x))
    (hcont : ∀ (out : Out (Lin F)) (m : Nat),
      S.post (evalShape env x) (evalShape env out) →
      Honest h env m ((f out).ops m) →
      ConstraintsHold env ((f out).ops m)) :
    ConstraintsHold env ((main x >>= f).ops n) := by
  simp only [Circuit.ops_bind, constraintsHold_append, honest_append,
    Circuit.allocCount_ops] at hh ⊢
  have hc1 := hi.complete n h env x hpre hadv hh.1
  have hpost := hi.sound n env x hpre hc1
  exact ⟨hc1, hcont ((main x).output n) (n + (main x).size n) hpost hh.2⟩

/-- Step through an unbound statement `main x; d ()` (`SeqRight`) in a `Sound` proof. -/
theorem seqRight_sound_step [Shape Out] {main : In (Lin F) → Circuit F H (Out (Lin F))}
    {S : Spec F H In Out}
    (hs : Sound main S)
    {β : Type} {d : Unit → Circuit F H β} {P : β → Prop}
    {n : Nat} {env : Env F} {x : In (Lin F)}
    (hc : ConstraintsHold env ((SeqRight.seqRight (main x) d).ops n))
    (hpre : S.pre (evalShape env x))
    (hcont : ∀ (out : Out (Lin F)) (m : Nat),
      S.post (evalShape env x) (evalShape env out) →
      ConstraintsHold env ((d ()).ops m) →
      P ((d ()).output m)) :
    P ((SeqRight.seqRight (main x) d).output n) := by
  simp only [Circuit.ops_seqRight, constraintsHold_append, Circuit.output_seqRight] at hc ⊢
  exact hcont ((main x).output n) (n + (main x).size n) (hs n env x hpre hc.1) hc.2

/-- Step through an unbound statement `main x; d ()` (`SeqRight`) in a `Complete` proof. -/
theorem seqRight_complete_step [Shape Out] {main : In (Lin F) → Circuit F H (Out (Lin F))}
    {S : Spec F H In Out}
    (hi : Implements main S)
    {β : Type} {d : Unit → Circuit F H β}
    {n : Nat} {h : H} {env : Env F} {x : In (Lin F)}
    (hh : Honest h env n ((SeqRight.seqRight (main x) d).ops n))
    (hpre : S.pre (evalShape env x))
    (hadv : S.advice h (evalShape env x))
    (hcont : ∀ (out : Out (Lin F)) (m : Nat),
      S.post (evalShape env x) (evalShape env out) →
      Honest h env m ((d ()).ops m) →
      ConstraintsHold env ((d ()).ops m)) :
    ConstraintsHold env ((SeqRight.seqRight (main x) d).ops n) := by
  simp only [Circuit.ops_seqRight, constraintsHold_append, honest_append,
    Circuit.allocCount_ops] at hh ⊢
  have hc1 := hi.complete n h env x hpre hadv hh.1
  have hpost := hi.sound n env x hpre hc1
  exact ⟨hc1, hcont ((main x).output n) (n + (main x).size n) hpost hh.2⟩

/-- Step through an assertion statement `let _ ← main x; f ()` (`Bind.bind`) in a `Sound` proof
using `AssertSpec.Sound`. -/
theorem bind_assert_sound_step {main : In (Lin F) → Circuit F H Unit} {S : AssertSpec F H In}
    (hs : S.Sound main)
    {β : Type} {f : Unit → Circuit F H β} {P : β → Prop}
    {n : Nat} {env : Env F} {x : In (Lin F)}
    (hc : ConstraintsHold env ((main x >>= f).ops n))
    (hpre : S.pre (evalShape env x))
    (hcont : ∀ (m : Nat),
      S.prop (evalShape env x) →
      ConstraintsHold env ((f ()).ops m) →
      P ((f ()).output m)) :
    P ((main x >>= f).output n) := by
  simp only [Circuit.ops_bind, constraintsHold_append, Circuit.output_bind] at hc ⊢
  exact hcont (n + (main x).size n) (hs n env x hpre hc.1) hc.2

/-- Step through an assertion statement `let _ ← main x; f ()` (`Bind.bind`) in a `Complete` proof
using `AssertSpec.Complete`. -/
theorem bind_assert_complete_step {main : In (Lin F) → Circuit F H Unit}
    {S : AssertSpec F H In}
    (hcThm : S.Complete main)
    {β : Type} {f : Unit → Circuit F H β}
    {n : Nat} {h : H} {env : Env F} {x : In (Lin F)}
    (hh : Honest h env n ((main x >>= f).ops n))
    (hpre : S.pre (evalShape env x))
    (hprop : S.prop (evalShape env x))
    (hadv : S.advice h (evalShape env x))
    (hcont : ∀ (m : Nat),
      Honest h env m ((f ()).ops m) →
      ConstraintsHold env ((f ()).ops m)) :
    ConstraintsHold env ((main x >>= f).ops n) := by
  simp only [Circuit.ops_bind, constraintsHold_append, honest_append,
    Circuit.allocCount_ops] at hh ⊢
  exact ⟨hcThm n h env x hpre hprop hadv hh.1, hcont (n + (main x).size n) hh.2⟩

/-- Step through an assertion statement `main x; d ()` (`SeqRight`) in a `Sound` proof using
`AssertSpec.Sound`. -/
theorem seqRight_assert_sound_step {main : In (Lin F) → Circuit F H Unit} {S : AssertSpec F H In}
    (hs : S.Sound main)
    {β : Type} {d : Unit → Circuit F H β} {P : β → Prop}
    {n : Nat} {env : Env F} {x : In (Lin F)}
    (hc : ConstraintsHold env ((SeqRight.seqRight (main x) d).ops n))
    (hpre : S.pre (evalShape env x))
    (hcont : ∀ (m : Nat),
      S.prop (evalShape env x) →
      ConstraintsHold env ((d ()).ops m) →
      P ((d ()).output m)) :
    P ((SeqRight.seqRight (main x) d).output n) := by
  simp only [Circuit.ops_seqRight, constraintsHold_append, Circuit.output_seqRight] at hc ⊢
  exact hcont (n + (main x).size n) (hs n env x hpre hc.1) hc.2

/-- Step through an assertion statement `main x; d ()` (`SeqRight`) in a `Complete` proof using
`AssertSpec.Complete`. -/
theorem seqRight_assert_complete_step {main : In (Lin F) → Circuit F H Unit}
    {S : AssertSpec F H In}
    (hcThm : S.Complete main)
    {β : Type} {d : Unit → Circuit F H β}
    {n : Nat} {h : H} {env : Env F} {x : In (Lin F)}
    (hh : Honest h env n ((SeqRight.seqRight (main x) d).ops n))
    (hpre : S.pre (evalShape env x))
    (hprop : S.prop (evalShape env x))
    (hadv : S.advice h (evalShape env x))
    (hcont : ∀ (m : Nat),
      Honest h env m ((d ()).ops m) →
      ConstraintsHold env ((d ()).ops m)) :
    ConstraintsHold env ((SeqRight.seqRight (main x) d).ops n) := by
  simp only [Circuit.ops_seqRight, constraintsHold_append, honest_append,
    Circuit.allocCount_ops] at hh ⊢
  exact ⟨hcThm n h env x hpre hprop hadv hh.1, hcont (n + (main x).size n) hh.2⟩

/-- Step through `let y ← alloc gen; f y` in a `Sound` proof without accumulating offsets. -/
theorem bind_alloc_sound {gen : H → Env F → F} {β : Type}
    {f : Lin F → Circuit F H β} {P : β → Prop}
    {n : Nat} {env : Env F}
    (hc : ConstraintsHold env ((alloc gen >>= f).ops n))
    (hcont : ∀ (y : Lin F) (m : Nat),
      ConstraintsHold env ((f y).ops m) → P ((f y).output m)) :
    P ((alloc gen >>= f).output n) := by
  simp only [Circuit.ops_bind, ops_alloc, constraintsHold_append, constraintsHold_alloc,
    constraintsHold_nil, true_and, Circuit.output_bind, output_alloc, size_alloc] at hc ⊢
  exact hcont (.var (.aux n)) (n + 1) hc

/-- Step through `let y ← alloc gen; f y` in a `Complete` proof, giving `y.eval env = gen h env`
directly on the abstract wire `y`. -/
theorem bind_alloc_complete {gen : H → Env F → F} {β : Type}
    {f : Lin F → Circuit F H β}
    {n : Nat} {h : H} {env : Env F}
    (hh : Honest h env n ((alloc gen >>= f).ops n))
    (hcont : ∀ (y : Lin F) (m : Nat),
      y.eval env = gen h env →
      Honest h env m ((f y).ops m) →
      ConstraintsHold env ((f y).ops m)) :
    ConstraintsHold env ((alloc gen >>= f).ops n) := by
  simp only [Circuit.ops_bind, ops_alloc, constraintsHold_append, constraintsHold_alloc,
    constraintsHold_nil, true_and, honest_append, honest_alloc, honest_nil, and_true,
    allocCount_cons, Op.allocCount_alloc, allocCount_nil, Nat.add_zero,
    output_alloc, size_alloc] at hh ⊢
  exact hcont (.var (.aux n)) (n + 1) hh.1 hh.2

/-- Step through `enforce a b c l; d ()` in a `Sound` proof. -/
theorem seqRight_enforce_sound {a b c : Lin F} {l : String} {β : Type}
    {d : Unit → Circuit F H β} {P : β → Prop}
    {n : Nat} {env : Env F}
    (hc : ConstraintsHold env ((SeqRight.seqRight (enforce a b c l) d).ops n))
    (hcont : a.eval env * b.eval env = c.eval env →
      ConstraintsHold env ((d ()).ops n) → P ((d ()).output n)) :
    P ((SeqRight.seqRight (enforce a b c l) d).output n) := by
  simp only [Circuit.ops_seqRight, ops_enforce, constraintsHold_append, constraintsHold_enforce,
    constraintsHold_nil, and_true, Circuit.output_seqRight, size_enforce, Nat.add_zero] at hc ⊢
  exact hcont hc.1 hc.2

/-- Step through `enforce a b c l; d ()` in a `Complete` proof. -/
theorem seqRight_enforce_complete {a b c : Lin F} {l : String} {β : Type}
    {d : Unit → Circuit F H β}
    {n : Nat} {h : H} {env : Env F}
    (hh : Honest h env n ((SeqRight.seqRight (enforce a b c l) d).ops n))
    (heq : a.eval env * b.eval env = c.eval env)
    (hcont : Honest h env n ((d ()).ops n) → ConstraintsHold env ((d ()).ops n)) :
    ConstraintsHold env ((SeqRight.seqRight (enforce a b c l) d).ops n) := by
  simp only [Circuit.ops_seqRight, ops_enforce, constraintsHold_append, constraintsHold_enforce,
    constraintsHold_nil, and_true, honest_append, honest_enforce, honest_nil, true_and,
    allocCount_cons, Op.allocCount_enforce, allocCount_nil, size_enforce, Nat.add_zero] at hh ⊢
  exact ⟨heq, hcont hh⟩

end Composition

end Lurk

end

public meta section

namespace Lurk

/-! ## Meta tactic helpers (`circuit_split`, `circuit_use`, `circuit_step`, smart openers) -/

namespace TacticMeta

open Lean Meta Elab Tactic

/-- Array of parsed `simp` arguments (lemmas, erasures, or `*`). -/
abbrev SimpArgArray :=
  TSyntaxArray [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase,
    ``Lean.Parser.Tactic.simpLemma]

/-- Recursively split a metavariable of `Prod` type into `Prod.mk ?a ?b` so that tuple-uncurried
gadgets like `fun xy => mul xy.1 xy.2` reduce to first-order `mul ?a ?b` before `isDefEq`. -/
partial def etaExpandProdMVar (e : Expr) : MetaM Unit := do
  let e ← instantiateMVars e
  if !e.isMVar then return
  let mvarId := e.mvarId!
  let ty ← whnfR (← mvarId.getType)
  if ty.isAppOfArity ``Prod 2 then
    let a ← mkFreshExprMVar (some ty.appFn!.appArg!)
    let b ← mkFreshExprMVar (some ty.appArg!)
    let pair ← mkAppM ``Prod.mk #[a, b]
    mvarId.assign pair
    etaExpandProdMVar a
    etaExpandProdMVar b

set_option hygiene false in
/-- Attempt to close a side-condition metavariable (`pre`, `prop`, or `advice`) using
`lurk_circuit` simplification + `trivial` / `assumption` / `grind`. Returns `true` if closed. -/
def tryDischargeSideGoal (mvarId : MVarId) (extraArgs : SimpArgArray) : TacticM Bool := do
  let saved ← saveState
  try
    let goals ← Tactic.run mvarId do
      if extraArgs.isEmpty then
        evalTactic (← `(tactic| (try simp only [lurk_circuit] at *); all_goals (first | exact True.intro | trivial | assumption | grind)))
      else
        evalTactic (← `(tactic| (try simp only [lurk_circuit, $[$extraArgs],*] at *); all_goals (first | exact True.intro | trivial | assumption | grind)))
    if goals.isEmpty then
      return true
    else
      restoreState saved
      return false
  catch _ =>
    restoreState saved
    return false

/-- Extract a concrete `Nat` literal from an expression if `1 ≤ k ≤ maxVal`. -/
def getSmallNatLit? (e : Expr) (maxVal : Nat := 16) : MetaM (Option Nat) := do
  match ← getNatValue? e with
  | some k => if 1 ≤ k && k ≤ maxVal then return some k else return none
  | none => return none

/-- Check if `ltTy` is `iFVar < k` (as `LT.lt` or `Nat.lt`) for a small numeral `1 ≤ k ≤ 16`. -/
def matchVarLtSmallNat? (iFVar : Expr) (ltTy : Expr) : MetaM (Option Nat) := do
  let e := ltTy.consumeMData
  if e.isAppOfArity ``LT.lt 4 && e.appFn!.appArg! == iFVar then
    return ← getSmallNatLit? e.appArg!
  if e.isAppOfArity ``Nat.lt 2 && e.appFn!.appArg! == iFVar then
    return ← getSmallNatLit? e.appArg!
  return none

set_option hygiene false in
/-- Unpack small concrete `allocN` universal hypotheses `∀ i (hi : i < k), ...` (with `1 ≤ k ≤ 16`)
in the current goal into per-index hypotheses simplified with `@[lurk_circuit]`. -/
def unpackSmallAllocN : TacticM Unit := do
  let goal ← getMainGoal
  let lctx ← goal.withContext getLCtx
  let mut targets : Array (FVarId × Name × Nat) := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let foundK? ← goal.withContext do
      forallTelescope ldecl.type fun xs _ => do
        if xs.size < 2 then return none
        let dom0 ← whnf (← inferType xs[0]!)
        if !dom0.isConstOf ``Nat then return none
        let dom1 ← inferType xs[1]!
        matchVarLtSmallNat? xs[0]! dom1
    if let some k := foundK? then
      targets := targets.push (ldecl.fvarId, ldecl.userName, k)
  for (fvarId, baseName, k) in targets do
    let cleanBase := baseName.eraseMacroScopes
    for j in List.range k do
      let g ← getMainGoal
      let hypName := Name.mkSimple s!"{cleanBase}_{j}"
      let (newGoal, newFVar) ← g.withContext do
        let hExpr := Expr.fvar fvarId
        let jExpr := mkNatLit j
        let ltProp ← mkAppM ``LT.lt #[jExpr, mkNatLit k]
        let ltProof ← mkDecideProof ltProp
        let val := mkApp2 hExpr jExpr ltProof
        let valTy ← inferType val
        let g' ← g.assert hypName valTy val
        let (fv, g'') ← g'.intro1P
        return (g'', fv)
      replaceMainGoal [newGoal]
      let hIdent := mkIdent (← (← getMainGoal).withContext (newFVar.getUserName))
      try
        evalTactic (← `(tactic| simp only [lurk_circuit, Vector.getElem_mk, List.getElem_toArray,
          List.getElem_cons_zero, List.getElem_cons_succ] at $hIdent:ident))
      catch _ => pure ()

/-- Recursively split all `And` hypotheses in the local context. -/
partial def splitAndHyps : TacticM Unit := do
  let goal ← getMainGoal
  let found? ← goal.withContext do
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let ty ← whnfR ldecl.type
      if ty.isAppOfArity ``And 2 then
        return some ldecl.fvarId
    return none
  if let some fvarId := found? then
    let subgoals ← goal.cases fvarId
    replaceMainGoal (subgoals.toList.map (·.mvarId))
    splitAndHyps

/-- Kind of specification theorem recognized by `circuit_use` and `circuit_step`. -/
inductive SpecThmKind where
  | implements
  | sound
  | complete
  | assertImplements
  | assertSound
  | assertComplete

/-- Recognize a specification head without unfolding `Sound`/`Complete`/`AssertSpec.Sound`/`Complete`. -/
def matchSpecHead? (ty : Expr) : MetaM (Option (SpecThmKind × Expr)) := do
  let ty ← whnfR ty
  if ty.isAppOf ``Lurk.Implements then
    let args := ty.getAppArgs
    return some (.implements, args[args.size - 2]!)
  if ty.isAppOf ``Lurk.Sound then
    let args := ty.getAppArgs
    return some (.sound, args[args.size - 2]!)
  if ty.isAppOf ``Lurk.Complete then
    let args := ty.getAppArgs
    return some (.complete, args[args.size - 2]!)
  if ty.isAppOf ``Lurk.AssertSpec.Implements then
    let args := ty.getAppArgs
    return some (.assertImplements, args[args.size - 1]!)
  if ty.isAppOf ``Lurk.AssertSpec.Sound then
    let args := ty.getAppArgs
    return some (.assertSound, args[args.size - 1]!)
  if ty.isAppOf ``Lurk.AssertSpec.Complete then
    let args := ty.getAppArgs
    return some (.assertComplete, args[args.size - 1]!)
  return none

/-- Elaborate a spec theorem term `tStx` while postponing unresolved typeclasses (such as
`FieldModel ?F`) until unification against the goal determines `F` and `H`. Stops instantiating
`∀` binders as soon as a `Sound`/`Complete`/`Implements`/`AssertSpec.*` head is reached. -/
def inspectSpecThm (tStx : Term) : TacticM (SpecThmKind × Expr × Expr) := do
  let e ← Term.elabTerm tStx none
  let mut curE := e
  let mut curTy ← inferType e
  for _ in List.range 32 do
    if let some (kind, main) ← matchSpecHead? curTy then
      return (kind, curE, main)
    let tyR ← whnfR curTy
    match tyR with
    | .forallE _ dom body _ =>
      let mv ← mkFreshExprMVar (some dom)
      curE := mkApp curE mv
      curTy := body.instantiate1 mv
    | _ => break
  throwError "expected a `Sound`, `Complete`, `Implements`, or `AssertSpec.*` theorem, got:{indentExpr curTy}"

/-- Extract `(env, circuitExpr, idxExpr)` from `ConstraintsHold env (Circuit.ops circuitExpr idxExpr)`
without unfolding `ConstraintsHold` or `Circuit.ops`. -/
def matchConstraintsHoldOps? (ty : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let ty ← whnfR (← instantiateMVars ty)
  if !ty.isAppOf ``Lurk.ConstraintsHold then return none
  let args := ty.getAppArgs
  if args.size < 2 then return none
  let env := args[args.size - 2]!
  let ops := args[args.size - 1]!
  let ops ← whnfR (← instantiateMVars ops)
  if !ops.isAppOf ``Lurk.Circuit.ops then return none
  let opsArgs := ops.getAppArgs
  if opsArgs.size < 2 then return none
  return some (env, opsArgs[opsArgs.size - 2]!, opsArgs[opsArgs.size - 1]!)

/-- Extract `(h, env, idxExpr, circuitExpr)` from `Honest h env n (Circuit.ops circuitExpr n)`
without unfolding `Honest` or `Circuit.ops`. -/
def matchHonestOps? (ty : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let ty ← whnfR (← instantiateMVars ty)
  if !ty.isAppOf ``Lurk.Honest then return none
  let args := ty.getAppArgs
  if args.size < 4 then return none
  let h := args[args.size - 4]!
  let env := args[args.size - 3]!
  let n := args[args.size - 2]!
  let ops := args[args.size - 1]!
  let ops ← whnfR (← instantiateMVars ops)
  if !ops.isAppOf ``Lurk.Circuit.ops then return none
  let opsArgs := ops.getAppArgs
  if opsArgs.size < 2 then return none
  return some (h, env, n, opsArgs[opsArgs.size - 2]!)

/-- Extract `(isBind, headCircuit, contFn)` from `Bind.bind c f`, `Circuit.bind c f`, or
`SeqRight.seqRight c d` without unfolding `Circuit.bind` (beta-reducing leading redexes first). -/
def matchBindOrSeqRight? (c : Expr) : MetaM (Option (Bool × Expr × Expr)) := do
  let c := (← instantiateMVars c).consumeMData.headBeta.consumeMData
  if c.isAppOf ``Bind.bind || c.isAppOf ``Lurk.Circuit.bind then
    let args := c.getAppArgs
    if args.size ≥ 2 then
      return some (true, args[args.size - 2]!, args[args.size - 1]!)
  if c.isAppOf ``SeqRight.seqRight then
    let args := c.getAppArgs
    if args.size ≥ 2 then
      return some (false, args[args.size - 2]!, args[args.size - 1]!)
  let c' ← whnfR c
  if c'.isAppOf ``Lurk.Circuit.bind then
    let args := c'.getAppArgs
    if args.size ≥ 2 then
      return some (true, args[args.size - 2]!, args[args.size - 1]!)
  return none

/-- Unify the `{F}` and `{H}` parameters of a spec theorem `eApp` with those of `envExpr`
(`Env F`) and `circExpr` (`Circuit F H α`) and synthesize postponed typeclasses (such as
`[FieldModel F]`) BEFORE calling `mkAppM` on `Sound.apply` / `Implements.ofHonest` / `bind_*_step`. -/
def unifySpecFH (eApp envExpr circExpr : Expr) : TermElabM Bool := do
  let envTy ← whnfR (← inferType envExpr)
  if !envTy.isAppOfArity ``Lurk.Env 1 then return true
  let fTarget := envTy.appArg!
  let circTy ← whnfR (← inferType circExpr)
  let hTarget? : Option Expr :=
    if circTy.isAppOf ``Lurk.Circuit && circTy.getAppNumArgs ≥ 2 then
      some circTy.getAppArgs[1]!
    else none
  let thmTy ← whnfR (← inferType eApp)
  let args := thmTy.getAppArgs
  if args.size ≥ 2 then
    if !(← isDefEq args[0]! fTarget) then return false
    if let some hTarget := hTarget? then
      if !(← isDefEq args[1]! hTarget) then return false
  try Term.synthesizeSyntheticMVars (postpone := .yes) catch _ => pure ()
  return true

/-- Unify `main xMVar` with `circExpr`, trying `Prod`-eta expansion on `xMVar` if needed. -/
def unifyMainApp (main xMVar circExpr : Expr) : MetaM Bool := do
  if ← isDefEq (mkApp main xMVar) circExpr then
    return true
  etaExpandProdMVar xMVar
  isDefEq (mkApp main xMVar) circExpr

set_option hygiene false in
/-- Simplify a named hypothesis with `@[lurk_circuit]` plus optional extra args. -/
def simpHypWith (fvarId : FVarId) (extraArgs : SimpArgArray) : TacticM Unit := do
  let hIdent := mkIdent (← (← getMainGoal).withContext (fvarId.getUserName))
  try
    if extraArgs.isEmpty then
      evalTactic (← `(tactic| simp only [lurk_circuit] at $hIdent:ident))
    else
      evalTactic (← `(tactic| simp only [lurk_circuit, $[$extraArgs],*] at $hIdent:ident))
  catch _ => pure ()

/-- Run `circuit_use t [with defs...]`. -/
def runCircuitUse (tStx : Term) (extraArgs : SimpArgArray) : TacticM Unit := do
  splitAndHyps
  let goal ← getMainGoal
  goal.withContext do
    let (kind, eApp, main) ← inspectSpecThm tStx
    let lctx ← getLCtx
    -- Pass 1: try matching `Honest` hypotheses for `Implements` / `Complete` / `AssertSpec.*`
    if kind matches .implements | .complete | .assertImplements | .assertComplete then
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        let some (hExpr, envExpr, nExpr, circExpr) ← matchHonestOps? ldecl.type | continue
        let saved ← saveState
        let matched ← try
          if !(← unifySpecFH eApp envExpr circExpr) then restoreState saved; continue
          let baseApp ← match kind with
            | .implements => mkAppM ``Lurk.Implements.ofHonest #[eApp]
            | .complete => mkAppM ``Lurk.Complete.apply #[eApp]
            | .assertImplements =>
              let comp ← mkAppM ``Lurk.AssertSpec.Implements.complete #[eApp]
              mkAppM ``Lurk.AssertSpec.Complete.apply #[comp]
            | .assertComplete => mkAppM ``Lurk.AssertSpec.Complete.apply #[eApp]
            | _ => unreachable!
          let (mvars, _, _) ← forallMetaTelescopeReducing (← inferType baseApp)
          -- Arguments after `thm`:
          -- `Implements.ofHonest` / `Complete.apply`: `{n} {h} {env} {x} hpre hadv hh` (7)
          -- `AssertSpec.Complete.apply`: `{n} {h} {env} {x} hpre hprop hadv hh` (8)
          let (nMv, hMv, envMv, xMv, sideMVs, hhMv) := match kind with
            | .assertImplements | .assertComplete =>
              (mvars[0]!, mvars[1]!, mvars[2]!, mvars[3]!, #[mvars[4]!, mvars[5]!, mvars[6]!], mvars[7]!)
            | _ =>
              (mvars[0]!, mvars[1]!, mvars[2]!, mvars[3]!, #[mvars[4]!, mvars[5]!], mvars[6]!)
          if !(← isDefEq nMv nExpr) then restoreState saved; continue
          if !(← isDefEq hMv hExpr) then restoreState saved; continue
          if !(← isDefEq envMv envExpr) then restoreState saved; continue
          try Term.synthesizeSyntheticMVars (postpone := .yes) catch _ => pure ()
          if !(← unifyMainApp main xMv circExpr) then restoreState saved; continue
          if !(← isDefEq hhMv ldecl.toExpr) then restoreState saved; continue
          Term.synthesizeSyntheticMVarsNoPostponing (ignoreStuckTC := false)
          pure (some (mkAppN baseApp mvars, sideMVs.map (·.mvarId!)))
        catch _ =>
          restoreState saved; pure none
        if let some (resExpr, sideMVars) := matched then
          let mut extraGoals : List MVarId := []
          for smv in sideMVars do
            let closed ← tryDischargeSideGoal smv extraArgs
            if !closed then extraGoals := extraGoals ++ [smv]
          let resExpr ← instantiateMVars resExpr
          match kind with
          | .implements =>
            let hcExpr ← mkAppM ``And.left #[resExpr]
            let postExpr ← mkAppM ``And.right #[resExpr]
            let g1 ← goal.assert `hc_child (← inferType hcExpr) hcExpr
            let (_, g2) ← g1.intro1P
            let g3 ← g2.assert `hpost_child (← inferType postExpr) postExpr
            let (postFVar, g4) ← g3.intro1P
            replaceMainGoal (g4 :: extraGoals)
            simpHypWith postFVar extraArgs
          | _ =>
            let g1 ← goal.assert `hc_child (← inferType resExpr) resExpr
            let (_, g2) ← g1.intro1P
            replaceMainGoal (g2 :: extraGoals)
          return
    -- Pass 2: try matching `ConstraintsHold` hypotheses for `Sound` / `Implements` / `AssertSpec.*`
    if kind matches .sound | .implements | .assertSound | .assertImplements then
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        let some (envExpr, circExpr, nExpr) ← matchConstraintsHoldOps? ldecl.type | continue
        let saved ← saveState
        let matched ← try
          if !(← unifySpecFH eApp envExpr circExpr) then restoreState saved; continue
          let baseApp ← match kind with
            | .sound => mkAppM ``Lurk.Sound.apply #[eApp]
            | .implements =>
              let s ← mkAppM ``Lurk.Implements.sound #[eApp]
              mkAppM ``Lurk.Sound.apply #[s]
            | .assertSound => mkAppM ``Lurk.AssertSpec.Sound.apply #[eApp]
            | .assertImplements =>
              let s ← mkAppM ``Lurk.AssertSpec.Implements.sound #[eApp]
              mkAppM ``Lurk.AssertSpec.Sound.apply #[s]
            | _ => unreachable!
          let (mvars, _, _) ← forallMetaTelescopeReducing (← inferType baseApp)
          -- Arguments after `hs`: `{n} {env} {x} hpre hc` (5)
          let (nMv, envMv, xMv, preMv, hcMv) := (mvars[0]!, mvars[1]!, mvars[2]!, mvars[3]!, mvars[4]!)
          if !(← isDefEq nMv nExpr) then restoreState saved; continue
          if !(← isDefEq envMv envExpr) then restoreState saved; continue
          try Term.synthesizeSyntheticMVars (postpone := .yes) catch _ => pure ()
          if !(← unifyMainApp main xMv circExpr) then restoreState saved; continue
          if !(← isDefEq hcMv ldecl.toExpr) then restoreState saved; continue
          Term.synthesizeSyntheticMVarsNoPostponing (ignoreStuckTC := false)
          pure (some (mkAppN baseApp mvars, preMv.mvarId!))
        catch _ =>
          restoreState saved; pure none
        if let some (resExpr, preMVar) := matched then
          let preClosed ← tryDischargeSideGoal preMVar extraArgs
          let resExpr ← instantiateMVars resExpr
          let extraGoals := if preClosed then [] else [preMVar]
          let g1 ← goal.assert `hpost_child (← inferType resExpr) resExpr
          let (postFVar, g2) ← g1.intro1P
          replaceMainGoal (g2 :: extraGoals)
          simpHypWith postFVar extraArgs
          return
    throwError "circuit_use: no matching `Honest` or `ConstraintsHold` hypothesis found for `{tStx}`"

/-- Run `circuit_step t [with defs...]`. -/
def runCircuitStep (tStx : Term) (extraArgs : SimpArgArray) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let (kind, eApp, main) ← inspectSpecThm tStx
    let target ← goal.getType
    -- Complete mode: target is `ConstraintsHold env ((head >>= cont).ops n)`
    if let some (envExpr, circExpr, nExpr) ← matchConstraintsHoldOps? target then
      let some (isBind, headCirc, contFn) ← matchBindOrSeqRight? circExpr
        | throwError "circuit_step: goal is not a `>>=` or `;` bind; use `circuit_use` for the final call"
      let lctx ← getLCtx
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        let some (hExpr, envH, nH, circH) ← matchHonestOps? ldecl.type | continue
        if !(← isDefEq envH envExpr) then continue
        if !(← isDefEq nH nExpr) then continue
        if !(← isDefEq circH circExpr) then continue
        let saved ← saveState
        let matched ← try
          if !(← unifySpecFH eApp envExpr headCirc) then restoreState saved; continue
          let baseApp ← match kind, isBind with
            | .implements, true => mkAppM ``Lurk.bind_complete_step #[eApp]
            | .implements, false => mkAppM ``Lurk.seqRight_complete_step #[eApp]
            | .assertImplements, true =>
              let comp ← mkAppM ``Lurk.AssertSpec.Implements.complete #[eApp]
              mkAppM ``Lurk.bind_assert_complete_step #[comp]
            | .assertComplete, true => mkAppM ``Lurk.bind_assert_complete_step #[eApp]
            | .assertImplements, false =>
              let comp ← mkAppM ``Lurk.AssertSpec.Implements.complete #[eApp]
              mkAppM ``Lurk.seqRight_assert_complete_step #[comp]
            | .assertComplete, false => mkAppM ``Lurk.seqRight_assert_complete_step #[eApp]
            | _, _ => restoreState saved; continue
          let (mvars, _, _) ← forallMetaTelescopeReducing (← inferType baseApp)
          -- For `bind_complete_step`/`seqRight_complete_step`:
          -- `{β} {f/d} {n} {h} {env} {x} hh hpre hadv hcont` (10)
          -- For `seqRight_assert_complete_step`:
          -- `{β} {d} {n} {h} {env} {x} hh hpre hprop hadv hcont` (11)
          let (fMv, nMv, hMv, envMv, xMv, hhMv, sideMVs, contMv, isAssert) := match kind with
            | .assertImplements | .assertComplete =>
              (mvars[1]!, mvars[2]!, mvars[3]!, mvars[4]!, mvars[5]!, mvars[6]!,
                #[mvars[7]!, mvars[8]!, mvars[9]!], mvars[10]!, true)
            | _ =>
              (mvars[1]!, mvars[2]!, mvars[3]!, mvars[4]!, mvars[5]!, mvars[6]!,
                #[mvars[7]!, mvars[8]!], mvars[9]!, false)
          if !(← isDefEq fMv contFn) then restoreState saved; continue
          if !(← isDefEq nMv nExpr) then restoreState saved; continue
          if !(← isDefEq hMv hExpr) then restoreState saved; continue
          if !(← isDefEq envMv envExpr) then restoreState saved; continue
          try Term.synthesizeSyntheticMVars (postpone := .yes) catch _ => pure ()
          if !(← unifyMainApp main xMv headCirc) then restoreState saved; continue
          if !(← isDefEq hhMv ldecl.toExpr) then restoreState saved; continue
          Term.synthesizeSyntheticMVarsNoPostponing (ignoreStuckTC := false)
          pure (some (mkAppN baseApp mvars, sideMVs.map (·.mvarId!), contMv.mvarId!, isAssert))
        catch _ =>
          restoreState saved; pure none
        if let some (proofExpr, sideMVars, contMVar, isAssert) := matched then
          goal.assign proofExpr
          let mut extraGoals : List MVarId := []
          for smv in sideMVars do
            let closed ← tryDischargeSideGoal smv extraArgs
            if !closed then extraGoals := extraGoals ++ [smv]
          if isAssert then
            let (_, contGoal) ← contMVar.introN 2 [`m, `hh]
            replaceMainGoal (contGoal :: extraGoals)
          else
            let (fvars, contGoal) ← contMVar.introN 4 [`out, `m, `hpost_step, `hh]
            replaceMainGoal (contGoal :: extraGoals)
            simpHypWith fvars[2]! extraArgs
          return
      throwError "circuit_step: could not match `ConstraintsHold` goal and `Honest` hypothesis with `{tStx}`"
    -- Sound mode: look for `hc : ConstraintsHold env ((head >>= cont).ops n)`
    let lctx ← getLCtx
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let some (envExpr, circExpr, nExpr) ← matchConstraintsHoldOps? ldecl.type | continue
      let some (isBind, headCirc, contFn) ← matchBindOrSeqRight? circExpr | continue
      let saved ← saveState
      let matched ← try
        if !(← unifySpecFH eApp envExpr headCirc) then restoreState saved; continue
        let baseApp ← match kind, isBind with
          | .sound, true => mkAppM ``Lurk.bind_sound_step #[eApp]
          | .sound, false => mkAppM ``Lurk.seqRight_sound_step #[eApp]
          | .implements, true =>
            let s ← mkAppM ``Lurk.Implements.sound #[eApp]
            mkAppM ``Lurk.bind_sound_step #[s]
          | .implements, false =>
            let s ← mkAppM ``Lurk.Implements.sound #[eApp]
            mkAppM ``Lurk.seqRight_sound_step #[s]
          | .assertSound, true => mkAppM ``Lurk.bind_assert_sound_step #[eApp]
          | .assertImplements, true =>
            let s ← mkAppM ``Lurk.AssertSpec.Implements.sound #[eApp]
            mkAppM ``Lurk.bind_assert_sound_step #[s]
          | .assertSound, false => mkAppM ``Lurk.seqRight_assert_sound_step #[eApp]
          | .assertImplements, false =>
            let s ← mkAppM ``Lurk.AssertSpec.Implements.sound #[eApp]
            mkAppM ``Lurk.seqRight_assert_sound_step #[s]
          | _, _ => restoreState saved; continue
        let (mvars, _, resTy) ← forallMetaTelescopeReducing (← inferType baseApp)
        -- `{β} {f/d} {P} {n} {env} {x} hc hpre hcont` (9)
        let (fMv, pMv, nMv, envMv, xMv, hcMv, preMv, contMv) :=
          (mvars[1]!, mvars[2]!, mvars[3]!, mvars[4]!, mvars[5]!, mvars[6]!, mvars[7]!, mvars[8]!)
        if !(← isDefEq fMv contFn) then restoreState saved; continue
        if !(← isDefEq nMv nExpr) then restoreState saved; continue
        if !(← isDefEq envMv envExpr) then restoreState saved; continue
        try Term.synthesizeSyntheticMVars (postpone := .yes) catch _ => pure ()
        if !(← unifyMainApp main xMv headCirc) then restoreState saved; continue
        if !(← isDefEq hcMv ldecl.toExpr) then restoreState saved; continue
        Term.synthesizeSyntheticMVarsNoPostponing (ignoreStuckTC := false)
        let resTy ← instantiateMVars resTy
        let outExpr := resTy.appArg!
        let outTy ← inferType outExpr
        let abstracted ← kabstract target outExpr
        let pLam := Expr.lam `r outTy abstracted .default
        if !(← isDefEq pMv pLam) then restoreState saved; continue
        let isAssert := kind matches .assertSound | .assertImplements
        pure (some (mkAppN baseApp mvars, preMv.mvarId!, contMv.mvarId!, isAssert))
      catch _ =>
        restoreState saved; pure none
      if let some (proofExpr, preMVar, contMVar, isAssert) := matched then
        goal.assign proofExpr
        let preClosed ← tryDischargeSideGoal preMVar extraArgs
        let extraGoals := if preClosed then [] else [preMVar]
        if isAssert then
          let (fvars, contGoal) ← contMVar.introN 3 [`m, `hpost_step, `hc]
          replaceMainGoal (contGoal :: extraGoals)
          simpHypWith fvars[1]! extraArgs
        else
          let (fvars, contGoal) ← contMVar.introN 4 [`out, `m, `hpost_step, `hc]
          replaceMainGoal (contGoal :: extraGoals)
          simpHypWith fvars[2]! extraArgs
        return
    throwError "circuit_step: could not match `ConstraintsHold` hypothesis with `{tStx}`"

/-- Check whether the current main goal is an `AssertSpec.Complete` goal. -/
def isAssertCompleteGoal : TacticM Bool := do
  let goal ← getMainGoal
  goal.withContext do
    let ty ← whnfR (← goal.getType)
    return ty.isAppOf ``Lurk.AssertSpec.Complete

end TacticMeta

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
/-- Open a `Sound`, `Spec.Sound`, or `AssertSpec.Sound` goal, introducing `n`, `env`, `x`, `hpre`,
`hc` and simplifying `hpre`, `hc`, and the target with `@[lurk_circuit]` plus any listed defs. -/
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

/-- Open a `Complete`, `Spec.Complete`, or `AssertSpec.Complete` goal, introducing
`n h env x hpre hadv hh` (or `n h env x hpre hprop hadv hh` for `AssertSpec.Complete`) and
simplifying with `@[lurk_circuit]` plus any listed defs. -/
syntax "circuit_complete" (" [" simpArg,* "]")? : tactic

set_option hygiene false in
elab_rules : tactic
  | `(tactic| circuit_complete) => do
    if ← TacticMeta.isAssertCompleteGoal then
      Elab.Tactic.evalTactic (← `(tactic| (
        intro n h env x hpre hprop hadv hh
        try simp only [lurk_circuit] at hpre hprop hadv hh ⊢)))
    else
      Elab.Tactic.evalTactic (← `(tactic| (
        intro n h env x hpre hadv hh
        try simp only [lurk_circuit] at hpre hadv hh ⊢)))
  | `(tactic| circuit_complete [$args,*]) => do
    if ← TacticMeta.isAssertCompleteGoal then
      Elab.Tactic.evalTactic (← `(tactic| (
        intro n h env x hpre hprop hadv hh
        try simp only [lurk_circuit, $args,*] at hpre hprop hadv hh ⊢)))
    else
      Elab.Tactic.evalTactic (← `(tactic| (
        intro n h env x hpre hadv hh
        try simp only [lurk_circuit, $args,*] at hpre hadv hh ⊢)))

/-- Split an `Implements`, `Spec.Implements`, or `AssertSpec.Implements` goal into `Sound` and
`Complete` and open both with `circuit_sound` and `circuit_complete`. -/
syntax "circuit_implements" (" [" simpArg,* "]")? : tactic

macro_rules
  | `(tactic| circuit_implements) =>
    `(tactic| (constructor; swap; circuit_complete; swap; circuit_sound))
  | `(tactic| circuit_implements [$args,*]) =>
    `(tactic| (constructor; swap; circuit_complete [$args,*]; swap; circuit_sound [$args,*]))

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

/-- Open a `Sound` / `AssertSpec.Sound` goal with `circuit_sound` and close it with `grind`. -/
syntax "circuit_sound!" (" [" simpArg,* "]")? : tactic

macro_rules
  | `(tactic| circuit_sound!) =>
    `(tactic| (circuit_sound; all_goals grind))
  | `(tactic| circuit_sound! [$args,*]) =>
    `(tactic| (circuit_sound [$args,*]; all_goals grind))

/-- Open a `Complete` / `AssertSpec.Complete` goal with `circuit_complete` and close it with
`grind` (also succeeds on 0-constraint gadgets where `circuit_complete` already closes the goal). -/
syntax "circuit_complete!" (" [" simpArg,* "]")? : tactic

macro_rules
  | `(tactic| circuit_complete!) =>
    `(tactic| (circuit_complete; all_goals grind))
  | `(tactic| circuit_complete! [$args,*]) =>
    `(tactic| (circuit_complete [$args,*]; all_goals grind))

/-- Prove an `Implements`, `Spec.Implements`, or `AssertSpec.Implements` goal in one step by
opening `Sound` and `Complete` and closing both with `grind`. -/
syntax "circuit_implements!" (" [" simpArg,* "]")? : tactic

macro_rules
  | `(tactic| circuit_implements!) =>
    `(tactic| refine ⟨by circuit_sound!, by circuit_complete!⟩)
  | `(tactic| circuit_implements! [$args,*]) =>
    `(tactic| refine ⟨by circuit_sound! [$args,*], by circuit_complete! [$args,*]⟩)

/-- Recursively split `And` hypotheses in the local context and unpack small concrete `allocN`
universal hypotheses (`∀ i < k, ...`, `k ≤ 16`) into per-index equations simplified with
`@[lurk_circuit]`. -/
elab "circuit_split" : tactic => do
  TacticMeta.splitAndHyps
  TacticMeta.unpackSmallAllocN

/-- Apply a child gadget theorem (`Sound`, `Complete`, `Implements`, or `AssertSpec.*`) to the
matching `ConstraintsHold` or `Honest` hypothesis in the local context, handling implicit `{F H}`,
tuple-shaped (`Both`) inputs, and allocation offsets automatically. Optional `with [defs...]`
unfolds child spec defs. -/
syntax "circuit_use " term (" with " "[" simpArg,* "]")? : tactic

elab_rules : tactic
  | `(tactic| circuit_use $t:term) =>
    TacticMeta.runCircuitUse t #[]
  | `(tactic| circuit_use $t:term with [$args,*]) =>
    TacticMeta.runCircuitUse t args.getElems

/-- Step through the head of an unflattened `do`-block (`child x >>= f` or `child x; f`) using a
child theorem (`Sound` / `AssertSpec.Sound` in `Sound` mode, `Implements` / `AssertSpec.Complete`
in `Complete` mode), generalizing the output wire and allocation offset `n + size` so offset
arithmetic never accumulates. -/
syntax "circuit_step " term (" with " "[" simpArg,* "]")? : tactic

elab_rules : tactic
  | `(tactic| circuit_step $t:term) =>
    TacticMeta.runCircuitStep t #[]
  | `(tactic| circuit_step $t:term with [$args,*]) =>
    TacticMeta.runCircuitStep t args.getElems

end Tactics

end Lurk
