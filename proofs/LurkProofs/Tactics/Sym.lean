module

public meta import Lean
public import LurkProofs.CircuitWP
public import LurkProofs.Tactics.Loops
public import LurkProofs.Tactics.Causality

/-!
# `SymM` Proof Automation (`lurk_sym_simp`, `sym_lift_lets`, `circuit_verify`) (§5.1, D85/D87)

Provides the structural `SymM` simplification variant, let-lifting tactic, and single-pass
`vcgen` verification driver for `Circuit F H` proofs:

- `lurk_sym_simp`: a `register_sym_simp` variant over `@[lurk_sym_circuit]` (populated from
  `[lurk_circuit]` plus `Lin.eval`, `Lin.wfBelow`, `Lin.noPub`, `evalShape`, `pubInput`, and
  `Spec` projection equations), with `control >> telescope` pre-processing and `grind` discharge.
- `sym_lift_lets`: lifts and converts non-dependent `let` expressions in the goal target via
  `Lean.Meta.Sym.liftLets` and `Lean.Meta.Sym.letToHave` (available both as a standard Lean
  tactic and inside `sym =>` blocks).
- `circuit_verify`: runs `sym => intros; vcgen [...]; ...` followed by `lurk_sym_simp` and
  `grind`/`finish` to discharge all 4 `CMode` branches (`.sound`, `.complete`, `.causal false`,
  `.causal true`) in a single pass.
-/

@[expose] public section

namespace Lurk

/-! ## Populate `@[lurk_sym_circuit]` for `Sym.simp` -/

attribute [lurk_sym_circuit]
  Env.get_pub Env.get_aux
  Lin.eval_var Lin.eval_const Lin.eval_add Lin.eval_sub Lin.eval_neg Lin.eval_scale
  Lin.eval_zero Lin.eval_one Lin.eval_natCast
  Lin.eval_sum_nil Lin.eval_sum_cons
  Lin.eval_dot_nil_left Lin.eval_dot_nil_right Lin.eval_dot_cons
  Lin.eval_comb_nil Lin.eval_comb_cons
  Lin.eval_sumVec Lin.eval_dotVec
  Lin.noPub_var_aux Lin.noPub_var_pub Lin.noPub_const Lin.noPub_zero Lin.noPub_one
  Lin.noPub_add Lin.noPub_sub Lin.noPub_neg Lin.noPub_scale
  Lin.wfBelow_var_aux Lin.wfBelow_var_pub Lin.wfBelow_const Lin.wfBelow_zero
  Lin.wfBelow_one Lin.wfBelow_natCast Lin.wfBelow_add Lin.wfBelow_sub Lin.wfBelow_neg
  Lin.wfBelow_scale
  pubInput_eval pubInput_noPub pubInput_wfBelow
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

attribute [grind =]
  evalShape_single evalShape_unit evalShape_both
  evalShape_vec evalShape_vec_get evalShape_vec_ofFn
  evalShape_listOf evalShape_arrayOf
  Spec.ofFun_pre Spec.ofFun_advice Spec.ofFun_post
  AssertSpec.ofProp_pre AssertSpec.ofProp_advice AssertSpec.ofProp_prop
  AssertSpec.toSpec_pre AssertSpec.toSpec_advice AssertSpec.toSpec_post

/-- Evaluate any `Both S T` wire container under `evalShape` (works on variables without
destructuring to `Prod.mk`), registered for `Sym.simp` and `grind`. -/
@[grind =, lurk_sym_circuit] theorem evalShape_both_var {F : Type} [PrimeField F]
    {S T : Type → Type} [Shape S] [Shape T] (env : Env F) (p : Both S T (Lin F)) :
    evalShape (In := Both S T) env p = (evalShape env p.1, evalShape env p.2) := rfl

/-- Evaluate a `Pair` (`Both Single Single`) of wires under `evalShape`, registered for
`Sym.simp` and `grind`. -/
@[grind =, lurk_sym_circuit] theorem evalShape_pair_sym {F : Type} [PrimeField F] (env : Env F)
    (a b : Lin F) :
    evalShape (In := Both Single Single) env (a, b) = (a.eval env, b.eval env) := rfl

/-- Evaluate a `Ptr` of wires under `evalShape`, registered for `Sym.simp` and `grind`. -/
@[grind =, lurk_sym_circuit] theorem evalShape_ptr_sym {F : Type} [PrimeField F] (env : Env F)
    (p : Ptr (Lin F)) :
    evalShape env p = Ptr.mk (p.tag.eval env) (p.hash.eval env) := rfl

/-- Evaluate a `CurvePoint` of wires under `evalShape`, registered for `Sym.simp` and `grind`. -/
@[grind =, lurk_sym_circuit] theorem evalShape_curvePoint_sym {F : Type} [PrimeField F] (env : Env F)
    (p : CurvePoint (Lin F)) :
    evalShape env p = CurvePoint.mk (p.x.eval env) (p.y.eval env) (p.isInf.eval env) := rfl

/-! ## `AllWires`, `GenWf`, and congruence lemmas for `Sym.simp` and `grind` -/

@[grind =, lurk_sym_circuit] theorem allWires_single_iff {α : Type} (P : α → Prop) (x : Single α) :
    AllWires.all (T := Single) P x ↔ P x := Iff.rfl

@[grind =, lurk_sym_circuit] theorem allWires_unit_iff {α : Type} (P : α → Prop) (x : UnitShape α) :
    AllWires.all (T := UnitShape) P x ↔ True := Iff.rfl

@[grind =, lurk_sym_circuit] theorem allWires_both_iff {S T : Type → Type} [AllWires S] [AllWires T]
    {α : Type} (P : α → Prop) (x : Both S T α) :
    AllWires.all (T := Both S T) P x ↔ AllWires.all P x.1 ∧ AllWires.all P x.2 := Iff.rfl

@[grind =, lurk_sym_circuit] theorem allWires_ptr_iff {α : Type} (P : α → Prop) (p : Ptr α) :
    AllWires.all (T := Ptr) P p ↔ P p.tag ∧ P p.hash := Iff.rfl

@[grind =, lurk_sym_circuit] theorem allWires_curvePoint_iff {α : Type} (P : α → Prop)
    (p : CurvePoint α) :
    AllWires.all (T := CurvePoint) P p ↔ P p.x ∧ P p.y ∧ P p.isInf := Iff.rfl

@[grind =, lurk_sym_circuit] theorem genWf_false_iff {F H α : Type} [PrimeField F]
    (n : Nat) (gen : H → Env F → α) :
    GenWf false n gen ↔ ∀ h env₁ env₂, Env.AgreeBelow n env₁ env₂ → gen h env₁ = gen h env₂ :=
  Iff.rfl

@[grind =, lurk_sym_circuit] theorem genWf_true_iff {F H α : Type} [PrimeField F]
    (n : Nat) (gen : H → Env F → α) :
    GenWf true n gen ↔ ∀ h env₁ env₂, Reloc.AgreeAuxBelow n env₁ env₂ → gen h env₁ = gen h env₂ :=
  Iff.rfl

/-- Congruence trigger for `grind`: if `x.wfBelow false n` and `env₁, env₂` agree below `n`,
then `x.eval env₁ = x.eval env₂`. Enables `grind` to discharge `GenWf false` for arbitrary
witness-generator expressions via congruence closure. -/
@[grind →] theorem Lin.eval_eq_of_wfBelow_false {F : Type} [PrimeField F]
    {n : Nat} {x : Lin F} {env₁ env₂ : Env F}
    (hx : x.wfBelow false n) (h : Env.AgreeBelow n env₁ env₂) :
    x.eval env₁ = x.eval env₂ :=
  Lin.eval_eq_of_agreeBelow h hx.2

/-- Congruence trigger for `grind`: if `x.wfBelow true n` and `env₁, env₂` agree on aux wires
below `n`, then `x.eval env₁ = x.eval env₂`. Enables `grind` to discharge `GenWf true` for
arbitrary relocation-safe witness-generator expressions via congruence closure. -/
@[grind →] theorem Lin.eval_eq_of_wfBelow_true {F : Type} [PrimeField F]
    {n : Nat} {x : Lin F} {env₁ env₂ : Env F}
    (hx : x.wfBelow true n) (h : Reloc.AgreeAuxBelow n env₁ env₂) :
    x.eval env₁ = x.eval env₂ :=
  GenWf.of_lin (H := Unit) hx () env₁ env₂ h

/-- Shape-level congruence trigger for `grind` under `Env.AgreeBelow`. -/
@[grind →] theorem LawfulShape.evalShape_eq_of_wfBelow_false {F : Type} [PrimeField F]
    {S : Type → Type} [Shape S] [AllWires S] [LawfulShape S]
    {n : Nat} {x : S (Lin F)} {env₁ env₂ : Env F}
    (hx : AllWires.all (Lin.wfBelow false n) x) (h : Env.AgreeBelow n env₁ env₂) :
    evalShape env₁ x = evalShape env₂ x :=
  LawfulShape.evalShape_eq_of_agreeBelow h (LawfulShape.all_wfBelow_false_iff.mp hx)

/-- Shape-level congruence trigger for `grind` under `Reloc.AgreeAuxBelow`. -/
@[grind →] theorem LawfulShape.evalShape_eq_of_wfBelow_true {F : Type} [PrimeField F]
    {S : Type → Type} [Shape S] [AllWires S] [LawfulShape S]
    {n : Nat} {x : S (Lin F)} {env₁ env₂ : Env F}
    (hx : AllWires.all (Lin.wfBelow true n) x) (h : Reloc.AgreeAuxBelow n env₁ env₂) :
    evalShape env₁ x = evalShape env₂ x :=
  LawfulShape.evalShape_eq_of_agreeAuxBelow h hx

/- Structural `Sym.simp` variant for Lurk circuit verification (§5.1).
Combines control-flow/telescope pre-processing with ground evaluation and `@[lurk_sym_circuit]`
rewriting (without ever unfolding `Std.WP.WP.wp` or `cwp`), discharging side conditions via
`grind`. -/
register_sym_simp lurk_sym_simp where
  pre        := control >> telescope
  post       := ground >> rewrite lurk_sym_circuit with self
  discharger := grind

/-! ## `sym_lift_lets` and `split_cmode` -/

/-- Lift nested `let`/`have` bindings toward the root of the goal target and convert
non-dependent `let` bindings into `have` bindings using `Lean.Meta.Sym.liftLets` and
`Lean.Meta.Sym.letToHave`. Preserves definitional equality and avoids exponential term
duplication in deep circuit `do`-blocks. -/
syntax (name := symLiftLetsTactic) "sym_lift_lets" : tactic

/-- Case-split any `CMode F H` hypothesis in the local context into its 4 concrete modes
(`.sound env`, `.complete h env`, `.causal false`, `.causal true`) so `match mode with ...`
reduces immediately before simplification and `grind`. -/
syntax (name := splitCModeTactic) "split_cmode" : tactic

meta section

open Lean Meta Elab Tactic

@[tactic symLiftLetsTactic]
def elabSymLiftLetsTactic : Tactic := fun _ => do
  withMainContext do
    let mvarId ← getMainGoal
    let target ← instantiateMVars (← mvarId.getType)
    let target' ← Sym.SymM.run do
      let t0 ← Sym.shareCommon target
      let t1 ← Sym.liftLets t0
      Sym.letToHave t1
    if !Sym.isSameExpr target target' then
      let mvarId' ← mvarId.replaceTargetDefEq target'
      replaceMainGoal [mvarId']

@[tactic splitCModeTactic]
def elabSplitCModeTactic : Tactic := fun _ => do
  withMainContext do
    let mvarId ← getMainGoal
    let lctx ← getLCtx
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if ty.getAppFn.constName? == some ``Lurk.CMode then
        let subgoals ← mvarId.cases decl.fvarId
        let mut out : List MVarId := []
        for sg in subgoals do
          if sg.ctorName == ``Lurk.CMode.causal && sg.fields.size > 0 then
            let bFVar := sg.fields[0]!.fvarId!
            let bSubgoals ← sg.mvarId.cases bFVar
            for bsg in bSubgoals do
              out := out ++ [bsg.mvarId]
          else
            out := out ++ [sg.mvarId]
        replaceMainGoal out
        evalTactic (← `(tactic| all_goals dsimp only [evalShape, Shape.map, AllWires.all] at *))
        return ()

end

/-- Inside `sym =>`, `sym_lift_lets` runs `try lift_lets; try let_to_have`. -/
macro "sym_lift_lets" : grind =>
  `(grind| (try lift_lets; try let_to_have))

/-! ## `circuit_verify`: Single-pass `SymM` + `vcgen` + `lurk_sym_simp` + `grind` driver -/

/-- Single-pass 4-mode circuit verification macro (`§5.1`).

Given a `Spec.RelocVerified`, `AssertSpec.RelocVerified`, or `Std.WP.Triple` goal over
`Circuit F H`, `circuit_verify` applies `cwp_to_relocVerified` / `cwp_to_assert_relocVerified`
if needed, enters `sym =>`, lifts non-dependent `let`s, runs `vcgen` (with optional extra
`@[spec]` / unfolding lemmas `[...]`), splits each emitted VC on `CMode` (`.sound`, `.complete`,
`.causal false`, `.causal true`), simplifies with `lurk_sym_simp`, and closes each branch via
`finish` / `grind`.

Usage:
- `circuit_verify`
- `circuit_verify [myChild_relocVerified.spec, mySpec]` -/
syntax (name := circuitVerify)
  "circuit_verify" (" [" withoutPosition((Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),*,?) "] ")? : tactic

macro_rules
  | `(tactic| circuit_verify) =>
    `(tactic|
      (try apply cwp_to_relocVerified) <;>
      (try apply cwp_to_assert_relocVerified) <;>
      sym =>
        try intros
        try lift_lets
        try let_to_have
        vcgen
        all_goals tactic =>
          split_cmode
          all_goals
            first
              | (sym => try simp lurk_sym_simp; try intros; finish)
              | grind)
  | `(tactic| circuit_verify [ $lemmas,* ]) =>
    `(tactic|
      (try apply cwp_to_relocVerified) <;>
      (try apply cwp_to_assert_relocVerified) <;>
      sym =>
        try intros
        try lift_lets
        try let_to_have
        vcgen [$lemmas,*]
        all_goals tactic =>
          split_cmode
          all_goals
            first
              | (sym => try simp lurk_sym_simp; try intros; finish)
              | grind)

end Lurk
