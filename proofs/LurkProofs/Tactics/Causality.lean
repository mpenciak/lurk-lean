module

public meta import Lean
public import LurkProofs.Witness
public import LurkProofs.Compiler
public import LurkProofs.Tactics.Loops

/-!
# Proof automation for witness causality (`GadgetCausal`, `OpsCausal`, `GenCausal`, `Lin.auxBelow`)

Extends `LurkProofs.Witness` with:
1. `Lin.auxBelow` lemmas for `Lin` combinators (`natCast`, `sum`, `dot`, `comb`, `sumVec`,
   `dotVec`, additive `foldl`).
2. `OpsCausal` and output-`auxBelow` lemmas for `materialize`, `seqLeft`, `seqR`, `forList`,
   `forVec`, `forFin`, `forIn` (`for x in xs do ...`), `mapList`, `mapVec`, `foldList`,
   `foldVec`, and `foldFin`.
3. Compositional `GadgetCausal` combinators (`GadgetCausal.scope`, `GadgetCausal.comp`).
4. Tactics:
   - `circuit_aux_below`: proves `l.auxBelow m` / `AllWires.all (Lin.auxBelow m) x` goals from
     context assumptions using `Lin.auxBelow_mono` and `omega`.
   - `circuit_gen_causal`: automatically proves `GenCausal k (fun h env => ...)` for arbitrary
     generators (including `if`, `match`, `Vector.ofFn`, advice lookups) by rewriting every
     `Lin.eval e₁ l` to `Lin.eval e₂ l` via `Lin.eval_eq_of_agreeBelow`.
   - `circuit_causal [defs...]`: opens a `GadgetCausal` (or `OpsCausal`) goal, unfolds `[defs...]`,
     splits conjunctions, and discharges `GenCausal` and `auxBelow` subgoals automatically.
-/

@[expose] public section

namespace Lurk

/-! ## Additional `Lin.auxBelow` lemmas for `Lin` combinators -/

section AuxBelowCombinators

variable {F : Type}

@[simp] theorem Lin.auxBelow_natCast [PrimeField F] (k n : Nat) :
    ((n : Lin F)).auxBelow k ↔ True := Iff.rfl

@[simp] theorem allWires_pair {α : Type} (P : α → Prop) (a b : α) :
    AllWires.all (T := Both Single Single) P (a, b) ↔ P a ∧ P b := Iff.rfl

theorem Lin.auxBelow_sum [Zero F] (k : Nat) (xs : List (Lin F))
    (h : ∀ x ∈ xs, x.auxBelow k) : (Lin.sum xs).auxBelow k := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
      exact ⟨h x (by simp), ih (fun y hy => h y (by simp [hy]))⟩

theorem Lin.auxBelow_dot [Zero F] (k : Nat) (cs : List F) (xs : List (Lin F))
    (h : ∀ x ∈ xs, x.auxBelow k) : (Lin.dot cs xs).auxBelow k := by
  induction cs generalizing xs with
  | nil => trivial
  | cons c cs ih =>
      cases xs with
      | nil => trivial
      | cons x xs =>
          exact ⟨h x (by simp), ih xs (fun y hy => h y (by simp [hy]))⟩

theorem Lin.auxBelow_comb [Zero F] (k : Nat) (xs : List (F × Lin F))
    (h : ∀ p ∈ xs, p.2.auxBelow k) : (Lin.comb xs).auxBelow k := by
  induction xs with
  | nil => trivial
  | cons p ps ih =>
      exact ⟨h p (by simp), ih (fun q hq => h q (by simp [hq]))⟩

theorem Lin.auxBelow_sumVec [Zero F] {m : Nat} (k : Nat) (xs : Vector (Lin F) m)
    (h : ∀ i (hi : i < m), xs[i].auxBelow k) : (Lin.sumVec xs).auxBelow k := by
  apply Lin.auxBelow_sum
  intro x hx
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have him : i < m := by simpa using hi
  simpa using h i him

theorem Lin.auxBelow_dotVec [Zero F] {m : Nat} (k : Nat) (cs : Vector F m) (xs : Vector (Lin F) m)
    (h : ∀ i (hi : i < m), xs[i].auxBelow k) : (Lin.dotVec cs xs).auxBelow k := by
  apply Lin.auxBelow_dot
  intro x hx
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have him : i < m := by simpa using hi
  simpa using h i him

theorem Lin.auxBelow_foldl_add {α : Type} (k : Nat) (f : α → Lin F) (init : Lin F) (xs : List α)
    (hinit : init.auxBelow k) (hf : ∀ a ∈ xs, (f a).auxBelow k) :
    (xs.foldl (fun acc a => acc + f a) init).auxBelow k := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons a as ih =>
      exact ih (init + f a) ⟨hinit, hf a (by simp)⟩ (fun b hb => hf b (by simp [hb]))

end AuxBelowCombinators

/-! ## `OpsCausal` and output-`auxBelow` lemmas for combinators -/

section OpsCausalCombinators

variable {F H α β : Type}

@[simp] theorem opsCausal_seqR (n : Nat) (c : Circuit F H α) (d : Circuit F H β) :
    OpsCausal n ((c *> d).ops n) ↔
      OpsCausal n (c.ops n) ∧ OpsCausal (n + c.size n) (d.ops (n + c.size n)) := by
  simp [Circuit.ops_seqR, Circuit.size]

@[simp] theorem opsCausal_seqLeft (n : Nat) (c : Circuit F H α) (d : Circuit F H β) :
    OpsCausal n ((c <* d).ops n) ↔
      OpsCausal n (c.ops n) ∧ OpsCausal (n + c.size n) (d.ops (n + c.size n)) := by
  simp [Circuit.ops_seqLeft, Circuit.size]

@[simp] theorem opsCausal_materialize [PrimeField F] (n : Nat) (x : Lin F) (l : String) :
    OpsCausal n ((materialize (H := H) x l).ops n) ↔ GenCausal (H := H) n (fun _ env => x.eval env) := by
  simp [ops_materialize]

theorem opsCausal_forList (n : Nat) (xs : List α) (f : α → Circuit F H Unit)
    (hstep : ∀ x ∈ xs, ∀ m, n ≤ m → OpsCausal m ((f x).ops m)) :
    OpsCausal n ((Circuit.forList xs f).ops n) := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
      simp only [Circuit.ops_forList_cons, opsCausal_append, Circuit.allocCount_ops]
      refine ⟨hstep x (by simp) n (Nat.le_refl n), ?_⟩
      exact ih (n + (f x).size n) (fun y hy m hm =>
        hstep y (by simp [hy]) m (Nat.le_trans (Nat.le_add_right _ _) hm))

theorem opsCausal_forVec {k : Nat} (n : Nat) (xs : Vector α k) (f : α → Circuit F H Unit)
    (hstep : ∀ (i : Nat) (hi : i < k), ∀ m, n ≤ m → OpsCausal m ((f xs[i]).ops m)) :
    OpsCausal n ((Circuit.forVec xs f).ops n) := by
  apply opsCausal_forList n xs.toList f
  intro x hx m hm
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hik : i < k := by simpa using hi
  have hget : xs.toList[i] = xs[i] := by simp
  rw [hget]
  exact hstep i hik m hm

theorem opsCausal_forIn_list [PrimeField F] (n : Nat) (xs : List α)
    (body : α → Circuit F H Unit)
    (hstep : ∀ x ∈ xs, ∀ m, n ≤ m → OpsCausal m ((body x).ops m)) :
    OpsCausal n
      ((forIn xs PUnit.unit fun x _ => do body x; pure (ForInStep.yield PUnit.unit)).ops n) := by
  rw [Circuit.ops_forIn_list_yield]
  exact opsCausal_forList n xs body hstep

theorem opsCausal_forIn_vector [PrimeField F] {k : Nat} (n : Nat) (xs : Vector α k)
    (body : α → Circuit F H Unit)
    (hstep : ∀ (i : Nat) (hi : i < k), ∀ m, n ≤ m → OpsCausal m ((body xs[i]).ops m)) :
    OpsCausal n
      ((forIn xs PUnit.unit fun x _ => do body x; pure (ForInStep.yield PUnit.unit)).ops n) := by
  rw [Circuit.ops_forIn_vector_yield]
  exact opsCausal_forVec n xs body hstep

theorem opsCausal_mapList (n : Nat) (xs : List α) (f : α → Circuit F H β)
    (hstep : ∀ x ∈ xs, ∀ m, n ≤ m → OpsCausal m ((f x).ops m)) :
    OpsCausal n ((Circuit.mapList xs f).ops n) := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
      simp only [Circuit.ops_mapList_cons, opsCausal_append, Circuit.allocCount_ops]
      refine ⟨hstep x (by simp) n (Nat.le_refl n), ?_⟩
      exact ih (n + (f x).size n) (fun y hy m hm =>
        hstep y (by simp [hy]) m (Nat.le_trans (Nat.le_add_right _ _) hm))

theorem opsCausal_mapVec {k : Nat} (n : Nat) (xs : Vector α k) (f : α → Circuit F H β)
    (hstep : ∀ (i : Nat) (hi : i < k), ∀ m, n ≤ m → OpsCausal m ((f xs[i]).ops m)) :
    OpsCausal n ((Circuit.mapVec xs f).ops n) := by
  rw [Circuit.ops_mapVec]
  apply opsCausal_mapList n xs.toList f
  intro x hx m hm
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hik : i < k := by simpa using hi
  have hget : xs.toList[i] = xs[i] := by simp
  rw [hget]
  exact hstep i hik m hm

theorem opsCausal_foldList (n : Nat) (xs : List α) (init : β) (f : β → α → Circuit F H β)
    (P : Nat → β → Prop)
    (hinit : P n init)
    (hstep : ∀ x ∈ xs, ∀ m acc, n ≤ m → P m acc →
      OpsCausal m ((f acc x).ops m) ∧ P (m + (f acc x).size m) ((f acc x).output m)) :
    OpsCausal n ((Circuit.foldList init xs f).ops n) ∧
      P (n + (Circuit.foldList init xs f).size n) ((Circuit.foldList init xs f).output n) := by
  induction xs generalizing n init with
  | nil =>
      simpa [Circuit.size] using hinit
  | cons x xs ih =>
      simp only [Circuit.ops_foldList_cons, opsCausal_append, Circuit.allocCount_ops,
        Circuit.output_foldList_cons]
      have ⟨hc1, hp1⟩ := hstep x (by simp) n init (Nat.le_refl n) hinit
      have ⟨hc2, hp2⟩ := ih (n + (f init x).size n) ((f init x).output n) hp1
        (fun y hy m acc hm hp => hstep y (by simp [hy]) m acc
          (Nat.le_trans (Nat.le_add_right _ _) hm) hp)
      have hsz : (Circuit.foldList init (x :: xs) f).size n =
          (f init x).size n + (Circuit.foldList ((f init x).output n) xs f).size (n + (f init x).size n) := by
        simp [Circuit.size]
      rw [hsz, ← Nat.add_assoc]
      exact ⟨⟨hc1, hc2⟩, hp2⟩

theorem opsCausal_foldVec {k : Nat} (n : Nat) (xs : Vector α k) (init : β)
    (f : β → α → Circuit F H β) (P : Nat → β → Prop)
    (hinit : P n init)
    (hstep : ∀ (i : Nat) (hi : i < k), ∀ m acc, n ≤ m → P m acc →
      OpsCausal m ((f acc xs[i]).ops m) ∧ P (m + (f acc xs[i]).size m) ((f acc xs[i]).output m)) :
    OpsCausal n ((Circuit.foldVec init xs f).ops n) ∧
      P (n + (Circuit.foldVec init xs f).size n) ((Circuit.foldVec init xs f).output n) := by
  apply opsCausal_foldList n xs.toList init f P hinit
  intro x hx m acc hm hp
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hik : i < k := by simpa using hi
  have hget : xs.toList[i] = xs[i] := by simp
  rw [hget]
  exact hstep i hik m acc hm hp

/-- `GadgetCausal` is preserved by wrapping in `scope`. -/
theorem GadgetCausal.scope {In Out : Type → Type} [AllWires In] [AllWires Out]
    {main : In (Lin F) → Circuit F H (Out (Lin F))}
    (hc : GadgetCausal main) (name : String) :
    GadgetCausal (fun x => Lurk.scope name (main x)) := by
  intro n x hx
  simpa [ops_scope, output_scope, size_scope] using hc n x hx

/-- Sequential composition of two `GadgetCausal` gadgets (`g₁ x >>= g₂`). -/
theorem GadgetCausal.comp {In Mid Out : Type → Type} [AllWires In] [AllWires Mid] [AllWires Out]
    {g₁ : In (Lin F) → Circuit F H (Mid (Lin F))}
    {g₂ : Mid (Lin F) → Circuit F H (Out (Lin F))}
    (h₁ : GadgetCausal g₁) (h₂ : GadgetCausal g₂) :
    GadgetCausal (fun x => g₁ x >>= g₂) := by
  intro n x hx
  have ⟨hc1, hout1⟩ := h₁ n x hx
  have ⟨hc2, hout2⟩ := h₂ (n + (g₁ x).size n) ((g₁ x).output n) hout1
  simp only [opsCausal_bind, Circuit.output_bind, Circuit.size_bind, ← Nat.add_assoc]
  exact ⟨⟨hc1, hc2⟩, hout2⟩

end OpsCausalCombinators

end Lurk

end

public meta section

namespace Lurk

/-! ## Meta tactics for causality (`circuit_aux_below`, `circuit_gen_causal`, `circuit_causal`) -/

namespace CausalityMeta

open Lean Meta Elab Tactic

/-- Attempt to close a leaf `l.auxBelow m` goal from any `h : l.auxBelow n` in the local context
using `Lin.auxBelow.mono h (by omega)`. -/
def tryCloseAuxBelowFromCtx : TacticM Bool := do
  let goal ← getMainGoal
  let target ← goal.withContext do whnfR (← instantiateMVars (← goal.getType))
  if !target.isAppOf ``Lurk.Lin.auxBelow then return false
  let tArgs := target.getAppArgs
  if tArgs.size < 3 then return false
  let lTarget := tArgs[tArgs.size - 1]!
  let lctx ← goal.withContext getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let saved ← saveState
    let ok ← try
      let ty ← goal.withContext (whnfR ldecl.type)
      if ty.isAppOf ``Lurk.Lin.auxBelow then
        let args := ty.getAppArgs
        if args.size ≥ 3 then
          if ← goal.withContext (isDefEq args[args.size - 1]! lTarget) then
            let hIdent := mkIdent ldecl.userName
            let goals ← Tactic.run goal do
              evalTactic (← `(tactic| exact Lurk.Lin.auxBelow.mono $hIdent (by omega)))
            if goals.isEmpty then pure true else do restoreState saved; pure false
          else do
            restoreState saved; pure false
        else do
          restoreState saved; pure false
      else
        pure false
    catch _ =>
      restoreState saved; pure false
    if ok then return true
  return false

/-- Recursively prove `Lin.auxBelow` / `AllWires.all (Lin.auxBelow k)` goals by structural
simplification, conjunction splitting, `omega`, and monotonic lookup in the local context. -/
partial def solveAuxBelow : TacticM Unit := do
  try
    evalTactic (← `(tactic|
      simp only [Lurk.Lin.auxBelow_var_pub, Lurk.Lin.auxBelow_var_aux, Lurk.Lin.auxBelow_const,
        Lurk.Lin.auxBelow_add, Lurk.Lin.auxBelow_sub, Lurk.Lin.auxBelow_neg, Lurk.Lin.auxBelow_scale,
        Lurk.Lin.auxBelow_zero, Lurk.Lin.auxBelow_one, Lurk.Lin.auxBelow_natCast,
        Lurk.allWires_single, Lurk.allWires_const, Lurk.allWires_both, Lurk.allWires_pair,
        Lurk.allWires_vecOf, Lurk.allWires_listOf, Lurk.allWires_arrayOf,
        Vector.getElem_ofFn, Fin.val_mk, and_true, true_and]))
  catch _ => pure ()
  if (← getGoals).isEmpty then return
  let goal ← getMainGoal
  let ty ← goal.withContext do whnfR (← instantiateMVars (← goal.getType))
  if ty.isAppOfArity ``And 2 then
    let subgoals ← goal.applyConst ``And.intro
    replaceMainGoal subgoals
    for _ in subgoals do
      solveAuxBelow
    return
  if ty.isForall then
    let (_, g') ← goal.intro1P
    replaceMainGoal [g']
    solveAuxBelow
    return
  -- Try `trivial`, `assumption`, `omega`, or `Lin.auxBelow.mono` from context
  let saved ← saveState
  try
    evalTactic (← `(tactic| first | trivial | assumption | omega))
    if (← getGoals).isEmpty then return
  catch _ => restoreState saved
  if ← tryCloseAuxBelowFromCtx then
    replaceMainGoal []
    return
  -- Try `Lin.auxBelow_compact` / `Lin.auxBelow_compactIfLarge` if present
  for thmName in #[``Lurk.Lin.auxBelow_compact, ``Lurk.Lin.auxBelow_compactIfLarge] do
    let saved2 ← saveState
    try
      let subgoals ← goal.applyConst thmName
      replaceMainGoal subgoals
      for _ in subgoals do
        solveAuxBelow
      if (← getGoals).isEmpty then return
    catch _ => restoreState saved2
  throwError "circuit_aux_below: could not prove{indentExpr ty}"

/-- Collect all distinct `l` appearing inside `Lin.eval envFVar l` in `e` that have no loose bvars. -/
def collectLinEvals (envFVar : Expr) (e : Expr) : MetaM (Array Expr) := do
  let ref ← IO.mkRef (#[] : Array Expr)
  let rec visit (t : Expr) : MetaM Unit := do
    if t.hasLooseBVars then return
    if t.isAppOf ``Lurk.Lin.eval then
      let args := t.getAppArgs
      if args.size ≥ 4 && args[args.size - 2]! == envFVar then
        let l := args[args.size - 1]!
        let cur ← ref.get
        if !cur.any (· == l) then
          ref.set (cur.push l)
        return
    match t with
    | .app f a => visit f; visit a
    | .lam _ _ b _ => visit b
    | .forallE _ d b _ => visit d; visit b
    | .letE _ _ v b _ => visit v; visit b
    | .mdata _ b => visit b
    | .proj _ _ b => visit b
    | _ => pure ()
  visit e
  ref.get

/-- Rewrite every `Lin.eval e1FVar l` in the current goal to `Lin.eval e2FVar l` using
`Lin.eval_eq_of_agreeBelow hagree hl`, discharging `hl : l.auxBelow k` with `solveAuxBelow`. -/
def rewriteLinEvalsWithAgree (e1FVar : Expr) (hagreeId : FVarId) : TacticM Unit := do
  let goal ← getMainGoal
  let target ← goal.withContext do instantiateMVars (← goal.getType)
  let lins ← goal.withContext (collectLinEvals e1FVar target)
  for l in lins do
    if (← getGoals).isEmpty then return
    let g ← getMainGoal
    let (heq?, nextGoal) ← g.withContext do
      let hagreeExpr := Expr.fvar hagreeId
      let hagreeTy ← whnfR (← inferType hagreeExpr)
      if !hagreeTy.isAppOf ``Lurk.Env.AgreeBelow then return (none, g)
      let kExpr := hagreeTy.getAppArgs[1]!
      let auxProp ← mkAppM ``Lurk.Lin.auxBelow #[kExpr, l]
      let auxMVar ← mkFreshExprMVar (some auxProp)
      let saved ← saveState
      let solved ← try
        let rem ← Tactic.run auxMVar.mvarId! solveAuxBelow
        pure rem.isEmpty
      catch _ =>
        restoreState saved; pure false
      if !solved then return (none, g)
      let eqProof ← mkAppM ``Lurk.Lin.eval_eq_of_agreeBelow #[hagreeExpr, auxMVar]
      let eqTy ← inferType eqProof
      let g1 ← g.assert `_h_lin_eq eqTy eqProof
      let (fv, g2) ← g1.intro1P
      return (some fv, g2)
    replaceMainGoal [nextGoal]
    if let some fv := heq? then
      let hIdent := mkIdent (← (← getMainGoal).withContext (fv.getUserName))
      try
        evalTactic (← `(tactic| rw [$hIdent:ident]))
      catch _ => pure ()
      if (← getGoals).isEmpty then return
      let gNow ← getMainGoal
      let gCleared ← gNow.tryClear fv
      replaceMainGoal [gCleared]

/-- Prove a `GenCausal k (fun h env => ...)` goal automatically. -/
def solveGenCausal : TacticM Unit := do
  let goal ← getMainGoal
  let (fvars, g1) ← goal.introN 4 [`_h, `_e1, `_e2, `_hagree]
  replaceMainGoal [g1]
  try evalTactic (← `(tactic| dsimp only)) catch _ => pure ()
  let e1FVar := Expr.fvar fvars[1]!
  let hagreeId := fvars[3]!
  rewriteLinEvalsWithAgree e1FVar hagreeId
  if (← getGoals).isEmpty then return
  -- Try closing immediately by `rfl`
  let saved ← saveState
  try
    evalTactic (← `(tactic| rfl))
    if (← getGoals).isEmpty then return
  catch _ => restoreState saved
  -- If RHS/LHS is `Vector.ofFn ...`, peel `Vector.ofFn` and rewrite inside!
  let saved2 ← saveState
  try
    evalTactic (← `(tactic| congr 1; funext _i))
    rewriteLinEvalsWithAgree e1FVar hagreeId
    if (← getGoals).isEmpty then return
    evalTactic (← `(tactic| rfl))
    if (← getGoals).isEmpty then return
  catch _ => restoreState saved2
  throwError "circuit_gen_causal: could not close `GenCausal` goal"

/-- Recursively split `And` hypotheses in local context (for `AllWires` pair inputs). -/
partial def splitAllAndHyps : TacticM Unit := do
  let goal ← getMainGoal
  let found? ← goal.withContext do
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let ty ← whnfR ldecl.type
      if ty.isAppOfArity ``And 2 then
        return some ldecl.fvarId
    return none
  if let some fv := found? then
    let subgoals ← goal.cases fv
    replaceMainGoal (subgoals.toList.map (·.mvarId))
    splitAllAndHyps

/-- Recursively split `And` goals and discharge `True`, `GenCausal`, and `Lin.auxBelow` leaves. -/
partial def solveCausalGoals : TacticM Unit := do
  let goals ← getGoals
  let mut remaining : List MVarId := []
  for g in goals do
    setGoals [g]
    let ty ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    if ty.isAppOfArity ``And 2 then
      let subgoals ← g.applyConst ``And.intro
      setGoals subgoals
      solveCausalGoals
      remaining := remaining ++ (← getGoals)
    else if ty.isConstOf ``True then
      evalTactic (← `(tactic| trivial))
      remaining := remaining ++ (← getGoals)
    else if ty.isAppOf ``Lurk.GenCausal then
      let saved ← saveState
      try
        solveGenCausal
        remaining := remaining ++ (← getGoals)
      catch _ =>
        restoreState saved
        remaining := remaining ++ [g]
    else if ty.isAppOf ``Lurk.Lin.auxBelow || ty.isAppOf ``Lurk.AllWires.all then
      let saved ← saveState
      try
        solveAuxBelow
        remaining := remaining ++ (← getGoals)
      catch _ =>
        restoreState saved
        remaining := remaining ++ [g]
    else
      let saved ← saveState
      try
        evalTactic (← `(tactic| first | trivial | assumption | omega))
        remaining := remaining ++ (← getGoals)
      catch _ =>
        restoreState saved
        remaining := remaining ++ [g]
  setGoals remaining

end CausalityMeta

section CausalityTactics

open Lean Parser.Tactic

/-- Prove a `Lin.auxBelow k` or `AllWires.all (Lin.auxBelow k)` goal from local context assumptions. -/
elab "circuit_aux_below" : tactic =>
  CausalityMeta.solveAuxBelow

/-- Automatically prove a `GenCausal k (fun h env => ...)` goal by rewriting every `Lin.eval e₁ l`
to `Lin.eval e₂ l` via `Lin.eval_eq_of_agreeBelow`. -/
elab "circuit_gen_causal" : tactic =>
  CausalityMeta.solveGenCausal

/-- Open a `GadgetCausal` (or `OpsCausal`) goal, unfold the listed gadget definitions, simplify
with causality rules, split conjunctions, and automatically discharge `GenCausal` and `auxBelow`
subgoals. Any remaining subgoals (e.g. child gadget causality calls) are left cleanly open. -/
syntax "circuit_causal" (" [" simpArg,* "]")? : tactic

set_option hygiene false in
elab_rules : tactic
  | `(tactic| circuit_causal) => do
    let g ← Elab.Tactic.getMainGoal
    let isGC ← g.withContext do
      let ty ← Meta.whnfR (← g.getType)
      return ty.isAppOf ``Lurk.GadgetCausal
    if isGC then
      Elab.Tactic.evalTactic (← `(tactic| intro n x hx))
    try
      Elab.Tactic.evalTactic (← `(tactic|
        simp only [Lurk.opsCausal_nil, Lurk.opsCausal_alloc, Lurk.opsCausal_allocN,
          Lurk.opsCausal_enforce, Lurk.opsCausal_enter, Lurk.opsCausal_exit, Lurk.opsCausal_fail,
          Lurk.opsCausal_append,
          Lurk.opsCausal_pure, Lurk.opsCausal_pure_eq, Lurk.opsCausal_bind, Lurk.opsCausal_bind_eq,
          Lurk.opsCausal_seqRight, Lurk.opsCausal_seqR, Lurk.opsCausal_seqLeft, Lurk.opsCausal_map,
          Lurk.opsCausal_scope, Lurk.opsCausal_alloc_circuit, Lurk.opsCausal_allocN_circuit,
          Lurk.opsCausal_enforce_circuit, Lurk.opsCausal_fail_circuit, Lurk.opsCausal_materialize,
          Lurk.allocCount_nil, Lurk.allocCount_cons, Lurk.allocCount_append,
          Lurk.Op.allocCount_alloc, Lurk.Op.allocCount_allocN, Lurk.Op.allocCount_enforce,
          Lurk.Op.allocCount_enter, Lurk.Op.allocCount_exit, Lurk.Op.allocCount_fail,
          Lurk.Circuit.output_pure, Lurk.Circuit.ops_pure, Lurk.Circuit.size_pure,
          Lurk.Circuit.output_bind, Lurk.Circuit.ops_bind, Lurk.Circuit.size_bind,
          Lurk.Circuit.output_fmap, Lurk.Circuit.ops_fmap, Lurk.Circuit.size_fmap,
          Lurk.Circuit.output_seqR, Lurk.Circuit.ops_seqR, Lurk.Circuit.size_seqR,
          Lurk.Circuit.output_seqLeft, Lurk.Circuit.ops_seqLeft, Lurk.Circuit.size_seqLeft,
          Lurk.output_alloc, Lurk.ops_alloc, Lurk.size_alloc,
          Lurk.output_allocN, Lurk.ops_allocN, Lurk.size_allocN,
          Lurk.output_enforce, Lurk.ops_enforce, Lurk.size_enforce,
          Lurk.output_fail, Lurk.ops_fail, Lurk.size_fail,
          Lurk.guard_true, Lurk.guard_false,
          Lurk.output_scope, Lurk.ops_scope, Lurk.size_scope,
          Lurk.output_materialize, Lurk.ops_materialize, Lurk.size_materialize,
          Lurk.allWires_single, Lurk.allWires_const, Lurk.allWires_both, Lurk.allWires_pair,
          Lurk.allWires_vecOf, Lurk.allWires_listOf, Lurk.allWires_arrayOf,
          Lurk.Lin.auxBelow_var_pub, Lurk.Lin.auxBelow_var_aux, Lurk.Lin.auxBelow_const,
          Lurk.Lin.auxBelow_add, Lurk.Lin.auxBelow_sub, Lurk.Lin.auxBelow_neg,
          Lurk.Lin.auxBelow_scale, Lurk.Lin.auxBelow_zero, Lurk.Lin.auxBelow_one,
          Lurk.Lin.auxBelow_natCast,
          and_true, true_and, Nat.add_zero, Nat.zero_add] at *))
    catch _ => pure ()
    if (← Elab.Tactic.getGoals).isEmpty then return
    CausalityMeta.splitAllAndHyps
    CausalityMeta.solveCausalGoals
  | `(tactic| circuit_causal [$args,*]) => do
    let g ← Elab.Tactic.getMainGoal
    let isGC ← g.withContext do
      let ty ← Meta.whnfR (← g.getType)
      return ty.isAppOf ``Lurk.GadgetCausal
    if isGC then
      Elab.Tactic.evalTactic (← `(tactic| intro n x hx))
    try
      Elab.Tactic.evalTactic (← `(tactic|
        simp only [Lurk.opsCausal_nil, Lurk.opsCausal_alloc, Lurk.opsCausal_allocN,
          Lurk.opsCausal_enforce, Lurk.opsCausal_enter, Lurk.opsCausal_exit, Lurk.opsCausal_fail,
          Lurk.opsCausal_append,
          Lurk.opsCausal_pure, Lurk.opsCausal_pure_eq, Lurk.opsCausal_bind, Lurk.opsCausal_bind_eq,
          Lurk.opsCausal_seqRight, Lurk.opsCausal_seqR, Lurk.opsCausal_seqLeft, Lurk.opsCausal_map,
          Lurk.opsCausal_scope, Lurk.opsCausal_alloc_circuit, Lurk.opsCausal_allocN_circuit,
          Lurk.opsCausal_enforce_circuit, Lurk.opsCausal_fail_circuit, Lurk.opsCausal_materialize,
          Lurk.allocCount_nil, Lurk.allocCount_cons, Lurk.allocCount_append,
          Lurk.Op.allocCount_alloc, Lurk.Op.allocCount_allocN, Lurk.Op.allocCount_enforce,
          Lurk.Op.allocCount_enter, Lurk.Op.allocCount_exit, Lurk.Op.allocCount_fail,
          Lurk.Circuit.output_pure, Lurk.Circuit.ops_pure, Lurk.Circuit.size_pure,
          Lurk.Circuit.output_bind, Lurk.Circuit.ops_bind, Lurk.Circuit.size_bind,
          Lurk.Circuit.output_fmap, Lurk.Circuit.ops_fmap, Lurk.Circuit.size_fmap,
          Lurk.Circuit.output_seqR, Lurk.Circuit.ops_seqR, Lurk.Circuit.size_seqR,
          Lurk.Circuit.output_seqLeft, Lurk.Circuit.ops_seqLeft, Lurk.Circuit.size_seqLeft,
          Lurk.output_alloc, Lurk.ops_alloc, Lurk.size_alloc,
          Lurk.output_allocN, Lurk.ops_allocN, Lurk.size_allocN,
          Lurk.output_enforce, Lurk.ops_enforce, Lurk.size_enforce,
          Lurk.output_fail, Lurk.ops_fail, Lurk.size_fail,
          Lurk.guard_true, Lurk.guard_false,
          Lurk.output_scope, Lurk.ops_scope, Lurk.size_scope,
          Lurk.output_materialize, Lurk.ops_materialize, Lurk.size_materialize,
          Lurk.allWires_single, Lurk.allWires_const, Lurk.allWires_both, Lurk.allWires_pair,
          Lurk.allWires_vecOf, Lurk.allWires_listOf, Lurk.allWires_arrayOf,
          Lurk.Lin.auxBelow_var_pub, Lurk.Lin.auxBelow_var_aux, Lurk.Lin.auxBelow_const,
          Lurk.Lin.auxBelow_add, Lurk.Lin.auxBelow_sub, Lurk.Lin.auxBelow_neg,
          Lurk.Lin.auxBelow_scale, Lurk.Lin.auxBelow_zero, Lurk.Lin.auxBelow_one,
          Lurk.Lin.auxBelow_natCast,
          and_true, true_and, Nat.add_zero, Nat.zero_add, $args,*] at *))
    catch _ => pure ()
    if (← Elab.Tactic.getGoals).isEmpty then return
    CausalityMeta.splitAllAndHyps
    CausalityMeta.solveCausalGoals

end CausalityTactics

end Lurk
