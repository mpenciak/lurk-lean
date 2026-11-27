module

public import Lurk.Lang.CEK
public import LurkProofs.VM.Collision
public import Std.Data.HashMap.Lemmas
public import Std.WP

/-!
# Fuel-Free Big-Step Semantics, Omni-WP, and CEK Adequacy (`LurkProofs.Lang.BigStep`)

Implements the fuel-free inductive big-step operational semantics `BigStep` for mini-Lurk 2.0,
a bespoke `Std.WP.WP` omni-semantics for `Lang.Expr`, `Lang.Cont`, and `Lang.State` with local
`@[spec]` Hoare triples (`§7.2`, `D88`), canonical `cek_steps_terminal_has_val`, adequacy with
respect to the small-step CEK machine `CEK.Steps`, `@[grind]` commitment-oracle monotonicity
(`OracleExtends`), and soundness/completeness of the executable `evalFuel` interpreter
(see `docs/lurk-design.md` Section 5.4; decision `D57`).
-/

set_option experimental.vcgen true

@[expose] public section

namespace LurkProofs.Lang

open Lurk
open Lurk.Lang

/-! ## Big-Step Result and Inductive Semantics -/

/-- Outcome of big-step evaluation: either a runtime value or a deterministic runtime error. -/
inductive Result where
  | val (v : Val)
  | err
  deriving DecidableEq, Repr

/-- Fuel-free inductive big-step operational semantics for mini-Lurk 2.0, matching `CEK.step?`
exactly on every `Expr` constructor and error propagation case. Calls to `open`/`secret` on a
`Comm`/`Num` digest missing from `co` have no derivation (matching stuck `none` in `CEK.step?`). -/
inductive BigStep (co : CommOracle) : Env → Expr → Result → Prop where
  | val (env : Env) (v : Val) :
      BigStep co env (.val v) (.val v)
  | var_ok {env : Env} {idx : Nat} {v : Val} :
      env[idx]? = some v →
      BigStep co env (.var idx) (.val v)
  | var_err {env : Env} {idx : Nat} :
      env[idx]? = none →
      BigStep co env (.var idx) .err
  | lam (env : Env) (body : Expr) :
      BigStep co env (.lam body) (.val (.closure body env))
  | letrec {env : Env} {fnBody body : Expr} {r : Result} :
      BigStep co (.recClosure fnBody env :: env) body r →
      BigStep co env (.letrec fnBody body) r
  | let_ok {env : Env} {rhs body : Expr} {v : Val} {r : Result} :
      BigStep co env rhs (.val v) →
      BigStep co (v :: env) body r →
      BigStep co env (.let_ rhs body) r
  | let_err {env : Env} {rhs body : Expr} :
      BigStep co env rhs .err →
      BigStep co env (.let_ rhs body) .err
  | app_fn_err {env : Env} {fn arg : Expr} :
      BigStep co env fn .err →
      BigStep co env (.app fn arg) .err
  | app_arg_err {env : Env} {fn arg : Expr} {fv : Val} :
      BigStep co env fn (.val fv) →
      BigStep co env arg .err →
      BigStep co env (.app fn arg) .err
  | app_closure {env cEnv : Env} {fn arg body : Expr} {av : Val} {r : Result} :
      BigStep co env fn (.val (.closure body cEnv)) →
      BigStep co env arg (.val av) →
      BigStep co (av :: cEnv) body r →
      BigStep co env (.app fn arg) r
  | app_recClosure {env cEnv : Env} {fn arg fnBody : Expr} {av : Val} {r : Result} :
      BigStep co env fn (.val (.recClosure fnBody cEnv)) →
      BigStep co env arg (.val av) →
      BigStep co (av :: .recClosure fnBody cEnv :: cEnv) fnBody r →
      BigStep co env (.app fn arg) r
  | app_nonFunc {env : Env} {fn arg : Expr} {fv av : Val} :
      BigStep co env fn (.val fv) →
      BigStep co env arg (.val av) →
      (∀ body cEnv, fv ≠ .closure body cEnv) →
      (∀ fnBody cEnv, fv ≠ .recClosure fnBody cEnv) →
      BigStep co env (.app fn arg) .err
  | if_err {env : Env} {cond thenBranch elseBranch : Expr} :
      BigStep co env cond .err →
      BigStep co env (.if_ cond thenBranch elseBranch) .err
  | if_false {env : Env} {cond thenBranch elseBranch : Expr} {r : Result} :
      BigStep co env cond (.val .nil) →
      BigStep co env elseBranch r →
      BigStep co env (.if_ cond thenBranch elseBranch) r
  | if_true {env : Env} {cond thenBranch elseBranch : Expr} {v : Val} {r : Result} :
      BigStep co env cond (.val v) →
      v ≠ .nil →
      BigStep co env thenBranch r →
      BigStep co env (.if_ cond thenBranch elseBranch) r
  | unop_err {env : Env} {op : Op1} {arg : Expr} :
      BigStep co env arg .err →
      BigStep co env (.unop op arg) .err
  | unop_ok {env : Env} {op : Op1} {arg : Expr} {v v' : Val} :
      BigStep co env arg (.val v) →
      evalOp1 co op v = .ok v' →
      BigStep co env (.unop op arg) (.val v')
  | unop_typeError {env : Env} {op : Op1} {arg : Expr} {v : Val} :
      BigStep co env arg (.val v) →
      evalOp1 co op v = .typeError →
      BigStep co env (.unop op arg) .err
  | binop_err1 {env : Env} {op : Op2} {a1 a2 : Expr} :
      BigStep co env a1 .err →
      BigStep co env (.binop op a1 a2) .err
  | binop_err2 {env : Env} {op : Op2} {a1 a2 : Expr} {v1 : Val} :
      BigStep co env a1 (.val v1) →
      BigStep co env a2 .err →
      BigStep co env (.binop op a1 a2) .err
  | binop_ok {env : Env} {op : Op2} {a1 a2 : Expr} {v1 v2 v' : Val} :
      BigStep co env a1 (.val v1) →
      BigStep co env a2 (.val v2) →
      evalOp2 op v1 v2 = .ok v' →
      BigStep co env (.binop op a1 a2) (.val v')
  | binop_error {env : Env} {op : Op2} {a1 a2 : Expr} {v1 v2 : Val} :
      BigStep co env a1 (.val v1) →
      BigStep co env a2 (.val v2) →
      evalOp2 op v1 v2 = .error →
      BigStep co env (.binop op a1 a2) .err

/-- `BigStep` is deterministic: any expression evaluates to at most one `Result`. -/
theorem BigStep.det {co : CommOracle} {env : Env} {e : Expr} {r1 r2 : Result}
    (h1 : BigStep co env e r1) (h2 : BigStep co env e r2) : r1 = r2 := by
  induction h1 generalizing r2 with
  | val => cases h2; rfl
  | var_ok hget =>
    cases h2 with
    | var_ok hget2 => rw [hget] at hget2; cases hget2; rfl
    | var_err hget2 => rw [hget] at hget2; cases hget2
  | var_err hget =>
    cases h2 with
    | var_ok hget2 => rw [hget] at hget2; cases hget2
    | var_err => rfl
  | lam => cases h2; rfl
  | letrec _ ih => cases h2 with | letrec h2' => exact ih h2'
  | let_ok _ _ ih1 ih2 =>
    cases h2 with
    | let_ok h2r h2b =>
      have hv := ih1 h2r; cases hv; exact ih2 h2b
    | let_err h2r =>
      have hv := ih1 h2r; cases hv
  | let_err _ ih =>
    cases h2 with
    | let_ok h2r _ => have hv := ih h2r; cases hv
    | let_err => rfl
  | app_fn_err _ ih =>
    cases h2 with
    | app_fn_err => rfl
    | app_arg_err hfn _ => have h := ih hfn; cases h
    | app_closure hfn _ _ => have h := ih hfn; cases h
    | app_recClosure hfn _ _ => have h := ih hfn; cases h
    | app_nonFunc hfn _ _ _ => have h := ih hfn; cases h
  | app_arg_err _ _ ihf iha =>
    cases h2 with
    | app_fn_err hfn => have h := ihf hfn; cases h
    | app_arg_err => rfl
    | app_closure _ harg _ => have h := iha harg; cases h
    | app_recClosure _ harg _ => have h := iha harg; cases h
    | app_nonFunc _ harg _ _ => have h := iha harg; cases h
  | app_closure _ _ _ ihf iha ihb =>
    cases h2 with
    | app_fn_err hfn => have h := ihf hfn; cases h
    | app_arg_err _ harg => have h := iha harg; cases h
    | app_closure hfn harg hbody =>
      have hf := ihf hfn; cases hf
      have ha := iha harg; cases ha
      exact ihb hbody
    | app_recClosure hfn _ _ => have hf := ihf hfn; cases hf
    | app_nonFunc hfn _ hnc _ =>
      have hf := ihf hfn; cases hf
      exact absurd rfl (hnc _ _)
  | app_recClosure _ _ _ ihf iha ihb =>
    cases h2 with
    | app_fn_err hfn => have h := ihf hfn; cases h
    | app_arg_err _ harg => have h := iha harg; cases h
    | app_closure hfn _ _ => have hf := ihf hfn; cases hf
    | app_recClosure hfn harg hbody =>
      have hf := ihf hfn; cases hf
      have ha := iha harg; cases ha
      exact ihb hbody
    | app_nonFunc hfn _ _ hnrc =>
      have hf := ihf hfn; cases hf
      exact absurd rfl (hnrc _ _)
  | app_nonFunc _ _ hnc hnrc ihf iha =>
    cases h2 with
    | app_fn_err hfn => have h := ihf hfn; cases h
    | app_arg_err _ harg => have h := iha harg; cases h
    | app_closure hfn _ _ =>
      have hf := ihf hfn; cases hf
      exact absurd rfl (hnc _ _)
    | app_recClosure hfn _ _ =>
      have hf := ihf hfn; cases hf
      exact absurd rfl (hnrc _ _)
    | app_nonFunc => rfl
  | if_err _ ih =>
    cases h2 with
    | if_err => rfl
    | if_false hc _ => have h := ih hc; cases h
    | if_true hc _ _ => have h := ih hc; cases h
  | if_false _ _ ihc ihe =>
    cases h2 with
    | if_err hc => have h := ihc hc; cases h
    | if_false _ he => exact ihe he
    | if_true hc hne _ =>
      have h := ihc hc; cases h; exact absurd rfl hne
  | if_true _ hne _ ihc iht =>
    cases h2 with
    | if_err hc => have h := ihc hc; cases h
    | if_false hc _ =>
      have h := ihc hc; cases h; exact absurd rfl hne
    | if_true _ _ ht => exact iht ht
  | unop_err _ ih =>
    cases h2 with
    | unop_err => rfl
    | unop_ok ha _ => have h := ih ha; cases h
    | unop_typeError ha _ => have h := ih ha; cases h
  | unop_ok _ hop ih =>
    cases h2 with
    | unop_err ha => have h := ih ha; cases h
    | unop_ok ha hop2 =>
      have h := ih ha; cases h
      rw [hop] at hop2; cases hop2; rfl
    | unop_typeError ha hop2 =>
      have h := ih ha; cases h
      rw [hop] at hop2; cases hop2
  | unop_typeError _ hop ih =>
    cases h2 with
    | unop_err ha => have h := ih ha; cases h
    | unop_ok ha hop2 =>
      have h := ih ha; cases h
      rw [hop] at hop2; cases hop2
    | unop_typeError => rfl
  | binop_err1 _ ih =>
    cases h2 with
    | binop_err1 => rfl
    | binop_err2 ha1 _ => have h := ih ha1; cases h
    | binop_ok ha1 _ _ => have h := ih ha1; cases h
    | binop_error ha1 _ _ => have h := ih ha1; cases h
  | binop_err2 _ _ ih1 ih2 =>
    cases h2 with
    | binop_err1 ha1 => have h := ih1 ha1; cases h
    | binop_err2 => rfl
    | binop_ok _ ha2 _ => have h := ih2 ha2; cases h
    | binop_error _ ha2 _ => have h := ih2 ha2; cases h
  | binop_ok _ _ hop ih1 ih2 =>
    cases h2 with
    | binop_err1 ha1 => have h := ih1 ha1; cases h
    | binop_err2 _ ha2 => have h := ih2 ha2; cases h
    | binop_ok ha1 ha2 hop2 =>
      have h1' := ih1 ha1; cases h1'
      have h2' := ih2 ha2; cases h2'
      rw [hop] at hop2; cases hop2; rfl
    | binop_error ha1 ha2 hop2 =>
      have h1' := ih1 ha1; cases h1'
      have h2' := ih2 ha2; cases h2'
      rw [hop] at hop2; cases hop2
  | binop_error _ _ hop ih1 ih2 =>
    cases h2 with
    | binop_err1 ha1 => have h := ih1 ha1; cases h
    | binop_err2 _ ha2 => have h := ih2 ha2; cases h
    | binop_ok ha1 ha2 hop2 =>
      have h1' := ih1 ha1; cases h1'
      have h2' := ih2 ha2; cases h2'
      rw [hop] at hop2; cases hop2
    | binop_error => rfl

/-! ## `CEK.Steps` Helper Lemmas -/

theorem CEK.Steps.single {co : CommOracle} {s1 s2 : State}
    (h : CEK.step? co s1 = some s2) : CEK.Steps co 1 s1 s2 :=
  CEK.Steps.step h (CEK.Steps.refl s2)

theorem CEK.Steps.trans {co : CommOracle} {n1 n2 : Nat} {s1 s2 s3 : State}
    (h1 : CEK.Steps co n1 s1 s2) (h2 : CEK.Steps co n2 s2 s3) :
    CEK.Steps co (n1 + n2) s1 s3 := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
    simpa [Nat.succ_add] using CEK.Steps.step hs (ih h2)

theorem CEK.steps_iff_stepN? {co : CommOracle} {n : Nat} {s1 s2 : State} :
    CEK.Steps co n s1 s2 ↔ CEK.stepN? co n s1 = some s2 := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | step hs _ ih => simp [CEK.stepN?, hs, ih]
  · intro h
    induction n generalizing s1 with
    | zero =>
      simp [CEK.stepN?] at h
      subst h
      exact CEK.Steps.refl s1
    | succ n ih =>
      simp only [CEK.stepN?] at h
      cases hstep : CEK.step? co s1 with
      | none => rw [hstep] at h; cases h
      | some s' =>
        rw [hstep] at h
        exact CEK.Steps.step hstep (ih h)

theorem CEK.Steps.det {co : CommOracle} {n : Nat} {s s1 s2 : State}
    (h1 : CEK.Steps co n s s1) (h2 : CEK.Steps co n s s2) : s1 = s2 := by
  rw [CEK.steps_iff_stepN?] at h1 h2
  rw [h1] at h2
  cases h2
  rfl

theorem CEK.step?_terminal (co : CommOracle) (c : Control) (env : Env) :
    CEK.step? co ⟨c, env, .terminal⟩ = some ⟨c, env, .terminal⟩ := rfl

theorem CEK.step?_error (co : CommOracle) (c : Control) (env : Env) :
    CEK.step? co ⟨c, env, .error⟩ = some ⟨c, env, .error⟩ := rfl

theorem CEK.Steps.terminal_eq {co : CommOracle} {n : Nat} {c : Control} {env : Env} {s : State}
    (h : CEK.Steps co n ⟨c, env, .terminal⟩ s) : s = ⟨c, env, .terminal⟩ := by
  induction n with
  | zero => cases h; rfl
  | succ n ih =>
    cases h with
    | step hstep hrest =>
      rw [CEK.step?_terminal] at hstep
      cases hstep
      exact ih hrest

theorem CEK.Steps.error_eq {co : CommOracle} {n : Nat} {c : Control} {env : Env} {s : State}
    (h : CEK.Steps co n ⟨c, env, .error⟩ s) : s = ⟨c, env, .error⟩ := by
  induction n with
  | zero => cases h; rfl
  | succ n ih =>
    cases h with
    | step hstep hrest =>
      rw [CEK.step?_error] at hstep
      cases hstep
      exact ih hrest

/-! ## Forward Adequacy (`BigStep → CEK.Steps`) -/

private theorem step?_nonStop_expr (co : CommOracle) (e : Expr) (env : Env) (k : Cont)
    (hk1 : k ≠ .terminal) (hk2 : k ≠ .error) :
    CEK.step? co ⟨.expr e, env, k⟩ =
      match e with
      | .val v =>
        match k with
        | .outermost => some ⟨.expr (.val v), [], .terminal⟩
        | .arg argE savedEnv k' => some ⟨.expr argE, savedEnv, .func v k'⟩
        | .func (.closure body closedEnv) k' => some ⟨.expr body, v :: closedEnv, k'⟩
        | .func (.recClosure fnBody closedEnv) k' =>
          some ⟨.expr fnBody, v :: .recClosure fnBody closedEnv :: closedEnv, k'⟩
        | .func _ _ => some State.errorState
        | .let_ body savedEnv k' => some ⟨.expr body, v :: savedEnv, k'⟩
        | .if_ thenE elseE savedEnv k' =>
          if v == .nil then some ⟨.expr elseE, savedEnv, k'⟩ else some ⟨.expr thenE, savedEnv, k'⟩
        | .unop op k' =>
          match evalOp1 co op v with
          | .ok v' => some ⟨.expr (.val v'), env, k'⟩
          | .typeError => some State.errorState
          | .missingPreimage => none
        | .binop1 op arg2 savedEnv k' => some ⟨.expr arg2, savedEnv, .binop2 op v k'⟩
        | .binop2 op v1 k' =>
          match evalOp2 op v1 v with
          | .ok v' => some ⟨.expr (.val v'), env, k'⟩
          | .error => some State.errorState
        | .lookup _ _ => some State.errorState
        | .terminal | .error => some ⟨.expr (.val v), env, k⟩
      | .var idx =>
        match idx, env with
        | 0, v0 :: _ => some ⟨.expr (.val v0), env, k⟩
        | 1, _ :: v1 :: _ => some ⟨.expr (.val v1), env, k⟩
        | 2, _ :: _ :: v2 :: _ => some ⟨.expr (.val v2), env, k⟩
        | 3, _ :: _ :: _ :: v3 :: _ => some ⟨.expr (.val v3), env, k⟩
        | idx' + 4, _ :: _ :: _ :: _ :: rest4 => some ⟨.lookup idx', rest4, .lookup env k⟩
        | _, _ => some State.errorState
      | .lam body => some ⟨.expr (.val (.closure body env)), env, k⟩
      | .letrec fnBody body => some ⟨.expr body, .recClosure fnBody env :: env, k⟩
      | .app fnE argE => some ⟨.expr fnE, env, .arg argE env k⟩
      | .let_ rhs body => some ⟨.expr rhs, env, .let_ body env k⟩
      | .if_ condE thenE elseE => some ⟨.expr condE, env, .if_ thenE elseE env k⟩
      | .unop op argE => some ⟨.expr argE, env, .unop op k⟩
      | .binop op arg1 arg2 => some ⟨.expr arg1, env, .binop1 op arg2 env k⟩ := by
  cases k with
  | terminal => exact absurd rfl hk1
  | error => exact absurd rfl hk2
  | func fv _ =>
    cases e with
    | val _ => cases fv <;> rfl
    | _ => rfl
  | _ => cases e <;> rfl

private theorem lookup_ok_steps {co : CommOracle} {idx : Nat} {env savedEnv : Env}
    {v : Val} {k : Cont} (hget : env[idx]? = some v) :
    ∃ n, CEK.Steps co n ⟨.lookup idx, env, .lookup savedEnv k⟩ ⟨.expr (.val v), savedEnv, k⟩ := by
  induction idx using Nat.strongRecOn generalizing env with
  | ind idx ih =>
    match idx, env with
    | 0, x :: _ =>
      simp only [List.getElem?_cons_zero] at hget; cases hget
      exact ⟨1, CEK.Steps.single rfl⟩
    | 1, _ :: x :: _ =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hget; cases hget
      exact ⟨1, CEK.Steps.single rfl⟩
    | 2, _ :: _ :: x :: _ =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hget; cases hget
      exact ⟨1, CEK.Steps.single rfl⟩
    | 3, _ :: _ :: _ :: x :: _ =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hget; cases hget
      exact ⟨1, CEK.Steps.single rfl⟩
    | idx' + 4, _ :: _ :: _ :: _ :: rest4 =>
      simp only [List.getElem?_cons_succ] at hget
      obtain ⟨n, hn⟩ := ih idx' (by omega) hget
      exact ⟨n + 1, CEK.Steps.step rfl hn⟩
    | _, [] | _ + 1, [_] | _ + 2, [_, _] | _ + 3, [_, _, _] =>
      simp at hget

private theorem lookup_err_steps {co : CommOracle} {idx : Nat} {env savedEnv : Env}
    {k : Cont} (hget : env[idx]? = none) :
    ∃ n, CEK.Steps co n ⟨.lookup idx, env, .lookup savedEnv k⟩ State.errorState := by
  induction idx using Nat.strongRecOn generalizing env with
  | ind idx ih =>
    match idx, env with
    | 0, _ :: _ => simp at hget
    | 1, _ :: _ :: _ => simp at hget
    | 2, _ :: _ :: _ :: _ => simp at hget
    | 3, _ :: _ :: _ :: _ :: _ => simp at hget
    | idx' + 4, _ :: _ :: _ :: _ :: rest4 =>
      simp only [List.getElem?_cons_succ] at hget
      obtain ⟨n, hn⟩ := ih idx' (by omega) hget
      exact ⟨n + 1, CEK.Steps.step rfl hn⟩
    | _, [] | _ + 1, [_] | _ + 2, [_, _] | _ + 3, [_, _, _] =>
      refine ⟨1, CEK.Steps.single ?_⟩
      simp only [CEK.step?]

/-- Generalized forward adequacy over any non-terminal, non-error continuation `k`. -/
theorem BigStep.toCEK_cont {co : CommOracle} {env : Env} {e : Expr} {r : Result}
    (h : BigStep co env e r) :
    ∀ k, k ≠ .terminal → k ≠ .error →
      match r with
      | .val v => ∃ n env', CEK.Steps co n ⟨.expr e, env, k⟩ ⟨.expr (.val v), env', k⟩
      | .err => ∃ n, CEK.Steps co n ⟨.expr e, env, k⟩ State.errorState := by
  induction h with
  | val env v =>
    intro k _ _
    exact ⟨0, env, CEK.Steps.refl _⟩
  | @var_ok env idx v hget =>
    intro k hk1 hk2
    match idx, env with
    | 0, x :: rest =>
      simp only [List.getElem?_cons_zero] at hget; cases hget
      refine ⟨1, v :: rest, CEK.Steps.single ?_⟩
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    | 1, x0 :: x1 :: rest =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hget; cases hget
      refine ⟨1, x0 :: v :: rest, CEK.Steps.single ?_⟩
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    | 2, x0 :: x1 :: x2 :: rest =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hget; cases hget
      refine ⟨1, x0 :: x1 :: v :: rest, CEK.Steps.single ?_⟩
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    | 3, x0 :: x1 :: x2 :: x3 :: rest =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hget; cases hget
      refine ⟨1, x0 :: x1 :: x2 :: v :: rest, CEK.Steps.single ?_⟩
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    | idx' + 4, x0 :: x1 :: x2 :: x3 :: rest4 =>
      simp only [List.getElem?_cons_succ] at hget
      obtain ⟨n, hn⟩ := lookup_ok_steps (co := co) (savedEnv := x0 :: x1 :: x2 :: x3 :: rest4) (k := k) hget
      refine ⟨n + 1, x0 :: x1 :: x2 :: x3 :: rest4, CEK.Steps.step ?_ hn⟩
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    | _, [] | _ + 1, [_] | _ + 2, [_, _] | _ + 3, [_, _, _] =>
      simp at hget
  | @var_err env idx hget =>
    intro k hk1 hk2
    match idx, env with
    | 0, _ :: _ => simp at hget
    | 1, _ :: _ :: _ => simp at hget
    | 2, _ :: _ :: _ :: _ => simp at hget
    | 3, _ :: _ :: _ :: _ :: _ => simp at hget
    | idx' + 4, x0 :: x1 :: x2 :: x3 :: rest4 =>
      simp only [List.getElem?_cons_succ] at hget
      obtain ⟨n, hn⟩ := lookup_err_steps (co := co) (savedEnv := x0 :: x1 :: x2 :: x3 :: rest4) (k := k) hget
      refine ⟨n + 1, CEK.Steps.step ?_ hn⟩
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    | _, [] | _ + 1, [_] | _ + 2, [_, _] | _ + 3, [_, _, _] =>
      refine ⟨1, CEK.Steps.single ?_⟩
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
      dsimp only; split <;> first | rfl | omega | (exfalso; simp_all)
  | lam env body =>
    intro k hk1 hk2
    refine ⟨1, env, CEK.Steps.single ?_⟩
    rw [step?_nonStop_expr co _ _ k hk1 hk2]
  | @letrec env fnBody body r _ ih =>
    intro k hk1 hk2
    have hstep : CEK.step? co ⟨.expr (.letrec fnBody body), env, k⟩ =
        some ⟨.expr body, .recClosure fnBody env :: env, k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    cases r with
    | val v =>
      obtain ⟨n, env', hn⟩ := ih k hk1 hk2
      exact ⟨n + 1, env', CEK.Steps.step hstep hn⟩
    | err =>
      obtain ⟨n, hn⟩ := ih k hk1 hk2
      exact ⟨n + 1, CEK.Steps.step hstep hn⟩
  | @let_ok env rhs body v r _ _ ihRhs ihBody =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.let_ rhs body), env, k⟩ =
        some ⟨.expr rhs, env, .let_ body env k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, env1, hn1⟩ := ihRhs (.let_ body env k) (by simp) (by simp)
    have hstep2 : CEK.step? co ⟨.expr (.val v), env1, .let_ body env k⟩ =
        some ⟨.expr body, v :: env, k⟩ := rfl
    cases r with
    | val v' =>
      obtain ⟨n2, env2, hn2⟩ := ihBody k hk1 hk2
      exact ⟨_, env2, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.step hstep2 hn2))⟩
    | err =>
      obtain ⟨n2, hn2⟩ := ihBody k hk1 hk2
      exact ⟨_, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.step hstep2 hn2))⟩
  | @let_err env rhs body _ ihRhs =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.let_ rhs body), env, k⟩ =
        some ⟨.expr rhs, env, .let_ body env k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, hn1⟩ := ihRhs (.let_ body env k) (by simp) (by simp)
    exact ⟨n1 + 1, CEK.Steps.step hstep1 hn1⟩
  | @app_fn_err env fn arg _ ihFn =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.app fn arg), env, k⟩ =
        some ⟨.expr fn, env, .arg arg env k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, hn1⟩ := ihFn (.arg arg env k) (by simp) (by simp)
    exact ⟨n1 + 1, CEK.Steps.step hstep1 hn1⟩
  | @app_arg_err env fn arg fv _ _ ihFn ihArg =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.app fn arg), env, k⟩ =
        some ⟨.expr fn, env, .arg arg env k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, env1, hn1⟩ := ihFn (.arg arg env k) (by simp) (by simp)
    have hstep2 : CEK.step? co ⟨.expr (.val fv), env1, .arg arg env k⟩ =
        some ⟨.expr arg, env, .func fv k⟩ := rfl
    obtain ⟨n2, hn2⟩ := ihArg (.func fv k) (by simp) (by simp)
    exact ⟨_, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.step hstep2 hn2))⟩
  | @app_closure env cEnv fn arg body av r _ _ _ ihFn ihArg ihBody =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.app fn arg), env, k⟩ =
        some ⟨.expr fn, env, .arg arg env k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, env1, hn1⟩ := ihFn (.arg arg env k) (by simp) (by simp)
    have hstep2 : CEK.step? co ⟨.expr (.val (.closure body cEnv)), env1, .arg arg env k⟩ =
        some ⟨.expr arg, env, .func (.closure body cEnv) k⟩ := rfl
    obtain ⟨n2, env2, hn2⟩ := ihArg (.func (.closure body cEnv) k) (by simp) (by simp)
    have hstep3 : CEK.step? co ⟨.expr (.val av), env2, .func (.closure body cEnv) k⟩ =
        some ⟨.expr body, av :: cEnv, k⟩ := rfl
    cases r with
    | val v' =>
      obtain ⟨n3, env3, hn3⟩ := ihBody k hk1 hk2
      exact ⟨_, env3, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.step hstep2
        (CEK.Steps.trans hn2 (CEK.Steps.step hstep3 hn3))))⟩
    | err =>
      obtain ⟨n3, hn3⟩ := ihBody k hk1 hk2
      exact ⟨_, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.step hstep2
        (CEK.Steps.trans hn2 (CEK.Steps.step hstep3 hn3))))⟩
  | @app_recClosure env cEnv fn arg fnBody av r _ _ _ ihFn ihArg ihBody =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.app fn arg), env, k⟩ =
        some ⟨.expr fn, env, .arg arg env k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, env1, hn1⟩ := ihFn (.arg arg env k) (by simp) (by simp)
    have hstep2 : CEK.step? co ⟨.expr (.val (.recClosure fnBody cEnv)), env1, .arg arg env k⟩ =
        some ⟨.expr arg, env, .func (.recClosure fnBody cEnv) k⟩ := rfl
    obtain ⟨n2, env2, hn2⟩ := ihArg (.func (.recClosure fnBody cEnv) k) (by simp) (by simp)
    have hstep3 : CEK.step? co ⟨.expr (.val av), env2, .func (.recClosure fnBody cEnv) k⟩ =
        some ⟨.expr fnBody, av :: .recClosure fnBody cEnv :: cEnv, k⟩ := rfl
    cases r with
    | val v' =>
      obtain ⟨n3, env3, hn3⟩ := ihBody k hk1 hk2
      exact ⟨_, env3, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.step hstep2
        (CEK.Steps.trans hn2 (CEK.Steps.step hstep3 hn3))))⟩
    | err =>
      obtain ⟨n3, hn3⟩ := ihBody k hk1 hk2
      exact ⟨_, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.step hstep2
        (CEK.Steps.trans hn2 (CEK.Steps.step hstep3 hn3))))⟩
  | @app_nonFunc env fn arg fv av _ _ hnc hnrc ihFn ihArg =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.app fn arg), env, k⟩ =
        some ⟨.expr fn, env, .arg arg env k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, env1, hn1⟩ := ihFn (.arg arg env k) (by simp) (by simp)
    have hstep2 : CEK.step? co ⟨.expr (.val fv), env1, .arg arg env k⟩ =
        some ⟨.expr arg, env, .func fv k⟩ := rfl
    obtain ⟨n2, env2, hn2⟩ := ihArg (.func fv k) (by simp) (by simp)
    have hstep3 : CEK.step? co ⟨.expr (.val av), env2, .func fv k⟩ = some State.errorState := by
      cases fv with
      | closure b e => exact absurd rfl (hnc b e)
      | recClosure b e => exact absurd rfl (hnrc b e)
      | _ => rfl
    exact ⟨_, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.step hstep2
      (CEK.Steps.trans hn2 (CEK.Steps.single hstep3))))⟩
  | @if_err env cond thenBranch elseBranch _ ihCond =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.if_ cond thenBranch elseBranch), env, k⟩ =
        some ⟨.expr cond, env, .if_ thenBranch elseBranch env k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, hn1⟩ := ihCond (.if_ thenBranch elseBranch env k) (by simp) (by simp)
    exact ⟨n1 + 1, CEK.Steps.step hstep1 hn1⟩
  | @if_false env cond thenBranch elseBranch r _ _ ihCond ihElse =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.if_ cond thenBranch elseBranch), env, k⟩ =
        some ⟨.expr cond, env, .if_ thenBranch elseBranch env k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, env1, hn1⟩ := ihCond (.if_ thenBranch elseBranch env k) (by simp) (by simp)
    have hstep2 : CEK.step? co ⟨.expr (.val .nil), env1, .if_ thenBranch elseBranch env k⟩ =
        some ⟨.expr elseBranch, env, k⟩ := rfl
    cases r with
    | val v' =>
      obtain ⟨n2, env2, hn2⟩ := ihElse k hk1 hk2
      exact ⟨_, env2, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.step hstep2 hn2))⟩
    | err =>
      obtain ⟨n2, hn2⟩ := ihElse k hk1 hk2
      exact ⟨_, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.step hstep2 hn2))⟩
  | @if_true env cond thenBranch elseBranch v r _ hne _ ihCond ihThen =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.if_ cond thenBranch elseBranch), env, k⟩ =
        some ⟨.expr cond, env, .if_ thenBranch elseBranch env k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, env1, hn1⟩ := ihCond (.if_ thenBranch elseBranch env k) (by simp) (by simp)
    have hbeq : (v == .nil) = false := beq_false_of_ne hne
    have hstep2 : CEK.step? co ⟨.expr (.val v), env1, .if_ thenBranch elseBranch env k⟩ =
        some ⟨.expr thenBranch, env, k⟩ := by
      simp [CEK.step?, hbeq]
    cases r with
    | val v' =>
      obtain ⟨n2, env2, hn2⟩ := ihThen k hk1 hk2
      exact ⟨_, env2, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.step hstep2 hn2))⟩
    | err =>
      obtain ⟨n2, hn2⟩ := ihThen k hk1 hk2
      exact ⟨_, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.step hstep2 hn2))⟩
  | @unop_err env op arg _ ihArg =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.unop op arg), env, k⟩ =
        some ⟨.expr arg, env, .unop op k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, hn1⟩ := ihArg (.unop op k) (by simp) (by simp)
    exact ⟨n1 + 1, CEK.Steps.step hstep1 hn1⟩
  | @unop_ok env op arg v v' _ hop ihArg =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.unop op arg), env, k⟩ =
        some ⟨.expr arg, env, .unop op k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, env1, hn1⟩ := ihArg (.unop op k) (by simp) (by simp)
    have hstep2 : CEK.step? co ⟨.expr (.val v), env1, .unop op k⟩ =
        some ⟨.expr (.val v'), env1, k⟩ := by
      simp [CEK.step?, hop]
    exact ⟨_, env1, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.single hstep2))⟩
  | @unop_typeError env op arg v _ hop ihArg =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.unop op arg), env, k⟩ =
        some ⟨.expr arg, env, .unop op k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, env1, hn1⟩ := ihArg (.unop op k) (by simp) (by simp)
    have hstep2 : CEK.step? co ⟨.expr (.val v), env1, .unop op k⟩ = some State.errorState := by
      simp [CEK.step?, hop]
    exact ⟨_, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.single hstep2))⟩
  | @binop_err1 env op a1 a2 _ ih1 =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.binop op a1 a2), env, k⟩ =
        some ⟨.expr a1, env, .binop1 op a2 env k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, hn1⟩ := ih1 (.binop1 op a2 env k) (by simp) (by simp)
    exact ⟨n1 + 1, CEK.Steps.step hstep1 hn1⟩
  | @binop_err2 env op a1 a2 v1 _ _ ih1 ih2 =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.binop op a1 a2), env, k⟩ =
        some ⟨.expr a1, env, .binop1 op a2 env k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, env1, hn1⟩ := ih1 (.binop1 op a2 env k) (by simp) (by simp)
    have hstep2 : CEK.step? co ⟨.expr (.val v1), env1, .binop1 op a2 env k⟩ =
        some ⟨.expr a2, env, .binop2 op v1 k⟩ := rfl
    obtain ⟨n2, hn2⟩ := ih2 (.binop2 op v1 k) (by simp) (by simp)
    exact ⟨_, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.step hstep2 hn2))⟩
  | @binop_ok env op a1 a2 v1 v2 v' _ _ hop ih1 ih2 =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.binop op a1 a2), env, k⟩ =
        some ⟨.expr a1, env, .binop1 op a2 env k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, env1, hn1⟩ := ih1 (.binop1 op a2 env k) (by simp) (by simp)
    have hstep2 : CEK.step? co ⟨.expr (.val v1), env1, .binop1 op a2 env k⟩ =
        some ⟨.expr a2, env, .binop2 op v1 k⟩ := rfl
    obtain ⟨n2, env2, hn2⟩ := ih2 (.binop2 op v1 k) (by simp) (by simp)
    have hstep3 : CEK.step? co ⟨.expr (.val v2), env2, .binop2 op v1 k⟩ =
        some ⟨.expr (.val v'), env2, k⟩ := by
      simp [CEK.step?, hop]
    exact ⟨_, env2, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.step hstep2
      (CEK.Steps.trans hn2 (CEK.Steps.single hstep3))))⟩
  | @binop_error env op a1 a2 v1 v2 _ _ hop ih1 ih2 =>
    intro k hk1 hk2
    have hstep1 : CEK.step? co ⟨.expr (.binop op a1 a2), env, k⟩ =
        some ⟨.expr a1, env, .binop1 op a2 env k⟩ := by
      rw [step?_nonStop_expr co _ _ k hk1 hk2]
    obtain ⟨n1, env1, hn1⟩ := ih1 (.binop1 op a2 env k) (by simp) (by simp)
    have hstep2 : CEK.step? co ⟨.expr (.val v1), env1, .binop1 op a2 env k⟩ =
        some ⟨.expr a2, env, .binop2 op v1 k⟩ := rfl
    obtain ⟨n2, env2, hn2⟩ := ih2 (.binop2 op v1 k) (by simp) (by simp)
    have hstep3 : CEK.step? co ⟨.expr (.val v2), env2, .binop2 op v1 k⟩ =
        some State.errorState := by
      simp [CEK.step?, hop]
    exact ⟨_, CEK.Steps.step hstep1 (CEK.Steps.trans hn1 (CEK.Steps.step hstep2
      (CEK.Steps.trans hn2 (CEK.Steps.single hstep3))))⟩

/-- Top-level forward adequacy for terminating value derivations. -/
theorem BigStep.toCEK_val {co : CommOracle} {e : Expr} {v : Val}
    (h : BigStep co [] e (.val v)) :
    ∃ n, CEK.Steps co n (State.init e) ⟨.expr (.val v), [], .terminal⟩ := by
  obtain ⟨n, env', hn⟩ := h.toCEK_cont .outermost (by simp) (by simp)
  exact ⟨n + 1, CEK.Steps.trans hn (CEK.Steps.single rfl)⟩

/-- Top-level forward adequacy for deterministic error derivations. -/
theorem BigStep.toCEK_err {co : CommOracle} {e : Expr}
    (h : BigStep co [] e .err) :
    ∃ n, CEK.Steps co n (State.init e) State.errorState :=
  h.toCEK_cont .outermost (by simp) (by simp)

/-! ## Backward Adequacy (`CEK.Steps → BigStep`) -/

/-- A continuation with no `.terminal` or `.error` frames anywhere inside it. -/
def ContIsInner : Cont → Prop
  | .outermost => True
  | .terminal => False
  | .error => False
  | .lookup _ k => ContIsInner k
  | .arg _ _ k => ContIsInner k
  | .func _ k => ContIsInner k
  | .let_ _ _ k => ContIsInner k
  | .if_ _ _ _ k => ContIsInner k
  | .unop _ k => ContIsInner k
  | .binop1 _ _ _ k => ContIsInner k
  | .binop2 _ _ k => ContIsInner k

/-- A valid CEK continuation is either `.terminal`, `.error`, or an inner continuation stack. -/
def ContValid (k : Cont) : Prop :=
  k = .terminal ∨ k = .error ∨ ContIsInner k

private theorem ContIsInner.ne_terminal {k : Cont} (h : ContIsInner k) : k ≠ .terminal := by
  intro heq; subst heq; exact h

private theorem ContIsInner.ne_error {k : Cont} (h : ContIsInner k) : k ≠ .error := by
  intro heq; subst heq; exact h

theorem CEK.step?_preserves_valid {co : CommOracle} {s1 s2 : State}
    (hvalid : ContValid s1.cont) (hstep : CEK.step? co s1 = some s2) : ContValid s2.cont := by
  rcases s1 with ⟨ctrl, env, k⟩
  rcases hvalid with rfl | rfl | hinner
  · simp [CEK.step?] at hstep; subst hstep; exact Or.inl rfl
  · simp [CEK.step?] at hstep; subst hstep; exact Or.inr (Or.inl rfl)
  · cases ctrl with
    | expr e =>
      rw [step?_nonStop_expr co e env k hinner.ne_terminal hinner.ne_error] at hstep
      cases e with
      | val v =>
        cases k with
        | outermost => cases hstep; exact Or.inl rfl
        | arg _ _ k' => cases hstep; exact Or.inr (Or.inr hinner)
        | func fv k' =>
          cases fv <;> cases hstep <;> first | exact Or.inr (Or.inr hinner) | exact Or.inr (Or.inl rfl)
        | let_ _ _ k' => cases hstep; exact Or.inr (Or.inr hinner)
        | if_ _ _ _ k' =>
          dsimp only at hstep
          split at hstep <;> cases hstep <;> exact Or.inr (Or.inr hinner)
        | unop op k' =>
          dsimp only at hstep
          cases hop : evalOp1 co op v <;> rw [hop] at hstep <;> cases hstep
          · exact Or.inr (Or.inr hinner)
          · exact Or.inr (Or.inl rfl)
        | binop1 _ _ _ k' => cases hstep; exact Or.inr (Or.inr hinner)
        | binop2 op v1 k' =>
          dsimp only at hstep
          cases hop : evalOp2 op v1 v <;> rw [hop] at hstep <;> cases hstep
          · exact Or.inr (Or.inr hinner)
          · exact Or.inr (Or.inl rfl)
        | lookup _ _ => cases hstep; exact Or.inr (Or.inl rfl)
        | terminal => exact absurd rfl hinner.ne_terminal
        | error => exact absurd rfl hinner.ne_error
      | var idx =>
        dsimp only at hstep
        split at hstep <;> cases hstep
        · exact Or.inr (Or.inr hinner)
        · exact Or.inr (Or.inr hinner)
        · exact Or.inr (Or.inr hinner)
        · exact Or.inr (Or.inr hinner)
        · exact Or.inr (Or.inr hinner)
        · exact Or.inr (Or.inl rfl)
      | lam _ => cases hstep; exact Or.inr (Or.inr hinner)
      | letrec _ _ => cases hstep; exact Or.inr (Or.inr hinner)
      | app _ _ => cases hstep; exact Or.inr (Or.inr hinner)
      | let_ _ _ => cases hstep; exact Or.inr (Or.inr hinner)
      | if_ _ _ _ => cases hstep; exact Or.inr (Or.inr hinner)
      | unop _ _ => cases hstep; exact Or.inr (Or.inr hinner)
      | binop _ _ _ => cases hstep; exact Or.inr (Or.inr hinner)
    | lookup idx =>
      cases k with
      | terminal => exact absurd rfl hinner.ne_terminal
      | error => exact absurd rfl hinner.ne_error
      | lookup savedEnv origCont =>
        simp only [CEK.step?] at hstep
        split at hstep <;> cases hstep
        · exact Or.inr (Or.inr hinner)
        · exact Or.inr (Or.inr hinner)
        · exact Or.inr (Or.inr hinner)
        · exact Or.inr (Or.inr hinner)
        · exact Or.inr (Or.inr hinner)
        · exact Or.inr (Or.inl rfl)
      | _ =>
        simp only [CEK.step?] at hstep
        cases hstep
        exact Or.inr (Or.inl rfl)

/-- Continuation-stack big-step relation: given continuation `k` and intermediate result `rIn`,
the remaining computation produces top-level result `rOut`. -/
inductive ContBigStep (co : CommOracle) : Cont → Result → Result → Prop where
  | outermost (v : Val) :
      ContBigStep co .outermost (.val v) (.val v)
  | err_prop {k : Cont} :
      k ≠ .terminal →
      ContBigStep co k .err .err
  | arg {argE : Expr} {savedEnv : Env} {k : Cont} {v : Val} {rArg rOut : Result} :
      BigStep co savedEnv argE rArg →
      ContBigStep co (.func v k) rArg rOut →
      ContBigStep co (.arg argE savedEnv k) (.val v) rOut
  | func_closure {body : Expr} {cEnv : Env} {k : Cont} {v : Val} {rBody rOut : Result} :
      BigStep co (v :: cEnv) body rBody →
      ContBigStep co k rBody rOut →
      ContBigStep co (.func (.closure body cEnv) k) (.val v) rOut
  | func_recClosure {fnBody : Expr} {cEnv : Env} {k : Cont} {v : Val} {rBody rOut : Result} :
      BigStep co (v :: .recClosure fnBody cEnv :: cEnv) fnBody rBody →
      ContBigStep co k rBody rOut →
      ContBigStep co (.func (.recClosure fnBody cEnv) k) (.val v) rOut
  | func_nonFunc {fv v : Val} {k : Cont} :
      (∀ body cEnv, fv ≠ .closure body cEnv) →
      (∀ fnBody cEnv, fv ≠ .recClosure fnBody cEnv) →
      ContBigStep co (.func fv k) (.val v) .err
  | let_ {body : Expr} {savedEnv : Env} {k : Cont} {v : Val} {rBody rOut : Result} :
      BigStep co (v :: savedEnv) body rBody →
      ContBigStep co k rBody rOut →
      ContBigStep co (.let_ body savedEnv k) (.val v) rOut
  | if_false {thenE elseE : Expr} {savedEnv : Env} {k : Cont} {rBranch rOut : Result} :
      BigStep co savedEnv elseE rBranch →
      ContBigStep co k rBranch rOut →
      ContBigStep co (.if_ thenE elseE savedEnv k) (.val .nil) rOut
  | if_true {thenE elseE : Expr} {savedEnv : Env} {k : Cont} {v : Val} {rBranch rOut : Result} :
      v ≠ .nil →
      BigStep co savedEnv thenE rBranch →
      ContBigStep co k rBranch rOut →
      ContBigStep co (.if_ thenE elseE savedEnv k) (.val v) rOut
  | unop_ok {op : Op1} {k : Cont} {v v' : Val} {rOut : Result} :
      evalOp1 co op v = .ok v' →
      ContBigStep co k (.val v') rOut →
      ContBigStep co (.unop op k) (.val v) rOut
  | unop_typeError {op : Op1} {k : Cont} {v : Val} :
      evalOp1 co op v = .typeError →
      ContBigStep co (.unop op k) (.val v) .err
  | binop1 {op : Op2} {arg2 : Expr} {savedEnv : Env} {k : Cont} {v : Val} {r2 rOut : Result} :
      BigStep co savedEnv arg2 r2 →
      ContBigStep co (.binop2 op v k) r2 rOut →
      ContBigStep co (.binop1 op arg2 savedEnv k) (.val v) rOut
  | binop2_ok {op : Op2} {v1 v v' : Val} {k : Cont} {rOut : Result} :
      evalOp2 op v1 v = .ok v' →
      ContBigStep co k (.val v') rOut →
      ContBigStep co (.binop2 op v1 k) (.val v) rOut
  | binop2_error {op : Op2} {v1 v : Val} {k : Cont} :
      evalOp2 op v1 v = .error →
      ContBigStep co (.binop2 op v1 k) (.val v) .err
  | lookup_val {savedEnv : Env} {k : Cont} {v : Val} :
      ContBigStep co (.lookup savedEnv k) (.val v) .err

/-- Big-step meaning of an arbitrary CEK machine `State`. -/
def StateBigStep (co : CommOracle) (s : State) (rOut : Result) : Prop :=
  match s.cont with
  | .terminal =>
    match s.control with
    | .expr (.val v) => rOut = .val v
    | _ => False
  | .error => rOut = .err
  | k =>
    match s.control with
    | .expr e => ∃ rMid, BigStep co s.env e rMid ∧ ContBigStep co k rMid rOut
    | .lookup idx =>
      match k with
      | .lookup _ origCont =>
        ∃ rMid, BigStep co s.env (.var idx) rMid ∧ ContBigStep co origCont rMid rOut
      | _ => rOut = .err

private theorem StateBigStep.inner_expr {co : CommOracle} {e : Expr} {env : Env} {k : Cont}
    {rOut : Result} (hk : ContIsInner k) :
    StateBigStep co ⟨.expr e, env, k⟩ rOut ↔
      ∃ rMid, BigStep co env e rMid ∧ ContBigStep co k rMid rOut := by
  cases k with
  | terminal => exact absurd rfl hk.ne_terminal
  | error => exact absurd rfl hk.ne_error
  | _ => rfl

private theorem StateBigStep.inner_val {co : CommOracle} {v : Val} {env : Env} {k : Cont}
    {rOut : Result} (hk : ContIsInner k)
    (h : StateBigStep co ⟨.expr (.val v), env, k⟩ rOut) :
    ContBigStep co k (.val v) rOut := by
  rw [StateBigStep.inner_expr hk] at h
  obtain ⟨rMid, hval, hk'⟩ := h
  cases hval
  exact hk'

private theorem BigStep.var_cons_succ {co : CommOracle} {x : Val} {rest : Env} {idx : Nat}
    {r : Result} (h : BigStep co rest (.var idx) r) :
    BigStep co (x :: rest) (.var (idx + 1)) r := by
  cases h with
  | var_ok hget => exact BigStep.var_ok (by simpa using hget)
  | var_err hget => exact BigStep.var_err (by simpa using hget)

/-- Single-step backward preservation of `StateBigStep` along valid CEK states. -/
theorem StateBigStep.of_step {co : CommOracle} {s1 s2 : State} {rOut : Result}
    (hvalid : ContValid s1.cont)
    (hstep : CEK.step? co s1 = some s2)
    (hs2 : StateBigStep co s2 rOut) :
    StateBigStep co s1 rOut := by
  rcases s1 with ⟨ctrl, env, k⟩
  rcases hvalid with rfl | rfl | hinner
  · simp [CEK.step?] at hstep; subst hstep; exact hs2
  · simp [CEK.step?] at hstep; subst hstep; exact hs2
  · cases ctrl with
    | expr e =>
      rw [step?_nonStop_expr co e env k hinner.ne_terminal hinner.ne_error] at hstep
      rw [StateBigStep.inner_expr hinner]
      cases e with
      | val v =>
        refine ⟨.val v, BigStep.val env v, ?_⟩
        cases k with
        | outermost =>
          cases hstep
          cases hs2
          exact ContBigStep.outermost v
        | arg argE savedEnv k' =>
          cases hstep
          rw [StateBigStep.inner_expr (show ContIsInner (Cont.func v k') from hinner)] at hs2
          obtain ⟨rArg, hArg, hFunc⟩ := hs2
          exact ContBigStep.arg hArg hFunc
        | func fv k' =>
          cases fv with
          | closure body cEnv =>
            cases hstep
            rw [StateBigStep.inner_expr (k := k') hinner] at hs2
            obtain ⟨rBody, hBody, hk'⟩ := hs2
            exact ContBigStep.func_closure hBody hk'
          | recClosure fnBody cEnv =>
            cases hstep
            rw [StateBigStep.inner_expr (k := k') hinner] at hs2
            obtain ⟨rBody, hBody, hk'⟩ := hs2
            exact ContBigStep.func_recClosure hBody hk'
          | _ =>
            cases hstep
            cases hs2
            exact ContBigStep.func_nonFunc (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        | let_ body savedEnv k' =>
          cases hstep
          rw [StateBigStep.inner_expr (k := k') hinner] at hs2
          obtain ⟨rBody, hBody, hk'⟩ := hs2
          exact ContBigStep.let_ hBody hk'
        | if_ thenE elseE savedEnv k' =>
          dsimp only at hstep
          by_cases hv : v = .nil
          · subst hv
            simp only [beq_self_eq_true, ↓reduceIte] at hstep
            cases hstep
            rw [StateBigStep.inner_expr (k := k') hinner] at hs2
            obtain ⟨rB, hB, hk'⟩ := hs2
            exact ContBigStep.if_false hB hk'
          · have hbeq : (v == .nil) = false := beq_false_of_ne hv
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
            cases hstep
            rw [StateBigStep.inner_expr (k := k') hinner] at hs2
            obtain ⟨rB, hB, hk'⟩ := hs2
            exact ContBigStep.if_true hv hB hk'
        | unop op k' =>
          dsimp only at hstep
          cases hop : evalOp1 co op v with
          | ok v' =>
            rw [hop] at hstep; cases hstep
            exact ContBigStep.unop_ok hop (StateBigStep.inner_val (k := k') hinner hs2)
          | typeError =>
            rw [hop] at hstep; cases hstep
            cases hs2
            exact ContBigStep.unop_typeError hop
          | missingPreimage =>
            rw [hop] at hstep; cases hstep
        | binop1 op arg2 savedEnv k' =>
          cases hstep
          rw [StateBigStep.inner_expr (show ContIsInner (Cont.binop2 op v k') from hinner)] at hs2
          obtain ⟨r2, h2, hk2⟩ := hs2
          exact ContBigStep.binop1 h2 hk2
        | binop2 op v1 k' =>
          dsimp only at hstep
          cases hop : evalOp2 op v1 v with
          | ok v' =>
            rw [hop] at hstep; cases hstep
            exact ContBigStep.binop2_ok hop (StateBigStep.inner_val (k := k') hinner hs2)
          | error =>
            rw [hop] at hstep; cases hstep
            cases hs2
            exact ContBigStep.binop2_error hop
        | lookup savedEnv k' =>
          cases hstep
          cases hs2
          exact ContBigStep.lookup_val
        | terminal => exact absurd rfl hinner.ne_terminal
        | error => exact absurd rfl hinner.ne_error
      | var idx =>
        dsimp only at hstep
        split at hstep
        · cases hstep; exact ⟨.val _, BigStep.var_ok rfl, StateBigStep.inner_val hinner hs2⟩
        · cases hstep; exact ⟨.val _, BigStep.var_ok rfl, StateBigStep.inner_val hinner hs2⟩
        · cases hstep; exact ⟨.val _, BigStep.var_ok rfl, StateBigStep.inner_val hinner hs2⟩
        · cases hstep; exact ⟨.val _, BigStep.var_ok rfl, StateBigStep.inner_val hinner hs2⟩
        · cases hstep
          obtain ⟨rMid, hVar, hk'⟩ := hs2
          exact ⟨rMid, hVar.var_cons_succ.var_cons_succ.var_cons_succ.var_cons_succ, hk'⟩
        · rename_i hne0 hne1 hne2 hne3 hne4
          cases hstep; cases hs2
          have hnone : env[idx]? = none := by
            match idx, env with
            | 0, _ :: _ => exact False.elim (hne0 _ _ rfl rfl)
            | 1, _ :: _ :: _ => exact False.elim (hne1 _ _ _ rfl rfl)
            | 2, _ :: _ :: _ :: _ => exact False.elim (hne2 _ _ _ _ rfl rfl)
            | 3, _ :: _ :: _ :: _ :: _ => exact False.elim (hne3 _ _ _ _ _ rfl rfl)
            | _ + 4, _ :: _ :: _ :: _ :: _ => exact False.elim (hne4 _ _ _ _ _ _ rfl rfl)
            | _, [] | _ + 1, [_] | _ + 2, [_, _] | _ + 3, [_, _, _] => rfl
          exact ⟨.err, BigStep.var_err hnone, ContBigStep.err_prop hinner.ne_terminal⟩
      | lam body =>
        cases hstep
        exact ⟨.val (.closure body env), BigStep.lam env body, StateBigStep.inner_val hinner hs2⟩
      | letrec fnBody body =>
        cases hstep
        rw [StateBigStep.inner_expr hinner] at hs2
        obtain ⟨rMid, hBody, hk'⟩ := hs2
        exact ⟨rMid, BigStep.letrec hBody, hk'⟩
      | app fnE argE =>
        cases hstep
        rw [StateBigStep.inner_expr (show ContIsInner (Cont.arg argE env k) from hinner)] at hs2
        obtain ⟨rFn, hFn, hArgCont⟩ := hs2
        cases hArgCont with
        | err_prop =>
          exact ⟨.err, BigStep.app_fn_err hFn, ContBigStep.err_prop hinner.ne_terminal⟩
        | arg hArg hFuncCont =>
          cases hFuncCont with
          | err_prop =>
            exact ⟨.err, BigStep.app_arg_err hFn hArg, ContBigStep.err_prop hinner.ne_terminal⟩
          | func_closure hBody hk' =>
            exact ⟨_, BigStep.app_closure hFn hArg hBody, hk'⟩
          | func_recClosure hBody hk' =>
            exact ⟨_, BigStep.app_recClosure hFn hArg hBody, hk'⟩
          | func_nonFunc hnc hnrc =>
            exact ⟨.err, BigStep.app_nonFunc hFn hArg hnc hnrc,
              ContBigStep.err_prop hinner.ne_terminal⟩
      | let_ rhs body =>
        cases hstep
        rw [StateBigStep.inner_expr (show ContIsInner (Cont.let_ body env k) from hinner)] at hs2
        obtain ⟨rRhs, hRhs, hLetCont⟩ := hs2
        cases hLetCont with
        | err_prop =>
          exact ⟨.err, BigStep.let_err hRhs, ContBigStep.err_prop hinner.ne_terminal⟩
        | let_ hBody hk' =>
          exact ⟨_, BigStep.let_ok hRhs hBody, hk'⟩
      | if_ condE thenE elseE =>
        cases hstep
        rw [StateBigStep.inner_expr (show ContIsInner (Cont.if_ thenE elseE env k) from hinner)] at hs2
        obtain ⟨rCond, hCond, hIfCont⟩ := hs2
        cases hIfCont with
        | err_prop =>
          exact ⟨.err, BigStep.if_err hCond, ContBigStep.err_prop hinner.ne_terminal⟩
        | if_false hElse hk' =>
          exact ⟨_, BigStep.if_false hCond hElse, hk'⟩
        | if_true hne hThen hk' =>
          exact ⟨_, BigStep.if_true hCond hne hThen, hk'⟩
      | unop op argE =>
        cases hstep
        rw [StateBigStep.inner_expr (show ContIsInner (Cont.unop op k) from hinner)] at hs2
        obtain ⟨rArg, hArg, hUnopCont⟩ := hs2
        cases hUnopCont with
        | err_prop =>
          exact ⟨.err, BigStep.unop_err hArg, ContBigStep.err_prop hinner.ne_terminal⟩
        | unop_ok hop hk' =>
          exact ⟨_, BigStep.unop_ok hArg hop, hk'⟩
        | unop_typeError hop =>
          exact ⟨.err, BigStep.unop_typeError hArg hop, ContBigStep.err_prop hinner.ne_terminal⟩
      | binop op a1 a2 =>
        cases hstep
        rw [StateBigStep.inner_expr (show ContIsInner (Cont.binop1 op a2 env k) from hinner)] at hs2
        obtain ⟨r1, h1, hB1Cont⟩ := hs2
        cases hB1Cont with
        | err_prop =>
          exact ⟨.err, BigStep.binop_err1 h1, ContBigStep.err_prop hinner.ne_terminal⟩
        | binop1 h2 hB2Cont =>
          cases hB2Cont with
          | err_prop =>
            exact ⟨.err, BigStep.binop_err2 h1 h2, ContBigStep.err_prop hinner.ne_terminal⟩
          | binop2_ok hop hk' =>
            exact ⟨_, BigStep.binop_ok h1 h2 hop, hk'⟩
          | binop2_error hop =>
            exact ⟨.err, BigStep.binop_error h1 h2 hop, ContBigStep.err_prop hinner.ne_terminal⟩
    | lookup idx =>
      cases k with
      | terminal => exact absurd rfl hinner.ne_terminal
      | error => exact absurd rfl hinner.ne_error
      | lookup savedEnv origCont =>
        simp only [CEK.step?] at hstep
        split at hstep
        · cases hstep; exact ⟨.val _, BigStep.var_ok rfl, StateBigStep.inner_val (k := origCont) hinner hs2⟩
        · cases hstep; exact ⟨.val _, BigStep.var_ok rfl, StateBigStep.inner_val (k := origCont) hinner hs2⟩
        · cases hstep; exact ⟨.val _, BigStep.var_ok rfl, StateBigStep.inner_val (k := origCont) hinner hs2⟩
        · cases hstep; exact ⟨.val _, BigStep.var_ok rfl, StateBigStep.inner_val (k := origCont) hinner hs2⟩
        · cases hstep
          obtain ⟨rMid, hVar, hk'⟩ := hs2
          exact ⟨rMid, hVar.var_cons_succ.var_cons_succ.var_cons_succ.var_cons_succ, hk'⟩
        · rename_i hne0 hne1 hne2 hne3 hne4
          cases hstep; cases hs2
          have hnone : env[idx]? = none := by
            match idx, env with
            | 0, _ :: _ => exact False.elim (hne0 _ _ rfl rfl)
            | 1, _ :: _ :: _ => exact False.elim (hne1 _ _ _ rfl rfl)
            | 2, _ :: _ :: _ :: _ => exact False.elim (hne2 _ _ _ _ rfl rfl)
            | 3, _ :: _ :: _ :: _ :: _ => exact False.elim (hne3 _ _ _ _ _ rfl rfl)
            | _ + 4, _ :: _ :: _ :: _ :: _ => exact False.elim (hne4 _ _ _ _ _ _ rfl rfl)
            | _, [] | _ + 1, [_] | _ + 2, [_, _] | _ + 3, [_, _, _] => rfl
          exact ⟨.err, BigStep.var_err hnone, ContBigStep.err_prop (ContIsInner.ne_terminal (k := origCont) hinner)⟩
      | _ =>
        simp only [CEK.step?] at hstep
        cases hstep
        cases hs2
        rfl

/-- Multi-step backward preservation of `StateBigStep`. -/
theorem StateBigStep.of_steps {co : CommOracle} {n : Nat} {s1 s2 : State} {rOut : Result}
    (hvalid : ContValid s1.cont)
    (hsteps : CEK.Steps co n s1 s2)
    (hs2 : StateBigStep co s2 rOut) :
    StateBigStep co s1 rOut := by
  induction hsteps with
  | refl => exact hs2
  | step hstep _ ih =>
    exact StateBigStep.of_step hvalid hstep
      (ih (CEK.step?_preserves_valid hvalid hstep) hs2)

/-- Top-level backward adequacy for terminating value runs. -/
theorem BigStep.ofCEK_val {co : CommOracle} {n : Nat} {e : Expr} {v : Val}
    (h : CEK.Steps co n (State.init e) ⟨.expr (.val v), [], .terminal⟩) :
    BigStep co [] e (.val v) := by
  have hvalid : ContValid (State.init e).cont := Or.inr (Or.inr trivial)
  have hs : StateBigStep co (State.init e) (.val v) :=
    StateBigStep.of_steps hvalid h rfl
  obtain ⟨rMid, hBig, hOut⟩ := hs
  cases hOut
  exact hBig

/-- Top-level backward adequacy for deterministic error runs. -/
theorem BigStep.ofCEK_err {co : CommOracle} {n : Nat} {e : Expr}
    (h : CEK.Steps co n (State.init e) State.errorState) :
    BigStep co [] e .err := by
  have hvalid : ContValid (State.init e).cont := Or.inr (Or.inr trivial)
  have hs : StateBigStep co (State.init e) .err :=
    StateBigStep.of_steps hvalid h rfl
  obtain ⟨rMid, hBig, hOut⟩ := hs
  cases hOut
  exact hBig

/-! ## Adequacy Biconditionals (`BigStep ≃ CEK*`, Section 5.4) -/

/-- Adequacy for terminating values: `BigStep` evaluates `e` to `v` iff the CEK machine reaches
the terminal state `⟨.expr (.val v), [], .terminal⟩` in finitely many steps. -/
theorem bigStep_val_iff_cek (co : CommOracle) (e : Expr) (v : Val) :
    BigStep co [] e (.val v) ↔
      ∃ n, CEK.Steps co n (State.init e) ⟨.expr (.val v), [], .terminal⟩ :=
  ⟨BigStep.toCEK_val, fun ⟨_, h⟩ => BigStep.ofCEK_val h⟩

/-- Adequacy for deterministic runtime errors: `BigStep` evaluates `e` to `.err` iff the CEK
machine reaches `State.errorState` in finitely many steps. -/
theorem bigStep_err_iff_cek (co : CommOracle) (e : Expr) :
    BigStep co [] e .err ↔
      ∃ n, CEK.Steps co n (State.init e) State.errorState :=
  ⟨BigStep.toCEK_err, fun ⟨_, h⟩ => BigStep.ofCEK_err h⟩

/-- Canonical single-step preservation of the terminal-value invariant: a valid CEK state can only
enter `.terminal` with a `.expr (.val v)` control. -/
theorem cek_step?_terminal_has_val {co : CommOracle} {sa sb : State}
    (hvalid : ContValid sa.cont)
    (hTerm : sa.cont = .terminal → ∃ v, sa.control = .expr (.val v))
    (hstep : CEK.step? co sa = some sb) :
    sb.cont = .terminal → ∃ v, sb.control = .expr (.val v) := by
  intro hsb
  rcases sa with ⟨ctrl, env, k⟩
  rcases hvalid with rfl | rfl | hinner
  · simp [CEK.step?] at hstep; subst hstep; exact hTerm rfl
  · simp [CEK.step?] at hstep; subst hstep; cases hsb
  · cases ctrl with
    | expr e =>
      rw [step?_nonStop_expr co e env k hinner.ne_terminal hinner.ne_error] at hstep
      cases e with
      | val v =>
        cases k with
        | outermost => cases hstep; exact ⟨v, rfl⟩
        | arg _ _ _ | binop1 _ _ _ _ => cases hstep; cases hsb
        | let_ _ _ k' => cases hstep; exact absurd hsb (ContIsInner.ne_terminal (k := k') hinner)
        | func fv k' =>
          cases fv <;> cases hstep <;>
            first | exact absurd hsb (ContIsInner.ne_terminal (k := k') hinner) | cases hsb
        | if_ _ _ _ k' =>
          dsimp only at hstep
          split at hstep <;> cases hstep <;>
            exact absurd hsb (ContIsInner.ne_terminal (k := k') hinner)
        | unop op k' =>
          dsimp only at hstep
          cases hop : evalOp1 co op v <;> rw [hop] at hstep <;> cases hstep
          · exact absurd hsb (ContIsInner.ne_terminal (k := k') hinner)
          · cases hsb
        | binop2 op v1 k' =>
          dsimp only at hstep
          cases hop : evalOp2 op v1 v <;> rw [hop] at hstep <;> cases hstep
          · exact absurd hsb (ContIsInner.ne_terminal (k := k') hinner)
          · cases hsb
        | lookup _ _ => cases hstep; cases hsb
        | terminal => exact absurd rfl hinner.ne_terminal
        | error => exact absurd rfl hinner.ne_error
      | var _ =>
        dsimp only at hstep
        split at hstep <;> cases hstep <;>
          first | exact absurd hsb (ContIsInner.ne_terminal (k := k) hinner) | cases hsb
      | lam _ | letrec _ _ =>
        cases hstep; exact absurd hsb (ContIsInner.ne_terminal (k := k) hinner)
      | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
        cases hstep; cases hsb
    | lookup _ =>
      cases k with
      | terminal => exact absurd rfl hinner.ne_terminal
      | error => exact absurd rfl hinner.ne_error
      | lookup _ k' =>
        simp only [CEK.step?] at hstep
        split at hstep <;> cases hstep <;>
          first | exact absurd hsb (ContIsInner.ne_terminal (k := k') hinner) | cases hsb
      | _ => simp only [CEK.step?] at hstep; cases hstep; cases hsb

/-- Canonical multi-step preservation of the terminal-value invariant (`§7.2`, replacing duplicate
copies in `StepSoundness`, `NovaComposition`, and `CompressedComposition`): any `CEK.Steps` run from
a valid state satisfying `s1.cont = .terminal → ∃ v, s1.control = .expr (.val v)` can only end in
`.terminal` with a `.expr (.val v)` control. -/
theorem cek_steps_terminal_has_val {co : CommOracle} {N : Nat} {s1 s2 : State}
    (hvalid : ContValid s1.cont)
    (hTerm : s1.cont = .terminal → ∃ v, s1.control = .expr (.val v))
    (hsteps : CEK.Steps co N s1 s2) :
    s2.cont = .terminal → ∃ v, s2.control = .expr (.val v) := by
  induction hsteps with
  | refl => exact hTerm
  | step hstep _ ih =>
    exact ih (CEK.step?_preserves_valid hvalid hstep) (cek_step?_terminal_has_val hvalid hTerm hstep)

/-! ## Commitment Oracle Monotonicity -/

/-- Oracle `co₂` extends `co₁` when every preimage known to `co₁` is preserved in `co₂`. -/
def OracleExtends (co₁ co₂ : CommOracle) : Prop :=
  ∀ h p, co₁ h = some p → co₂ h = some p

@[grind .] theorem OracleExtends.refl (co : CommOracle) : OracleExtends co co :=
  fun _ _ h => h

theorem OracleExtends.apply {co₁ co₂ : CommOracle} (hext : OracleExtends co₁ co₂)
    {h : VestaFp} {p : VestaFp × Val} (hp : co₁ h = some p) : co₂ h = some p :=
  hext h p hp

@[grind →] theorem OracleExtends.trans {co₁ co₂ co₃ : CommOracle}
    (h12 : OracleExtends co₁ co₂) (h23 : OracleExtends co₂ co₃) : OracleExtends co₁ co₃ :=
  fun h p hp => h23 h p (h12 h p hp)

@[grind →] theorem evalOp1_mono_ok {co₁ co₂ : CommOracle} (hext : OracleExtends co₁ co₂)
    {op : Op1} {v v' : Val} (h : evalOp1 co₁ op v = .ok v') :
    evalOp1 co₂ op v = .ok v' := by
  cases op <;> cases v <;> simp only [evalOp1] at h ⊢
  all_goals first
    | exact h
    | (cases hc : co₁ _ with
       | none => rw [hc] at h; cases h
       | some p => rw [hc] at h; rw [hext _ _ hc]; exact h)

theorem evalOp1_mono_typeError {co₁ co₂ : CommOracle} (_hext : OracleExtends co₁ co₂)
    {op : Op1} {v : Val} (h : evalOp1 co₁ op v = .typeError) :
    evalOp1 co₂ op v = .typeError := by
  cases op <;> cases v <;> simp only [evalOp1] at h ⊢
  all_goals first
    | exact h
    | (cases hc : co₁ _ with
       | none => rw [hc] at h; cases h
       | some p => rw [hc] at h; cases h)

@[grind →] theorem CEK.step?_mono {co₁ co₂ : CommOracle} (hext : OracleExtends co₁ co₂)
    {s1 s2 : State} (h : CEK.step? co₁ s1 = some s2) :
    CEK.step? co₂ s1 = some s2 := by
  rcases s1 with ⟨ctrl, env, k⟩
  cases k with
  | terminal => exact h
  | error => exact h
  | unop op k' =>
    cases ctrl with
    | expr e =>
      cases e with
      | val v =>
        simp only [CEK.step?] at h ⊢
        cases hop : evalOp1 co₁ op v with
        | ok v' =>
          rw [hop] at h
          rw [evalOp1_mono_ok hext hop]
          exact h
        | typeError =>
          rw [hop] at h
          rw [evalOp1_mono_typeError hext hop]
          exact h
        | missingPreimage =>
          rw [hop] at h; cases h
      | _ => simp only [CEK.step?] at h ⊢; exact h
    | lookup _ => simp only [CEK.step?] at h ⊢; exact h
  | func fv _ =>
    cases ctrl with
    | expr e =>
      cases e with
      | val _ => cases fv <;> (simp only [CEK.step?] at h ⊢; exact h)
      | _ => simp only [CEK.step?] at h ⊢; exact h
    | lookup _ => simp only [CEK.step?] at h ⊢; exact h
  | _ =>
    cases ctrl with
    | expr e => cases e <;> (simp only [CEK.step?] at h ⊢; exact h)
    | lookup _ => simp only [CEK.step?] at h ⊢; exact h

@[grind →] theorem CEK.Steps.mono {co₁ co₂ : CommOracle} (hext : OracleExtends co₁ co₂)
    {n : Nat} {s1 s2 : State} (h : CEK.Steps co₁ n s1 s2) :
    CEK.Steps co₂ n s1 s2 := by
  induction h with
  | refl => exact CEK.Steps.refl _
  | step hstep _ ih => exact CEK.Steps.step (CEK.step?_mono hext hstep) ih

@[grind →] theorem BigStep.mono {co₁ co₂ : CommOracle} (hext : OracleExtends co₁ co₂)
    {env : Env} {e : Expr} {r : Result} (h : BigStep co₁ env e r) :
    BigStep co₂ env e r := by
  induction h with
  | val env v => exact BigStep.val env v
  | var_ok hget => exact BigStep.var_ok hget
  | var_err hget => exact BigStep.var_err hget
  | lam env body => exact BigStep.lam env body
  | letrec _ ih => exact BigStep.letrec ih
  | let_ok _ _ ih1 ih2 => exact BigStep.let_ok ih1 ih2
  | let_err _ ih => exact BigStep.let_err ih
  | app_fn_err _ ih => exact BigStep.app_fn_err ih
  | app_arg_err _ _ ih1 ih2 => exact BigStep.app_arg_err ih1 ih2
  | app_closure _ _ _ ih1 ih2 ih3 => exact BigStep.app_closure ih1 ih2 ih3
  | app_recClosure _ _ _ ih1 ih2 ih3 => exact BigStep.app_recClosure ih1 ih2 ih3
  | app_nonFunc _ _ hnc hnrc ih1 ih2 => exact BigStep.app_nonFunc ih1 ih2 hnc hnrc
  | if_err _ ih => exact BigStep.if_err ih
  | if_false _ _ ih1 ih2 => exact BigStep.if_false ih1 ih2
  | if_true _ hne _ ih1 ih2 => exact BigStep.if_true ih1 hne ih2
  | unop_err _ ih => exact BigStep.unop_err ih
  | unop_ok _ hop ih => exact BigStep.unop_ok ih (evalOp1_mono_ok hext hop)
  | unop_typeError _ hop ih => exact BigStep.unop_typeError ih (evalOp1_mono_typeError hext hop)
  | binop_err1 _ ih => exact BigStep.binop_err1 ih
  | binop_err2 _ _ ih1 ih2 => exact BigStep.binop_err2 ih1 ih2
  | binop_ok _ _ hop ih1 ih2 => exact BigStep.binop_ok ih1 ih2 hop
  | binop_error _ _ hop ih1 ih2 => exact BigStep.binop_error ih1 ih2 hop

/-! ## Soundness and Completeness of `evalFuel` -/

/-- A commitment map is well-formed when its induced oracle is valid and every stored value is
well-formed (`Val.WellFormed`) and has single-block symbols (`Val.ShortSyms`). -/
def CommMap.WellFormed (comms : CommMap) : Prop :=
  LurkProofs.VM.CommOracle.WellFormed (CommMap.toOracle comms)

/-- All Poseidon permutation inputs used to hash every commitment currently in `comms`. -/
def commMapQueries (comms : CommMap) : List (Vector VestaFp 5) :=
  comms.toList.flatMap fun (_, (sec, v)) => LurkProofs.VM.commitQueries sec v

/-- All Poseidon permutation inputs used to hash the commitment created at state `s` (if any). -/
def stepCommQueries (s : State) : List (Vector VestaFp 5) :=
  match s with
  | ⟨.expr (.val v), _, .unop .commit _⟩ => LurkProofs.VM.commitQueries 0 v
  | ⟨.expr (.val v), _, .binop2 .hide (.num sec) _⟩ => LurkProofs.VM.commitQueries sec v
  | _ => []

/-- Explicit, choice-free finite list of Poseidon permutation inputs encountered across the
commitment-map checks of `evalFuel.go remFuel _ s comms` (`AUD-27`). -/
def evalFuelGoQueries : Nat → State → CommMap → List (Vector VestaFp 5)
  | 0, _, _ => []
  | remFuel + 1, s, comms =>
    match s.cont with
    | .terminal | .error => []
    | _ =>
      match CEK.step? (CommMap.toOracle comms) s with
      | none => []
      | some s' =>
        commMapQueries comms ++ stepCommQueries s ++
          evalFuelGoQueries remFuel s' (recordStepComm s comms)

/-- Explicit, choice-free finite list of Poseidon permutation inputs encountered during
`evalFuel fuel e initComms` (`AUD-27`). -/
def evalFuelQueries (fuel : Nat) (e : Expr) (initComms : CommMap) : List (Vector VestaFp 5) :=
  evalFuelGoQueries fuel (State.init e) initComms

theorem allActiveDomainTags_commMapQueries (comms : CommMap) :
    LurkProofs.VM.AllActiveDomainTags (commMapQueries comms) := by
  intro q hq
  simp only [commMapQueries, List.mem_flatMap] at hq
  obtain ⟨⟨_, sec, v⟩, _, hq'⟩ := hq
  exact LurkProofs.VM.allActiveDomainTags_commitQueries sec v q hq'

theorem allActiveDomainTags_stepCommQueries (s : State) :
    LurkProofs.VM.AllActiveDomainTags (stepCommQueries s) := by
  rcases s with ⟨ctrl, env, k⟩
  cases ctrl with
  | lookup _ => exact LurkProofs.VM.allActiveDomainTags_nil
  | expr e =>
    cases e with
    | val v =>
      cases k with
      | unop op _ =>
        cases op with
        | commit => exact LurkProofs.VM.allActiveDomainTags_commitQueries 0 v
        | _ => exact LurkProofs.VM.allActiveDomainTags_nil
      | binop2 op v1 _ =>
        cases op with
        | hide =>
          cases v1 with
          | num sec => exact LurkProofs.VM.allActiveDomainTags_commitQueries sec v
          | _ => exact LurkProofs.VM.allActiveDomainTags_nil
        | _ => exact LurkProofs.VM.allActiveDomainTags_nil
      | _ => exact LurkProofs.VM.allActiveDomainTags_nil
    | _ => exact LurkProofs.VM.allActiveDomainTags_nil

theorem allActiveDomainTags_evalFuelGoQueries (remFuel : Nat) (s : State) (comms : CommMap) :
    LurkProofs.VM.AllActiveDomainTags (evalFuelGoQueries remFuel s comms) := by
  induction remFuel generalizing s comms with
  | zero => exact LurkProofs.VM.allActiveDomainTags_nil
  | succ remFuel' ih =>
    unfold evalFuelGoQueries
    cases s.cont <;> try exact LurkProofs.VM.allActiveDomainTags_nil
    all_goals
      cases CEK.step? (CommMap.toOracle comms) s with
      | none => exact LurkProofs.VM.allActiveDomainTags_nil
      | some s' =>
        exact LurkProofs.VM.allActiveDomainTags_append
          (LurkProofs.VM.allActiveDomainTags_append
            (allActiveDomainTags_commMapQueries comms)
            (allActiveDomainTags_stepCommQueries s))
          (ih s' (recordStepComm s comms))

theorem allActiveDomainTags_evalFuelQueries (fuel : Nat) (e : Expr) (initComms : CommMap) :
    LurkProofs.VM.AllActiveDomainTags (evalFuelQueries fuel e initComms) :=
  allActiveDomainTags_evalFuelGoQueries fuel (State.init e) initComms

private theorem evalFuelGoQueries_step {k : Nat} {s s' : State} {comms : CommMap}
    (hk1 : s.cont ≠ .terminal) (hk2 : s.cont ≠ .error)
    (hstep : CEK.step? (CommMap.toOracle comms) s = some s') :
    evalFuelGoQueries (k + 1) s comms =
      commMapQueries comms ++ stepCommQueries s ++
        evalFuelGoQueries k s' (recordStepComm s comms) := by
  cases h : s.cont with
  | terminal => exact absurd h hk1
  | error => exact absurd h hk2
  | _ => simp [evalFuelGoQueries, h, hstep]

/-- Non-vacuity regression check (`AUD-27`): evaluating `nil` with an empty commitment map
generates no commitment queries, so `∃ m, HasLane1Collision (evalFuelQueries m (.val .nil) {})`
is provably false. -/
theorem not_exists_evalFuelQueries_nil :
    ¬ ∃ m, LurkProofs.VM.HasLane1Collision (evalFuelQueries m (.val .nil) {}) := by
  rintro ⟨m, hcol⟩
  have hEmpty : commMapQueries ({} : CommMap) = [] := by
    simp [commMapQueries]
  have hnil : evalFuelQueries m (.val .nil) {} = [] := by
    cases m with
    | zero => rfl
    | succ m' =>
      have h1 : evalFuelQueries (m' + 1) (.val .nil) {} =
          commMapQueries ({} : CommMap) ++ stepCommQueries (State.init (.val .nil)) ++
            evalFuelGoQueries m' ⟨.expr (.val .nil), [], .terminal⟩ ({} : CommMap) := by
        simpa [evalFuelQueries, recordStepComm, State.init] using
          (evalFuelGoQueries_step (k := m') (s := State.init (.val .nil))
            (s' := ⟨.expr (.val .nil), [], .terminal⟩) (comms := ({} : CommMap))
            (by simp [State.init]) (by simp [State.init]) rfl)
      rw [h1, hEmpty]
      cases m' <;> simp [stepCommQueries, State.init, evalFuelGoQueries]
  rw [hnil] at hcol
  exact LurkProofs.VM.not_hasLane1Collision_nil hcol

theorem recordStepComm_valid {s : State} {comms : CommMap}
    (hValid : CommOracle.Valid (CommMap.toOracle comms)) :
    CommOracle.Valid (CommMap.toOracle (recordStepComm s comms)) := by
  intro h sec v hget
  unfold recordStepComm at hget
  rcases s with ⟨ctrl, env, k⟩
  dsimp only at hget
  have hIns : ∀ (sec0 : VestaFp) (v0 : Val),
      CommMap.toOracle (comms.insert (commitHash sec0 v0) (sec0, v0)) h = some (sec, v) →
      commitHash sec v = h := by
    intro sec0 v0 hInsGet
    simp only [CommMap.toOracle, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hInsGet
    split at hInsGet
    · rename_i heq
      cases hInsGet
      exact (beq_iff_eq.mp heq)
    · exact hValid h sec v (by simpa [CommMap.toOracle, Std.HashMap.get?_eq_getElem?] using hInsGet)
  split at hget
  · exact hIns 0 _ hget
  · exact hIns _ _ hget
  · exact hValid h sec v hget

theorem recordStepComm_wf {s : State} {comms : CommMap}
    (hWF : CommMap.WellFormed comms)
    (hsWF : LurkProofs.VM.State.WellFormed s)
    (hsSS : LurkProofs.VM.State.ShortSyms s) :
    CommMap.WellFormed (recordStepComm s comms) := by
  refine ⟨recordStepComm_valid hWF.1, ?_⟩
  intro h sec v hget
  have hIns : ∀ (sec0 : VestaFp) (v0 : Val),
      Val.WellFormed v0 → LurkProofs.VM.Val.ShortSyms v0 →
      CommMap.toOracle (comms.insert (commitHash sec0 v0) (sec0, v0)) h = some (sec, v) →
      Val.WellFormed v ∧ LurkProofs.VM.Val.ShortSyms v := by
    intro sec0 v0 hw0 hs0 hInsGet
    simp only [CommMap.toOracle, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hInsGet
    split at hInsGet
    · cases hInsGet; exact ⟨hw0, hs0⟩
    · exact hWF.2 h sec v (by simpa [CommMap.toOracle, Std.HashMap.get?_eq_getElem?] using hInsGet)
  rcases s with ⟨ctrl, env, k⟩
  unfold recordStepComm at hget
  dsimp only at hget
  split at hget
  · exact hIns 0 _ hsWF.1 hsSS.1 hget
  · exact hIns _ _ hsWF.1 hsSS.1 hget
  · exact hWF.2 h sec v hget

theorem recordStepComm_extends {s : State} {comms : CommMap}
    (hWF : CommMap.WellFormed comms)
    (hsWF : LurkProofs.VM.State.WellFormed s)
    (hsSS : LurkProofs.VM.State.ShortSyms s) :
    OracleExtends (CommMap.toOracle comms) (CommMap.toOracle (recordStepComm s comms)) ∨
      LurkProofs.VM.HasLane1Collision (commMapQueries comms ++ stepCommQueries s) := by
  by_cases hExt : OracleExtends (CommMap.toOracle comms) (CommMap.toOracle (recordStepComm s comms))
  · exact Or.inl hExt
  · right
    unfold OracleExtends at hExt
    push Not at hExt
    obtain ⟨h, ⟨sec1, v1⟩, hp, hne⟩ := hExt
    have h1 : commitHash sec1 v1 = h := hWF.1 h sec1 v1 hp
    have ⟨hw1, hs1⟩ := hWF.2 h sec1 v1 hp
    have hMemList : (h, (sec1, v1)) ∈ comms.toList := by
      rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
      simpa [CommMap.toOracle, Std.HashMap.get?_eq_getElem?] using hp
    have hSub1 : ∀ q ∈ LurkProofs.VM.commitQueries sec1 v1, q ∈ commMapQueries comms := by
      intro q hq
      simp only [commMapQueries, List.mem_flatMap]
      exact ⟨(h, (sec1, v1)), hMemList, hq⟩
    have hIns : ∀ (sec0 : VestaFp) (v0 : Val),
        Val.WellFormed v0 → LurkProofs.VM.Val.ShortSyms v0 →
        stepCommQueries s = LurkProofs.VM.commitQueries sec0 v0 →
        CommMap.toOracle (comms.insert (commitHash sec0 v0) (sec0, v0)) h ≠ some (sec1, v1) →
        LurkProofs.VM.HasLane1Collision (commMapQueries comms ++ stepCommQueries s) := by
      intro sec0 v0 hw0 hs0 hsq hneIns
      simp only [CommMap.toOracle, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hneIns
      split at hneIns
      · rename_i heq
        have hkh : commitHash sec0 v0 = h := beq_iff_eq.mp heq
        rcases LurkProofs.VM.commitHash_eq_imp_eq_or_collision hw0 hw1 hs0 hs1 (hkh.trans h1.symm) with
          ⟨rfl, rfl⟩ | hcol
        · exact absurd rfl hneIns
        · refine hcol.mono fun q hq => ?_
          rw [hsq]
          rcases List.mem_append.mp hq with hq0 | hq1
          · exact List.mem_append_right _ hq0
          · exact List.mem_append_left _ (hSub1 q hq1)
      · exact absurd (by simpa [CommMap.toOracle, Std.HashMap.get?_eq_getElem?] using hp) hneIns
    rcases s with ⟨ctrl, env, k⟩
    cases ctrl with
    | lookup _ =>
      exact absurd hp hne
    | expr e =>
      cases e with
      | val v0 =>
        cases k with
        | unop op k' =>
          cases op with
          | commit => exact hIns 0 v0 hsWF.1 hsSS.1 rfl hne
          | _ => exact absurd hp hne
        | binop2 op v1' k' =>
          cases op with
          | hide =>
            cases v1' with
            | num sec0 => exact hIns sec0 v0 hsWF.1 hsSS.1 rfl hne
            | _ => exact absurd hp hne
          | _ => exact absurd hp hne
        | _ => exact absurd hp hne
      | _ => exact absurd hp hne

/-- `evalFuel.go` preserves `CommOracle.Valid` unconditionally (no collision assumption needed). -/
theorem evalFuel_go_preserves_valid {remFuel steps totalSteps : Nat} {s : State}
    {comms finalComms : CommMap} {v : Val}
    (hValid : CommOracle.Valid (CommMap.toOracle comms))
    (hEval : evalFuel.go remFuel steps s comms = .terminal v totalSteps finalComms) :
    CommOracle.Valid (CommMap.toOracle finalComms) := by
  induction remFuel generalizing steps s comms with
  | zero =>
    unfold evalFuel.go at hEval
    cases hk : s.cont with
    | terminal =>
      rw [hk] at hEval
      cases hc : s.control with
      | expr e =>
        rw [hc] at hEval
        cases e with
        | val v' => cases hEval; exact hValid
        | _ => cases hEval
      | lookup _ => rw [hc] at hEval; cases hEval
    | error => rw [hk] at hEval; cases hEval
    | _ => rw [hk] at hEval; cases hEval
  | succ remFuel' ih =>
    unfold evalFuel.go at hEval
    cases hk : s.cont with
    | terminal =>
      rw [hk] at hEval
      cases hc : s.control with
      | expr e =>
        rw [hc] at hEval
        cases e with
        | val v' => cases hEval; exact hValid
        | _ => cases hEval
      | lookup _ => rw [hc] at hEval; cases hEval
    | error => rw [hk] at hEval; cases hEval
    | _ =>
      rw [hk] at hEval
      cases hstep : CEK.step? (CommMap.toOracle comms) s with
      | none => rw [hstep] at hEval; cases hEval
      | some s' =>
        rw [hstep] at hEval
        exact ih (recordStepComm_valid hValid) hEval

/-- `evalFuel` preserves `CommOracle.Valid` unconditionally. -/
theorem evalFuel_preserves_valid {fuel steps : Nat} {e : Expr}
    {initComms finalComms : CommMap} {v : Val}
    (hValid : CommOracle.Valid (CommMap.toOracle initComms))
    (hEval : evalFuel fuel e initComms = .terminal v steps finalComms) :
    CommOracle.Valid (CommMap.toOracle finalComms) :=
  evalFuel_go_preserves_valid hValid hEval

private theorem evalFuel_go_terminal_sound {remFuel steps totalSteps : Nat} {s : State}
    {comms finalComms : CommMap} {v : Val}
    (hWF : CommMap.WellFormed comms)
    (hsWF : LurkProofs.VM.State.WellFormed s)
    (hsSS : LurkProofs.VM.State.ShortSyms s)
    (hEval : evalFuel.go remFuel steps s comms = .terminal v totalSteps finalComms) :
    (∃ env',
      steps ≤ totalSteps ∧
      OracleExtends (CommMap.toOracle comms) (CommMap.toOracle finalComms) ∧
      CommOracle.Valid (CommMap.toOracle finalComms) ∧
      CEK.Steps (CommMap.toOracle finalComms) (totalSteps - steps) s
        ⟨.expr (.val v), env', .terminal⟩) ∨
      LurkProofs.VM.HasLane1Collision (evalFuelGoQueries remFuel s comms) := by
  induction remFuel generalizing steps s comms with
  | zero =>
    unfold evalFuel.go at hEval
    cases hk : s.cont with
    | terminal =>
      rw [hk] at hEval
      cases hc : s.control with
      | expr e =>
        rw [hc] at hEval
        cases e with
        | val v' =>
          cases hEval
          left
          refine ⟨s.env, Nat.le_refl _, OracleExtends.refl _, hWF.1, ?_⟩
          rw [Nat.sub_self]
          rcases s with ⟨_, env, _⟩
          simp only at hc hk
          subst hc; subst hk
          exact CEK.Steps.refl _
        | _ => cases hEval
      | lookup _ => rw [hc] at hEval; cases hEval
    | error => rw [hk] at hEval; cases hEval
    | _ => rw [hk] at hEval; cases hEval
  | succ remFuel' ih =>
    unfold evalFuel.go at hEval
    cases hk : s.cont with
    | terminal =>
      rw [hk] at hEval
      cases hc : s.control with
      | expr e =>
        rw [hc] at hEval
        cases e with
        | val v' =>
          cases hEval
          left
          refine ⟨s.env, Nat.le_refl _, OracleExtends.refl _, hWF.1, ?_⟩
          rw [Nat.sub_self]
          rcases s with ⟨_, env, _⟩
          simp only at hc hk
          subst hc; subst hk
          exact CEK.Steps.refl _
        | _ => cases hEval
      | lookup _ => rw [hc] at hEval; cases hEval
    | error => rw [hk] at hEval; cases hEval
    | _ =>
      rw [hk] at hEval
      cases hstep : CEK.step? (CommMap.toOracle comms) s with
      | none => rw [hstep] at hEval; cases hEval
      | some s' =>
        rw [hstep] at hEval
        have hqEq : evalFuelGoQueries (remFuel' + 1) s comms =
            commMapQueries comms ++ stepCommQueries s ++
              evalFuelGoQueries remFuel' s' (recordStepComm s comms) :=
          evalFuelGoQueries_step (by simp [hk]) (by simp [hk]) hstep
        rcases recordStepComm_extends hWF hsWF hsSS with hExt1 | hCol1
        · have hWF1 := recordStepComm_wf hWF hsWF hsSS
          have ⟨hsWF', hsSS'⟩ := LurkProofs.VM.cek_step?_preserves_wf_shortSyms hWF hsWF hsSS hstep
          rcases ih hWF1 hsWF' hsSS' hEval with ⟨env', hle, hExt2, hVal2, hSteps⟩ | hCol2
          · left
            have hExt := OracleExtends.trans hExt1 hExt2
            have hstep' := CEK.step?_mono hExt hstep
            refine ⟨env', Nat.le_of_succ_le hle, hExt, hVal2, ?_⟩
            have hsub : totalSteps - steps = (totalSteps - (steps + 1)) + 1 := by omega
            rw [hsub]
            exact CEK.Steps.step hstep' hSteps
          · right
            rw [hqEq]
            exact hCol2.append_right
        · right
          rw [hqEq]
          exact hCol1.append_left

private theorem step?_terminal_has_val {co : CommOracle} {s1 s2 : State}
    (hvalid : ContValid s1.cont)
    (hTerm1 : s1.cont = .terminal → ∃ v, s1.control = .expr (.val v))
    (hstep : CEK.step? co s1 = some s2)
    (hTerm2 : s2.cont = .terminal) :
    ∃ v, s2.control = .expr (.val v) := by
  rcases s1 with ⟨ctrl, env, k⟩
  rcases hvalid with rfl | rfl | hinner
  · simp [CEK.step?] at hstep; subst hstep; exact hTerm1 rfl
  · simp [CEK.step?] at hstep; subst hstep; cases hTerm2
  · cases ctrl with
    | expr e =>
      rw [step?_nonStop_expr co e env k hinner.ne_terminal hinner.ne_error] at hstep
      cases e with
      | val v =>
        cases k with
        | outermost => cases hstep; exact ⟨v, rfl⟩
        | arg _ _ k' => cases hstep; cases hTerm2
        | func fv k' =>
          cases fv with
          | closure _ _ => cases hstep; exact absurd hTerm2 (ContIsInner.ne_terminal (k := k') hinner)
          | recClosure _ _ => cases hstep; exact absurd hTerm2 (ContIsInner.ne_terminal (k := k') hinner)
          | _ => cases hstep; cases hTerm2
        | let_ _ _ k' => cases hstep; exact absurd hTerm2 (ContIsInner.ne_terminal (k := k') hinner)
        | if_ _ _ _ k' =>
          dsimp only at hstep
          split at hstep <;> (cases hstep; exact absurd hTerm2 (ContIsInner.ne_terminal (k := k') hinner))
        | unop op k' =>
          dsimp only at hstep
          cases hop : evalOp1 co op v <;> rw [hop] at hstep <;> cases hstep
          · exact absurd hTerm2 (ContIsInner.ne_terminal (k := k') hinner)
          · cases hTerm2
        | binop1 _ _ _ k' => cases hstep; cases hTerm2
        | binop2 op v1 k' =>
          dsimp only at hstep
          cases hop : evalOp2 op v1 v <;> rw [hop] at hstep <;> cases hstep
          · exact absurd hTerm2 (ContIsInner.ne_terminal (k := k') hinner)
          · cases hTerm2
        | lookup _ _ => cases hstep; cases hTerm2
        | terminal => exact absurd rfl hinner.ne_terminal
        | error => exact absurd rfl hinner.ne_error
      | var idx =>
        dsimp only at hstep
        split at hstep <;> cases hstep
        · exact absurd hTerm2 hinner.ne_terminal
        · exact absurd hTerm2 hinner.ne_terminal
        · exact absurd hTerm2 hinner.ne_terminal
        · exact absurd hTerm2 hinner.ne_terminal
        · cases hTerm2
        · cases hTerm2
      | lam _ => cases hstep; exact absurd hTerm2 hinner.ne_terminal
      | letrec _ _ => cases hstep; exact absurd hTerm2 hinner.ne_terminal
      | app _ _ => cases hstep; cases hTerm2
      | let_ _ _ => cases hstep; cases hTerm2
      | if_ _ _ _ => cases hstep; cases hTerm2
      | unop _ _ => cases hstep; cases hTerm2
      | binop _ _ _ => cases hstep; cases hTerm2
    | lookup idx =>
      cases k with
      | terminal => exact absurd rfl hinner.ne_terminal
      | error => exact absurd rfl hinner.ne_error
      | lookup savedEnv origCont =>
        simp only [CEK.step?] at hstep
        split at hstep <;> cases hstep
        · exact absurd hTerm2 (ContIsInner.ne_terminal (k := origCont) hinner)
        · exact absurd hTerm2 (ContIsInner.ne_terminal (k := origCont) hinner)
        · exact absurd hTerm2 (ContIsInner.ne_terminal (k := origCont) hinner)
        · exact absurd hTerm2 (ContIsInner.ne_terminal (k := origCont) hinner)
        · cases hTerm2
        · cases hTerm2
      | _ =>
        simp only [CEK.step?] at hstep
        cases hstep; cases hTerm2

private theorem evalFuel_go_error_sound {remFuel steps totalSteps : Nat} {s : State}
    {comms : CommMap}
    (hWF : CommMap.WellFormed comms)
    (hsWF : LurkProofs.VM.State.WellFormed s)
    (hsSS : LurkProofs.VM.State.ShortSyms s)
    (hContValid : ContValid s.cont)
    (hTerm : s.cont = .terminal → ∃ v, s.control = .expr (.val v))
    (hEval : evalFuel.go remFuel steps s comms = .error totalSteps) :
    (∃ finalComms c env',
      steps ≤ totalSteps ∧
      OracleExtends (CommMap.toOracle comms) (CommMap.toOracle finalComms) ∧
      CommOracle.Valid (CommMap.toOracle finalComms) ∧
      CEK.Steps (CommMap.toOracle finalComms) (totalSteps - steps) s ⟨c, env', .error⟩) ∨
      LurkProofs.VM.HasLane1Collision (evalFuelGoQueries remFuel s comms) := by
  induction remFuel generalizing steps s comms with
  | zero =>
    unfold evalFuel.go at hEval
    cases hk : s.cont with
    | terminal =>
      obtain ⟨v, hv⟩ := hTerm hk
      rw [hk, hv] at hEval; cases hEval
    | error =>
      rw [hk] at hEval; cases hEval
      left
      refine ⟨comms, s.control, s.env, Nat.le_refl _, OracleExtends.refl _, hWF.1, ?_⟩
      rw [Nat.sub_self]
      rcases s with ⟨c, env, _⟩
      simp only at hk; subst hk
      exact CEK.Steps.refl _
    | _ => rw [hk] at hEval; cases hEval
  | succ remFuel' ih =>
    unfold evalFuel.go at hEval
    cases hk : s.cont with
    | terminal =>
      obtain ⟨v, hv⟩ := hTerm hk
      rw [hk, hv] at hEval; cases hEval
    | error =>
      rw [hk] at hEval; cases hEval
      left
      refine ⟨comms, s.control, s.env, Nat.le_refl _, OracleExtends.refl _, hWF.1, ?_⟩
      rw [Nat.sub_self]
      rcases s with ⟨c, env, _⟩
      simp only at hk; subst hk
      exact CEK.Steps.refl _
    | _ =>
      rw [hk] at hEval
      cases hstep : CEK.step? (CommMap.toOracle comms) s with
      | none => rw [hstep] at hEval; cases hEval
      | some s' =>
        rw [hstep] at hEval
        have hqEq : evalFuelGoQueries (remFuel' + 1) s comms =
            commMapQueries comms ++ stepCommQueries s ++
              evalFuelGoQueries remFuel' s' (recordStepComm s comms) :=
          evalFuelGoQueries_step (by simp [hk]) (by simp [hk]) hstep
        rcases recordStepComm_extends hWF hsWF hsSS with hExt1 | hCol1
        · have hWF1 := recordStepComm_wf hWF hsWF hsSS
          have ⟨hsWF', hsSS'⟩ := LurkProofs.VM.cek_step?_preserves_wf_shortSyms hWF hsWF hsSS hstep
          have hContValid' := CEK.step?_preserves_valid hContValid hstep
          have hTerm' : s'.cont = .terminal → ∃ v, s'.control = .expr (.val v) :=
            step?_terminal_has_val hContValid hTerm hstep
          rcases ih hWF1 hsWF' hsSS' hContValid' hTerm' hEval with
            ⟨finalComms, c, env', hle, hExt2, hVal2, hSteps⟩ | hCol2
          · left
            have hExt := OracleExtends.trans hExt1 hExt2
            have hstep' := CEK.step?_mono hExt hstep
            refine ⟨finalComms, c, env', Nat.le_of_succ_le hle, hExt, hVal2, ?_⟩
            have hsub : totalSteps - steps = (totalSteps - (steps + 1)) + 1 := by omega
            rw [hsub]
            exact CEK.Steps.step hstep' hSteps
          · right
            rw [hqEq]
            exact hCol2.append_right
        · right
          rw [hqEq]
          exact hCol1.append_left

/-- Soundness of `evalFuel` for terminal values: if `evalFuel` returns `.terminal v steps comms`
on a well-formed short-symbol expression and commitment map, then either
`BigStep comms.toOracle [] e (.val v)` holds (with `comms` validly extending `initComms`) or the
explicit finite commitment queries `evalFuelQueries fuel e initComms` contain a lane-1 Poseidon
collision (`AUD-27`). -/
theorem evalFuel_terminal_sound {fuel steps : Nat} {e : Expr}
    {initComms finalComms : CommMap} {v : Val}
    (hWF : CommMap.WellFormed initComms)
    (heWF : Expr.WellFormed e)
    (heSS : LurkProofs.VM.Expr.ShortSyms e)
    (hEval : evalFuel fuel e initComms = .terminal v steps finalComms) :
    (BigStep (CommMap.toOracle finalComms) [] e (.val v) ∧
      OracleExtends (CommMap.toOracle initComms) (CommMap.toOracle finalComms) ∧
      CommOracle.Valid (CommMap.toOracle finalComms)) ∨
      LurkProofs.VM.HasLane1Collision (evalFuelQueries fuel e initComms) := by
  have hsWF : LurkProofs.VM.State.WellFormed (State.init e) := ⟨heWF, trivial, trivial⟩
  have hsSS : LurkProofs.VM.State.ShortSyms (State.init e) := ⟨heSS, trivial, trivial⟩
  rcases evalFuel_go_terminal_sound hWF hsWF hsSS hEval with
    ⟨env', _, hExt, hVal, hSteps⟩ | hCol
  · left
    have hs : StateBigStep (CommMap.toOracle finalComms) (State.init e) (.val v) :=
      StateBigStep.of_steps (Or.inr (Or.inr trivial)) hSteps rfl
    obtain ⟨rMid, hBig, hOut⟩ := hs
    cases hOut
    exact ⟨hBig, hExt, hVal⟩
  · exact Or.inr hCol

/-- Soundness of `evalFuel` for deterministic errors: if `evalFuel` returns `.error steps` on a
well-formed short-symbol expression and commitment map, then either there is a valid oracle
extension `finalComms` under which `BigStep finalComms.toOracle [] e .err` or the explicit finite
commitment queries `evalFuelQueries fuel e initComms` contain a lane-1 Poseidon collision
(`AUD-27`). -/
theorem evalFuel_error_sound {fuel steps : Nat} {e : Expr} {initComms : CommMap}
    (hWF : CommMap.WellFormed initComms)
    (heWF : Expr.WellFormed e)
    (heSS : LurkProofs.VM.Expr.ShortSyms e)
    (hEval : evalFuel fuel e initComms = .error steps) :
    (∃ finalComms : CommMap,
      OracleExtends (CommMap.toOracle initComms) (CommMap.toOracle finalComms) ∧
      CommOracle.Valid (CommMap.toOracle finalComms) ∧
      BigStep (CommMap.toOracle finalComms) [] e .err) ∨
      LurkProofs.VM.HasLane1Collision (evalFuelQueries fuel e initComms) := by
  have hsWF : LurkProofs.VM.State.WellFormed (State.init e) := ⟨heWF, trivial, trivial⟩
  have hsSS : LurkProofs.VM.State.ShortSyms (State.init e) := ⟨heSS, trivial, trivial⟩
  have hTerm0 : (State.init e).cont = .terminal → ∃ v, (State.init e).control = .expr (.val v) := by
    intro h; cases h
  have hvalid0 : ContValid (State.init e).cont := Or.inr (Or.inr trivial)
  rcases evalFuel_go_error_sound hWF hsWF hsSS hvalid0 hTerm0 hEval with
    ⟨finalComms, c, env', _, hExt, hVal, hSteps⟩ | hCol
  · left
    have hs : StateBigStep (CommMap.toOracle finalComms) (State.init e) .err :=
      StateBigStep.of_steps hvalid0 hSteps rfl
    obtain ⟨rMid, hBig, hOut⟩ := hs
    cases hOut
    exact ⟨finalComms, hExt, hVal, hBig⟩
  · exact Or.inr hCol

private theorem evalFuel_go_val_complete {n : Nat} {s : State} {v : Val}
    {comms : CommMap}
    (hWF : CommMap.WellFormed comms)
    (hsWF : LurkProofs.VM.State.WellFormed s)
    (hsSS : LurkProofs.VM.State.ShortSyms s)
    (hSteps : CEK.Steps (CommMap.toOracle comms) n s ⟨.expr (.val v), [], .terminal⟩) :
    ∀ steps,
      (∃ m finalComms,
        m ≤ n ∧
        OracleExtends (CommMap.toOracle comms) (CommMap.toOracle finalComms) ∧
        CommOracle.Valid (CommMap.toOracle finalComms) ∧
        ∀ remFuel, m ≤ remFuel →
          evalFuel.go remFuel steps s comms = .terminal v (steps + m) finalComms) ∨
      (∃ m, m ≤ n ∧ LurkProofs.VM.HasLane1Collision (evalFuelGoQueries m s comms)) := by
  induction n generalizing s comms with
  | zero =>
    cases hSteps
    intro steps
    left
    refine ⟨0, comms, Nat.le_refl _, OracleExtends.refl _, hWF.1, ?_⟩
    intro remFuel _
    unfold evalFuel.go
    rfl
  | succ n' ih =>
    intro steps
    cases hk : s.cont with
    | terminal =>
      rcases s with ⟨ctrl, env, _⟩
      simp only at hk; subst hk
      have heq := CEK.Steps.terminal_eq hSteps
      cases heq
      left
      refine ⟨0, comms, Nat.zero_le _, OracleExtends.refl _, hWF.1, ?_⟩
      intro remFuel _
      unfold evalFuel.go
      rfl
    | error =>
      rcases s with ⟨ctrl, env, _⟩
      simp only at hk; subst hk
      have heq := CEK.Steps.error_eq hSteps
      cases heq
    | _ =>
      cases hSteps with
      | @step _ _ s' _ hstep hrest =>
        have hqEq : ∀ k, evalFuelGoQueries (k + 1) s comms =
            commMapQueries comms ++ stepCommQueries s ++
              evalFuelGoQueries k s' (recordStepComm s comms) :=
          fun k => evalFuelGoQueries_step (by simp [hk]) (by simp [hk]) hstep
        rcases recordStepComm_extends hWF hsWF hsSS with hExt1 | hCol1
        · have hWF1 := recordStepComm_wf hWF hsWF hsSS
          have ⟨hsWF', hsSS'⟩ := LurkProofs.VM.cek_step?_preserves_wf_shortSyms hWF hsWF hsSS hstep
          have hrest' := CEK.Steps.mono hExt1 hrest
          rcases ih hWF1 hsWF' hsSS' hrest' (steps + 1) with
            ⟨m, finalComms, hm, hExt2, hVal2, hgo⟩ | ⟨m, hm, hCol2⟩
          · left
            refine ⟨m + 1, finalComms, Nat.succ_le_succ hm, OracleExtends.trans hExt1 hExt2, hVal2, ?_⟩
            intro remFuel hrem
            cases remFuel with
            | zero => omega
            | succ remFuel' =>
              unfold evalFuel.go
              rw [hk, hstep]
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                hgo remFuel' (Nat.le_of_succ_le_succ hrem)
          · right
            refine ⟨m + 1, Nat.succ_le_succ hm, ?_⟩
            rw [hqEq m]
            exact hCol2.append_right
        · right
          refine ⟨1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
          rw [hqEq 0]
          exact hCol1.append_left

private theorem evalFuel_go_err_complete {n : Nat} {s : State}
    {comms : CommMap}
    (hWF : CommMap.WellFormed comms)
    (hsWF : LurkProofs.VM.State.WellFormed s)
    (hsSS : LurkProofs.VM.State.ShortSyms s)
    (hSteps : CEK.Steps (CommMap.toOracle comms) n s State.errorState) :
    ∀ steps,
      (∃ m,
        m ≤ n ∧
        ∀ remFuel, m ≤ remFuel →
          evalFuel.go remFuel steps s comms = .error (steps + m)) ∨
      (∃ m, m ≤ n ∧ LurkProofs.VM.HasLane1Collision (evalFuelGoQueries m s comms)) := by
  induction n generalizing s comms with
  | zero =>
    cases hSteps
    intro steps
    left
    refine ⟨0, Nat.le_refl _, ?_⟩
    intro remFuel _
    unfold evalFuel.go
    rfl
  | succ n' ih =>
    intro steps
    cases hk : s.cont with
    | terminal =>
      rcases s with ⟨ctrl, env, _⟩
      simp only at hk; subst hk
      have heq := CEK.Steps.terminal_eq hSteps
      cases heq
    | error =>
      left
      refine ⟨0, Nat.zero_le _, ?_⟩
      intro remFuel _
      unfold evalFuel.go
      rw [hk]
      simp
    | _ =>
      cases hSteps with
      | @step _ _ s' _ hstep hrest =>
        have hqEq : ∀ k, evalFuelGoQueries (k + 1) s comms =
            commMapQueries comms ++ stepCommQueries s ++
              evalFuelGoQueries k s' (recordStepComm s comms) :=
          fun k => evalFuelGoQueries_step (by simp [hk]) (by simp [hk]) hstep
        rcases recordStepComm_extends hWF hsWF hsSS with hExt1 | hCol1
        · have hWF1 := recordStepComm_wf hWF hsWF hsSS
          have ⟨hsWF', hsSS'⟩ := LurkProofs.VM.cek_step?_preserves_wf_shortSyms hWF hsWF hsSS hstep
          have hrest' := CEK.Steps.mono hExt1 hrest
          rcases ih hWF1 hsWF' hsSS' hrest' (steps + 1) with
            ⟨m, hm, hgo⟩ | ⟨m, hm, hCol2⟩
          · left
            refine ⟨m + 1, Nat.succ_le_succ hm, ?_⟩
            intro remFuel hrem
            cases remFuel with
            | zero => omega
            | succ remFuel' =>
              unfold evalFuel.go
              rw [hk, hstep]
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                hgo remFuel' (Nat.le_of_succ_le_succ hrem)
          · right
            refine ⟨m + 1, Nat.succ_le_succ hm, ?_⟩
            rw [hqEq m]
            exact hCol2.append_right
        · right
          refine ⟨1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
          rw [hqEq 0]
          exact hCol1.append_left

/-- Completeness of `evalFuel` for terminating values: if `BigStep initComms.toOracle [] e (.val v)`
on a well-formed short-symbol expression and commitment map, then either for all sufficiently large
`fuel`, `evalFuel fuel e initComms` returns `.terminal v m finalComms` (with `finalComms` validly
extending `initComms`), or some finite prefix `evalFuelQueries m e initComms` contains a lane-1
Poseidon collision (`AUD-27`). -/
theorem evalFuel_val_complete {e : Expr} {v : Val} {initComms : CommMap}
    (hWF : CommMap.WellFormed initComms)
    (heWF : Expr.WellFormed e)
    (heSS : LurkProofs.VM.Expr.ShortSyms e)
    (hBig : BigStep (CommMap.toOracle initComms) [] e (.val v)) :
    (∃ m finalComms,
      OracleExtends (CommMap.toOracle initComms) (CommMap.toOracle finalComms) ∧
      CommOracle.Valid (CommMap.toOracle finalComms) ∧
      ∀ fuel, m ≤ fuel → evalFuel fuel e initComms = .terminal v m finalComms) ∨
      ∃ m, LurkProofs.VM.HasLane1Collision (evalFuelQueries m e initComms) := by
  obtain ⟨n, hn⟩ := hBig.toCEK_val
  have hsWF : LurkProofs.VM.State.WellFormed (State.init e) := ⟨heWF, trivial, trivial⟩
  have hsSS : LurkProofs.VM.State.ShortSyms (State.init e) := ⟨heSS, trivial, trivial⟩
  rcases evalFuel_go_val_complete hWF hsWF hsSS hn 0 with
    ⟨m, finalComms, _, hExt, hVal, hgo⟩ | ⟨m, _, hCol⟩
  · left
    refine ⟨m, finalComms, hExt, hVal, fun fuel hfuel => ?_⟩
    simpa [evalFuel] using hgo fuel hfuel
  · exact Or.inr ⟨m, hCol⟩

/-- Completeness of `evalFuel` for deterministic errors: if `BigStep initComms.toOracle [] e .err`
on a well-formed short-symbol expression and commitment map, then either for all sufficiently large
`fuel`, `evalFuel fuel e initComms` returns `.error m`, or some finite prefix
`evalFuelQueries m e initComms` contains a lane-1 Poseidon collision (`AUD-27`). -/
theorem evalFuel_err_complete {e : Expr} {initComms : CommMap}
    (hWF : CommMap.WellFormed initComms)
    (heWF : Expr.WellFormed e)
    (heSS : LurkProofs.VM.Expr.ShortSyms e)
    (hBig : BigStep (CommMap.toOracle initComms) [] e .err) :
    (∃ m, ∀ fuel, m ≤ fuel → evalFuel fuel e initComms = .error m) ∨
      ∃ m, LurkProofs.VM.HasLane1Collision (evalFuelQueries m e initComms) := by
  obtain ⟨n, hn⟩ := hBig.toCEK_err
  have hsWF : LurkProofs.VM.State.WellFormed (State.init e) := ⟨heWF, trivial, trivial⟩
  have hsSS : LurkProofs.VM.State.ShortSyms (State.init e) := ⟨heSS, trivial, trivial⟩
  rcases evalFuel_go_err_complete hWF hsWF hsSS hn 0 with ⟨m, _, hgo⟩ | ⟨m, _, hCol⟩
  · left
    refine ⟨m, fun fuel hfuel => ?_⟩
    simpa [evalFuel] using hgo fuel hfuel
  · exact Or.inr ⟨m, hCol⟩

/-! ## Bespoke `Std.WP.WP` Omni-Semantics for `BigStep`, `Cont`, and `CEK` (`§7.2`, `D88`) -/

section OmniWP

open scoped Std.WP

/-- Alias for big-step evaluation outcomes used in omni-WP postconditions (`§7.2`). -/
abbrev BigStepOutcome := Result

/-- Alias for explicit finite Poseidon query sets carried through omni-WP postconditions (`§7.2`). -/
abbrev QuerySet := List (Vector VestaFp 5)

/-- Wrapper pairing an environment `Env` with an `Expr` for `Std.WP.WP` over `CommOracle → QuerySet → Prop`. -/
structure EvalExpr where
  env  : Env
  expr : Expr

/-- Wrapper pairing a continuation `Cont` with its incoming `BigStepOutcome` for `Std.WP.WP`. -/
structure ContFrame where
  cont  : Cont
  input : BigStepOutcome

/-- Total omni-semantics weakest precondition for `EvalExpr` under `BigStep`. -/
def bigStepWP (ee : EvalExpr) (post : BigStepOutcome → CommOracle → QuerySet → Prop) :
    CommOracle → QuerySet → Prop :=
  fun co qs => ∃ r, BigStep co ee.env ee.expr r ∧ post r co qs

/-- Total omni-semantics weakest precondition for `ContFrame` evaluation under `ContBigStep`. -/
def contWP (cf : ContFrame) (post : BigStepOutcome → CommOracle → QuerySet → Prop) :
    CommOracle → QuerySet → Prop :=
  fun co qs => ∃ rOut, ContBigStep co cf.cont cf.input rOut ∧ post rOut co qs

/-- Total omni-semantics weakest precondition for CEK `State` evaluation under `StateBigStep`. -/
def stateWP (s : State) (post : BigStepOutcome → CommOracle → QuerySet → Prop) :
    CommOracle → QuerySet → Prop :=
  fun co qs => ∃ rOut, StateBigStep co s rOut ∧ post rOut co qs

/-- Bespoke `Std.WP.WP` omni-semantics instance for `EvalExpr` (`Lang.Expr` in an `Env`). -/
instance instWPEvalExpr :
    Std.WP.WP EvalExpr BigStepOutcome (CommOracle → QuerySet → Prop) Std.WP.EStackEnd where
  trans ee := { apply := fun post _ => bigStepWP ee post }
  trans_monotone _ := fun _ _ _ _ _ hle _ _ ⟨r, hb, hp⟩ => ⟨r, hb, hle r _ _ hp⟩

/-- Bespoke `Std.WP.WP` omni-semantics instance for `ContFrame`. -/
instance instWPContFrame :
    Std.WP.WP ContFrame BigStepOutcome (CommOracle → QuerySet → Prop) Std.WP.EStackEnd where
  trans cf := { apply := fun post _ => contWP cf post }
  trans_monotone _ := fun _ _ _ _ _ hle _ _ ⟨r, hc, hp⟩ => ⟨r, hc, hle r _ _ hp⟩

/-- Bespoke `Std.WP.WP` omni-semantics instance for CEK `Lang.State`. -/
instance instWPState :
    Std.WP.WP State BigStepOutcome (CommOracle → QuerySet → Prop) Std.WP.EStackEnd where
  trans s := { apply := fun post _ => stateWP s post }
  trans_monotone _ := fun _ _ _ _ _ hle _ _ ⟨r, hs, hp⟩ => ⟨r, hs, hle r _ _ hp⟩

theorem wp_evalExpr_eq (ee : EvalExpr) (post : BigStepOutcome → CommOracle → QuerySet → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.wp ee post eposts = bigStepWP ee post := rfl

theorem wp_contFrame_eq (cf : ContFrame) (post : BigStepOutcome → CommOracle → QuerySet → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.wp cf post eposts = contWP cf post := rfl

theorem wp_state_eq (s : State) (post : BigStepOutcome → CommOracle → QuerySet → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.wp s post eposts = stateWP s post := rfl

/-- Oracle monotonicity lifts directly through `bigStepWP`. -/
theorem bigStepWP_mono_oracle {ee : EvalExpr} {post : BigStepOutcome → CommOracle → QuerySet → Prop}
    {co₁ co₂ : CommOracle} {qs : QuerySet}
    (hext : OracleExtends co₁ co₂)
    (hpost : ∀ r, post r co₁ qs → post r co₂ qs)
    (h : bigStepWP ee post co₁ qs) :
    bigStepWP ee post co₂ qs := by
  obtain ⟨r, hb, hp⟩ := h
  exact ⟨r, hb.mono hext, hpost r hp⟩

/-- Backward CEK step lifting for `stateWP`. -/
theorem stateWP_of_step {co : CommOracle} {s1 s2 : State}
    {post : BigStepOutcome → CommOracle → QuerySet → Prop} {qs : QuerySet}
    (hvalid : ContValid s1.cont) (hstep : CEK.step? co s1 = some s2)
    (h : stateWP s2 post co qs) :
    stateWP s1 post co qs := by
  obtain ⟨r, hs, hp⟩ := h
  exact ⟨r, StateBigStep.of_step hvalid hstep hs, hp⟩

/-- Multi-step backward CEK lifting for `stateWP`. -/
theorem stateWP_of_steps {co : CommOracle} {n : Nat} {s1 s2 : State}
    {post : BigStepOutcome → CommOracle → QuerySet → Prop} {qs : QuerySet}
    (hvalid : ContValid s1.cont) (hsteps : CEK.Steps co n s1 s2)
    (h : stateWP s2 post co qs) :
    stateWP s1 post co qs := by
  obtain ⟨r, hs, hp⟩ := h
  exact ⟨r, StateBigStep.of_steps hvalid hsteps hs, hp⟩

/-- Top-level equivalence between `stateWP (State.init e)` and `bigStepWP ⟨[], e⟩`. -/
theorem stateWP_init_iff_bigStepWP (e : Expr)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (co : CommOracle) (qs : QuerySet) :
    stateWP (State.init e) post co qs ↔ bigStepWP ⟨[], e⟩ post co qs := by
  constructor
  · rintro ⟨rOut, ⟨rMid, hb, hcont⟩, hp⟩
    cases hcont with
    | outermost v => exact ⟨.val v, hb, hp⟩
    | err_prop _ => exact ⟨.err, hb, hp⟩
  · rintro ⟨r, hb, hp⟩
    cases r with
    | val v => exact ⟨.val v, ⟨.val v, hb, ContBigStep.outermost v⟩, hp⟩
    | err => exact ⟨.err, ⟨.err, hb, ContBigStep.err_prop (by intro h; cases h)⟩, hp⟩

/-! ### Compositional `@[spec]` Hoare Triples for `BigStep` Rules -/

@[spec] theorem bigStep_val_spec (env : Env) (v : Val)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.val v)) (fun co qs => post (.val v) co qs) post eposts := by
  constructor
  intro co qs hp
  exact ⟨.val v, BigStep.val env v, hp⟩

@[spec] theorem bigStep_var_spec (env : Env) (idx : Nat)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.var idx))
      (fun co qs =>
        match env[idx]? with
        | some v => post (.val v) co qs
        | none => post .err co qs)
      post eposts := by
  constructor
  intro co qs hp
  cases hget : env[idx]? with
  | some v =>
    rw [hget] at hp
    exact ⟨.val v, BigStep.var_ok hget, hp⟩
  | none =>
    rw [hget] at hp
    exact ⟨.err, BigStep.var_err hget, hp⟩

@[spec] theorem bigStep_lam_spec (env : Env) (body : Expr)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.lam body))
      (fun co qs => post (.val (.closure body env)) co qs) post eposts := by
  constructor
  intro co qs hp
  exact ⟨.val (.closure body env), BigStep.lam env body, hp⟩

@[spec] theorem bigStep_letrec_spec (env : Env) (fnBody body : Expr)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.letrec fnBody body))
      (Std.WP.wp (EvalExpr.mk (.recClosure fnBody env :: env) body) post eposts)
      post eposts := by
  constructor
  intro co qs ⟨r, hb, hp⟩
  exact ⟨r, BigStep.letrec hb, hp⟩

@[spec] theorem bigStep_let_spec (env : Env) (rhs body : Expr)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.let_ rhs body))
      (Std.WP.wp (EvalExpr.mk env rhs) (fun r co' qs' =>
        match r with
        | .val v => Std.WP.wp (EvalExpr.mk (v :: env) body) post eposts co' qs'
        | .err => post .err co' qs') eposts)
      post eposts := by
  constructor
  intro co qs ⟨r, hr, hcont⟩
  cases r with
  | val v =>
    obtain ⟨r2, hb, hp⟩ := hcont
    exact ⟨r2, BigStep.let_ok hr hb, hp⟩
  | err =>
    exact ⟨.err, BigStep.let_err hr, hcont⟩

@[spec] theorem bigStep_app_spec (env : Env) (fn arg : Expr)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.app fn arg))
      (Std.WP.wp (EvalExpr.mk env fn) (fun rFn co1 qs1 =>
        match rFn with
        | .err => post .err co1 qs1
        | .val fv =>
          Std.WP.wp (EvalExpr.mk env arg) (fun rArg co2 qs2 =>
            match rArg with
            | .err => post .err co2 qs2
            | .val av =>
              match fv with
              | .closure body cEnv =>
                Std.WP.wp (EvalExpr.mk (av :: cEnv) body) post eposts co2 qs2
              | .recClosure fnBody cEnv =>
                Std.WP.wp (EvalExpr.mk (av :: .recClosure fnBody cEnv :: cEnv) fnBody)
                  post eposts co2 qs2
              | _ => post .err co2 qs2) eposts co1 qs1) eposts)
      post eposts := by
  constructor
  intro co qs ⟨rFn, hFn, h1⟩
  cases rFn with
  | err => exact ⟨.err, BigStep.app_fn_err hFn, h1⟩
  | val fv =>
    obtain ⟨rArg, hArg, h2⟩ := h1
    cases rArg with
    | err => exact ⟨.err, BigStep.app_arg_err hFn hArg, h2⟩
    | val av =>
      cases fv with
      | closure body cEnv =>
        obtain ⟨rB, hB, hp⟩ := h2
        exact ⟨rB, BigStep.app_closure hFn hArg hB, hp⟩
      | recClosure fnBody cEnv =>
        obtain ⟨rB, hB, hp⟩ := h2
        exact ⟨rB, BigStep.app_recClosure hFn hArg hB, hp⟩
      | _ =>
        exact ⟨.err, BigStep.app_nonFunc hFn hArg (fun _ _ h => by cases h) (fun _ _ h => by cases h), h2⟩

@[spec] theorem bigStep_if_spec (env : Env) (cond thenE elseE : Expr)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.if_ cond thenE elseE))
      (Std.WP.wp (EvalExpr.mk env cond) (fun rC co1 qs1 =>
        match rC with
        | .err => post .err co1 qs1
        | .val .nil => Std.WP.wp (EvalExpr.mk env elseE) post eposts co1 qs1
        | .val _ => Std.WP.wp (EvalExpr.mk env thenE) post eposts co1 qs1) eposts)
      post eposts := by
  constructor
  intro co qs ⟨rC, hC, h1⟩
  cases rC with
  | err => exact ⟨.err, BigStep.if_err hC, h1⟩
  | val v =>
    cases v with
    | nil =>
      obtain ⟨rE, hE, hp⟩ := h1
      exact ⟨rE, BigStep.if_false hC hE, hp⟩
    | _ =>
      obtain ⟨rT, hT, hp⟩ := h1
      exact ⟨rT, BigStep.if_true hC (by intro h; cases h) hT, hp⟩

@[spec] theorem bigStep_unop_spec (env : Env) (op : Op1) (arg : Expr)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.unop op arg))
      (Std.WP.wp (EvalExpr.mk env arg) (fun rA co1 qs1 =>
        match rA with
        | .err => post .err co1 qs1
        | .val v =>
          match evalOp1 co1 op v with
          | .ok v' => post (.val v') co1 qs1
          | .typeError => post .err co1 qs1
          | .missingPreimage => False) eposts)
      post eposts := by
  constructor
  intro co qs ⟨rA, hA, h1⟩
  cases rA with
  | err => exact ⟨.err, BigStep.unop_err hA, h1⟩
  | val v =>
    dsimp only at h1
    cases hop : evalOp1 co op v with
    | ok v' =>
      rw [hop] at h1
      exact ⟨.val v', BigStep.unop_ok hA hop, h1⟩
    | typeError =>
      rw [hop] at h1
      exact ⟨.err, BigStep.unop_typeError hA hop, h1⟩
    | missingPreimage =>
      rw [hop] at h1
      exact False.elim h1

/-- Dedicated `@[spec]` Hoare triple for commitment opening (`Expr.unop .open_ arg`). -/
@[spec] theorem bigStep_open_spec (env : Env) (arg : Expr)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.unop .open_ arg))
      (Std.WP.wp (EvalExpr.mk env arg) (fun rA co1 qs1 =>
        match rA with
        | .err => post .err co1 qs1
        | .val (.comm d) | .val (.num d) =>
          ∃ sec v', co1 d = some (sec, v') ∧ post (.val v') co1 qs1
        | .val _ => post .err co1 qs1) eposts)
      post eposts := by
  constructor
  intro co qs ⟨rA, hA, h1⟩
  cases rA with
  | err => exact ⟨.err, BigStep.unop_err hA, h1⟩
  | val v =>
    cases v with
    | comm d | num d =>
      obtain ⟨sec, v', hco, hp⟩ := h1
      exact ⟨.val v', BigStep.unop_ok hA (by simp [evalOp1, hco]), hp⟩
    | _ =>
      exact ⟨.err, BigStep.unop_typeError hA rfl, h1⟩

@[spec] theorem bigStep_binop_spec (env : Env) (op : Op2) (a1 a2 : Expr)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.binop op a1 a2))
      (Std.WP.wp (EvalExpr.mk env a1) (fun r1 co1 qs1 =>
        match r1 with
        | .err => post .err co1 qs1
        | .val v1 =>
          Std.WP.wp (EvalExpr.mk env a2) (fun r2 co2 qs2 =>
            match r2 with
            | .err => post .err co2 qs2
            | .val v2 =>
              match evalOp2 op v1 v2 with
              | .ok v' => post (.val v') co2 qs2
              | .error => post .err co2 qs2) eposts co1 qs1) eposts)
      post eposts := by
  constructor
  intro co qs ⟨r1, h1, hcont1⟩
  cases r1 with
  | err => exact ⟨.err, BigStep.binop_err1 h1, hcont1⟩
  | val v1 =>
    obtain ⟨r2, h2, hcont2⟩ := hcont1
    cases r2 with
    | err => exact ⟨.err, BigStep.binop_err2 h1 h2, hcont2⟩
    | val v2 =>
      dsimp only at hcont2
      cases hop : evalOp2 op v1 v2 with
      | ok v' =>
        rw [hop] at hcont2
        exact ⟨.val v', BigStep.binop_ok h1 h2 hop, hcont2⟩
      | error =>
        rw [hop] at hcont2
        exact ⟨.err, BigStep.binop_error h1 h2 hop, hcont2⟩

/-! ### Compositional `@[spec]` Hoare Triples for `CEK.Cont` Frames (`§7.2`) -/

@[spec] theorem cont_outermost_spec (rIn : BigStepOutcome)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk .outermost rIn)
      (fun co qs => post rIn co qs) post eposts := by
  constructor
  intro co qs hp
  cases rIn with
  | val v => exact ⟨.val v, ContBigStep.outermost v, hp⟩
  | err => exact ⟨.err, ContBigStep.err_prop (by decide), hp⟩

@[spec] theorem cont_err_spec (k : Cont)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk k .err)
      (fun co qs => k ≠ .terminal ∧ post .err co qs) post eposts := by
  constructor
  intro co qs ⟨hne, hp⟩
  exact ⟨.err, ContBigStep.err_prop hne, hp⟩

@[spec] theorem cont_arg_spec (argE : Expr) (savedEnv : Env) (k : Cont) (v : Val)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk (.arg argE savedEnv k) (.val v))
      (Std.WP.wp (EvalExpr.mk savedEnv argE) (fun rArg co1 qs1 =>
        Std.WP.wp (ContFrame.mk (.func v k) rArg) post eposts co1 qs1) eposts)
      post eposts := by
  constructor
  intro co qs ⟨rArg, hArg, ⟨rOut, hFunc, hp⟩⟩
  exact ⟨rOut, ContBigStep.arg hArg hFunc, hp⟩

@[spec] theorem cont_func_spec (fv v : Val) (k : Cont)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk (.func fv k) (.val v))
      (fun co qs =>
        match fv with
        | .closure body cEnv =>
          Std.WP.wp (EvalExpr.mk (v :: cEnv) body) (fun rB co1 qs1 =>
            Std.WP.wp (ContFrame.mk k rB) post eposts co1 qs1) eposts co qs
        | .recClosure fnBody cEnv =>
          Std.WP.wp (EvalExpr.mk (v :: .recClosure fnBody cEnv :: cEnv) fnBody) (fun rB co1 qs1 =>
            Std.WP.wp (ContFrame.mk k rB) post eposts co1 qs1) eposts co qs
        | _ => post .err co qs)
      post eposts := by
  constructor
  intro co qs h
  cases fv with
  | closure body cEnv =>
    obtain ⟨rB, hB, ⟨rOut, hK, hp⟩⟩ := h
    exact ⟨rOut, ContBigStep.func_closure hB hK, hp⟩
  | recClosure fnBody cEnv =>
    obtain ⟨rB, hB, ⟨rOut, hK, hp⟩⟩ := h
    exact ⟨rOut, ContBigStep.func_recClosure hB hK, hp⟩
  | _ =>
    exact ⟨.err, ContBigStep.func_nonFunc (fun _ _ h => by cases h) (fun _ _ h => by cases h), h⟩

@[spec] theorem cont_let_spec (body : Expr) (savedEnv : Env) (k : Cont) (v : Val)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk (.let_ body savedEnv k) (.val v))
      (Std.WP.wp (EvalExpr.mk (v :: savedEnv) body) (fun rB co1 qs1 =>
        Std.WP.wp (ContFrame.mk k rB) post eposts co1 qs1) eposts)
      post eposts := by
  constructor
  intro co qs ⟨rB, hB, ⟨rOut, hK, hp⟩⟩
  exact ⟨rOut, ContBigStep.let_ hB hK, hp⟩

@[spec] theorem cont_if_spec (thenE elseE : Expr) (savedEnv : Env) (k : Cont) (v : Val)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk (.if_ thenE elseE savedEnv k) (.val v))
      (fun co qs =>
        match v with
        | .nil =>
          Std.WP.wp (EvalExpr.mk savedEnv elseE) (fun rB co1 qs1 =>
            Std.WP.wp (ContFrame.mk k rB) post eposts co1 qs1) eposts co qs
        | _ =>
          Std.WP.wp (EvalExpr.mk savedEnv thenE) (fun rB co1 qs1 =>
            Std.WP.wp (ContFrame.mk k rB) post eposts co1 qs1) eposts co qs)
      post eposts := by
  constructor
  intro co qs h
  cases v with
  | nil =>
    obtain ⟨rB, hB, ⟨rOut, hK, hp⟩⟩ := h
    exact ⟨rOut, ContBigStep.if_false hB hK, hp⟩
  | _ =>
    obtain ⟨rB, hB, ⟨rOut, hK, hp⟩⟩ := h
    exact ⟨rOut, ContBigStep.if_true (by intro h; cases h) hB hK, hp⟩

@[spec] theorem cont_unop_spec (op : Op1) (k : Cont) (v : Val)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk (.unop op k) (.val v))
      (fun co qs =>
        match evalOp1 co op v with
        | .ok v' => Std.WP.wp (ContFrame.mk k (.val v')) post eposts co qs
        | .typeError => post .err co qs
        | .missingPreimage => False)
      post eposts := by
  constructor
  intro co qs h
  cases hop : evalOp1 co op v with
  | ok v' =>
    rw [hop] at h
    obtain ⟨rOut, hK, hp⟩ := h
    exact ⟨rOut, ContBigStep.unop_ok hop hK, hp⟩
  | typeError =>
    rw [hop] at h
    exact ⟨.err, ContBigStep.unop_typeError hop, h⟩
  | missingPreimage =>
    rw [hop] at h
    exact False.elim h

@[spec] theorem cont_binop1_spec (op : Op2) (arg2 : Expr) (savedEnv : Env) (k : Cont) (v : Val)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk (.binop1 op arg2 savedEnv k) (.val v))
      (Std.WP.wp (EvalExpr.mk savedEnv arg2) (fun r2 co1 qs1 =>
        Std.WP.wp (ContFrame.mk (.binop2 op v k) r2) post eposts co1 qs1) eposts)
      post eposts := by
  constructor
  intro co qs ⟨r2, h2, ⟨rOut, hK, hp⟩⟩
  exact ⟨rOut, ContBigStep.binop1 h2 hK, hp⟩

@[spec] theorem cont_binop2_spec (op : Op2) (v1 v : Val) (k : Cont)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk (.binop2 op v1 k) (.val v))
      (fun co qs =>
        match evalOp2 op v1 v with
        | .ok v' => Std.WP.wp (ContFrame.mk k (.val v')) post eposts co qs
        | .error => post .err co qs)
      post eposts := by
  constructor
  intro co qs h
  cases hop : evalOp2 op v1 v with
  | ok v' =>
    rw [hop] at h
    obtain ⟨rOut, hK, hp⟩ := h
    exact ⟨rOut, ContBigStep.binop2_ok hop hK, hp⟩
  | error =>
    rw [hop] at h
    exact ⟨.err, ContBigStep.binop2_error hop, h⟩

@[spec] theorem cont_lookup_spec (savedEnv : Env) (k : Cont) (v : Val)
    (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk (.lookup savedEnv k) (.val v))
      (fun co qs => post .err co qs) post eposts := by
  constructor
  intro co qs hp
  exact ⟨.err, ContBigStep.lookup_val, hp⟩

end OmniWP

end LurkProofs.Lang
