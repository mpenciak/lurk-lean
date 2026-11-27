module

public import Lurk.Lang.CEK
public import LurkProofs.VM.Collision
public import Std.Data.HashMap.Lemmas
public import Std.WP

/-!
# Fuel-Free Big-Step Semantics, Omni-WP, and CEK Adequacy (`LurkProofs.Lang.BigStep`)

Fuel-free inductive big-step operational semantics `BigStep` for mini-Lurk 2.0, adequacy with
respect to `CEK.Steps`, canonical `cek_steps_terminal_has_val`, `@[grind]` commitment-oracle
monotonicity (`OracleExtends`), soundness/completeness of `evalFuel`, and bespoke `Std.WP.WP`
omni-semantics with `@[spec]` Hoare triples (`§7.2`, `D57`, `D88`).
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
exactly on every `Expr` constructor and error propagation case. -/
inductive BigStep (co : CommOracle) : Env → Expr → Result → Prop where
  | val (env : Env) (v : Val) : BigStep co env (.val v) (.val v)
  | var_ok {env : Env} {idx : Nat} {v : Val} : env[idx]? = some v → BigStep co env (.var idx) (.val v)
  | var_err {env : Env} {idx : Nat} : env[idx]? = none → BigStep co env (.var idx) .err
  | lam (env : Env) (body : Expr) : BigStep co env (.lam body) (.val (.closure body env))
  | letrec {env : Env} {fnBody body : Expr} {r : Result} :
      BigStep co (.recClosure fnBody env :: env) body r → BigStep co env (.letrec fnBody body) r
  | let_ok {env : Env} {rhs body : Expr} {v : Val} {r : Result} :
      BigStep co env rhs (.val v) → BigStep co (v :: env) body r → BigStep co env (.let_ rhs body) r
  | let_err {env : Env} {rhs body : Expr} : BigStep co env rhs .err → BigStep co env (.let_ rhs body) .err
  | app_fn_err {env : Env} {fn arg : Expr} : BigStep co env fn .err → BigStep co env (.app fn arg) .err
  | app_arg_err {env : Env} {fn arg : Expr} {fv : Val} :
      BigStep co env fn (.val fv) → BigStep co env arg .err → BigStep co env (.app fn arg) .err
  | app_closure {env cEnv : Env} {fn arg body : Expr} {av : Val} {r : Result} :
      BigStep co env fn (.val (.closure body cEnv)) → BigStep co env arg (.val av) →
      BigStep co (av :: cEnv) body r → BigStep co env (.app fn arg) r
  | app_recClosure {env cEnv : Env} {fn arg fnBody : Expr} {av : Val} {r : Result} :
      BigStep co env fn (.val (.recClosure fnBody cEnv)) → BigStep co env arg (.val av) →
      BigStep co (av :: .recClosure fnBody cEnv :: cEnv) fnBody r → BigStep co env (.app fn arg) r
  | app_nonFunc {env : Env} {fn arg : Expr} {fv av : Val} :
      BigStep co env fn (.val fv) → BigStep co env arg (.val av) →
      (∀ body cEnv, fv ≠ .closure body cEnv) → (∀ fnBody cEnv, fv ≠ .recClosure fnBody cEnv) →
      BigStep co env (.app fn arg) .err
  | if_err {env : Env} {cond thenBranch elseBranch : Expr} :
      BigStep co env cond .err → BigStep co env (.if_ cond thenBranch elseBranch) .err
  | if_false {env : Env} {cond thenBranch elseBranch : Expr} {r : Result} :
      BigStep co env cond (.val .nil) → BigStep co env elseBranch r →
      BigStep co env (.if_ cond thenBranch elseBranch) r
  | if_true {env : Env} {cond thenBranch elseBranch : Expr} {v : Val} {r : Result} :
      BigStep co env cond (.val v) → v ≠ .nil → BigStep co env thenBranch r →
      BigStep co env (.if_ cond thenBranch elseBranch) r
  | unop_err {env : Env} {op : Op1} {arg : Expr} : BigStep co env arg .err → BigStep co env (.unop op arg) .err
  | unop_ok {env : Env} {op : Op1} {arg : Expr} {v v' : Val} :
      BigStep co env arg (.val v) → evalOp1 co op v = .ok v' → BigStep co env (.unop op arg) (.val v')
  | unop_typeError {env : Env} {op : Op1} {arg : Expr} {v : Val} :
      BigStep co env arg (.val v) → evalOp1 co op v = .typeError → BigStep co env (.unop op arg) .err
  | binop_err1 {env : Env} {op : Op2} {a1 a2 : Expr} :
      BigStep co env a1 .err → BigStep co env (.binop op a1 a2) .err
  | binop_err2 {env : Env} {op : Op2} {a1 a2 : Expr} {v1 : Val} :
      BigStep co env a1 (.val v1) → BigStep co env a2 .err → BigStep co env (.binop op a1 a2) .err
  | binop_ok {env : Env} {op : Op2} {a1 a2 : Expr} {v1 v2 v' : Val} :
      BigStep co env a1 (.val v1) → BigStep co env a2 (.val v2) → evalOp2 op v1 v2 = .ok v' →
      BigStep co env (.binop op a1 a2) (.val v')
  | binop_error {env : Env} {op : Op2} {a1 a2 : Expr} {v1 v2 : Val} :
      BigStep co env a1 (.val v1) → BigStep co env a2 (.val v2) → evalOp2 op v1 v2 = .error →
      BigStep co env (.binop op a1 a2) .err

/-- `BigStep` is deterministic: any expression evaluates to at most one `Result`. -/
theorem BigStep.det {co : CommOracle} {env : Env} {e : Expr} {r1 r2 : Result}
    (h1 : BigStep co env e r1) (h2 : BigStep co env e r2) : r1 = r2 := by
  induction h1 generalizing r2 <;> cases h2 <;> first | rfl | grind

/-! ## `CEK.Steps` Helper Lemmas -/

theorem CEK.Steps.single {co : CommOracle} {s1 s2 : State} (h : CEK.step? co s1 = some s2) : CEK.Steps co 1 s1 s2 := .step h (.refl s2)
theorem CEK.Steps.trans {co : CommOracle} {n1 n2 : Nat} {s1 s2 s3 : State}
    (h1 : CEK.Steps co n1 s1 s2) (h2 : CEK.Steps co n2 s2 s3) : CEK.Steps co (n1 + n2) s1 s3 := by
  induction h1 with | refl => simpa using h2 | step hs _ ih => simpa [Nat.succ_add] using CEK.Steps.step hs (ih h2)
theorem CEK.steps_iff_stepN? {co : CommOracle} {n : Nat} {s1 s2 : State} :
    CEK.Steps co n s1 s2 ↔ CEK.stepN? co n s1 = some s2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with | refl => rfl | step hs _ ih => simp [CEK.stepN?, hs, ih]
  · induction n generalizing s1 with
    | zero => cases h; exact .refl _
    | succ _ ih =>
      simp only [CEK.stepN?] at h
      cases hs : CEK.step? co s1 with | none => simp [hs] at h | some _ => rw [hs] at h; exact .step hs (ih h)
theorem CEK.Steps.det {co : CommOracle} {n : Nat} {s s1 s2 : State}
    (h1 : CEK.Steps co n s s1) (h2 : CEK.Steps co n s s2) : s1 = s2 := by
  rw [CEK.steps_iff_stepN?] at h1 h2; grind
theorem CEK.step?_terminal (co : CommOracle) (c : Control) (env : Env) :
    CEK.step? co ⟨c, env, .terminal⟩ = some ⟨c, env, .terminal⟩ := rfl
theorem CEK.step?_error (co : CommOracle) (c : Control) (env : Env) :
    CEK.step? co ⟨c, env, .error⟩ = some ⟨c, env, .error⟩ := rfl
theorem CEK.Steps.terminal_eq {co : CommOracle} {n : Nat} {c : Control} {env : Env} {s : State}
    (h : CEK.Steps co n ⟨c, env, .terminal⟩ s) : s = ⟨c, env, .terminal⟩ := by
  induction n with | zero => cases h; rfl | succ _ ih => cases h with | step hs hr => cases hs; exact ih hr
theorem CEK.Steps.error_eq {co : CommOracle} {n : Nat} {c : Control} {env : Env} {s : State}
    (h : CEK.Steps co n ⟨c, env, .error⟩ s) : s = ⟨c, env, .error⟩ := by
  induction n with | zero => cases h; rfl | succ _ ih => cases h with | step hs hr => cases hs; exact ih hr

/-! ## Forward Adequacy (`BigStep → CEK.Steps`) -/

private def Reaches (co : CommOracle) (s : State) (k : Cont) : Result → Prop
  | .val v => ∃ n env', CEK.Steps co n s ⟨.expr (.val v), env', k⟩
  | .err => ∃ n, CEK.Steps co n s State.errorState
private theorem Reaches.pre {co : CommOracle} {s1 s2 : State} {k : Cont} {r : Result}
    (h : Reaches co s2 k r) (hs : CEK.step? co s1 = some s2) : Reaches co s1 k r := by
  cases r with | val _ => obtain ⟨n, e, hn⟩ := h; exact ⟨n + 1, e, .step hs hn⟩ | err => obtain ⟨n, hn⟩ := h; exact ⟨n + 1, .step hs hn⟩
private theorem Reaches.bind {co : CommOracle} {s1 s2 : State} {k1 k : Cont} {v : Val} {r : Result}
    (h1 : Reaches co s1 k1 (.val v)) (h2 : Reaches co s2 k r)
    (hs : ∀ env', CEK.step? co ⟨.expr (.val v), env', k1⟩ = some s2) : Reaches co s1 k r := by
  obtain ⟨_, env1, hn1⟩ := h1
  cases r with | val _ => obtain ⟨_, env2, hn2⟩ := h2; exact ⟨_, env2, CEK.Steps.trans hn1 (.step (hs env1) hn2)⟩ | err => obtain ⟨_, hn2⟩ := h2; exact ⟨_, CEK.Steps.trans hn1 (.step (hs env1) hn2)⟩
private theorem Reaches.bind1 {co : CommOracle} {s1 : State} {k1 k : Cont} {v v' : Val} (h1 : Reaches co s1 k1 (.val v))
    (hs : ∀ env', CEK.step? co ⟨.expr (.val v), env', k1⟩ = some ⟨.expr (.val v'), env', k⟩) : Reaches co s1 k (.val v') :=
  let ⟨_, env1, hn1⟩ := h1; ⟨_, env1, CEK.Steps.trans hn1 (CEK.Steps.single (hs env1))⟩
private theorem Reaches.bindErr {co : CommOracle} {s1 : State} {k1 k : Cont} {v : Val} (h1 : Reaches co s1 k1 (.val v))
    (hs : ∀ env', CEK.step? co ⟨.expr (.val v), env', k1⟩ = some State.errorState) : Reaches co s1 k .err :=
  let ⟨_, env1, hn1⟩ := h1; ⟨_, CEK.Steps.trans hn1 (CEK.Steps.single (hs env1))⟩

private theorem step?_var_nonStop {co : CommOracle} {idx : Nat} {env : Env} {k : Cont}
    (hk1 : k ≠ .terminal) (hk2 : k ≠ .error) :
    CEK.step? co ⟨.expr (.var idx), env, k⟩ = match idx, env with
      | 0, v0 :: _ => some ⟨.expr (.val v0), env, k⟩
      | 1, _ :: v1 :: _ => some ⟨.expr (.val v1), env, k⟩
      | 2, _ :: _ :: v2 :: _ => some ⟨.expr (.val v2), env, k⟩
      | 3, _ :: _ :: _ :: v3 :: _ => some ⟨.expr (.val v3), env, k⟩
      | idx' + 4, _ :: _ :: _ :: _ :: rest4 => some ⟨.lookup idx', rest4, .lookup env k⟩
      | _, _ => some State.errorState := by
  cases k <;> first | exact absurd rfl hk1 | exact absurd rfl hk2 | rfl

private theorem BigStep.var_tail4 {co : CommOracle} {a b c d : Val} {rest : Env} {idx : Nat} {r : Result}
    (h : BigStep co (a :: b :: c :: d :: rest) (.var (idx + 4)) r) : BigStep co rest (.var idx) r := by
  cases h with | var_ok g => exact .var_ok (by simpa using g) | var_err g => exact .var_err (by simpa using g)

private theorem lookup_steps {co : CommOracle} {idx : Nat} {env savedEnv : Env} {k : Cont} {r : Result}
    (h : BigStep co env (.var idx) r) : Reaches co ⟨.lookup idx, env, .lookup savedEnv k⟩ k r := by
  induction idx using Nat.strongRecOn generalizing env with
  | ind idx ih => match idx, env with
    | 0, _ :: _ | 1, _ :: _ :: _ | 2, _ :: _ :: _ :: _ | 3, _ :: _ :: _ :: _ :: _ =>
      cases h with | var_ok g => simp at g; subst g; exact ⟨1, savedEnv, CEK.Steps.single rfl⟩ | var_err g => simp at g
    | idx' + 4, _ :: _ :: _ :: _ :: _ => exact (ih idx' (by omega) h.var_tail4).pre rfl
    | _, [] | _ + 1, [_] | _ + 2, [_, _] | _ + 3, [_, _, _] =>
      cases h with | var_ok g => simp at g | var_err _ => exact ⟨1, CEK.Steps.single (by simp [CEK.step?])⟩

private theorem var_steps {co : CommOracle} {idx : Nat} {env : Env} {k : Cont} {r : Result}
    (hk1 : k ≠ .terminal) (hk2 : k ≠ .error) (h : BigStep co env (.var idx) r) : Reaches co ⟨.expr (.var idx), env, k⟩ k r := by
  have hs := step?_var_nonStop (co := co) (idx := idx) (env := env) hk1 hk2
  match idx, env with
  | 0, _ :: _ | 1, _ :: _ :: _ | 2, _ :: _ :: _ :: _ | 3, _ :: _ :: _ :: _ :: _ =>
    cases h with | var_ok g => simp at g; subst g; exact ⟨1, _, CEK.Steps.single hs⟩ | var_err g => simp at g
  | idx' + 4, _ :: _ :: _ :: _ :: _ => exact (lookup_steps h.var_tail4).pre hs
  | _, [] | _ + 1, [_] | _ + 2, [_, _] | _ + 3, [_, _, _] =>
    cases h with | var_ok g => simp at g | var_err _ => exact ⟨1, CEK.Steps.single (by rw [hs]; simp)⟩

/-- Generalized forward adequacy over any non-terminal, non-error continuation `k`. -/
theorem BigStep.toCEK_cont {co : CommOracle} {env : Env} {e : Expr} {r : Result} (h : BigStep co env e r) :
    ∀ k, k ≠ .terminal → k ≠ .error → match r with
      | .val v => ∃ n env', CEK.Steps co n ⟨.expr e, env, k⟩ ⟨.expr (.val v), env', k⟩
      | .err => ∃ n, CEK.Steps co n ⟨.expr e, env, k⟩ State.errorState := by
  intro k hk1 hk2; change Reaches co ⟨.expr e, env, k⟩ k r
  induction h generalizing k with
  | val => exact ⟨0, _, .refl _⟩
  | var_ok g => exact var_steps hk1 hk2 (.var_ok g) | var_err g => exact var_steps hk1 hk2 (.var_err g)
  | lam env' _ => exact ⟨1, env', CEK.Steps.single (by cases k <;> simp_all [CEK.step?])⟩
  | letrec _ ih => exact (ih k hk1 hk2).pre (by cases k <;> simp_all [CEK.step?])
  | @let_ok env' _ body _ _ _ _ ihR ihB => exact ((ihR (.let_ body env' k) (by simp) (by simp)).bind (ihB k hk1 hk2) fun _ => rfl).pre (by cases k <;> simp_all [CEK.step?])
  | @let_err env' _ body _ ihR => exact (ihR (.let_ body env' k) (by simp) (by simp)).pre (by cases k <;> simp_all [CEK.step?])
  | @app_fn_err env' _ arg _ ihF => exact (ihF (.arg arg env' k) (by simp) (by simp)).pre (by cases k <;> simp_all [CEK.step?])
  | @app_arg_err env' _ arg fv _ _ ihF ihA => exact ((ihF (.arg arg env' k) (by simp) (by simp)).bind (ihA (.func fv k) (by simp) (by simp)) fun _ => rfl).pre (by cases k <;> simp_all [CEK.step?])
  | @app_closure env' cEnv _ arg body _ _ _ _ _ ihF ihA ihB => exact ((ihF (.arg arg env' k) (by simp) (by simp)).bind ((ihA (.func (.closure body cEnv) k) (by simp) (by simp)).bind (ihB k hk1 hk2) fun _ => rfl) fun _ => rfl).pre (by cases k <;> simp_all [CEK.step?])
  | @app_recClosure env' cEnv _ arg fnBody _ _ _ _ _ ihF ihA ihB => exact ((ihF (.arg arg env' k) (by simp) (by simp)).bind ((ihA (.func (.recClosure fnBody cEnv) k) (by simp) (by simp)).bind (ihB k hk1 hk2) fun _ => rfl) fun _ => rfl).pre (by cases k <;> simp_all [CEK.step?])
  | @app_nonFunc env' _ arg fv _ _ _ hnc hnrc ihF ihA =>
    refine ((ihF (.arg arg env' k) (by simp) (by simp)).bind ((ihA (.func fv k) (by simp) (by simp)).bindErr fun _ => ?_) fun _ => rfl).pre (by cases k <;> simp_all [CEK.step?])
    cases fv with | closure b e => exact absurd rfl (hnc b e) | recClosure b e => exact absurd rfl (hnrc b e) | _ => rfl
  | @if_err env' _ tE eE _ ihC => exact (ihC (.if_ tE eE env' k) (by simp) (by simp)).pre (by cases k <;> simp_all [CEK.step?])
  | @if_false env' _ tE eE _ _ _ ihC ihE => exact ((ihC (.if_ tE eE env' k) (by simp) (by simp)).bind (ihE k hk1 hk2) fun _ => rfl).pre (by cases k <;> simp_all [CEK.step?])
  | @if_true env' _ tE eE _ _ _ hne _ ihC ihT => exact ((ihC (.if_ tE eE env' k) (by simp) (by simp)).bind (ihT k hk1 hk2) fun _ => by simp [CEK.step?, beq_false_of_ne hne]).pre (by cases k <;> simp_all [CEK.step?])
  | @unop_err _ op _ _ ihA => exact (ihA (.unop op k) (by simp) (by simp)).pre (by cases k <;> simp_all [CEK.step?])
  | @unop_ok _ op _ _ _ _ hop ihA => exact ((ihA (.unop op k) (by simp) (by simp)).bind1 fun _ => by simp [CEK.step?, hop]).pre (by cases k <;> simp_all [CEK.step?])
  | @unop_typeError _ op _ _ _ hop ihA => exact ((ihA (.unop op k) (by simp) (by simp)).bindErr fun _ => by simp [CEK.step?, hop]).pre (by cases k <;> simp_all [CEK.step?])
  | @binop_err1 env' op _ a2 _ ih1 => exact (ih1 (.binop1 op a2 env' k) (by simp) (by simp)).pre (by cases k <;> simp_all [CEK.step?])
  | @binop_err2 env' op _ a2 v1 _ _ ih1 ih2 => exact ((ih1 (.binop1 op a2 env' k) (by simp) (by simp)).bind (ih2 (.binop2 op v1 k) (by simp) (by simp)) fun _ => rfl).pre (by cases k <;> simp_all [CEK.step?])
  | @binop_ok env' op _ a2 v1 _ _ _ _ hop ih1 ih2 => exact ((ih1 (.binop1 op a2 env' k) (by simp) (by simp)).bind ((ih2 (.binop2 op v1 k) (by simp) (by simp)).bind1 fun _ => by simp [CEK.step?, hop]) fun _ => rfl).pre (by cases k <;> simp_all [CEK.step?])
  | @binop_error env' op _ a2 v1 _ _ _ hop ih1 ih2 => exact ((ih1 (.binop1 op a2 env' k) (by simp) (by simp)).bind ((ih2 (.binop2 op v1 k) (by simp) (by simp)).bindErr fun _ => by simp [CEK.step?, hop]) fun _ => rfl).pre (by cases k <;> simp_all [CEK.step?])

theorem BigStep.toCEK_val {co : CommOracle} {e : Expr} {v : Val} (h : BigStep co [] e (.val v)) :
    ∃ n, CEK.Steps co n (State.init e) ⟨.expr (.val v), [], .terminal⟩ := by
  obtain ⟨n, _, hn⟩ := h.toCEK_cont .outermost (by simp) (by simp)
  exact ⟨n + 1, CEK.Steps.trans hn (CEK.Steps.single rfl)⟩
theorem BigStep.toCEK_err {co : CommOracle} {e : Expr} (h : BigStep co [] e .err) :
    ∃ n, CEK.Steps co n (State.init e) State.errorState := h.toCEK_cont .outermost (by simp) (by simp)

/-! ## Backward Adequacy (`CEK.Steps → BigStep`) & Terminal-Value Invariant -/

/-- A continuation with no `.terminal` or `.error` frames anywhere inside it. -/
def ContIsInner : Cont → Prop
  | .outermost => True
  | .terminal | .error => False
  | .lookup _ k | .arg _ _ k | .func _ k | .let_ _ _ k | .if_ _ _ _ k
  | .unop _ k | .binop1 _ _ _ k | .binop2 _ _ k => ContIsInner k

/-- A valid CEK continuation is either `.terminal`, `.error`, or an inner continuation stack. -/
def ContValid (k : Cont) : Prop := k = .terminal ∨ k = .error ∨ ContIsInner k

private theorem ContIsInner.ne_terminal {k : Cont} (h : ContIsInner k) : k ≠ .terminal := by rintro rfl; exact h
private theorem ContIsInner.ne_error {k : Cont} (h : ContIsInner k) : k ≠ .error := by rintro rfl; exact h

private theorem step?_invariants {co : CommOracle} {s1 s2 : State}
    (hvalid : ContValid s1.cont) (hstep : CEK.step? co s1 = some s2) :
    ContValid s2.cont ∧
      ((s1.cont = .terminal → ∃ v, s1.control = .expr (.val v)) →
        s2.cont = .terminal → ∃ v, s2.control = .expr (.val v)) := by
  rcases s1 with ⟨ctrl, env, k⟩
  rcases hvalid with rfl | rfl | hinner
  · simp [CEK.step?] at hstep; subst hstep; exact ⟨Or.inl rfl, fun h _ => h rfl⟩
  · simp [CEK.step?] at hstep; subst hstep; exact ⟨Or.inr (Or.inl rfl), fun _ h => by cases h⟩
  · have hnt := hinner.ne_terminal; have hne := hinner.ne_error
    have hIn : ∀ {k'}, ContIsInner k' → ContValid k' ∧
        ((k = .terminal → ∃ v, ctrl = .expr (.val v)) → k' = .terminal → ∃ v, s2.control = .expr (.val v)) :=
      fun hk' => ⟨Or.inr (Or.inr hk'), fun _ ht => absurd ht hk'.ne_terminal⟩
    have hErr : ContValid .error ∧
        ((k = .terminal → ∃ v, ctrl = .expr (.val v)) → Cont.error = .terminal → ∃ v, s2.control = .expr (.val v)) :=
      ⟨Or.inr (Or.inl rfl), fun _ ht => by cases ht⟩
    cases ctrl with
    | expr e => cases e with
      | val v => cases k with
        | terminal => exact absurd rfl hnt | error => exact absurd rfl hne
        | outermost => cases hstep; exact ⟨Or.inl rfl, fun _ _ => ⟨v, rfl⟩⟩
        | arg _ _ _ | let_ _ _ _ | binop1 _ _ _ _ => cases hstep; exact hIn hinner
        | lookup _ _ => cases hstep; exact hErr
        | func fv _ => cases fv <;> cases hstep <;> first | exact hIn hinner | exact hErr
        | if_ _ _ _ _ => simp only [CEK.step?] at hstep; split at hstep <;> cases hstep <;> exact hIn hinner
        | unop _ _ => simp only [CEK.step?] at hstep; split at hstep <;> cases hstep <;> first | exact hIn hinner | exact hErr
        | binop2 _ _ _ => simp only [CEK.step?] at hstep; split at hstep <;> cases hstep <;> first | exact hIn hinner | exact hErr
      | var _ => rw [step?_var_nonStop hnt hne] at hstep; split at hstep <;> cases hstep <;> first | exact hIn hinner | exact hErr
      | _ => cases k <;> first | exact absurd rfl hnt | exact absurd rfl hne | (cases hstep; exact hIn hinner)
    | lookup _ => cases k with
      | terminal => exact absurd rfl hnt | error => exact absurd rfl hne
      | lookup _ _ => simp only [CEK.step?] at hstep; split at hstep <;> cases hstep <;> first | exact hIn hinner | exact hErr
      | _ => simp only [CEK.step?] at hstep; cases hstep; exact hErr

theorem CEK.step?_preserves_valid {co : CommOracle} {s1 s2 : State}
    (hvalid : ContValid s1.cont) (hstep : CEK.step? co s1 = some s2) : ContValid s2.cont :=
  (step?_invariants hvalid hstep).1

/-- Continuation-stack big-step relation. -/
inductive ContBigStep (co : CommOracle) : Cont → Result → Result → Prop where
  | outermost (v : Val) : ContBigStep co .outermost (.val v) (.val v)
  | err_prop {k : Cont} : k ≠ .terminal → ContBigStep co k .err .err
  | arg {argE : Expr} {savedEnv : Env} {k : Cont} {v : Val} {rArg rOut : Result} :
      BigStep co savedEnv argE rArg → ContBigStep co (.func v k) rArg rOut → ContBigStep co (.arg argE savedEnv k) (.val v) rOut
  | func_closure {body : Expr} {cEnv : Env} {k : Cont} {v : Val} {rBody rOut : Result} :
      BigStep co (v :: cEnv) body rBody → ContBigStep co k rBody rOut → ContBigStep co (.func (.closure body cEnv) k) (.val v) rOut
  | func_recClosure {fnBody : Expr} {cEnv : Env} {k : Cont} {v : Val} {rBody rOut : Result} :
      BigStep co (v :: .recClosure fnBody cEnv :: cEnv) fnBody rBody → ContBigStep co k rBody rOut → ContBigStep co (.func (.recClosure fnBody cEnv) k) (.val v) rOut
  | func_nonFunc {fv v : Val} {k : Cont} :
      (∀ body cEnv, fv ≠ .closure body cEnv) → (∀ fnBody cEnv, fv ≠ .recClosure fnBody cEnv) → ContBigStep co (.func fv k) (.val v) .err
  | let_ {body : Expr} {savedEnv : Env} {k : Cont} {v : Val} {rBody rOut : Result} :
      BigStep co (v :: savedEnv) body rBody → ContBigStep co k rBody rOut → ContBigStep co (.let_ body savedEnv k) (.val v) rOut
  | if_false {thenE elseE : Expr} {savedEnv : Env} {k : Cont} {rBranch rOut : Result} :
      BigStep co savedEnv elseE rBranch → ContBigStep co k rBranch rOut → ContBigStep co (.if_ thenE elseE savedEnv k) (.val .nil) rOut
  | if_true {thenE elseE : Expr} {savedEnv : Env} {k : Cont} {v : Val} {rBranch rOut : Result} :
      v ≠ .nil → BigStep co savedEnv thenE rBranch → ContBigStep co k rBranch rOut → ContBigStep co (.if_ thenE elseE savedEnv k) (.val v) rOut
  | unop_ok {op : Op1} {k : Cont} {v v' : Val} {rOut : Result} :
      evalOp1 co op v = .ok v' → ContBigStep co k (.val v') rOut → ContBigStep co (.unop op k) (.val v) rOut
  | unop_typeError {op : Op1} {k : Cont} {v : Val} : evalOp1 co op v = .typeError → ContBigStep co (.unop op k) (.val v) .err
  | binop1 {op : Op2} {arg2 : Expr} {savedEnv : Env} {k : Cont} {v : Val} {r2 rOut : Result} :
      BigStep co savedEnv arg2 r2 → ContBigStep co (.binop2 op v k) r2 rOut → ContBigStep co (.binop1 op arg2 savedEnv k) (.val v) rOut
  | binop2_ok {op : Op2} {v1 v v' : Val} {k : Cont} {rOut : Result} :
      evalOp2 op v1 v = .ok v' → ContBigStep co k (.val v') rOut → ContBigStep co (.binop2 op v1 k) (.val v) rOut
  | binop2_error {op : Op2} {v1 v : Val} {k : Cont} : evalOp2 op v1 v = .error → ContBigStep co (.binop2 op v1 k) (.val v) .err
  | lookup_val {savedEnv : Env} {k : Cont} {v : Val} : ContBigStep co (.lookup savedEnv k) (.val v) .err

/-- Big-step meaning of an arbitrary CEK machine `State`. -/
def StateBigStep (co : CommOracle) (s : State) (rOut : Result) : Prop :=
  match s.cont with
  | .terminal => match s.control with | .expr (.val v) => rOut = .val v | _ => False
  | .error => rOut = .err
  | k => match s.control with
    | .expr e => ∃ rMid, BigStep co s.env e rMid ∧ ContBigStep co k rMid rOut
    | .lookup idx => match k with
      | .lookup _ origCont => ∃ rMid, BigStep co s.env (.var idx) rMid ∧ ContBigStep co origCont rMid rOut
      | _ => rOut = .err

private theorem StateBigStep.inner_expr {co : CommOracle} {e : Expr} {env : Env} {k : Cont}
    {rOut : Result} (hk : ContIsInner k) :
    StateBigStep co ⟨.expr e, env, k⟩ rOut ↔ ∃ rMid, BigStep co env e rMid ∧ ContBigStep co k rMid rOut := by
  cases k <;> first | exact absurd rfl hk.ne_terminal | exact absurd rfl hk.ne_error | rfl

private theorem StateBigStep.inner_val {co : CommOracle} {v : Val} {env : Env} {k : Cont}
    {rOut : Result} (hk : ContIsInner k) (h : StateBigStep co ⟨.expr (.val v), env, k⟩ rOut) :
    ContBigStep co k (.val v) rOut := by
  obtain ⟨_, hval, hk'⟩ := (StateBigStep.inner_expr hk).mp h; cases hval; exact hk'

private theorem stateBigStep_var_hop {co : CommOracle} {idx : Nat} {env savedEnv : Env}
    {origCont : Cont} {s2 : State} {rOut : Result} (hk : ContIsInner origCont)
    (hstep : (match idx, env with
      | 0, v0 :: _ => some ⟨.expr (.val v0), savedEnv, origCont⟩
      | 1, _ :: v1 :: _ => some ⟨.expr (.val v1), savedEnv, origCont⟩
      | 2, _ :: _ :: v2 :: _ => some ⟨.expr (.val v2), savedEnv, origCont⟩
      | 3, _ :: _ :: _ :: v3 :: _ => some ⟨.expr (.val v3), savedEnv, origCont⟩
      | idx' + 4, _ :: _ :: _ :: _ :: rest4 => some ⟨.lookup idx', rest4, .lookup savedEnv origCont⟩
      | _, _ => some State.errorState) = some s2)
    (hs2 : StateBigStep co s2 rOut) :
    ∃ rMid, BigStep co env (.var idx) rMid ∧ ContBigStep co origCont rMid rOut := by
  split at hstep
  all_goals try (cases hstep; exact ⟨.val _, .var_ok rfl, StateBigStep.inner_val hk hs2⟩)
  · cases hstep; obtain ⟨rMid, hVar, hk'⟩ := hs2
    exact ⟨rMid, by cases hVar with | var_ok g => exact .var_ok (by simpa using g) | var_err g => exact .var_err (by simpa using g), hk'⟩
  · rename_i h0 h1 h2 h3 h4; cases hstep; cases hs2
    have hnone : env[idx]? = none := by
      match idx, env with
      | 0, _ :: _ => exact (h0 _ _ rfl rfl).elim | 1, _ :: _ :: _ => exact (h1 _ _ _ rfl rfl).elim
      | 2, _ :: _ :: _ :: _ => exact (h2 _ _ _ _ rfl rfl).elim | 3, _ :: _ :: _ :: _ :: _ => exact (h3 _ _ _ _ _ rfl rfl).elim
      | _ + 4, _ :: _ :: _ :: _ :: _ => exact (h4 _ _ _ _ _ _ rfl rfl).elim
      | _, [] | _ + 1, [_] | _ + 2, [_, _] | _ + 3, [_, _, _] => rfl
    exact ⟨.err, .var_err hnone, .err_prop hk.ne_terminal⟩

/-- Single-step backward preservation of `StateBigStep` along valid CEK states. -/
theorem StateBigStep.of_step {co : CommOracle} {s1 s2 : State} {rOut : Result}
    (hvalid : ContValid s1.cont) (hstep : CEK.step? co s1 = some s2)
    (hs2 : StateBigStep co s2 rOut) : StateBigStep co s1 rOut := by
  rcases s1 with ⟨ctrl, env, k⟩
  rcases hvalid with rfl | rfl | hinner
  · simp [CEK.step?] at hstep; subst hstep; exact hs2
  · simp [CEK.step?] at hstep; subst hstep; exact hs2
  · have hnt := hinner.ne_terminal; have hne := hinner.ne_error
    cases ctrl with
    | expr e =>
      rw [StateBigStep.inner_expr hinner]
      cases e with
      | val v =>
        refine ⟨.val v, .val env v, ?_⟩
        cases k with
        | terminal => exact absurd rfl hnt | error => exact absurd rfl hne
        | outermost => cases hstep; cases hs2; exact .outermost v
        | arg _ _ k' => cases hstep; rcases (StateBigStep.inner_expr (k := .func v k') hinner).mp hs2 with ⟨_, hA, hF⟩; exact .arg hA hF
        | func fv k' => cases fv with
          | closure _ _ => cases hstep; rcases (StateBigStep.inner_expr (k := k') hinner).mp hs2 with ⟨_, hB, hk'⟩; exact .func_closure hB hk'
          | recClosure _ _ => cases hstep; rcases (StateBigStep.inner_expr (k := k') hinner).mp hs2 with ⟨_, hB, hk'⟩; exact .func_recClosure hB hk'
          | _ => cases hstep; cases hs2; exact .func_nonFunc (by intro _ _ h; cases h) (by intro _ _ h; cases h)
        | let_ _ _ k' => cases hstep; rcases (StateBigStep.inner_expr (k := k') hinner).mp hs2 with ⟨_, hB, hk'⟩; exact .let_ hB hk'
        | if_ _ _ _ k' =>
          simp only [CEK.step?] at hstep; by_cases hv : v = .nil
          · subst hv; simp at hstep; subst hstep; rcases (StateBigStep.inner_expr (k := k') hinner).mp hs2 with ⟨_, hB, hk'⟩; exact .if_false hB hk'
          · simp [beq_false_of_ne hv] at hstep; subst hstep; rcases (StateBigStep.inner_expr (k := k') hinner).mp hs2 with ⟨_, hB, hk'⟩; exact .if_true hv hB hk'
        | unop op k' =>
          simp only [CEK.step?] at hstep; cases hop : evalOp1 co op v with
          | ok _ => rw [hop] at hstep; cases hstep; exact .unop_ok hop (StateBigStep.inner_val (k := k') hinner hs2)
          | typeError => rw [hop] at hstep; cases hstep; cases hs2; exact .unop_typeError hop
          | missingPreimage => rw [hop] at hstep; cases hstep
        | binop1 op _ _ k' => cases hstep; rcases (StateBigStep.inner_expr (k := .binop2 op v k') hinner).mp hs2 with ⟨_, h2, hk2⟩; exact .binop1 h2 hk2
        | binop2 op v1 k' =>
          simp only [CEK.step?] at hstep; cases hop : evalOp2 op v1 v with
          | ok _ => rw [hop] at hstep; cases hstep; exact .binop2_ok hop (StateBigStep.inner_val (k := k') hinner hs2)
          | error => rw [hop] at hstep; cases hstep; cases hs2; exact .binop2_error hop
        | lookup _ _ => cases hstep; cases hs2; exact .lookup_val
      | var idx => rw [step?_var_nonStop hnt hne] at hstep; exact stateBigStep_var_hop hinner hstep hs2
      | lam body =>
        have : s2 = ⟨.expr (.val (.closure body env)), env, k⟩ := by cases k <;> simp_all [CEK.step?]
        subst this; exact ⟨_, .lam env body, StateBigStep.inner_val hinner hs2⟩
      | letrec fnBody body =>
        have : s2 = ⟨.expr body, .recClosure fnBody env :: env, k⟩ := by cases k <;> simp_all [CEK.step?]
        subst this; rcases (StateBigStep.inner_expr hinner).mp hs2 with ⟨_, hB, hk'⟩; exact ⟨_, .letrec hB, hk'⟩
      | app fnE argE =>
        have : s2 = ⟨.expr fnE, env, .arg argE env k⟩ := by cases k <;> simp_all [CEK.step?]
        subst this; rcases (StateBigStep.inner_expr (k := .arg argE env k) hinner).mp hs2 with ⟨_, hFn, hC⟩
        cases hC with
        | err_prop => exact ⟨.err, .app_fn_err hFn, .err_prop hnt⟩
        | arg hArg hFC => cases hFC with
          | err_prop => exact ⟨.err, .app_arg_err hFn hArg, .err_prop hnt⟩
          | func_closure hB hk' => exact ⟨_, .app_closure hFn hArg hB, hk'⟩
          | func_recClosure hB hk' => exact ⟨_, .app_recClosure hFn hArg hB, hk'⟩
          | func_nonFunc h1 h2 => exact ⟨.err, .app_nonFunc hFn hArg h1 h2, .err_prop hnt⟩
      | let_ rhs body =>
        have : s2 = ⟨.expr rhs, env, .let_ body env k⟩ := by cases k <;> simp_all [CEK.step?]
        subst this; rcases (StateBigStep.inner_expr (k := .let_ body env k) hinner).mp hs2 with ⟨_, hR, hC⟩
        cases hC with | err_prop => exact ⟨.err, .let_err hR, .err_prop hnt⟩ | let_ hB hk' => exact ⟨_, .let_ok hR hB, hk'⟩
      | if_ condE thenE elseE =>
        have : s2 = ⟨.expr condE, env, .if_ thenE elseE env k⟩ := by cases k <;> simp_all [CEK.step?]
        subst this; rcases (StateBigStep.inner_expr (k := .if_ thenE elseE env k) hinner).mp hs2 with ⟨_, hC, hK⟩
        cases hK with
        | err_prop => exact ⟨.err, .if_err hC, .err_prop hnt⟩
        | if_false hE hk' => exact ⟨_, .if_false hC hE, hk'⟩ | if_true hne' hT hk' => exact ⟨_, .if_true hC hne' hT, hk'⟩
      | unop op argE =>
        have : s2 = ⟨.expr argE, env, .unop op k⟩ := by cases k <;> simp_all [CEK.step?]
        subst this; rcases (StateBigStep.inner_expr (k := .unop op k) hinner).mp hs2 with ⟨_, hA, hK⟩
        cases hK with
        | err_prop => exact ⟨.err, .unop_err hA, .err_prop hnt⟩ | unop_ok hop hk' => exact ⟨_, .unop_ok hA hop, hk'⟩
        | unop_typeError hop => exact ⟨.err, .unop_typeError hA hop, .err_prop hnt⟩
      | binop op a1 a2 =>
        have : s2 = ⟨.expr a1, env, .binop1 op a2 env k⟩ := by cases k <;> simp_all [CEK.step?]
        subst this; rcases (StateBigStep.inner_expr (k := .binop1 op a2 env k) hinner).mp hs2 with ⟨_, h1, hK⟩
        cases hK with
        | err_prop => exact ⟨.err, .binop_err1 h1, .err_prop hnt⟩
        | binop1 h2 hK2 => cases hK2 with
          | err_prop => exact ⟨.err, .binop_err2 h1 h2, .err_prop hnt⟩
          | binop2_ok hop hk' => exact ⟨_, .binop_ok h1 h2 hop, hk'⟩ | binop2_error hop => exact ⟨.err, .binop_error h1 h2 hop, .err_prop hnt⟩
    | lookup idx =>
      cases k with
      | terminal => exact absurd rfl hnt | error => exact absurd rfl hne
      | lookup _ origCont => simp only [CEK.step?] at hstep; exact stateBigStep_var_hop (origCont := origCont) hinner hstep hs2
      | _ => simp only [CEK.step?] at hstep; cases hstep; cases hs2; rfl

theorem StateBigStep.of_steps {co : CommOracle} {n : Nat} {s1 s2 : State} {rOut : Result}
    (hvalid : ContValid s1.cont) (hsteps : CEK.Steps co n s1 s2)
    (hs2 : StateBigStep co s2 rOut) : StateBigStep co s1 rOut := by
  induction hsteps with
  | refl => exact hs2
  | step hstep _ ih => exact .of_step hvalid hstep (ih (CEK.step?_preserves_valid hvalid hstep) hs2)

theorem BigStep.ofCEK_val {co : CommOracle} {n : Nat} {e : Expr} {v : Val}
    (h : CEK.Steps co n (State.init e) ⟨.expr (.val v), [], .terminal⟩) : BigStep co [] e (.val v) := by
  obtain ⟨_, hBig, hOut⟩ := StateBigStep.of_steps (s1 := State.init e) (Or.inr (Or.inr trivial)) h rfl; cases hOut; exact hBig

theorem BigStep.ofCEK_err {co : CommOracle} {n : Nat} {e : Expr}
    (h : CEK.Steps co n (State.init e) State.errorState) : BigStep co [] e .err := by
  obtain ⟨_, hBig, hOut⟩ := StateBigStep.of_steps (s1 := State.init e) (Or.inr (Or.inr trivial)) h rfl; cases hOut; exact hBig

/-! ## Adequacy Biconditionals & Terminal-Value Invariant -/

theorem bigStep_val_iff_cek (co : CommOracle) (e : Expr) (v : Val) :
    BigStep co [] e (.val v) ↔ ∃ n, CEK.Steps co n (State.init e) ⟨.expr (.val v), [], .terminal⟩ :=
  ⟨BigStep.toCEK_val, fun ⟨_, h⟩ => BigStep.ofCEK_val h⟩

theorem bigStep_err_iff_cek (co : CommOracle) (e : Expr) :
    BigStep co [] e .err ↔ ∃ n, CEK.Steps co n (State.init e) State.errorState :=
  ⟨BigStep.toCEK_err, fun ⟨_, h⟩ => BigStep.ofCEK_err h⟩

theorem cek_step?_terminal_has_val {co : CommOracle} {sa sb : State}
    (hvalid : ContValid sa.cont) (hTerm : sa.cont = .terminal → ∃ v, sa.control = .expr (.val v))
    (hstep : CEK.step? co sa = some sb) : sb.cont = .terminal → ∃ v, sb.control = .expr (.val v) :=
  (step?_invariants hvalid hstep).2 hTerm

/-- Canonical multi-step preservation of the terminal-value invariant (`§7.2`). -/
theorem cek_steps_terminal_has_val {co : CommOracle} {N : Nat} {s1 s2 : State}
    (hvalid : ContValid s1.cont) (hTerm : s1.cont = .terminal → ∃ v, s1.control = .expr (.val v))
    (hsteps : CEK.Steps co N s1 s2) : s2.cont = .terminal → ∃ v, s2.control = .expr (.val v) := by
  induction hsteps with
  | refl => exact hTerm
  | step hstep _ ih => exact ih (CEK.step?_preserves_valid hvalid hstep) (cek_step?_terminal_has_val hvalid hTerm hstep)

/-! ## Commitment Oracle Monotonicity -/

/-- Oracle `co₂` extends `co₁` when every preimage known to `co₁` is preserved in `co₂`. -/
def OracleExtends (co₁ co₂ : CommOracle) : Prop := ∀ h p, co₁ h = some p → co₂ h = some p

@[grind .] theorem OracleExtends.refl (co : CommOracle) : OracleExtends co co := fun _ _ h => h
theorem OracleExtends.apply {co₁ co₂ : CommOracle} (hext : OracleExtends co₁ co₂)
    {h : VestaFp} {p : VestaFp × Val} (hp : co₁ h = some p) : co₂ h = some p := hext h p hp
@[grind →] theorem OracleExtends.trans {co₁ co₂ co₃ : CommOracle}
    (h12 : OracleExtends co₁ co₂) (h23 : OracleExtends co₂ co₃) : OracleExtends co₁ co₃ :=
  fun h p hp => h23 h p (h12 h p hp)

@[grind →] theorem evalOp1_mono_ok {co₁ co₂ : CommOracle} (hext : OracleExtends co₁ co₂)
    {op : Op1} {v v' : Val} (h : evalOp1 co₁ op v = .ok v') : evalOp1 co₂ op v = .ok v' := by
  cases op <;> cases v <;> simp only [evalOp1] at h ⊢
  all_goals first | exact h | (cases hc : co₁ _ with | none => rw [hc] at h; cases h | some _ => rw [hc] at h; rw [hext _ _ hc]; exact h)

theorem evalOp1_mono_typeError {co₁ co₂ : CommOracle} (_hext : OracleExtends co₁ co₂)
    {op : Op1} {v : Val} (h : evalOp1 co₁ op v = .typeError) : evalOp1 co₂ op v = .typeError := by
  cases op <;> cases v <;> simp only [evalOp1] at h ⊢
  all_goals first | exact h | (cases hc : co₁ _ with | none => rw [hc] at h; cases h | some _ => rw [hc] at h; cases h)

@[grind →] theorem CEK.step?_mono {co₁ co₂ : CommOracle} (hext : OracleExtends co₁ co₂)
    {s1 s2 : State} (h : CEK.step? co₁ s1 = some s2) : CEK.step? co₂ s1 = some s2 := by
  rcases s1 with ⟨ctrl, env, k⟩
  cases k with
  | terminal | error => exact h
  | unop op k' =>
    cases ctrl with
    | lookup _ => exact h
    | expr e => cases e with
      | val v =>
        simp only [CEK.step?] at h ⊢
        cases hop : evalOp1 co₁ op v with
        | ok _ => rw [hop] at h; rw [evalOp1_mono_ok hext hop]; exact h
        | typeError => rw [hop] at h; rw [evalOp1_mono_typeError hext hop]; exact h
        | missingPreimage => rw [hop] at h; cases h
      | _ => exact h
  | func fv _ => cases ctrl with | lookup _ => exact h | expr e => cases e with | val _ => cases fv <;> exact h | _ => exact h
  | _ => cases ctrl with | lookup _ => exact h | expr e => cases e <;> exact h

@[grind →] theorem CEK.Steps.mono {co₁ co₂ : CommOracle} (hext : OracleExtends co₁ co₂)
    {n : Nat} {s1 s2 : State} (h : CEK.Steps co₁ n s1 s2) : CEK.Steps co₂ n s1 s2 := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (CEK.step?_mono hext hs) ih

@[grind →] theorem BigStep.mono {co₁ co₂ : CommOracle} (hext : OracleExtends co₁ co₂)
    {env : Env} {e : Expr} {r : Result} (h : BigStep co₁ env e r) : BigStep co₂ env e r := by
  induction h with
  | val e v => exact .val e v | var_ok g => exact .var_ok g | var_err g => exact .var_err g
  | lam e b => exact .lam e b | letrec _ ih => exact .letrec ih
  | let_ok _ _ ih1 ih2 => exact .let_ok ih1 ih2 | let_err _ ih => exact .let_err ih
  | app_fn_err _ ih => exact .app_fn_err ih | app_arg_err _ _ ih1 ih2 => exact .app_arg_err ih1 ih2
  | app_closure _ _ _ ih1 ih2 ih3 => exact .app_closure ih1 ih2 ih3
  | app_recClosure _ _ _ ih1 ih2 ih3 => exact .app_recClosure ih1 ih2 ih3
  | app_nonFunc _ _ h1 h2 ih1 ih2 => exact .app_nonFunc ih1 ih2 h1 h2
  | if_err _ ih => exact .if_err ih | if_false _ _ ih1 ih2 => exact .if_false ih1 ih2
  | if_true _ hne _ ih1 ih2 => exact .if_true ih1 hne ih2 | unop_err _ ih => exact .unop_err ih
  | unop_ok _ hop ih => exact .unop_ok ih (evalOp1_mono_ok hext hop)
  | unop_typeError _ hop ih => exact .unop_typeError ih (evalOp1_mono_typeError hext hop)
  | binop_err1 _ ih => exact .binop_err1 ih | binop_err2 _ _ ih1 ih2 => exact .binop_err2 ih1 ih2
  | binop_ok _ _ hop ih1 ih2 => exact .binop_ok ih1 ih2 hop | binop_error _ _ hop ih1 ih2 => exact .binop_error ih1 ih2 hop

/-! ## Soundness and Completeness of `evalFuel` -/

def CommMap.WellFormed (comms : CommMap) : Prop :=
  LurkProofs.VM.CommOracle.WellFormed (CommMap.toOracle comms)
def commMapQueries (comms : CommMap) : List (Vector VestaFp 5) :=
  comms.toList.flatMap fun (_, (sec, v)) => LurkProofs.VM.commitQueries sec v
def stepCommQueries : State → List (Vector VestaFp 5)
  | ⟨.expr (.val v), _, .unop .commit _⟩ => LurkProofs.VM.commitQueries 0 v
  | ⟨.expr (.val v), _, .binop2 .hide (.num sec) _⟩ => LurkProofs.VM.commitQueries sec v
  | _ => []
def evalFuelGoQueries : Nat → State → CommMap → List (Vector VestaFp 5)
  | 0, _, _ => []
  | remFuel + 1, s, comms => match s.cont with
    | .terminal | .error => []
    | _ => match CEK.step? (CommMap.toOracle comms) s with
      | none => []
      | some s' => commMapQueries comms ++ stepCommQueries s ++ evalFuelGoQueries remFuel s' (recordStepComm s comms)
def evalFuelQueries (fuel : Nat) (e : Expr) (initComms : CommMap) : List (Vector VestaFp 5) :=
  evalFuelGoQueries fuel (State.init e) initComms

private theorem toOracle_insert (comms : CommMap) (k h : VestaFp) (p : VestaFp × Val) :
    CommMap.toOracle (comms.insert k p) h = if (k == h) then some p else CommMap.toOracle comms h := by
  simp [CommMap.toOracle, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]

private theorem recordStepComm_cases (s : State) (comms : CommMap) :
    (recordStepComm s comms = comms ∧ stepCommQueries s = []) ∨
    ∃ sec v, recordStepComm s comms = comms.insert (commitHash sec v) (sec, v) ∧
      stepCommQueries s = LurkProofs.VM.commitQueries sec v ∧
      (LurkProofs.VM.State.WellFormed s → Val.WellFormed v) ∧
      (LurkProofs.VM.State.ShortSyms s → LurkProofs.VM.Val.ShortSyms v) := by
  rcases s with ⟨ctrl, _, k⟩
  cases ctrl with
  | lookup _ => exact Or.inl ⟨rfl, rfl⟩
  | expr e => cases e with
    | val v => cases k with
      | unop op _ => cases op with | commit => exact Or.inr ⟨0, v, rfl, rfl, (·.1), (·.1)⟩ | _ => exact Or.inl ⟨rfl, rfl⟩
      | binop2 op v1 _ => cases op with
        | hide => cases v1 with | num sec => exact Or.inr ⟨sec, v, rfl, rfl, (·.1), (·.1)⟩ | _ => exact Or.inl ⟨rfl, rfl⟩
        | _ => exact Or.inl ⟨rfl, rfl⟩
      | _ => exact Or.inl ⟨rfl, rfl⟩
    | _ => exact Or.inl ⟨rfl, rfl⟩

theorem allActiveDomainTags_commMapQueries (comms : CommMap) :
    LurkProofs.VM.AllActiveDomainTags (commMapQueries comms) := fun q hq => by
  simp only [commMapQueries, List.mem_flatMap] at hq
  obtain ⟨⟨_, sec, v⟩, _, hq'⟩ := hq; exact LurkProofs.VM.allActiveDomainTags_commitQueries sec v q hq'

theorem allActiveDomainTags_stepCommQueries (s : State) :
    LurkProofs.VM.AllActiveDomainTags (stepCommQueries s) := by
  rcases recordStepComm_cases s {} with ⟨_, hq⟩ | ⟨sec, v, _, hq, _, _⟩
  · exact hq ▸ LurkProofs.VM.allActiveDomainTags_nil
  · exact hq ▸ LurkProofs.VM.allActiveDomainTags_commitQueries sec v

theorem allActiveDomainTags_evalFuelGoQueries (remFuel : Nat) (s : State) (comms : CommMap) :
    LurkProofs.VM.AllActiveDomainTags (evalFuelGoQueries remFuel s comms) := by
  induction remFuel generalizing s comms with
  | zero => exact LurkProofs.VM.allActiveDomainTags_nil
  | succ _ ih =>
    unfold evalFuelGoQueries; cases s.cont <;> try exact LurkProofs.VM.allActiveDomainTags_nil
    all_goals cases CEK.step? (CommMap.toOracle comms) s with
    | none => exact LurkProofs.VM.allActiveDomainTags_nil
    | some s' => exact LurkProofs.VM.allActiveDomainTags_append (LurkProofs.VM.allActiveDomainTags_append
        (allActiveDomainTags_commMapQueries comms) (allActiveDomainTags_stepCommQueries s)) (ih s' (recordStepComm s comms))

theorem allActiveDomainTags_evalFuelQueries (fuel : Nat) (e : Expr) (initComms : CommMap) :
    LurkProofs.VM.AllActiveDomainTags (evalFuelQueries fuel e initComms) :=
  allActiveDomainTags_evalFuelGoQueries fuel (State.init e) initComms

private theorem evalFuelGoQueries_step {k : Nat} {s s' : State} {comms : CommMap}
    (hk1 : s.cont ≠ .terminal) (hk2 : s.cont ≠ .error) (hstep : CEK.step? (CommMap.toOracle comms) s = some s') :
    evalFuelGoQueries (k + 1) s comms = commMapQueries comms ++ stepCommQueries s ++ evalFuelGoQueries k s' (recordStepComm s comms) := by
  cases h : s.cont <;> first | exact absurd h hk1 | exact absurd h hk2 | simp [evalFuelGoQueries, h, hstep]

theorem not_exists_evalFuelQueries_nil :
    ¬ ∃ m, LurkProofs.VM.HasLane1Collision (evalFuelQueries m (.val .nil) {}) := by
  rintro ⟨m, hcol⟩
  have hnil : evalFuelQueries m (.val .nil) {} = [] := by
    cases m with
    | zero => rfl
    | succ m' =>
      have h1 := evalFuelGoQueries_step (k := m') (s := State.init (.val .nil))
        (s' := ⟨.expr (.val .nil), [], .terminal⟩) (comms := ({} : CommMap)) (by simp [State.init]) (by simp [State.init]) rfl
      simp only [evalFuelQueries, recordStepComm, State.init] at h1 ⊢
      rw [h1]; cases m' <;> simp [commMapQueries, stepCommQueries, evalFuelGoQueries]
  exact LurkProofs.VM.not_hasLane1Collision_nil (hnil ▸ hcol)

theorem recordStepComm_valid {s : State} {comms : CommMap}
    (hValid : CommOracle.Valid (CommMap.toOracle comms)) : CommOracle.Valid (CommMap.toOracle (recordStepComm s comms)) := by
  intro h sec v hget
  rcases recordStepComm_cases s comms with ⟨hr, _⟩ | ⟨_, _, hr, _, _, _⟩
  · exact hValid h sec v (hr ▸ hget)
  · rw [hr, toOracle_insert] at hget; split at hget <;> [ (cases hget; exact beq_iff_eq.mp ‹_›); exact hValid h sec v hget ]

theorem recordStepComm_wf {s : State} {comms : CommMap} (hWF : CommMap.WellFormed comms)
    (hsWF : LurkProofs.VM.State.WellFormed s) (hsSS : LurkProofs.VM.State.ShortSyms s) : CommMap.WellFormed (recordStepComm s comms) := by
  refine ⟨recordStepComm_valid hWF.1, fun h sec v hget => ?_⟩
  rcases recordStepComm_cases s comms with ⟨hr, _⟩ | ⟨_, _, hr, _, hw0, hs0⟩
  · exact hWF.2 h sec v (hr ▸ hget)
  · rw [hr, toOracle_insert] at hget; split at hget <;> [ (cases hget; exact ⟨hw0 hsWF, hs0 hsSS⟩); exact hWF.2 h sec v hget ]

theorem recordStepComm_extends {s : State} {comms : CommMap} (hWF : CommMap.WellFormed comms)
    (hsWF : LurkProofs.VM.State.WellFormed s) (hsSS : LurkProofs.VM.State.ShortSyms s) :
    OracleExtends (CommMap.toOracle comms) (CommMap.toOracle (recordStepComm s comms)) ∨
      LurkProofs.VM.HasLane1Collision (commMapQueries comms ++ stepCommQueries s) := by
  rcases recordStepComm_cases s comms with ⟨hr, _⟩ | ⟨_, _, hr, hsq, hw0, hs0⟩
  · exact Or.inl (by rw [hr]; exact .refl _)
  · by_cases hExt : OracleExtends (CommMap.toOracle comms) (CommMap.toOracle (recordStepComm s comms))
    · exact Or.inl hExt
    · right; unfold OracleExtends at hExt; push Not at hExt; obtain ⟨h, ⟨sec1, v1⟩, hp, hne⟩ := hExt
      rw [hr, toOracle_insert] at hne; split at hne
      · rename_i heq; have ⟨hw1, hs1⟩ := hWF.2 h sec1 v1 hp
        rcases LurkProofs.VM.commitHash_eq_imp_eq_or_collision (hw0 hsWF) hw1 (hs0 hsSS) hs1
          ((beq_iff_eq.mp heq).trans (hWF.1 h sec1 v1 hp).symm) with ⟨rfl, rfl⟩ | hcol
        · exact absurd rfl hne
        · have hMem : (h, (sec1, v1)) ∈ comms.toList :=
            Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by simpa [CommMap.toOracle, Std.HashMap.get?_eq_getElem?] using hp)
          refine hcol.mono fun q hq => ?_; rw [hsq]
          rcases List.mem_append.mp hq with hq0 | hq1
          · exact List.mem_append_right _ hq0
          · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨(h, (sec1, v1)), hMem, hq1⟩)
      · exact absurd hp hne

theorem evalFuel_go_preserves_valid {remFuel steps totalSteps : Nat} {s : State} {comms finalComms : CommMap} {v : Val}
    (hValid : CommOracle.Valid (CommMap.toOracle comms))
    (hEval : evalFuel.go remFuel steps s comms = .terminal v totalSteps finalComms) : CommOracle.Valid (CommMap.toOracle finalComms) := by
  induction remFuel generalizing steps s comms with
  | zero => cases hk : s.cont <;> simp [evalFuel.go, hk] at hEval; split at hEval <;> cases hEval; exact hValid
  | succ _ ih =>
    cases hk : s.cont
    case terminal => simp only [evalFuel.go, hk] at hEval; split at hEval <;> cases hEval; exact hValid
    case error => simp [evalFuel.go, hk] at hEval
    all_goals simp only [evalFuel.go, hk] at hEval; cases hs : CEK.step? (CommMap.toOracle comms) s <;> rw [hs] at hEval
    all_goals first | cases hEval | exact ih (recordStepComm_valid hValid) hEval

theorem evalFuel_preserves_valid {fuel steps : Nat} {e : Expr} {initComms finalComms : CommMap} {v : Val}
    (hValid : CommOracle.Valid (CommMap.toOracle initComms))
    (hEval : evalFuel fuel e initComms = .terminal v steps finalComms) : CommOracle.Valid (CommMap.toOracle finalComms) :=
  evalFuel_go_preserves_valid hValid hEval

private def StopTarget : EvalResult → CommMap → Nat → State → Prop
  | .terminal v ts fc, fc', ts', s => fc' = fc ∧ ts' = ts ∧ ∃ env', s = ⟨.expr (.val v), env', .terminal⟩
  | .error ts, _, ts', s => ts' = ts ∧ ∃ c env', s = ⟨c, env', .error⟩
  | _, _, _, _ => False

private def EvalStopsAt (s : State) (comms : CommMap) (steps : Nat) (res : EvalResult) : Prop :=
  (∃ fc ts sEnd, steps ≤ ts ∧ OracleExtends comms.toOracle fc.toOracle ∧
    CommOracle.Valid fc.toOracle ∧ CEK.Steps fc.toOracle (ts - steps) s sEnd ∧ StopTarget res fc ts sEnd) ∨
  (match res with | .outOfFuel _ | .missingCommitment _ => True | _ => False)

private theorem evalFuel_go_stop {remFuel steps : Nat} {s : State} {comms : CommMap}
    (hValid : CommOracle.Valid (CommMap.toOracle comms))
    (hTerm : s.cont = .terminal → ∃ v, s.control = .expr (.val v))
    (hstop : s.cont = .terminal ∨ s.cont = .error) : EvalStopsAt s comms steps (evalFuel.go remFuel steps s comms) := by
  left; refine ⟨comms, steps, s, Nat.le_refl _, .refl _, hValid, by rw [Nat.sub_self]; exact .refl _, ?_⟩
  rcases hstop with hk | hk
  · obtain ⟨v, hv⟩ := hTerm hk; rcases s with ⟨_, env, _⟩; simp at hk hv; subst hk hv; unfold evalFuel.go; simp [StopTarget]
  · rcases s with ⟨c, env, _⟩; simp at hk; subst hk; unfold evalFuel.go; simp [StopTarget]

private theorem evalFuel_go_sound {remFuel steps : Nat} {s : State} {comms : CommMap}
    (hWF : CommMap.WellFormed comms) (hsWF : LurkProofs.VM.State.WellFormed s)
    (hsSS : LurkProofs.VM.State.ShortSyms s) (hValid : ContValid s.cont)
    (hTerm : s.cont = .terminal → ∃ v, s.control = .expr (.val v)) :
    EvalStopsAt s comms steps (evalFuel.go remFuel steps s comms) ∨
      LurkProofs.VM.HasLane1Collision (evalFuelGoQueries remFuel s comms) := by
  induction remFuel generalizing steps s comms with
  | zero =>
    left; cases hk : s.cont
    case terminal => exact evalFuel_go_stop hWF.1 hTerm (Or.inl hk)
    case error => exact evalFuel_go_stop hWF.1 hTerm (Or.inr hk)
    all_goals exact Or.inr (by simp [evalFuel.go, hk])
  | succ remFuel' ih =>
    cases hk : s.cont
    case terminal => exact Or.inl (evalFuel_go_stop hWF.1 hTerm (Or.inl hk))
    case error => exact Or.inl (evalFuel_go_stop hWF.1 hTerm (Or.inr hk))
    all_goals simp only [evalFuel.go, hk]; cases hstep : CEK.step? (CommMap.toOracle comms) s with
    | none => exact Or.inl (Or.inr trivial)
    | some s' =>
      have hqEq := evalFuelGoQueries_step (k := remFuel') (by simp [hk]) (by simp [hk]) hstep
      rcases recordStepComm_extends hWF hsWF hsSS with hExt1 | hCol1
      · have ⟨hsWF', hsSS'⟩ := LurkProofs.VM.cek_step?_preserves_wf_shortSyms hWF hsWF hsSS hstep
        rcases ih (recordStepComm_wf hWF hsWF hsSS) hsWF' hsSS' (CEK.step?_preserves_valid hValid hstep)
            (cek_step?_terminal_has_val hValid hTerm hstep) (steps := steps + 1) with (⟨fc, ts, sEnd, hle, hExt2, hVal2, hSteps, hT⟩ | hTriv) | hCol2
        · have hExt := OracleExtends.trans hExt1 hExt2
          exact Or.inl (Or.inl ⟨fc, ts, sEnd, Nat.le_of_succ_le hle, hExt, hVal2,
            by rw [show ts - steps = (ts - (steps + 1)) + 1 by omega]; exact .step (CEK.step?_mono hExt hstep) hSteps, hT⟩)
        · exact Or.inl (Or.inr hTriv)
        · exact Or.inr (hqEq ▸ hCol2.append_right)
      · exact Or.inr (hqEq ▸ hCol1.append_left)

/-- Soundness of `evalFuel` for terminal values (`AUD-27`). -/
theorem evalFuel_terminal_sound {fuel steps : Nat} {e : Expr} {initComms finalComms : CommMap} {v : Val}
    (hWF : CommMap.WellFormed initComms) (heWF : Expr.WellFormed e) (heSS : LurkProofs.VM.Expr.ShortSyms e)
    (hEval : evalFuel fuel e initComms = .terminal v steps finalComms) :
    (BigStep (CommMap.toOracle finalComms) [] e (.val v) ∧ OracleExtends (CommMap.toOracle initComms) (CommMap.toOracle finalComms) ∧
      CommOracle.Valid (CommMap.toOracle finalComms)) ∨ LurkProofs.VM.HasLane1Collision (evalFuelQueries fuel e initComms) := by
  have hs := evalFuel_go_sound (remFuel := fuel) (steps := 0) (s := State.init e)
    hWF ⟨heWF, trivial, trivial⟩ ⟨heSS, trivial, trivial⟩ (Or.inr (Or.inr trivial)) (fun h => by cases h)
  rw [show evalFuel.go fuel 0 (State.init e) initComms = .terminal v steps finalComms from hEval] at hs
  rcases hs with (⟨_, _, _, _, hExt, hVal, hSteps, rfl, rfl, _, rfl⟩ | hF) | hCol
  · obtain ⟨_, hBig, hOut⟩ := StateBigStep.of_steps (s1 := State.init e) (Or.inr (Or.inr trivial)) hSteps rfl
    cases hOut; exact Or.inl ⟨hBig, hExt, hVal⟩
  · exact hF.elim
  · exact Or.inr hCol

/-- Soundness of `evalFuel` for deterministic errors (`AUD-27`). -/
theorem evalFuel_error_sound {fuel steps : Nat} {e : Expr} {initComms : CommMap}
    (hWF : CommMap.WellFormed initComms) (heWF : Expr.WellFormed e) (heSS : LurkProofs.VM.Expr.ShortSyms e)
    (hEval : evalFuel fuel e initComms = .error steps) :
    (∃ finalComms : CommMap, OracleExtends (CommMap.toOracle initComms) (CommMap.toOracle finalComms) ∧
      CommOracle.Valid (CommMap.toOracle finalComms) ∧ BigStep (CommMap.toOracle finalComms) [] e .err) ∨
      LurkProofs.VM.HasLane1Collision (evalFuelQueries fuel e initComms) := by
  have hs := evalFuel_go_sound (remFuel := fuel) (steps := 0) (s := State.init e)
    hWF ⟨heWF, trivial, trivial⟩ ⟨heSS, trivial, trivial⟩ (Or.inr (Or.inr trivial)) (fun h => by cases h)
  rw [show evalFuel.go fuel 0 (State.init e) initComms = .error steps from hEval] at hs
  rcases hs with (⟨fc, _, _, _, hExt, hVal, hSteps, rfl, _, _, rfl⟩ | hF) | hCol
  · obtain ⟨_, hBig, hOut⟩ := StateBigStep.of_steps (s1 := State.init e) (Or.inr (Or.inr trivial)) hSteps rfl
    cases hOut; exact Or.inl ⟨fc, hExt, hVal, hBig⟩
  · exact hF.elim
  · exact Or.inr hCol

private def TargetState : Result → State | .val v => ⟨.expr (.val v), [], .terminal⟩ | .err => State.errorState
private def EvalCompletes (r : Result) (s : State) (comms : CommMap) (steps m : Nat) : Prop :=
  ∃ fc, OracleExtends comms.toOracle fc.toOracle ∧ CommOracle.Valid fc.toOracle ∧
    ∀ rf, m ≤ rf → evalFuel.go rf steps s comms = match r with | .val v => .terminal v (steps + m) fc | .err => .error (steps + m)

private theorem evalFuel_go_complete {n : Nat} {s : State} {r : Result} {comms : CommMap}
    (hWF : CommMap.WellFormed comms) (hsWF : LurkProofs.VM.State.WellFormed s)
    (hsSS : LurkProofs.VM.State.ShortSyms s) (hSteps : CEK.Steps (CommMap.toOracle comms) n s (TargetState r)) :
    ∀ steps, (∃ m, m ≤ n ∧ EvalCompletes r s comms steps m) ∨
      (∃ m, m ≤ n ∧ LurkProofs.VM.HasLane1Collision (evalFuelGoQueries m s comms)) := by
  induction n generalizing s comms with
  | zero => cases hSteps; intro steps; left; cases r <;> exact ⟨0, Nat.le_refl _, comms, .refl _, hWF.1, fun _ _ => by unfold evalFuel.go; rfl⟩
  | succ _ ih =>
    intro steps; cases hk : s.cont with
    | terminal =>
      rcases s with ⟨_, _, _⟩; simp at hk; subst hk; have heq := CEK.Steps.terminal_eq hSteps
      cases r with | val _ => cases heq; exact Or.inl ⟨0, Nat.zero_le _, comms, .refl _, hWF.1, fun _ _ => by unfold evalFuel.go; rfl⟩ | err => cases heq
    | error =>
      rcases s with ⟨_, _, _⟩; simp at hk; subst hk; have heq := CEK.Steps.error_eq hSteps
      cases r with | val _ => cases heq | err => exact Or.inl ⟨0, Nat.zero_le _, comms, .refl _, hWF.1, fun _ _ => by unfold evalFuel.go; rfl⟩
    | _ => cases hSteps with
      | @step _ _ s' _ hstep hrest =>
        have hqEq := fun k => evalFuelGoQueries_step (k := k) (by simp [hk]) (by simp [hk]) hstep
        rcases recordStepComm_extends hWF hsWF hsSS with hExt1 | hCol1
        · have ⟨hsWF', hsSS'⟩ := LurkProofs.VM.cek_step?_preserves_wf_shortSyms hWF hsWF hsSS hstep
          rcases ih (recordStepComm_wf hWF hsWF hsSS) hsWF' hsSS' (CEK.Steps.mono hExt1 hrest) (steps + 1) with
            ⟨m, hm, fc, hExt2, hVal2, hgo⟩ | ⟨m, hm, hCol2⟩
          · refine Or.inl ⟨m + 1, Nat.succ_le_succ hm, fc, OracleExtends.trans hExt1 hExt2, hVal2, fun rf hrf => ?_⟩
            cases rf with | zero => omega | succ rf' => simp only [evalFuel.go, hk, hstep]; simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hgo rf' (Nat.le_of_succ_le_succ hrf)
          · exact Or.inr ⟨m + 1, Nat.succ_le_succ hm, hqEq m ▸ hCol2.append_right⟩
        · exact Or.inr ⟨1, Nat.succ_le_succ (Nat.zero_le _), hqEq 0 ▸ hCol1.append_left⟩

/-- Completeness of `evalFuel` for terminating values (`AUD-27`). -/
theorem evalFuel_val_complete {e : Expr} {v : Val} {initComms : CommMap}
    (hWF : CommMap.WellFormed initComms) (heWF : Expr.WellFormed e) (heSS : LurkProofs.VM.Expr.ShortSyms e)
    (hBig : BigStep (CommMap.toOracle initComms) [] e (.val v)) :
    (∃ m finalComms, OracleExtends (CommMap.toOracle initComms) (CommMap.toOracle finalComms) ∧
      CommOracle.Valid (CommMap.toOracle finalComms) ∧ ∀ fuel, m ≤ fuel → evalFuel fuel e initComms = .terminal v m finalComms) ∨
      ∃ m, LurkProofs.VM.HasLane1Collision (evalFuelQueries m e initComms) := by
  obtain ⟨_, hn⟩ := hBig.toCEK_val
  rcases evalFuel_go_complete (s := State.init e) (r := .val v) hWF ⟨heWF, trivial, trivial⟩
      ⟨heSS, trivial, trivial⟩ hn 0 with ⟨m, _, fc, hExt, hVal, hgo⟩ | ⟨m, _, hCol⟩
  · exact Or.inl ⟨m, fc, hExt, hVal, fun fuel hf => by simpa [evalFuel] using hgo fuel hf⟩
  · exact Or.inr ⟨m, hCol⟩

/-- Completeness of `evalFuel` for deterministic errors (`AUD-27`). -/
theorem evalFuel_err_complete {e : Expr} {initComms : CommMap}
    (hWF : CommMap.WellFormed initComms) (heWF : Expr.WellFormed e) (heSS : LurkProofs.VM.Expr.ShortSyms e)
    (hBig : BigStep (CommMap.toOracle initComms) [] e .err) :
    (∃ m, ∀ fuel, m ≤ fuel → evalFuel fuel e initComms = .error m) ∨
      ∃ m, LurkProofs.VM.HasLane1Collision (evalFuelQueries m e initComms) := by
  obtain ⟨_, hn⟩ := hBig.toCEK_err
  rcases evalFuel_go_complete (s := State.init e) (r := .err) hWF ⟨heWF, trivial, trivial⟩
      ⟨heSS, trivial, trivial⟩ hn 0 with ⟨m, _, _, _, _, hgo⟩ | ⟨m, _, hCol⟩
  · exact Or.inl ⟨m, fun fuel hf => by simpa [evalFuel] using hgo fuel hf⟩
  · exact Or.inr ⟨m, hCol⟩

/-! ## Bespoke `Std.WP.WP` Omni-Semantics (`§7.2`, `D88`) -/

section OmniWP

open scoped Std.WP

abbrev BigStepOutcome := Result
abbrev QuerySet := List (Vector VestaFp 5)
structure EvalExpr where
  env  : Env
  expr : Expr
structure ContFrame where
  cont  : Cont
  input : BigStepOutcome

def bigStepWP (ee : EvalExpr) (post : BigStepOutcome → CommOracle → QuerySet → Prop) : CommOracle → QuerySet → Prop :=
  fun co qs => ∃ r, BigStep co ee.env ee.expr r ∧ post r co qs
def contWP (cf : ContFrame) (post : BigStepOutcome → CommOracle → QuerySet → Prop) : CommOracle → QuerySet → Prop :=
  fun co qs => ∃ rOut, ContBigStep co cf.cont cf.input rOut ∧ post rOut co qs
def stateWP (s : State) (post : BigStepOutcome → CommOracle → QuerySet → Prop) : CommOracle → QuerySet → Prop :=
  fun co qs => ∃ rOut, StateBigStep co s rOut ∧ post rOut co qs

instance instWPEvalExpr : Std.WP.WP EvalExpr BigStepOutcome (CommOracle → QuerySet → Prop) Std.WP.EStackEnd where
  trans ee := { apply := fun post _ => bigStepWP ee post }
  trans_monotone _ := fun _ _ _ _ _ hle _ _ ⟨r, hb, hp⟩ => ⟨r, hb, hle r _ _ hp⟩
instance instWPContFrame : Std.WP.WP ContFrame BigStepOutcome (CommOracle → QuerySet → Prop) Std.WP.EStackEnd where
  trans cf := { apply := fun post _ => contWP cf post }
  trans_monotone _ := fun _ _ _ _ _ hle _ _ ⟨r, hc, hp⟩ => ⟨r, hc, hle r _ _ hp⟩
instance instWPState : Std.WP.WP State BigStepOutcome (CommOracle → QuerySet → Prop) Std.WP.EStackEnd where
  trans s := { apply := fun post _ => stateWP s post }
  trans_monotone _ := fun _ _ _ _ _ hle _ _ ⟨r, hs, hp⟩ => ⟨r, hs, hle r _ _ hp⟩

theorem wp_evalExpr_eq (ee : EvalExpr) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.wp ee post eposts = bigStepWP ee post := rfl
theorem wp_contFrame_eq (cf : ContFrame) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.wp cf post eposts = contWP cf post := rfl
theorem wp_state_eq (s : State) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.wp s post eposts = stateWP s post := rfl

theorem bigStepWP_mono_oracle {ee : EvalExpr} {post : BigStepOutcome → CommOracle → QuerySet → Prop}
    {co₁ co₂ : CommOracle} {qs : QuerySet} (hext : OracleExtends co₁ co₂)
    (hpost : ∀ r, post r co₁ qs → post r co₂ qs) (h : bigStepWP ee post co₁ qs) : bigStepWP ee post co₂ qs :=
  let ⟨r, hb, hp⟩ := h; ⟨r, hb.mono hext, hpost r hp⟩
theorem stateWP_of_step {co : CommOracle} {s1 s2 : State} {post : BigStepOutcome → CommOracle → QuerySet → Prop}
    {qs : QuerySet} (hvalid : ContValid s1.cont) (hstep : CEK.step? co s1 = some s2)
    (h : stateWP s2 post co qs) : stateWP s1 post co qs :=
  let ⟨r, hs, hp⟩ := h; ⟨r, StateBigStep.of_step hvalid hstep hs, hp⟩
theorem stateWP_of_steps {co : CommOracle} {n : Nat} {s1 s2 : State} {post : BigStepOutcome → CommOracle → QuerySet → Prop}
    {qs : QuerySet} (hvalid : ContValid s1.cont) (hsteps : CEK.Steps co n s1 s2)
    (h : stateWP s2 post co qs) : stateWP s1 post co qs :=
  let ⟨r, hs, hp⟩ := h; ⟨r, StateBigStep.of_steps hvalid hsteps hs, hp⟩
theorem stateWP_init_iff_bigStepWP (e : Expr) (post : BigStepOutcome → CommOracle → QuerySet → Prop)
    (co : CommOracle) (qs : QuerySet) : stateWP (State.init e) post co qs ↔ bigStepWP ⟨[], e⟩ post co qs := by
  refine ⟨fun ⟨_, ⟨_, hb, hc⟩, hp⟩ => ?_, fun ⟨r, hb, hp⟩ => ?_⟩
  · cases hc with | outermost v => exact ⟨.val v, hb, hp⟩ | err_prop _ => exact ⟨.err, hb, hp⟩
  · cases r with | val v => exact ⟨.val v, ⟨.val v, hb, .outermost v⟩, hp⟩ | err => exact ⟨.err, ⟨.err, hb, .err_prop (by simp [State.init])⟩, hp⟩

/-! ### Compositional `@[spec]` Hoare Triples for `BigStep` and `CEK.Cont` (`§7.2`) -/

@[spec] theorem bigStep_val_spec (env : Env) (v : Val) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.val v)) (fun co qs => post (.val v) co qs) post eposts :=
  ⟨fun _ _ hp => ⟨.val v, .val env v, hp⟩⟩
@[spec] theorem bigStep_var_spec (env : Env) (idx : Nat) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.var idx))
      (fun co qs => match env[idx]? with | some v => post (.val v) co qs | none => post .err co qs) post eposts :=
  ⟨fun _ _ hp => by cases h : env[idx]? with | some v => rw [h] at hp; exact ⟨.val v, .var_ok h, hp⟩ | none => rw [h] at hp; exact ⟨.err, .var_err h, hp⟩⟩
@[spec] theorem bigStep_lam_spec (env : Env) (body : Expr) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.lam body)) (fun co qs => post (.val (.closure body env)) co qs) post eposts :=
  ⟨fun _ _ hp => ⟨_, .lam env body, hp⟩⟩
@[spec] theorem bigStep_letrec_spec (env : Env) (fnBody body : Expr) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.letrec fnBody body)) (Std.WP.wp (EvalExpr.mk (.recClosure fnBody env :: env) body) post eposts) post eposts :=
  ⟨fun _ _ ⟨r, hb, hp⟩ => ⟨r, .letrec hb, hp⟩⟩
@[spec] theorem bigStep_let_spec (env : Env) (rhs body : Expr) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.let_ rhs body))
      (Std.WP.wp (EvalExpr.mk env rhs) (fun r co' qs' => match r with
        | .val v => Std.WP.wp (EvalExpr.mk (v :: env) body) post eposts co' qs' | .err => post .err co' qs') eposts) post eposts :=
  ⟨fun _ _ ⟨r, hr, hc⟩ => by cases r with | val _ => rcases hc with ⟨r2, hb, hp⟩; exact ⟨r2, .let_ok hr hb, hp⟩ | err => exact ⟨.err, .let_err hr, hc⟩⟩
@[spec] theorem bigStep_app_spec (env : Env) (fn arg : Expr) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.app fn arg))
      (Std.WP.wp (EvalExpr.mk env fn) (fun rFn co1 qs1 => match rFn with
        | .err => post .err co1 qs1
        | .val fv => Std.WP.wp (EvalExpr.mk env arg) (fun rArg co2 qs2 => match rArg with
            | .err => post .err co2 qs2
            | .val av => match fv with
              | .closure body cEnv => Std.WP.wp (EvalExpr.mk (av :: cEnv) body) post eposts co2 qs2
              | .recClosure fnBody cEnv => Std.WP.wp (EvalExpr.mk (av :: .recClosure fnBody cEnv :: cEnv) fnBody) post eposts co2 qs2
              | _ => post .err co2 qs2) eposts co1 qs1) eposts) post eposts := ⟨fun _ _ ⟨rFn, hFn, h1⟩ => by
  cases rFn with
  | err => exact ⟨.err, .app_fn_err hFn, h1⟩
  | val fv => rcases h1 with ⟨rArg, hArg, h2⟩; cases rArg with
    | err => exact ⟨.err, .app_arg_err hFn hArg, h2⟩
    | val _ => cases fv with
      | closure _ _ => rcases h2 with ⟨rB, hB, hp⟩; exact ⟨rB, .app_closure hFn hArg hB, hp⟩
      | recClosure _ _ => rcases h2 with ⟨rB, hB, hp⟩; exact ⟨rB, .app_recClosure hFn hArg hB, hp⟩
      | _ => exact ⟨.err, .app_nonFunc hFn hArg (by intro _ _ h; cases h) (by intro _ _ h; cases h), h2⟩⟩
@[spec] theorem bigStep_if_spec (env : Env) (cond thenE elseE : Expr) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.if_ cond thenE elseE))
      (Std.WP.wp (EvalExpr.mk env cond) (fun rC co1 qs1 => match rC with
        | .err => post .err co1 qs1 | .val .nil => Std.WP.wp (EvalExpr.mk env elseE) post eposts co1 qs1
        | .val _ => Std.WP.wp (EvalExpr.mk env thenE) post eposts co1 qs1) eposts) post eposts := ⟨fun _ _ ⟨rC, hC, h1⟩ => by
  cases rC with
  | err => exact ⟨.err, .if_err hC, h1⟩
  | val v => cases v with
    | nil => rcases h1 with ⟨rE, hE, hp⟩; exact ⟨rE, .if_false hC hE, hp⟩
    | _ => rcases h1 with ⟨rT, hT, hp⟩; exact ⟨rT, .if_true hC (by intro h; cases h) hT, hp⟩⟩
@[spec] theorem bigStep_unop_spec (env : Env) (op : Op1) (arg : Expr) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.unop op arg))
      (Std.WP.wp (EvalExpr.mk env arg) (fun rA co1 qs1 => match rA with
        | .err => post .err co1 qs1
        | .val v => match evalOp1 co1 op v with
          | .ok v' => post (.val v') co1 qs1 | .typeError => post .err co1 qs1 | .missingPreimage => False) eposts) post eposts := ⟨fun co _ ⟨rA, hA, h1⟩ => by
  cases rA with
  | err => exact ⟨.err, .unop_err hA, h1⟩
  | val v => dsimp only at h1; cases hop : evalOp1 co op v with
    | ok v' => rw [hop] at h1; exact ⟨.val v', .unop_ok hA hop, h1⟩
    | typeError => rw [hop] at h1; exact ⟨.err, .unop_typeError hA hop, h1⟩ | missingPreimage => rw [hop] at h1; exact h1.elim⟩
@[spec] theorem bigStep_open_spec (env : Env) (arg : Expr) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.unop .open_ arg))
      (Std.WP.wp (EvalExpr.mk env arg) (fun rA co1 qs1 => match rA with
        | .err => post .err co1 qs1
        | .val (.comm d) | .val (.num d) => ∃ sec v', co1 d = some (sec, v') ∧ post (.val v') co1 qs1
        | .val _ => post .err co1 qs1) eposts) post eposts := ⟨fun _ _ ⟨rA, hA, h1⟩ => by
  cases rA with
  | err => exact ⟨.err, .unop_err hA, h1⟩
  | val v => cases v with
    | comm _ | num _ => rcases h1 with ⟨_, v', hco, hp⟩; exact ⟨.val v', .unop_ok hA (by simp [evalOp1, hco]), hp⟩
    | _ => exact ⟨.err, .unop_typeError hA rfl, h1⟩⟩
@[spec] theorem bigStep_binop_spec (env : Env) (op : Op2) (a1 a2 : Expr) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (EvalExpr.mk env (.binop op a1 a2))
      (Std.WP.wp (EvalExpr.mk env a1) (fun r1 co1 qs1 => match r1 with
        | .err => post .err co1 qs1
        | .val v1 => Std.WP.wp (EvalExpr.mk env a2) (fun r2 co2 qs2 => match r2 with
            | .err => post .err co2 qs2
            | .val v2 => match evalOp2 op v1 v2 with | .ok v' => post (.val v') co2 qs2 | .error => post .err co2 qs2) eposts co1 qs1) eposts)
      post eposts := ⟨fun _ _ ⟨r1, h1, hc1⟩ => by
  cases r1 with
  | err => exact ⟨.err, .binop_err1 h1, hc1⟩
  | val v1 => rcases hc1 with ⟨r2, h2, hc2⟩; cases r2 with
    | err => exact ⟨.err, .binop_err2 h1 h2, hc2⟩
    | val v2 => dsimp only at hc2; cases hop : evalOp2 op v1 v2 with
      | ok v' => rw [hop] at hc2; exact ⟨.val v', .binop_ok h1 h2 hop, hc2⟩ | error => rw [hop] at hc2; exact ⟨.err, .binop_error h1 h2 hop, hc2⟩⟩

@[spec] theorem cont_outermost_spec (rIn : BigStepOutcome) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk .outermost rIn) (fun co qs => post rIn co qs) post eposts :=
  ⟨fun _ _ hp => by cases rIn with | val v => exact ⟨.val v, .outermost v, hp⟩ | err => exact ⟨.err, .err_prop (by decide), hp⟩⟩
@[spec] theorem cont_err_spec (k : Cont) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk k .err) (fun co qs => k ≠ .terminal ∧ post .err co qs) post eposts :=
  ⟨fun _ _ ⟨hne, hp⟩ => ⟨.err, .err_prop hne, hp⟩⟩
@[spec] theorem cont_arg_spec (argE : Expr) (savedEnv : Env) (k : Cont) (v : Val) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk (.arg argE savedEnv k) (.val v))
      (Std.WP.wp (EvalExpr.mk savedEnv argE) (fun rArg co1 qs1 => Std.WP.wp (ContFrame.mk (.func v k) rArg) post eposts co1 qs1) eposts) post eposts :=
  ⟨fun _ _ ⟨_, hA, ⟨rOut, hF, hp⟩⟩ => ⟨rOut, .arg hA hF, hp⟩⟩
@[spec] theorem cont_func_spec (fv v : Val) (k : Cont) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk (.func fv k) (.val v))
      (fun co qs => match fv with
        | .closure body cEnv => Std.WP.wp (EvalExpr.mk (v :: cEnv) body) (fun rB co1 qs1 => Std.WP.wp (ContFrame.mk k rB) post eposts co1 qs1) eposts co qs
        | .recClosure fnBody cEnv => Std.WP.wp (EvalExpr.mk (v :: .recClosure fnBody cEnv :: cEnv) fnBody) (fun rB co1 qs1 => Std.WP.wp (ContFrame.mk k rB) post eposts co1 qs1) eposts co qs
        | _ => post .err co qs) post eposts := ⟨fun _ _ h => by
  cases fv with
  | closure _ _ => rcases h with ⟨_, hB, ⟨rOut, hK, hp⟩⟩; exact ⟨rOut, .func_closure hB hK, hp⟩
  | recClosure _ _ => rcases h with ⟨_, hB, ⟨rOut, hK, hp⟩⟩; exact ⟨rOut, .func_recClosure hB hK, hp⟩
  | _ => exact ⟨.err, .func_nonFunc (by intro _ _ h; cases h) (by intro _ _ h; cases h), h⟩⟩
@[spec] theorem cont_let_spec (body : Expr) (savedEnv : Env) (k : Cont) (v : Val) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk (.let_ body savedEnv k) (.val v))
      (Std.WP.wp (EvalExpr.mk (v :: savedEnv) body) (fun rB co1 qs1 => Std.WP.wp (ContFrame.mk k rB) post eposts co1 qs1) eposts) post eposts :=
  ⟨fun _ _ ⟨_, hB, ⟨rOut, hK, hp⟩⟩ => ⟨rOut, .let_ hB hK, hp⟩⟩
@[spec] theorem cont_if_spec (thenE elseE : Expr) (savedEnv : Env) (k : Cont) (v : Val) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk (.if_ thenE elseE savedEnv k) (.val v))
      (fun co qs => match v with
        | .nil => Std.WP.wp (EvalExpr.mk savedEnv elseE) (fun rB co1 qs1 => Std.WP.wp (ContFrame.mk k rB) post eposts co1 qs1) eposts co qs
        | _ => Std.WP.wp (EvalExpr.mk savedEnv thenE) (fun rB co1 qs1 => Std.WP.wp (ContFrame.mk k rB) post eposts co1 qs1) eposts co qs) post eposts := ⟨fun _ _ h => by
  cases v with
  | nil => rcases h with ⟨_, hB, ⟨rOut, hK, hp⟩⟩; exact ⟨rOut, .if_false hB hK, hp⟩
  | _ => rcases h with ⟨_, hB, ⟨rOut, hK, hp⟩⟩; exact ⟨rOut, .if_true (by intro h; cases h) hB hK, hp⟩⟩
@[spec] theorem cont_unop_spec (op : Op1) (k : Cont) (v : Val) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk (.unop op k) (.val v))
      (fun co qs => match evalOp1 co op v with
        | .ok v' => Std.WP.wp (ContFrame.mk k (.val v')) post eposts co qs | .typeError => post .err co qs | .missingPreimage => False) post eposts := ⟨fun co _ h => by
  cases hop : evalOp1 co op v with
  | ok _ => rw [hop] at h; rcases h with ⟨rOut, hK, hp⟩; exact ⟨rOut, .unop_ok hop hK, hp⟩
  | typeError => rw [hop] at h; exact ⟨.err, .unop_typeError hop, h⟩ | missingPreimage => rw [hop] at h; exact h.elim⟩
@[spec] theorem cont_binop1_spec (op : Op2) (arg2 : Expr) (savedEnv : Env) (k : Cont) (v : Val) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk (.binop1 op arg2 savedEnv k) (.val v))
      (Std.WP.wp (EvalExpr.mk savedEnv arg2) (fun r2 co1 qs1 => Std.WP.wp (ContFrame.mk (.binop2 op v k) r2) post eposts co1 qs1) eposts) post eposts :=
  ⟨fun _ _ ⟨_, h2, ⟨rOut, hK, hp⟩⟩ => ⟨rOut, .binop1 h2 hK, hp⟩⟩
@[spec] theorem cont_binop2_spec (op : Op2) (v1 v : Val) (k : Cont) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk (.binop2 op v1 k) (.val v))
      (fun co qs => match evalOp2 op v1 v with | .ok v' => Std.WP.wp (ContFrame.mk k (.val v')) post eposts co qs | .error => post .err co qs) post eposts := ⟨fun _ _ h => by
  cases hop : evalOp2 op v1 v with
  | ok _ => rw [hop] at h; rcases h with ⟨rOut, hK, hp⟩; exact ⟨rOut, .binop2_ok hop hK, hp⟩ | error => rw [hop] at h; exact ⟨.err, .binop2_error hop, h⟩⟩
@[spec] theorem cont_lookup_spec (savedEnv : Env) (k : Cont) (v : Val) (post : BigStepOutcome → CommOracle → QuerySet → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (ContFrame.mk (.lookup savedEnv k) (.val v)) (fun co qs => post .err co qs) post eposts :=
  ⟨fun _ _ hp => ⟨.err, .lookup_val, hp⟩⟩

end OmniWP

end LurkProofs.Lang
