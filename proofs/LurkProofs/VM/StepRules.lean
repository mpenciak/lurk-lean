module

public import Lurk.VM.StepCircuit
public import LurkProofs.VM.StepOps
public import LurkProofs.VM.CircuitGadgets
public import LurkProofs.Causality.VMGadgets
public import LurkProofs.VM.Collision
public import LurkProofs.Causality.Mux
public import LurkProofs.Causality.Bool
public import LurkProofs.Causality.Basic
public import LurkProofs.PastaField

/-!
# Verification of Variable Lookup and Compound Expression Step Rules (`LurkProofs.VM.StepRules`)

Proves soundness, completeness (both inactive-branch totality and active-branch exact CEK
simulation), and witness causality (`GadgetCausal`) for the variable-lookup and compound-expression
sub-gadgets in `Lurk/VM/StepCircuit.lean`:

1. **`selectPtr`**: pointer-level `select` (`selectPtrSpec`, `selectPtr_sound`, `selectPtr_complete`,
   `selectPtr_implements`, `selectPtr_causal`).
2. **`stepVarLookup`** (CEK rules 3 & 4: `Tag.var` and `Tag.lookupCtrl`):
   - `stepVarLookup_sound`: under any satisfying assignment with `(isVar, isLookupCtrl) ∈ {(1,0), (0,1)}`
     on an encoded well-formed non-stutter state `st`, either `PoseidonCollision` holds or the
     active `StepOut` matches `CEK.step? co st`.
   - `stepVarLookup_complete_inactive` / `stepVarLookup_complete_active` / `stepVarLookup_complete`:
     always succeeds when `isVar = 0 ∧ isLookupCtrl = 0` (for arbitrary inputs and store), and
     succeeds with exact `CEK.step?` output when active on an encoded well-formed state whose pair
     preimages are in `store`.
   - `stepVarLookup_causal`: `GadgetCausal` for `stepVarLookup proj`.
3. **`stepCompoundExpr`** (CEK rule 5: `lam`, `letrec`, `app`, `let_`, `ifExpr`, `unopExpr`,
   `binopExpr`):
   - `stepCompoundExpr_sound`: under any satisfying assignment with one active compound-expression
     selector on an encoded non-stutter state `st`, either `PoseidonCollision` holds or the active
     `StepOut` has `isErr = 0` and matches `CEK.step? co st`.
   - `stepCompoundExpr_complete_inactive` / `stepCompoundExpr_complete_active` /
     `stepCompoundExpr_complete`: always succeeds when all 7 selectors are `0` (for arbitrary inputs
     and store), and succeeds with exact `CEK.step?` output when the matching selector is `1` and
     the required pair preimages are in `store`.
   - `stepCompoundExpr_causal`: `GadgetCausal` for `stepCompoundExpr proj`.
-/

@[expose] public section

namespace LurkProofs.VM

open Lurk Lurk.VM

/-! ## `Shape`, `AllWires`, and Semantic Matching Helpers -/

/-- `Shape` instance for `CompoundOuts`. -/
instance : Shape CompoundOuts where
  map f c :=
    { lam := Shape.map f c.lam
      letrec := Shape.map f c.letrec
      app := Shape.map f c.app
      let_ := Shape.map f c.let_
      ifExpr := Shape.map f c.ifExpr
      unopExpr := Shape.map f c.unopExpr
      binopExpr := Shape.map f c.binopExpr }

@[simp] theorem evalShape_compoundOuts {F : Type} [PrimeField F] (env : Env F)
    (c : CompoundOuts (Lin F)) :
    evalShape (In := CompoundOuts) env c =
      { lam := evalShape (In := StepOut) env c.lam
        letrec := evalShape (In := StepOut) env c.letrec
        app := evalShape (In := StepOut) env c.app
        let_ := evalShape (In := StepOut) env c.let_
        ifExpr := evalShape (In := StepOut) env c.ifExpr
        unopExpr := evalShape (In := StepOut) env c.unopExpr
        binopExpr := evalShape (In := StepOut) env c.binopExpr } := rfl

/-- `AllWires` instance for `CompoundOuts`. -/
instance : AllWires CompoundOuts where
  all P c :=
    AllWires.all P c.lam ∧ AllWires.all P c.letrec ∧ AllWires.all P c.app ∧
    AllWires.all P c.let_ ∧ AllWires.all P c.ifExpr ∧ AllWires.all P c.unopExpr ∧
    AllWires.all P c.binopExpr

@[simp] theorem allWires_compoundOuts {α : Type} (P : α → Prop) (c : CompoundOuts α) :
    AllWires.all (T := CompoundOuts) P c ↔
      AllWires.all P c.lam ∧ AllWires.all P c.letrec ∧ AllWires.all P c.app ∧
      AllWires.all P c.let_ ∧ AllWires.all P c.ifExpr ∧ AllWires.all P c.unopExpr ∧
      AllWires.all P c.binopExpr := Iff.rfl

/-- A candidate `StepOut VestaFp` matches a CEK next state `st'` after top-level dynamic error
routing (`isErr = 1 ↦ State.errorState`, `isErr = 0 ↦ (ctrl, env, cont)`). -/
def stepOutMatchesState (out : StepOut VestaFp) (st' : Lang.State) : Prop :=
  IsBool out.isErr ∧
  if out.isErr = 1 then
    st' = Lang.State.errorState
  else
    out.ctrl = Lang.encodeControl st'.control ∧
    out.env = Lang.encodeEnv st'.env ∧
    out.cont = Lang.encodeCont st'.cont

/-- `store` records the pair preimage `(a, b)` under `Lang.hashPair a b`. -/
def storeHasPair (store : Store) (a b : Ptr VestaFp) : Prop :=
  store.pairs[Lang.hashPair a b]? = some (a, b)

/-- Store pair-preimage readiness for a single `stepVarLookup` transition on `st`. -/
def VarLookupStoreReady (store : Store) (st : Lang.State) : Prop :=
  (∀ v vs, st.env = v :: vs → storeHasPair store (Lang.encodeVal v) (Lang.encodeEnv vs)) ∧
  (∀ savedEnv origCont, st.cont = .lookup savedEnv origCont →
    storeHasPair store (Lang.encodeEnv savedEnv) (Lang.encodeCont origCont))

/-- Predicate asserting that the 7 compound-expression selectors are `1` on the exact constructor
matching `e` and `0` on the other 6. -/
def CompoundSelActive (sLam sLetrec sApp sLet sIf sUnop sBinop : VestaFp)
    (e : Lang.Expr) : Prop :=
  match e with
  | .lam _ =>
      sLam = 1 ∧ sLetrec = 0 ∧ sApp = 0 ∧ sLet = 0 ∧ sIf = 0 ∧ sUnop = 0 ∧ sBinop = 0
  | .letrec _ _ =>
      sLam = 0 ∧ sLetrec = 1 ∧ sApp = 0 ∧ sLet = 0 ∧ sIf = 0 ∧ sUnop = 0 ∧ sBinop = 0
  | .app _ _ =>
      sLam = 0 ∧ sLetrec = 0 ∧ sApp = 1 ∧ sLet = 0 ∧ sIf = 0 ∧ sUnop = 0 ∧ sBinop = 0
  | .let_ _ _ =>
      sLam = 0 ∧ sLetrec = 0 ∧ sApp = 0 ∧ sLet = 1 ∧ sIf = 0 ∧ sUnop = 0 ∧ sBinop = 0
  | .if_ _ _ _ =>
      sLam = 0 ∧ sLetrec = 0 ∧ sApp = 0 ∧ sLet = 0 ∧ sIf = 1 ∧ sUnop = 0 ∧ sBinop = 0
  | .unop _ _ =>
      sLam = 0 ∧ sLetrec = 0 ∧ sApp = 0 ∧ sLet = 0 ∧ sIf = 0 ∧ sUnop = 1 ∧ sBinop = 0
  | .binop _ _ _ =>
      sLam = 0 ∧ sLetrec = 0 ∧ sApp = 0 ∧ sLet = 0 ∧ sIf = 0 ∧ sUnop = 0 ∧ sBinop = 1
  | _ => False

/-- Pick the `StepOut` corresponding to a compound expression `e`. -/
def compoundOutForExpr {α : Type} (out : CompoundOuts α) : Lang.Expr → StepOut α
  | .lam _ => out.lam
  | .letrec _ _ => out.letrec
  | .app _ _ => out.app
  | .let_ _ _ => out.let_
  | .if_ _ _ _ => out.ifExpr
  | .unop _ _ => out.unopExpr
  | .binop _ _ _ => out.binopExpr
  | _ => out.lam

/-- Store pair-preimage readiness for a single `stepCompoundExpr` transition on expression `e`. -/
def CompoundStoreReady (store : Store) : Lang.Expr → Prop
  | .lam body => storeHasPair store (Lang.encodeExpr body) nilPtr
  | .letrec fnBody body => storeHasPair store (Lang.encodeExpr fnBody) (Lang.encodeExpr body)
  | .app fn arg => storeHasPair store (Lang.encodeExpr fn) (Lang.encodeExpr arg)
  | .let_ rhs body => storeHasPair store (Lang.encodeExpr rhs) (Lang.encodeExpr body)
  | .if_ c t e =>
      storeHasPair store (Lang.encodeExpr c) (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e))
  | .unop op arg => storeHasPair store (op1Ptr op) (Lang.encodeExpr arg)
  | .binop op a1 a2 =>
      storeHasPair store (op2Ptr op) (Lang.mkPair (Lang.encodeExpr a1) (Lang.encodeExpr a2)) ∧
      storeHasPair store (Lang.encodeExpr a1) (Lang.encodeExpr a2)
  | _ => True

/-! ## Private Compositional Stepping & Arithmetic Helpers -/

section PrivateHelpers

private theorem bind_honest_constraints_step {F H : Type} [PrimeField F] {In Out : Type → Type}
    [Shape In] [Shape Out]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (hi : Implements main S)
    {β : Type} {f : Out (Lin F) → Circuit F H β} {P : β → Prop}
    {n : Nat} {h : H} {env : Env F} {x : In (Lin F)}
    (hh : Honest h env n ((Bind.bind (main x) f).ops n))
    (hpre : S.pre (evalShape env x))
    (hadv : S.advice h (evalShape env x))
    (hcont : ∀ (out : Out (Lin F)) (m : Nat),
      S.post (evalShape env x) (evalShape env out) →
      Honest h env m ((f out).ops m) →
      ConstraintsHold env ((f out).ops m) ∧ P ((f out).output m)) :
    ConstraintsHold env ((Bind.bind (main x) f).ops n) ∧
      P ((Bind.bind (main x) f).output n) := by
  rw [Circuit.honest_bind_eq] at hh
  have ⟨hc1, hpost⟩ := hi.ofHonest hpre hadv hh.1
  have ⟨hc2, hp⟩ := hcont _ _ hpost hh.2
  rw [Circuit.constraintsHold_bind_eq, Circuit.output_bind_eq]
  exact ⟨⟨hc1, hc2⟩, hp⟩

private theorem bind_condUnconsPair_honest {H : Type} (proj : H → Store)
    (expectedTag : VestaFp)
    {β : Type} {f : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) → Circuit VestaFp H β} {P : β → Prop}
    {n : Nat} {h : H} {env : Env VestaFp} {active : Lin VestaFp} {p : Ptr (Lin VestaFp)}
    (hh : Honest h env n
      ((Bind.bind (condUnconsPair proj Lang.poseidonT5Params active expectedTag p) f).ops n))
    (hadv : active.eval env = 0 ∨
      (active.eval env = 1 ∧ p.tag.eval env = expectedTag ∧
        ∃ a b, (proj h).pairs[p.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = p.hash.eval env))
    (hcont : ∀ (out : Ptr (Lin VestaFp) × Ptr (Lin VestaFp)) (m : Nat),
      (∀ a b, active.eval env = 1 → (proj h).pairs[p.hash.eval env]? = some (a, b) →
        evalShape (In := Ptr) env out.1 = a ∧ evalShape (In := Ptr) env out.2 = b) →
      Honest h env m ((f out).ops m) →
      ConstraintsHold env ((f out).ops m) ∧ P ((f out).output m)) :
    ConstraintsHold env
      ((Bind.bind (condUnconsPair proj Lang.poseidonT5Params active expectedTag p) f).ops n) ∧
      P ((Bind.bind (condUnconsPair proj Lang.poseidonT5Params active expectedTag p) f).output n) := by
  rw [Circuit.honest_bind_eq] at hh
  have hadv' : (condUnconsPairSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params
      expectedTag).advice h (evalShape (In := Both Single Ptr) env (active, p)) := by
    simpa [condUnconsPairSpec, evalShape_both, evalShape_single, evalShape_ptr,
      HasConsPreimage.consPreimage, Lang.hashPair] using hadv
  have hc1 := condUnconsPair_complete (F := VestaFp) (H := H) proj Lang.poseidonT5Params
    expectedTag n h env (active, p) trivial hadv' hh.1
  have hout : ∀ a b, active.eval env = 1 → (proj h).pairs[p.hash.eval env]? = some (a, b) →
      evalShape (In := Ptr) env
        ((condUnconsPair proj Lang.poseidonT5Params active expectedTag p).output n).1 = a ∧
      evalShape (In := Ptr) env
        ((condUnconsPair proj Lang.poseidonT5Params active expectedTag p).output n).2 = b := by
    intro a b h1 hpre
    have heq := condUnconsPair_honest_output (F := VestaFp) (H := H) proj Lang.poseidonT5Params
      expectedTag n h env active p a b h1 hpre hh.1
    simpa [evalShape_both, Prod.ext_iff] using heq
  have ⟨hc2, hp⟩ := hcont _ _ hout hh.2
  rw [Circuit.constraintsHold_bind_eq, Circuit.output_bind_eq]
  exact ⟨⟨hc1, hc2⟩, hp⟩

private theorem causal_bind_ptr_pair {F H β : Type} {n : Nat}
    {c : Circuit F H (Ptr (Lin F) × Ptr (Lin F))}
    {f : Ptr (Lin F) × Ptr (Lin F) → Circuit F H β} {Q : Nat → β → Prop}
    (hc : OpsCausal n (c.ops n) ∧
      AllWires.all (T := Both Ptr Ptr) (Lin.auxBelow (n + c.size n)) (c.output n))
    (hf : ∀ m (ab : Ptr (Lin F) × Ptr (Lin F)), n ≤ m →
      AllWires.all (T := Both Ptr Ptr) (Lin.auxBelow m) ab →
      OpsCausal m ((f ab).ops m) ∧ Q (m + (f ab).size m) ((f ab).output m)) :
    OpsCausal n ((Bind.bind c f).ops n) ∧
      Q (n + (Bind.bind c f).size n) ((Bind.bind c f).output n) :=
  causal_bind (P := fun m ab => AllWires.all (T := Both Ptr Ptr) (Lin.auxBelow m) ab) hc hf

private theorem ptr_auxBelow_mono {F : Type} {n m : Nat} {p : Ptr (Lin F)}
    (hp : AllWires.all (T := Ptr) (Lin.auxBelow n) p) (h : n ≤ m) :
    AllWires.all (T := Ptr) (Lin.auxBelow m) p :=
  ⟨hp.1.mono h, hp.2.mono h⟩

private theorem vestaFp_ofNat_zero : VestaFp.ofNat 0 = 0 := rfl

private theorem vestaFp_ofNat_succ_ne_zero {idx' : Nat} (hlt : idx' + 1 < Pasta.q) :
    VestaFp.ofNat (idx' + 1) ≠ 0 := by
  rw [← vestaFp_ofNat_zero]
  exact vestaFp_ofNat_ne_of_lt hlt (by decide) (by omega)

private theorem cek_step_var (co : Lang.CommOracle) (idx : Nat) (sEnv : Lang.Env)
    (sCont : Lang.Cont) (hne : sCont ≠ .terminal ∧ sCont ≠ .error) :
    Lang.CEK.step? co ⟨.expr (.var idx), sEnv, sCont⟩ =
      match idx, sEnv with
      | 0, v :: _ => some ⟨.expr (.val v), sEnv, sCont⟩
      | idx' + 1, _ :: restEnv => some ⟨.lookup idx', restEnv, .lookup sEnv sCont⟩
      | _, [] => some Lang.State.errorState := by
  cases sCont with
  | terminal => exact absurd rfl hne.1
  | error => exact absurd rfl hne.2
  | _ => rfl

private theorem cek_step_lookup (co : Lang.CommOracle) (idx : Nat) (sEnv : Lang.Env)
    (sCont : Lang.Cont) (hne : sCont ≠ .terminal ∧ sCont ≠ .error) :
    Lang.CEK.step? co ⟨.lookup idx, sEnv, sCont⟩ =
      match sCont with
      | .lookup savedEnv origCont =>
        match idx, sEnv with
        | 0, v :: _ => some ⟨.expr (.val v), savedEnv, origCont⟩
        | idx' + 1, _ :: restEnv => some ⟨.lookup idx', restEnv, sCont⟩
        | _, [] => some Lang.State.errorState
      | _ => some Lang.State.errorState := by
  cases sCont with
  | terminal => exact absurd rfl hne.1
  | error => exact absurd rfl hne.2
  | _ => rfl

private theorem vestaFp_ofNat_succ_sub_one (idx' : Nat) :
    VestaFp.ofNat (idx' + 1) - 1 = VestaFp.ofNat idx' := by
  change (((idx' + 1 : Nat) : VestaFp)) - 1 = ((idx' : Nat) : VestaFp)
  rw [Nat.cast_succ]
  ring

private theorem encodeCont_tag_ne_lookupCont {k : Lang.Cont}
    (h : ∀ s o, k ≠ .lookup s o) : (Lang.encodeCont k).tag ≠ Tag.lookupCont := by
  intro htag
  have heq : Lang.encodeCont k = ⟨Tag.lookupCont, (Lang.encodeCont k).hash⟩ := by
    cases hk : Lang.encodeCont k with
    | mk t h' =>
      rw [hk] at htag
      simp only at htag
      subst htag
      rfl
  obtain ⟨s, o, hk, _⟩ := encodeCont_eq_lookup heq
  exact h s o hk

private theorem tag_envEmpty_ne_envCons : Tag.envEmpty ≠ Tag.envCons := by
  intro h
  have := congrArg VestaFp.toNat h
  simp at this

end PrivateHelpers

/-! ## `stepVarLookup` Verification (Rules 3 & 4) -/

section StepVarLookupProofs

variable {H : Type}

/-- Soundness of `stepVarLookup` for CEK rules 3 (`Tag.var`) and 4 (`Tag.lookupCtrl`):
if `stepVarLookup` is satisfied on an encoded well-formed non-stutter state `st` with either
`(activeVar = 1, activeLookup = 0)` on `Tag.var` or `(activeVar = 0, activeLookup = 1)` on
`Tag.lookupCtrl`, then either `PoseidonCollision` holds or the active output `StepOut` matches
`CEK.step? co st` (for any commitment oracle `co`). -/
theorem stepVarLookup_sound (proj : H → Store) (n : Nat) (env : Env VestaFp)
    (activeVar activeLookup : Lin VestaFp) (ctrl envPtr cont : Ptr (Lin VestaFp))
    (co : Lang.CommOracle) (st : Lang.State)
    (hwf : State.WellFormed st)
    (hcont_ne : st.cont ≠ .terminal ∧ st.cont ≠ .error)
    (hctrl : evalShape (In := Ptr) env ctrl = Lang.encodeControl st.control)
    (henv : evalShape (In := Ptr) env envPtr = Lang.encodeEnv st.env)
    (hcont : evalShape (In := Ptr) env cont = Lang.encodeCont st.cont)
    (hact :
      (activeVar.eval env = 1 ∧ activeLookup.eval env = 0 ∧
        (Lang.encodeControl st.control).tag = Tag.var) ∨
      (activeVar.eval env = 0 ∧ activeLookup.eval env = 1 ∧
        (Lang.encodeControl st.control).tag = Tag.lookupCtrl))
    (hc : ConstraintsHold env
      ((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).ops n)) :
    PoseidonCollision ∨
      ∃ st', Lang.CEK.step? co st = some st' ∧
        (let out := evalShape (In := Both StepOut StepOut) env
          ((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).output n)
         stepOutMatchesState (if activeVar.eval env = 1 then out.1 else out.2) st') := by
  have hactBool : IsBool (activeVar.eval env) ∧ IsBool (activeLookup.eval env) := by
    rcases hact with ⟨h1, h0, _⟩ | ⟨h0, h1, _⟩
    · exact ⟨Or.inr h1, Or.inl h0⟩
    · exact ⟨Or.inl h0, Or.inr h1⟩
  dsimp only [stepVarLookup] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let P : StepOut (Lin VestaFp) × StepOut (Lin VestaFp) → Prop := fun res =>
    PoseidonCollision ∨
      ∃ st', Lang.CEK.step? co st = some st' ∧
        (let out := evalShape (In := Both StepOut StepOut) env res
         stepOutMatchesState (if activeVar.eval env = 1 then out.1 else out.2) st')
  refine bind_sound_step (P := P) (x := (envPtr.tag, .const Tag.envCons))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc trivial
    fun envIsCons _ henvIsCons hc => ?_
  refine bind_sound_step (P := P) (x := (cont.tag, .const Tag.lookupCont))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc trivial
    fun contIsLookup _ hcontIsLookup hc => ?_
  refine bind_sound_step (P := P) (x := ctrl.hash)
    (isZero_sound (F := VestaFp) (H := H)) hc trivial
    fun idxIsZero _ hidxIsZero hc => ?_
  simp only [isEqualSpec, isZeroSpec, evalShape_both, evalShape_single, Lin.eval_const]
    at henvIsCons hcontIsLookup hidxIsZero
  have henvIsConsBool : IsBool (envIsCons.eval env) := by rw [henvIsCons]; exact IsBool.ite _
  have hcontIsLookupBool : IsBool (contIsLookup.eval env) := by rw [hcontIsLookup]; exact IsBool.ite _
  have hidxIsZeroBool : IsBool (idxIsZero.eval env) := by rw [hidxIsZero]; exact IsBool.ite _
  refine bind_sound_step (P := P) (x := (contIsLookup, envIsCons))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨hcontIsLookupBool, henvIsConsBool⟩
    fun lookupOk _ hlookupOk hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hlookupOk
  have hlookupOkBool : IsBool (lookupOk.eval env) := by rw [hlookupOk]; exact IsBool.ite _
  refine bind_sound_step (P := P) (x := (activeVar, envIsCons))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨hactBool.1, henvIsConsBool⟩
    fun activeVarEnv _ hactiveVarEnv hc => ?_
  refine bind_sound_step (P := P) (x := (activeLookup, lookupOk))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨hactBool.2, hlookupOkBool⟩
    fun activeLookupEnv _ hactiveLookupEnv hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveVarEnv hactiveLookupEnv
  have hactiveLookupEnvBool : IsBool (activeLookupEnv.eval env) := by
    rw [hactiveLookupEnv]; exact IsBool.ite _
  refine bind_sound_step (P := P) (x := (activeVarEnv + activeLookupEnv, envPtr))
    (condUnconsPair_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.envCons) hc trivial
    fun headRest _ hheadRest hc => ?_
  refine bind_sound_step (P := P) (x := (envPtr, cont))
    (poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params) hc trivial
    fun lkContH _ hlkContH hc => ?_
  refine bind_sound_step (P := P)
    (x := (idxIsZero, headRest.1, ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩))
    (selectPtr_sound (H := H)) hc hidxIsZeroBool fun varCtrl _ hvarCtrl hc => ?_
  refine bind_sound_step (P := P) (x := (idxIsZero, envPtr, headRest.2))
    (selectPtr_sound (H := H)) hc hidxIsZeroBool fun varEnv _ hvarEnv hc => ?_
  refine bind_sound_step (P := P) (x := (idxIsZero, cont, ⟨.const Tag.lookupCont, lkContH⟩))
    (selectPtr_sound (H := H)) hc hidxIsZeroBool fun varCont _ hvarCont hc => ?_
  refine bind_sound_step (P := P) (x := (activeLookupEnv, idxIsZero))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨hactiveLookupEnvBool, hidxIsZeroBool⟩
    fun activeLkCont _ hactiveLkCont hc => ?_
  refine bind_sound_step (P := P) (x := (activeLkCont, cont))
    (condUnconsPair_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.lookupCont) hc
    trivial fun savedOrig _ hsavedOrig hc => ?_
  refine bind_sound_step (P := P)
    (x := (idxIsZero, headRest.1, ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩))
    (selectPtr_sound (H := H)) hc hidxIsZeroBool fun lkCtrl _ hlkCtrl hc => ?_
  refine bind_sound_step (P := P) (x := (idxIsZero, savedOrig.1, headRest.2))
    (selectPtr_sound (H := H)) hc hidxIsZeroBool fun lkEnv _ hlkEnv hc => ?_
  have hlkCont := selectPtr_sound (H := H) _ env (idxIsZero, savedOrig.2, cont) hidxIsZeroBool
    (by simpa [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, constraintsHold_nil] using hc)
  simp only [condUnconsPairSpec, poseidonHashPtrsCompactSpec, selectPtrSpec, boolAndSpec,
    evalShape_both, evalShape_single, evalShape_ptr, Lin.eval_add, Lin.eval_const, Lin.eval_sub,
    Lin.eval_one]
    at hheadRest hlkContH hvarCtrl hvarEnv hvarCont hactiveLkCont hsavedOrig hlkCtrl hlkEnv hlkCont
  have hctrlTag : ctrl.tag.eval env = (Lang.encodeControl st.control).tag := congrArg Ptr.tag hctrl
  have hctrlHash : ctrl.hash.eval env = (Lang.encodeControl st.control).hash := congrArg Ptr.hash hctrl
  have henvTag : envPtr.tag.eval env = (Lang.encodeEnv st.env).tag := congrArg Ptr.tag henv
  have henvHash : envPtr.hash.eval env = (Lang.encodeEnv st.env).hash := congrArg Ptr.hash henv
  have hcontTag : cont.tag.eval env = (Lang.encodeCont st.cont).tag := congrArg Ptr.tag hcont
  have hcontHash : cont.hash.eval env = (Lang.encodeCont st.cont).hash := congrArg Ptr.hash hcont
  simp only [P, Circuit.output_bind_eq, Circuit.output_pure, evalShape_both, evalShape_stepOut,
    evalShape_ptr, Lin.eval_sub, Lin.eval_one]
  cases st with
  | mk sCtrl sEnv sCont =>
    simp only at hwf hcont_ne hctrl henv hcont hact hctrlTag hctrlHash henvTag henvHash hcontTag hcontHash
    rcases hact with ⟨hvar1, hlk0, htagVar⟩ | ⟨hvar0, hlk1, htagLk⟩
    · -- Rule 3: `Tag.var`
      have hne_lk : (Lang.encodeControl sCtrl).tag ≠ Tag.lookupCtrl := by
        rw [htagVar]; intro h; have := congrArg VestaFp.toNat h; simp at this
      obtain ⟨e, rfl⟩ := encodeControl_eq_expr_of_ne_lookup hne_lk
      have he_eq : Lang.encodeExpr e = ⟨Tag.var, (Lang.encodeExpr e).hash⟩ := by
        cases h : Lang.encodeExpr e with
        | mk t hh =>
          simp only [Lang.encodeControl, h] at htagVar
          subst htagVar; rfl
      obtain ⟨idx, rfl, _⟩ := encodeExpr_eq_var he_eq
      have hidx_lt : idx < Pasta.q := hwf.1
      simp only [hvar1, ↓reduceIte]
      cases sEnv with
      | nil =>
        have henv0 : envIsCons.eval env = 0 := by
          rw [henvIsCons, henvTag]
          simp [Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
        refine Or.inr ⟨Lang.State.errorState, by rw [cek_step_var co idx [] sCont hcont_ne]; cases idx <;> rfl, ?_⟩
        simp [stepOutMatchesState, henv0, IsBool]
      | cons v vs =>
        have henv1 : envIsCons.eval env = 1 := by
          rw [henvIsCons, henvTag]
          simp [Lang.encodeEnv]
        have hactUnpack : activeVarEnv.eval env + activeLookupEnv.eval env = 1 := by
          simp [hactiveVarEnv, hactiveLookupEnv, hvar1, hlk0, henv1]
        have ⟨_, hpair⟩ := hheadRest hactUnpack
        rw [henvHash] at hpair
        simp only [Lang.encodeEnv] at hpair
        rcases hashPair_eq_imp_eq_or_collision hpair with ⟨hhead_eq, hrest_eq⟩ | hcol
        · cases idx with
          | zero =>
            have hz1 : idxIsZero.eval env = 1 := by
              rw [hidxIsZero, hctrlHash]
              simp [Lang.encodeControl, Lang.encodeExpr, vestaFp_ofNat_zero]
            refine Or.inr ⟨⟨.expr (.val v), v :: vs, sCont⟩,
              by rw [cek_step_var co 0 (v :: vs) sCont hcont_ne], ?_⟩
            refine ⟨by simp [henv1, IsBool], ?_⟩
            simp only [henv1, sub_self, zero_ne_one, ↓reduceIte]
            refine ⟨?_, ?_, ?_⟩
            · simpa [hvarCtrl, hz1, evalShape_ptr, Lang.encodeControl, Lang.encodeExpr] using hhead_eq
            · simpa [hvarEnv, hz1, evalShape_ptr] using henv
            · simpa [hvarCont, hz1, evalShape_ptr] using hcont
          | succ idx' =>
            have hz0 : idxIsZero.eval env = 0 := by
              rw [hidxIsZero, hctrlHash]
              simp [Lang.encodeControl, Lang.encodeExpr, vestaFp_ofNat_succ_ne_zero hidx_lt]
            refine Or.inr ⟨⟨.lookup idx', vs, .lookup (v :: vs) sCont⟩,
              by rw [cek_step_var co (idx' + 1) (v :: vs) sCont hcont_ne], ?_⟩
            refine ⟨by simp [henv1, IsBool], ?_⟩
            simp only [henv1, sub_self, zero_ne_one, ↓reduceIte]
            refine ⟨?_, ?_, ?_⟩
            · rw [hvarCtrl, hz0]
              simp only [zero_ne_one, ↓reduceIte, hctrlHash, Lang.encodeControl, Lang.encodeExpr,
                vestaFp_ofNat_succ_sub_one]
            · simpa [hvarEnv, hz0, evalShape_ptr] using hrest_eq
            · rw [hvarCont, hz0]
              simp only [zero_ne_one, ↓reduceIte, hlkContH, Lang.encodeCont, Lang.hashPair]
              have he' : (⟨envPtr.tag.eval env, envPtr.hash.eval env⟩ : Ptr VestaFp) =
                  Lang.encodeEnv (v :: vs) := henv
              have hk' : (⟨cont.tag.eval env, cont.hash.eval env⟩ : Ptr VestaFp) =
                  Lang.encodeCont sCont := hcont
              rw [he', hk']
        · exact Or.inl hcol
    · -- Rule 4: `Tag.lookupCtrl`
      have hctrl_eq : Lang.encodeControl sCtrl = ⟨Tag.lookupCtrl, (Lang.encodeControl sCtrl).hash⟩ := by
        cases h : Lang.encodeControl sCtrl with
        | mk t hh =>
          rw [h] at htagLk; simp only at htagLk; subst htagLk; rfl
      obtain ⟨idx, rfl, _⟩ := encodeControl_eq_lookup hctrl_eq
      have hidx_lt : idx < Pasta.q := hwf.1
      simp only [hvar0, zero_ne_one, ↓reduceIte]
      by_cases hkLk : ∃ savedEnv origCont, sCont = .lookup savedEnv origCont
      · obtain ⟨savedEnv, origCont, rfl⟩ := hkLk
        have hcont1 : contIsLookup.eval env = 1 := by
          rw [hcontIsLookup, hcontTag]; simp [Lang.encodeCont]
        cases sEnv with
        | nil =>
          have henv0 : envIsCons.eval env = 0 := by
            rw [henvIsCons, henvTag]
            simp [Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
          have hlkOk0 : lookupOk.eval env = 0 := by simp [hlookupOk, henv0]
          refine Or.inr ⟨Lang.State.errorState,
            by rw [cek_step_lookup co idx [] (.lookup savedEnv origCont) hcont_ne]; cases idx <;> rfl, ?_⟩
          simp [stepOutMatchesState, hlkOk0, IsBool]
        | cons v vs =>
          have henv1 : envIsCons.eval env = 1 := by
            rw [henvIsCons, henvTag]; simp [Lang.encodeEnv]
          have hlkOk1 : lookupOk.eval env = 1 := by simp [hlookupOk, hcont1, henv1]
          have hactLkEnv1 : activeLookupEnv.eval env = 1 := by
            simp [hactiveLookupEnv, hlk1, hlkOk1]
          have hactUnpack : activeVarEnv.eval env + activeLookupEnv.eval env = 1 := by
            simp [hactiveVarEnv, hvar0, hactLkEnv1]
          have ⟨_, hpair⟩ := hheadRest hactUnpack
          rw [henvHash] at hpair
          simp only [Lang.encodeEnv] at hpair
          rcases hashPair_eq_imp_eq_or_collision hpair with ⟨hhead_eq, hrest_eq⟩ | hcol
          · cases idx with
            | zero =>
              have hz1 : idxIsZero.eval env = 1 := by
                rw [hidxIsZero, hctrlHash]; simp [Lang.encodeControl, vestaFp_ofNat_zero]
              have hactLkCont1 : activeLkCont.eval env = 1 := by
                simp [hactiveLkCont, hactLkEnv1, hz1]
              have ⟨_, hcontPair⟩ := hsavedOrig hactLkCont1
              rw [hcontHash] at hcontPair
              simp only [Lang.encodeCont] at hcontPair
              rcases hashPair_eq_imp_eq_or_collision hcontPair with ⟨hsaved_eq, horig_eq⟩ | hcol
              · refine Or.inr ⟨⟨.expr (.val v), savedEnv, origCont⟩,
                  by rw [cek_step_lookup co 0 (v :: vs) (.lookup savedEnv origCont) hcont_ne], ?_⟩
                refine ⟨by simp [hlkOk1, IsBool], ?_⟩
                simp only [hlkOk1, sub_self, zero_ne_one, ↓reduceIte]
                refine ⟨?_, ?_, ?_⟩
                · simpa [hlkCtrl, hz1, evalShape_ptr, Lang.encodeControl, Lang.encodeExpr] using
                    hhead_eq
                · simpa [hlkEnv, hz1, evalShape_ptr] using hsaved_eq
                · simpa [hlkCont, hz1, evalShape_ptr] using horig_eq
              · exact Or.inl hcol
            | succ idx' =>
              have hz0 : idxIsZero.eval env = 0 := by
                rw [hidxIsZero, hctrlHash]
                simp [Lang.encodeControl, vestaFp_ofNat_succ_ne_zero hidx_lt]
              refine Or.inr ⟨⟨.lookup idx', vs, .lookup savedEnv origCont⟩,
                by rw [cek_step_lookup co (idx' + 1) (v :: vs) (.lookup savedEnv origCont) hcont_ne], ?_⟩
              refine ⟨by simp [hlkOk1, IsBool], ?_⟩
              simp only [hlkOk1, sub_self, zero_ne_one, ↓reduceIte]
              refine ⟨?_, ?_, ?_⟩
              · rw [hlkCtrl, hz0]
                simp only [zero_ne_one, ↓reduceIte, hctrlHash, Lang.encodeControl,
                  vestaFp_ofNat_succ_sub_one]
              · simpa [hlkEnv, hz0, evalShape_ptr] using hrest_eq
              · simpa [hlkCont, hz0, evalShape_ptr] using hcont
          · exact Or.inl hcol
      · have hnotLk : ∀ s o, sCont ≠ .lookup s o := fun s o h => hkLk ⟨s, o, h⟩
        have hcont0 : contIsLookup.eval env = 0 := by
          rw [hcontIsLookup, hcontTag]
          simp [encodeCont_tag_ne_lookupCont hnotLk]
        have hlkOk0 : lookupOk.eval env = 0 := by simp [hlookupOk, hcont0]
        refine Or.inr ⟨Lang.State.errorState, ?_, ?_⟩
        · rw [cek_step_lookup co idx sEnv sCont hcont_ne]
          cases sCont with
          | lookup s o => exact absurd rfl (hnotLk s o)
          | _ => rfl
        · simp [stepOutMatchesState, hlkOk0, IsBool]

/-- Inactive-branch completeness of `stepVarLookup`: whenever `activeVar = 0 ∧ activeLookup = 0`,
an honest witness ALWAYS satisfies all constraints, for arbitrary inputs and any `h : H`. -/
theorem stepVarLookup_complete_inactive (proj : H → Store) (n : Nat) (h : H) (env : Env VestaFp)
    (activeVar activeLookup : Lin VestaFp) (ctrl envPtr cont : Ptr (Lin VestaFp))
    (hvar0 : activeVar.eval env = 0) (hlk0 : activeLookup.eval env = 0)
    (hh : Honest h env n
      ((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).ops n)) :
    ConstraintsHold env
      ((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).ops n) := by
  dsimp only [stepVarLookup] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  refine bind_complete_step (x := (envPtr.tag, .const Tag.envCons))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial
    fun envIsCons _ henvIsCons hh => ?_
  refine bind_complete_step (x := (cont.tag, .const Tag.lookupCont))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial
    fun contIsLookup _ hcontIsLookup hh => ?_
  refine bind_complete_step (x := ctrl.hash)
    (isZero_implements (F := VestaFp) (H := H)) hh trivial trivial
    fun idxIsZero _ hidxIsZero hh => ?_
  simp only [isEqualSpec, isZeroSpec, evalShape_both, evalShape_single, Lin.eval_const]
    at henvIsCons hcontIsLookup hidxIsZero
  have henvIsConsBool : IsBool (envIsCons.eval env) := by rw [henvIsCons]; exact IsBool.ite _
  have hcontIsLookupBool : IsBool (contIsLookup.eval env) := by rw [hcontIsLookup]; exact IsBool.ite _
  have hidxIsZeroBool : IsBool (idxIsZero.eval env) := by rw [hidxIsZero]; exact IsBool.ite _
  refine bind_complete_step (x := (contIsLookup, envIsCons))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hcontIsLookupBool, henvIsConsBool⟩ trivial
    fun lookupOk _ hlookupOk hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hlookupOk
  have hlookupOkBool : IsBool (lookupOk.eval env) := by rw [hlookupOk]; exact IsBool.ite _
  refine bind_complete_step (x := (activeVar, envIsCons))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨Or.inl hvar0, henvIsConsBool⟩ trivial
    fun activeVarEnv _ hactiveVarEnv hh => ?_
  refine bind_complete_step (x := (activeLookup, lookupOk))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨Or.inl hlk0, hlookupOkBool⟩ trivial
    fun activeLookupEnv _ hactiveLookupEnv hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveVarEnv hactiveLookupEnv
  have hav0 : activeVarEnv.eval env = 0 := by simp [hactiveVarEnv, hvar0]
  have hal0 : activeLookupEnv.eval env = 0 := by simp [hactiveLookupEnv, hlk0]
  refine bind_complete_step (x := (activeVarEnv + activeLookupEnv, envPtr))
    (condUnconsPair_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.envCons) hh
    trivial (Or.inl (by simp [hav0, hal0])) fun headRest _ _ hh => ?_
  refine bind_complete_step (x := (envPtr, cont))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun lkContH _ _ hh => ?_
  refine bind_complete_step
    (x := (idxIsZero, headRest.1, ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := (idxIsZero, envPtr, headRest.2))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := (idxIsZero, cont, ⟨.const Tag.lookupCont, lkContH⟩))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := (activeLookupEnv, idxIsZero))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨Or.inl hal0, hidxIsZeroBool⟩ trivial
    fun activeLkCont _ hactiveLkCont hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveLkCont
  have halc0 : activeLkCont.eval env = 0 := by simp [hactiveLkCont, hal0]
  refine bind_complete_step (x := (activeLkCont, cont))
    (condUnconsPair_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.lookupCont) hh
    trivial (Or.inl halc0) fun savedOrig _ _ hh => ?_
  refine bind_complete_step
    (x := (idxIsZero, headRest.1, ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := (idxIsZero, savedOrig.1, headRest.2))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun _ _ _ hh => ?_
  rw [Circuit.honest_bind_eq] at hh
  simp only [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, constraintsHold_nil, and_true]
  exact selectPtr_complete (H := H) _ h env (idxIsZero, savedOrig.2, cont)
    hidxIsZeroBool trivial hh.1

/-- Active-branch completeness of `stepVarLookup`: when active on an encoded well-formed
non-stutter state `st` whose pair preimages are in `proj h`, an honest witness ALWAYS satisfies all
constraints AND outputs the exact `CEK.step? co st` next state (with no collision clause). -/
theorem stepVarLookup_complete_active (proj : H → Store) (n : Nat) (h : H) (env : Env VestaFp)
    (activeVar activeLookup : Lin VestaFp) (ctrl envPtr cont : Ptr (Lin VestaFp))
    (co : Lang.CommOracle) (st : Lang.State)
    (hwf : State.WellFormed st)
    (hcont_ne : st.cont ≠ .terminal ∧ st.cont ≠ .error)
    (hctrl : evalShape (In := Ptr) env ctrl = Lang.encodeControl st.control)
    (henv : evalShape (In := Ptr) env envPtr = Lang.encodeEnv st.env)
    (hcont : evalShape (In := Ptr) env cont = Lang.encodeCont st.cont)
    (hact :
      (activeVar.eval env = 1 ∧ activeLookup.eval env = 0 ∧
        (Lang.encodeControl st.control).tag = Tag.var) ∨
      (activeVar.eval env = 0 ∧ activeLookup.eval env = 1 ∧
        (Lang.encodeControl st.control).tag = Tag.lookupCtrl))
    (hstore : VarLookupStoreReady (proj h) st)
    (hh : Honest h env n
      ((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).ops n)) :
    ConstraintsHold env
      ((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).ops n) ∧
      ∃ st', Lang.CEK.step? co st = some st' ∧
        (let out := evalShape (In := Both StepOut StepOut) env
          ((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).output n)
         stepOutMatchesState (if activeVar.eval env = 1 then out.1 else out.2) st') := by
  have hactBool : IsBool (activeVar.eval env) ∧ IsBool (activeLookup.eval env) := by
    rcases hact with ⟨h1, h0, _⟩ | ⟨h0, h1, _⟩
    · exact ⟨Or.inr h1, Or.inl h0⟩
    · exact ⟨Or.inl h0, Or.inr h1⟩
  dsimp only [stepVarLookup] at hh ⊢
  simp only [honest_scope, constraintsHold_scope, output_scope] at hh ⊢
  let P : StepOut (Lin VestaFp) × StepOut (Lin VestaFp) → Prop := fun res =>
    ∃ st', Lang.CEK.step? co st = some st' ∧
      (let out := evalShape (In := Both StepOut StepOut) env res
       stepOutMatchesState (if activeVar.eval env = 1 then out.1 else out.2) st')
  refine bind_honest_constraints_step (P := P) (x := (envPtr.tag, .const Tag.envCons))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial
    fun envIsCons _ henvIsCons hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (cont.tag, .const Tag.lookupCont))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial
    fun contIsLookup _ hcontIsLookup hh => ?_
  refine bind_honest_constraints_step (P := P) (x := ctrl.hash)
    (isZero_implements (F := VestaFp) (H := H)) hh trivial trivial
    fun idxIsZero _ hidxIsZero hh => ?_
  simp only [isEqualSpec, isZeroSpec, evalShape_both, evalShape_single, Lin.eval_const]
    at henvIsCons hcontIsLookup hidxIsZero
  have henvIsConsBool : IsBool (envIsCons.eval env) := by rw [henvIsCons]; exact IsBool.ite _
  have hcontIsLookupBool : IsBool (contIsLookup.eval env) := by rw [hcontIsLookup]; exact IsBool.ite _
  have hidxIsZeroBool : IsBool (idxIsZero.eval env) := by rw [hidxIsZero]; exact IsBool.ite _
  refine bind_honest_constraints_step (P := P) (x := (contIsLookup, envIsCons))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hcontIsLookupBool, henvIsConsBool⟩ trivial
    fun lookupOk _ hlookupOk hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hlookupOk
  have hlookupOkBool : IsBool (lookupOk.eval env) := by rw [hlookupOk]; exact IsBool.ite _
  refine bind_honest_constraints_step (P := P) (x := (activeVar, envIsCons))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hactBool.1, henvIsConsBool⟩ trivial
    fun activeVarEnv _ hactiveVarEnv hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (activeLookup, lookupOk))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hactBool.2, hlookupOkBool⟩ trivial
    fun activeLookupEnv _ hactiveLookupEnv hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveVarEnv hactiveLookupEnv
  have hactiveLookupEnvBool : IsBool (activeLookupEnv.eval env) := by
    rw [hactiveLookupEnv]; exact IsBool.ite _
  have hctrlHash : ctrl.hash.eval env = (Lang.encodeControl st.control).hash := congrArg Ptr.hash hctrl
  have henvTag : envPtr.tag.eval env = (Lang.encodeEnv st.env).tag := congrArg Ptr.tag henv
  have henvHash : envPtr.hash.eval env = (Lang.encodeEnv st.env).hash := congrArg Ptr.hash henv
  have hcontTag : cont.tag.eval env = (Lang.encodeCont st.cont).tag := congrArg Ptr.tag hcont
  have hcontHash : cont.hash.eval env = (Lang.encodeCont st.cont).hash := congrArg Ptr.hash hcont
  have hUnpackAdv : (activeVarEnv + activeLookupEnv).eval env = 0 ∨
      ((activeVarEnv + activeLookupEnv).eval env = 1 ∧ envPtr.tag.eval env = Tag.envCons ∧
        ∃ a b, (proj h).pairs[envPtr.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = envPtr.hash.eval env) := by
    cases hEnvEq : st.env with
    | nil =>
      have henv0 : envIsCons.eval env = 0 := by
        rw [henvIsCons, henvTag, hEnvEq]
        simp [Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
      left
      simp [Lin.eval_add, hactiveVarEnv, hactiveLookupEnv, hlookupOk, henv0]
    | cons v vs =>
      have henv1 : envIsCons.eval env = 1 := by
        rw [henvIsCons, henvTag, hEnvEq]; simp [Lang.encodeEnv]
      rcases hact with ⟨hvar1, hlk0, _⟩ | ⟨hvar0, hlk1, _⟩
      · right
        refine ⟨by simp [Lin.eval_add, hactiveVarEnv, hactiveLookupEnv, hvar1, hlk0, henv1],
          by rw [henvTag, hEnvEq]; rfl, Lang.encodeVal v, Lang.encodeEnv vs, ?_, ?_⟩
        · rw [henvHash, hEnvEq]; exact hstore.1 v vs hEnvEq
        · rw [henvHash, hEnvEq]; rfl
      · by_cases hlkOk1 : lookupOk.eval env = 1
        · right
          refine ⟨by simp [Lin.eval_add, hactiveVarEnv, hactiveLookupEnv, hvar0, hlk1, hlkOk1],
            by rw [henvTag, hEnvEq]; rfl, Lang.encodeVal v, Lang.encodeEnv vs, ?_, ?_⟩
          · rw [henvHash, hEnvEq]; exact hstore.1 v vs hEnvEq
          · rw [henvHash, hEnvEq]; rfl
        · left
          simp [Lin.eval_add, hactiveVarEnv, hactiveLookupEnv, hvar0, hlkOk1]
  refine bind_condUnconsPair_honest (P := P) proj Tag.envCons hh hUnpackAdv
    fun headRest _ hheadRestOut hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (envPtr, cont))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun lkContH _ hlkContH hh => ?_
  refine bind_honest_constraints_step (P := P)
    (x := (idxIsZero, headRest.1, ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun varCtrl _ hvarCtrl hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (idxIsZero, envPtr, headRest.2))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun varEnv _ hvarEnv hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (idxIsZero, cont, ⟨.const Tag.lookupCont, lkContH⟩))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun varCont _ hvarCont hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (activeLookupEnv, idxIsZero))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hactiveLookupEnvBool, hidxIsZeroBool⟩ trivial
    fun activeLkCont _ hactiveLkCont hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveLkCont
  have hContAdv : activeLkCont.eval env = 0 ∨
      (activeLkCont.eval env = 1 ∧ cont.tag.eval env = Tag.lookupCont ∧
        ∃ a b, (proj h).pairs[cont.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = cont.hash.eval env) := by
    by_cases h1 : activeLkCont.eval env = 1
    · right
      have hactLkEnv1 : activeLookupEnv.eval env = 1 := by
        by_contra hne
        simp [hne] at hactiveLkCont
        exact one_ne_zero (h1.symm.trans hactiveLkCont)
      have hlkOk1 : lookupOk.eval env = 1 := by
        by_contra hne
        simp [hne] at hactiveLookupEnv
        exact one_ne_zero (hactLkEnv1.symm.trans hactiveLookupEnv)
      have hcont1 : contIsLookup.eval env = 1 := by
        by_contra hne
        simp [hne] at hlookupOk
        exact one_ne_zero (hlkOk1.symm.trans hlookupOk)
      have hcontTagEq : cont.tag.eval env = Tag.lookupCont := by
        by_contra hne
        simp [hne] at hcontIsLookup
        exact one_ne_zero (hcont1.symm.trans hcontIsLookup)
      have hkEq : Lang.encodeCont st.cont = ⟨Tag.lookupCont, (Lang.encodeCont st.cont).hash⟩ := by
        cases h' : Lang.encodeCont st.cont with
        | mk t hh' =>
          rw [h'] at hcontTag
          simp only at hcontTag
          rw [← hcontTag, hcontTagEq]
      obtain ⟨savedEnv, origCont, hkLk, _⟩ := encodeCont_eq_lookup hkEq
      refine ⟨h1, hcontTagEq, Lang.encodeEnv savedEnv, Lang.encodeCont origCont, ?_, ?_⟩
      · rw [hcontHash, hkLk]; exact hstore.2 savedEnv origCont hkLk
      · rw [hcontHash, hkLk]; rfl
    · left
      have hb : IsBool (activeLkCont.eval env) := by rw [hactiveLkCont]; exact IsBool.ite _
      exact hb.resolve_right h1
  refine bind_condUnconsPair_honest (P := P) proj Tag.lookupCont hh hContAdv
    fun savedOrig _ hsavedOrigOut hh => ?_
  refine bind_honest_constraints_step (P := P)
    (x := (idxIsZero, headRest.1, ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun lkCtrl _ hlkCtrl hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (idxIsZero, savedOrig.1, headRest.2))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun lkEnv _ hlkEnv hh => ?_
  rw [Circuit.honest_bind_eq] at hh
  have ⟨hcLast, hlkCont⟩ := selectPtr_implements (H := H) |>.ofHonest
    (x := (idxIsZero, savedOrig.2, cont)) hidxIsZeroBool trivial hh.1
  simp only [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, constraintsHold_nil, and_true,
    Circuit.output_bind_eq, Circuit.output_pure]
  refine ⟨hcLast, ?_⟩
  simp only [poseidonHashPtrsCompactSpec, selectPtrSpec, evalShape_both, evalShape_single,
    evalShape_ptr, Lin.eval_const, Lin.eval_sub, Lin.eval_one]
    at hlkContH hvarCtrl hvarEnv hvarCont hlkCtrl hlkEnv hlkCont
  simp only [P, evalShape_both, evalShape_stepOut, evalShape_ptr, Lin.eval_sub, Lin.eval_one]
  cases st with
  | mk sCtrl sEnv sCont =>
    simp only at hwf hcont_ne hctrl henv hcont hact hstore hctrlHash henvTag henvHash hcontTag hcontHash
    rcases hact with ⟨hvar1, hlk0, htagVar⟩ | ⟨hvar0, hlk1, htagLk⟩
    · have hne_lk : (Lang.encodeControl sCtrl).tag ≠ Tag.lookupCtrl := by
        rw [htagVar]; intro h'; have := congrArg VestaFp.toNat h'; simp at this
      obtain ⟨e, rfl⟩ := encodeControl_eq_expr_of_ne_lookup hne_lk
      have he_eq : Lang.encodeExpr e = ⟨Tag.var, (Lang.encodeExpr e).hash⟩ := by
        cases h' : Lang.encodeExpr e with
        | mk t hh' =>
          simp only [Lang.encodeControl, h'] at htagVar
          subst htagVar; rfl
      obtain ⟨idx, rfl, _⟩ := encodeExpr_eq_var he_eq
      have hidx_lt : idx < Pasta.q := hwf.1
      simp only [hvar1, ↓reduceIte]
      cases sEnv with
      | nil =>
        have henv0 : envIsCons.eval env = 0 := by
          rw [henvIsCons, henvTag]
          simp [Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
        exact ⟨Lang.State.errorState,
          by rw [cek_step_var co idx [] sCont hcont_ne]; cases idx <;> rfl,
          by simp [stepOutMatchesState, henv0, IsBool]⟩
      | cons v vs =>
        have henv1 : envIsCons.eval env = 1 := by
          rw [henvIsCons, henvTag]; simp [Lang.encodeEnv]
        have hactUnpack : (activeVarEnv + activeLookupEnv).eval env = 1 := by
          simp [Lin.eval_add, hactiveVarEnv, hactiveLookupEnv, hvar1, hlk0, henv1]
        have hpreEnv : (proj h).pairs[envPtr.hash.eval env]? =
            some (Lang.encodeVal v, Lang.encodeEnv vs) := by
          rw [henvHash]; exact hstore.1 v vs rfl
        have ⟨hhead_eq, hrest_eq⟩ := hheadRestOut (Lang.encodeVal v) (Lang.encodeEnv vs)
          hactUnpack hpreEnv
        cases idx with
        | zero =>
          have hz1 : idxIsZero.eval env = 1 := by
            rw [hidxIsZero, hctrlHash]
            simp [Lang.encodeControl, Lang.encodeExpr, vestaFp_ofNat_zero]
          refine ⟨⟨.expr (.val v), v :: vs, sCont⟩,
            by rw [cek_step_var co 0 (v :: vs) sCont hcont_ne],
            by simp [henv1, IsBool], ?_⟩
          simp only [henv1, sub_self, zero_ne_one, ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · simpa [hvarCtrl, hz1, evalShape_ptr, Lang.encodeControl, Lang.encodeExpr] using hhead_eq
          · simpa [hvarEnv, hz1, evalShape_ptr] using henv
          · simpa [hvarCont, hz1, evalShape_ptr] using hcont
        | succ idx' =>
          have hz0 : idxIsZero.eval env = 0 := by
            rw [hidxIsZero, hctrlHash]
            simp [Lang.encodeControl, Lang.encodeExpr, vestaFp_ofNat_succ_ne_zero hidx_lt]
          refine ⟨⟨.lookup idx', vs, .lookup (v :: vs) sCont⟩,
            by rw [cek_step_var co (idx' + 1) (v :: vs) sCont hcont_ne],
            by simp [henv1, IsBool], ?_⟩
          simp only [henv1, sub_self, zero_ne_one, ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · rw [hvarCtrl, hz0]
            simp only [zero_ne_one, ↓reduceIte, hctrlHash, Lang.encodeControl, Lang.encodeExpr,
              vestaFp_ofNat_succ_sub_one]
          · simpa [hvarEnv, hz0, evalShape_ptr] using hrest_eq
          · rw [hvarCont, hz0]
            simp only [zero_ne_one, ↓reduceIte, hlkContH, Lang.encodeCont, Lang.hashPair]
            have he' : (⟨envPtr.tag.eval env, envPtr.hash.eval env⟩ : Ptr VestaFp) =
                Lang.encodeEnv (v :: vs) := henv
            have hk' : (⟨cont.tag.eval env, cont.hash.eval env⟩ : Ptr VestaFp) =
                Lang.encodeCont sCont := hcont
            rw [he', hk']
    · have hctrl_eq : Lang.encodeControl sCtrl = ⟨Tag.lookupCtrl, (Lang.encodeControl sCtrl).hash⟩ := by
        cases h' : Lang.encodeControl sCtrl with
        | mk t hh' =>
          rw [h'] at htagLk; simp only at htagLk; subst htagLk; rfl
      obtain ⟨idx, rfl, _⟩ := encodeControl_eq_lookup hctrl_eq
      have hidx_lt : idx < Pasta.q := hwf.1
      simp only [hvar0, zero_ne_one, ↓reduceIte]
      by_cases hkLk : ∃ savedEnv origCont, sCont = .lookup savedEnv origCont
      · obtain ⟨savedEnv, origCont, rfl⟩ := hkLk
        have hcont1 : contIsLookup.eval env = 1 := by
          rw [hcontIsLookup, hcontTag]; simp [Lang.encodeCont]
        cases sEnv with
        | nil =>
          have henv0 : envIsCons.eval env = 0 := by
            rw [henvIsCons, henvTag]
            simp [Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
          have hlkOk0 : lookupOk.eval env = 0 := by simp [hlookupOk, henv0]
          exact ⟨Lang.State.errorState,
            by rw [cek_step_lookup co idx [] (.lookup savedEnv origCont) hcont_ne]; cases idx <;> rfl,
            by simp [stepOutMatchesState, hlkOk0, IsBool]⟩
        | cons v vs =>
          have henv1 : envIsCons.eval env = 1 := by
            rw [henvIsCons, henvTag]; simp [Lang.encodeEnv]
          have hlkOk1 : lookupOk.eval env = 1 := by simp [hlookupOk, hcont1, henv1]
          have hactLkEnv1 : activeLookupEnv.eval env = 1 := by
            simp [hactiveLookupEnv, hlk1, hlkOk1]
          have hactUnpack : (activeVarEnv + activeLookupEnv).eval env = 1 := by
            simp [Lin.eval_add, hactiveVarEnv, hvar0, hactLkEnv1]
          have hpreEnv : (proj h).pairs[envPtr.hash.eval env]? =
              some (Lang.encodeVal v, Lang.encodeEnv vs) := by
            rw [henvHash]; exact hstore.1 v vs rfl
          have ⟨hhead_eq, hrest_eq⟩ := hheadRestOut (Lang.encodeVal v) (Lang.encodeEnv vs)
            hactUnpack hpreEnv
          cases idx with
          | zero =>
            have hz1 : idxIsZero.eval env = 1 := by
              rw [hidxIsZero, hctrlHash]; simp [Lang.encodeControl, vestaFp_ofNat_zero]
            have hactLkCont1 : activeLkCont.eval env = 1 := by
              simp [hactiveLkCont, hactLkEnv1, hz1]
            have hpreCont : (proj h).pairs[cont.hash.eval env]? =
                some (Lang.encodeEnv savedEnv, Lang.encodeCont origCont) := by
              rw [hcontHash]; exact hstore.2 savedEnv origCont rfl
            have ⟨hsaved_eq, horig_eq⟩ := hsavedOrigOut (Lang.encodeEnv savedEnv)
              (Lang.encodeCont origCont) hactLkCont1 hpreCont
            refine ⟨⟨.expr (.val v), savedEnv, origCont⟩,
              by rw [cek_step_lookup co 0 (v :: vs) (.lookup savedEnv origCont) hcont_ne],
              by simp [hlkOk1, IsBool], ?_⟩
            simp only [hlkOk1, sub_self, zero_ne_one, ↓reduceIte]
            refine ⟨?_, ?_, ?_⟩
            · simpa [hlkCtrl, hz1, evalShape_ptr, Lang.encodeControl, Lang.encodeExpr] using
                hhead_eq
            · simpa [hlkEnv, hz1, evalShape_ptr] using hsaved_eq
            · simpa [hlkCont, hz1, evalShape_ptr] using horig_eq
          | succ idx' =>
            have hz0 : idxIsZero.eval env = 0 := by
              rw [hidxIsZero, hctrlHash]
              simp [Lang.encodeControl, vestaFp_ofNat_succ_ne_zero hidx_lt]
            refine ⟨⟨.lookup idx', vs, .lookup savedEnv origCont⟩,
              by rw [cek_step_lookup co (idx' + 1) (v :: vs) (.lookup savedEnv origCont) hcont_ne],
              by simp [hlkOk1, IsBool], ?_⟩
            simp only [hlkOk1, sub_self, zero_ne_one, ↓reduceIte]
            refine ⟨?_, ?_, ?_⟩
            · rw [hlkCtrl, hz0]
              simp only [zero_ne_one, ↓reduceIte, hctrlHash, Lang.encodeControl,
                vestaFp_ofNat_succ_sub_one]
            · simpa [hlkEnv, hz0, evalShape_ptr] using hrest_eq
            · simpa [hlkCont, hz0, evalShape_ptr] using hcont
      · have hnotLk : ∀ s o, sCont ≠ .lookup s o := fun s o h' => hkLk ⟨s, o, h'⟩
        have hcont0 : contIsLookup.eval env = 0 := by
          rw [hcontIsLookup, hcontTag]
          simp [encodeCont_tag_ne_lookupCont hnotLk]
        have hlkOk0 : lookupOk.eval env = 0 := by simp [hlookupOk, hcont0]
        refine ⟨Lang.State.errorState, ?_, by simp [stepOutMatchesState, hlkOk0, IsBool]⟩
        rw [cek_step_lookup co idx sEnv sCont hcont_ne]
        cases sCont with
        | lookup s o => exact absurd rfl (hnotLk s o)
        | _ => rfl

/-- Unified completeness of `stepVarLookup`: succeeds both when inactive (`activeVar = 0 ∧
activeLookup = 0`, for any inputs and store) and when active on an encoded well-formed state with
ready pair preimages (producing the exact `CEK.step?` next state). -/
theorem stepVarLookup_complete (proj : H → Store) (n : Nat) (h : H) (env : Env VestaFp)
    (activeVar activeLookup : Lin VestaFp) (ctrl envPtr cont : Ptr (Lin VestaFp))
    (hcase :
      (activeVar.eval env = 0 ∧ activeLookup.eval env = 0) ∨
      ∃ (st : Lang.State),
        State.WellFormed st ∧ (st.cont ≠ .terminal ∧ st.cont ≠ .error) ∧
        evalShape (In := Ptr) env ctrl = Lang.encodeControl st.control ∧
        evalShape (In := Ptr) env envPtr = Lang.encodeEnv st.env ∧
        evalShape (In := Ptr) env cont = Lang.encodeCont st.cont ∧
        ((activeVar.eval env = 1 ∧ activeLookup.eval env = 0 ∧
            (Lang.encodeControl st.control).tag = Tag.var) ∨
         (activeVar.eval env = 0 ∧ activeLookup.eval env = 1 ∧
            (Lang.encodeControl st.control).tag = Tag.lookupCtrl)) ∧
        VarLookupStoreReady (proj h) st)
    (hh : Honest h env n
      ((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).ops n)) :
    ConstraintsHold env
      ((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).ops n) := by
  rcases hcase with ⟨hvar0, hlk0⟩ | ⟨st, hwf, hne, hctrl, henv, hcont, hact, hstore⟩
  · exact stepVarLookup_complete_inactive proj n h env activeVar activeLookup ctrl envPtr cont
      hvar0 hlk0 hh
  · exact (stepVarLookup_complete_active proj n h env activeVar activeLookup ctrl envPtr cont
      (fun _ => none) st hwf hne hctrl henv hcont hact hstore hh).1

/-- Witness causality (`GadgetCausal`) for `stepVarLookup proj`. -/
theorem stepVarLookup_causal (proj : H → Store) :
    GadgetCausal (F := VestaFp) (H := H)
      (In := Both Pair (Triple Ptr Ptr Ptr)) (Out := Both StepOut StepOut)
      (fun inp => stepVarLookup proj inp.1.1 inp.1.2 inp.2.1 inp.2.2.1 inp.2.2.2) := by
  intro n ⟨⟨activeVar, activeLookup⟩, ⟨ctrl, envPtr, cont⟩⟩ hinp
  simp only [stepVarLookup, allWires_both, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at hinp ⊢
  obtain ⟨⟨hav, hal⟩, ⟨hctrl, henv, hcont⟩⟩ := hinp
  let Qout : Nat → StepOut (Lin VestaFp) × StepOut (Lin VestaFp) → Prop := fun m out =>
    AllWires.all (T := Both StepOut StepOut) (Lin.auxBelow m) out
  refine causal_bind_lin (Q := Qout)
    (isEqual_causal (F := VestaFp) (H := H) n (envPtr.tag, .const Tag.envCons) ⟨henv.1, trivial⟩)
    fun m1 envIsCons h01 henvIsCons => ?_
  refine causal_bind_lin (Q := Qout)
    (isEqual_causal (F := VestaFp) (H := H) m1 (cont.tag, .const Tag.lookupCont)
      ⟨hcont.1.mono h01, trivial⟩)
    fun m2 contIsLookup h12 hcontIsLookup => ?_
  have h02 : n ≤ m2 := Nat.le_trans h01 h12
  refine causal_bind_lin (Q := Qout)
    (isZero_causal (F := VestaFp) (H := H) m2 ctrl.hash (hctrl.2.mono h02))
    fun m3 idxIsZero h23 hidxIsZero => ?_
  have h03 : n ≤ m3 := Nat.le_trans h02 h23
  have h13 : m1 ≤ m3 := Nat.le_trans h12 h23
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m3 (contIsLookup, envIsCons)
      ⟨hcontIsLookup.mono h23, henvIsCons.mono h13⟩)
    fun m4 lookupOk h34 hlookupOk => ?_
  have h04 : n ≤ m4 := Nat.le_trans h03 h34
  have h14 : m1 ≤ m4 := Nat.le_trans h13 h34
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m4 (activeVar, envIsCons)
      ⟨hav.mono h04, henvIsCons.mono h14⟩)
    fun m5 activeVarEnv h45 hactiveVarEnv => ?_
  have h05 : n ≤ m5 := Nat.le_trans h04 h45
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m5 (activeLookup, lookupOk)
      ⟨hal.mono h05, hlookupOk.mono h45⟩)
    fun m6 activeLookupEnv h56 hactiveLookupEnv => ?_
  have h06 : n ≤ m6 := Nat.le_trans h05 h56
  refine causal_bind_ptr_pair (Q := Qout)
    (condUnconsPair_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.envCons m6
      (activeVarEnv + activeLookupEnv, envPtr)
      ⟨⟨hactiveVarEnv.mono h56, hactiveLookupEnv⟩, ptr_auxBelow_mono henv h06⟩)
    fun m7 headRest h67 hheadRest => ?_
  have h07 : n ≤ m7 := Nat.le_trans h06 h67
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m7 (envPtr, cont)
      ⟨ptr_auxBelow_mono henv h07, ptr_auxBelow_mono hcont h07⟩)
    fun m8 lkContH h78 hlkContH => ?_
  have h08 : n ≤ m8 := Nat.le_trans h07 h78
  have h38 : m3 ≤ m8 := Nat.le_trans h34 (Nat.le_trans h45 (Nat.le_trans h56 (Nat.le_trans h67 h78)))
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m8
      (idxIsZero, headRest.1, ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩)
      ⟨hidxIsZero.mono h38, ptr_auxBelow_mono hheadRest.1 h78, ⟨trivial, ⟨hctrl.2.mono h08, trivial⟩⟩⟩)
    fun m9 varCtrl h89 hvarCtrl => ?_
  have h09 : n ≤ m9 := Nat.le_trans h08 h89
  have h39 : m3 ≤ m9 := Nat.le_trans h38 h89
  have h79 : m7 ≤ m9 := Nat.le_trans h78 h89
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m9 (idxIsZero, envPtr, headRest.2)
      ⟨hidxIsZero.mono h39, ptr_auxBelow_mono henv h09, ptr_auxBelow_mono hheadRest.2 h79⟩)
    fun m10 varEnv h910 hvarEnv => ?_
  have h010 : n ≤ m10 := Nat.le_trans h09 h910
  have h310 : m3 ≤ m10 := Nat.le_trans h39 h910
  have h810 : m8 ≤ m10 := Nat.le_trans h89 h910
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m10 (idxIsZero, cont, ⟨.const Tag.lookupCont, lkContH⟩)
      ⟨hidxIsZero.mono h310, ptr_auxBelow_mono hcont h010, ⟨trivial, hlkContH.mono h810⟩⟩)
    fun m11 varCont h1011 hvarCont => ?_
  have h311 : m3 ≤ m11 := Nat.le_trans h310 h1011
  have h611 : m6 ≤ m11 := Nat.le_trans h67 (Nat.le_trans h79 (Nat.le_trans h910 h1011))
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m11 (activeLookupEnv, idxIsZero)
      ⟨hactiveLookupEnv.mono h611, hidxIsZero.mono h311⟩)
    fun m12 activeLkCont h1112 hactiveLkCont => ?_
  have h012 : n ≤ m12 := Nat.le_trans h010 (Nat.le_trans h1011 h1112)
  refine causal_bind_ptr_pair (Q := Qout)
    (condUnconsPair_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.lookupCont m12
      (activeLkCont, cont) ⟨hactiveLkCont, ptr_auxBelow_mono hcont h012⟩)
    fun m13 savedOrig h1213 hsavedOrig => ?_
  have h013 : n ≤ m13 := Nat.le_trans h012 h1213
  have h313 : m3 ≤ m13 := Nat.le_trans h311 (Nat.le_trans h1112 h1213)
  have h713 : m7 ≤ m13 := Nat.le_trans h79 (Nat.le_trans h910 (Nat.le_trans h1011 (Nat.le_trans h1112 h1213)))
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m13
      (idxIsZero, headRest.1, ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩)
      ⟨hidxIsZero.mono h313, ptr_auxBelow_mono hheadRest.1 h713, ⟨trivial, ⟨hctrl.2.mono h013, trivial⟩⟩⟩)
    fun m14 lkCtrl h1314 hlkCtrl => ?_
  have h314 : m3 ≤ m14 := Nat.le_trans h313 h1314
  have h714 : m7 ≤ m14 := Nat.le_trans h713 h1314
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m14 (idxIsZero, savedOrig.1, headRest.2)
      ⟨hidxIsZero.mono h314, ptr_auxBelow_mono hsavedOrig.1 h1314, ptr_auxBelow_mono hheadRest.2 h714⟩)
    fun m15 lkEnv h1415 hlkEnv => ?_
  have h015 : n ≤ m15 := Nat.le_trans h013 (Nat.le_trans h1314 h1415)
  have h315 : m3 ≤ m15 := Nat.le_trans h314 h1415
  have h1315 : m13 ≤ m15 := Nat.le_trans h1314 h1415
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m15 (idxIsZero, savedOrig.2, cont)
      ⟨hidxIsZero.mono h315, ptr_auxBelow_mono hsavedOrig.2 h1315, ptr_auxBelow_mono hcont h015⟩)
    fun m16 lkCont h1516 hlkCont => ?_
  have h916 : m9 ≤ m16 := Nat.le_trans h910 (Nat.le_trans h1011 (Nat.le_trans h1112
    (Nat.le_trans h1213 (Nat.le_trans h1315 h1516))))
  have h1016 : m10 ≤ m16 := Nat.le_trans h1011 (Nat.le_trans h1112
    (Nat.le_trans h1213 (Nat.le_trans h1315 h1516)))
  have h1116 : m11 ≤ m16 := Nat.le_trans h1112 (Nat.le_trans h1213 (Nat.le_trans h1315 h1516))
  have h116 : m1 ≤ m16 := Nat.le_trans h14 (Nat.le_trans h45 (Nat.le_trans h56
    (Nat.le_trans h67 (Nat.le_trans h79 h916))))
  have h416 : m4 ≤ m16 := Nat.le_trans h45 (Nat.le_trans h56 (Nat.le_trans h67 (Nat.le_trans h79 h916)))
  have h1416 : m14 ≤ m16 := Nat.le_trans h1415 h1516
  refine ⟨by simp, ?_⟩
  simp only [Qout, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, allWires_both,
    allWires_stepOut, Lin.auxBelow_sub, Lin.auxBelow_one, true_and]
  exact ⟨⟨ptr_auxBelow_mono hvarCtrl h916, ptr_auxBelow_mono hvarEnv h1016,
      ptr_auxBelow_mono hvarCont h1116, henvIsCons.mono h116⟩,
    ⟨ptr_auxBelow_mono hlkCtrl h1416, ptr_auxBelow_mono hlkEnv h1516,
      hlkCont, hlookupOk.mono h416⟩⟩

end StepVarLookupProofs

/-! ## `stepCompoundExpr` Verification (Rule 5) -/

section StepCompoundExprProofs

variable {H : Type}

/-- Soundness of `stepCompoundExpr` for CEK rule 5 (all 7 compound expressions):
if `stepCompoundExpr` is satisfied on an encoded non-stutter state `st` with `st.control = .expr e`
and `CompoundSelActive` matching `e`, then either `PoseidonCollision` holds or the matching
`StepOut` has `isErr = 0` and matches `CEK.step? co st` (for any commitment oracle `co`). -/
theorem stepCompoundExpr_sound (proj : H → Store) (n : Nat) (env : Env VestaFp)
    (activeLam activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp)
    (ctrl envPtr cont : Ptr (Lin VestaFp))
    (co : Lang.CommOracle) (st : Lang.State) (e : Lang.Expr)
    (hctrl_e : st.control = .expr e)
    (hcont_ne : st.cont ≠ .terminal ∧ st.cont ≠ .error)
    (hctrl : evalShape (In := Ptr) env ctrl = Lang.encodeControl st.control)
    (henv : evalShape (In := Ptr) env envPtr = Lang.encodeEnv st.env)
    (hcont : evalShape (In := Ptr) env cont = Lang.encodeCont st.cont)
    (hsel : CompoundSelActive
      (activeLam.eval env) (activeLetrec.eval env) (activeApp.eval env) (activeLet.eval env)
      (activeIf.eval env) (activeUnop.eval env) (activeBinop.eval env) e)
    (hc : ConstraintsHold env
      ((stepCompoundExpr proj activeLam activeLetrec activeApp activeLet activeIf activeUnop
        activeBinop ctrl envPtr cont).ops n)) :
    PoseidonCollision ∨
      ∃ st', Lang.CEK.step? co st = some st' ∧
        (let out := compoundOutForExpr (evalShape (In := CompoundOuts) env
          ((stepCompoundExpr proj activeLam activeLetrec activeApp activeLet activeIf activeUnop
            activeBinop ctrl envPtr cont).output n)) e
         out.isErr = 0 ∧ stepOutMatchesState out st') := by
  dsimp only [stepCompoundExpr] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let P : CompoundOuts (Lin VestaFp) → Prop := fun res =>
    PoseidonCollision ∨
      ∃ st', Lang.CEK.step? co st = some st' ∧
        (let out := compoundOutForExpr (evalShape (In := CompoundOuts) env res) e
         out.isErr = 0 ∧ stepOutMatchesState out st')
  -- lam
  refine bind_sound_step (P := P) (x := (activeLam, ctrl))
    (condUnconsPair_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.lam) hc trivial
    fun lamPair _ hlamPair hc => ?_
  refine bind_sound_step (P := P) (x := (lamPair.1, envPtr))
    (poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params) hc trivial
    fun closH _ hclosH hc => ?_
  -- letrec
  refine bind_sound_step (P := P) (x := (activeLetrec, ctrl))
    (condUnconsPair_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.letrec) hc trivial
    fun lrPair _ hlrPair hc => ?_
  refine bind_sound_step (P := P) (x := (lrPair.1, envPtr))
    (poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params) hc trivial
    fun rvH _ hrvH hc => ?_
  refine bind_sound_step (P := P) (x := (⟨.const Tag.recClosure, rvH⟩, envPtr))
    (poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params) hc trivial
    fun lrEnvH _ hlrEnvH hc => ?_
  -- app
  refine bind_sound_step (P := P) (x := (activeApp, ctrl))
    (condUnconsPair_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.app) hc trivial
    fun appPair _ happPair hc => ?_
  refine bind_sound_step (P := P) (x := (appPair.2, envPtr))
    (poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params) hc trivial
    fun pArgEnvH _ hpArgEnvH hc => ?_
  refine bind_sound_step (P := P) (x := (⟨.const Tag.pair, pArgEnvH⟩, cont))
    (poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params) hc trivial
    fun argKH _ hargKH hc => ?_
  -- let_
  refine bind_sound_step (P := P) (x := (activeLet, ctrl))
    (condUnconsPair_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.let_) hc trivial
    fun letPair _ hletPair hc => ?_
  refine bind_sound_step (P := P) (x := (letPair.2, envPtr))
    (poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params) hc trivial
    fun pBodyEnvH _ hpBodyEnvH hc => ?_
  refine bind_sound_step (P := P) (x := (⟨.const Tag.pair, pBodyEnvH⟩, cont))
    (poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params) hc trivial
    fun letKH _ hletKH hc => ?_
  -- ifExpr
  refine bind_sound_step (P := P) (x := (activeIf, ctrl))
    (condUnconsPair_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.ifExpr) hc trivial
    fun ifPair _ hifPair hc => ?_
  refine bind_sound_step (P := P) (x := (ifPair.2, envPtr))
    (poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params) hc trivial
    fun pBEnvH _ hpBEnvH hc => ?_
  refine bind_sound_step (P := P) (x := (⟨.const Tag.pair, pBEnvH⟩, cont))
    (poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params) hc trivial
    fun ifKH _ hifKH hc => ?_
  -- unopExpr
  refine bind_sound_step (P := P) (x := (activeUnop, ctrl))
    (condUnconsPair_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.unopExpr) hc trivial
    fun uPair _ huPair hc => ?_
  refine bind_sound_step (P := P) (x := (uPair.1, cont))
    (poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params) hc trivial
    fun unopKH _ hunopKH hc => ?_
  -- binopExpr
  refine bind_sound_step (P := P) (x := (activeBinop, ctrl))
    (condUnconsPair_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.binopExpr) hc trivial
    fun bPair _ hbPair hc => ?_
  refine bind_sound_step (P := P) (x := (activeBinop, bPair.2))
    (condUnconsPair_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.pair) hc trivial
    fun bArgsPair _ hbArgsPair hc => ?_
  refine bind_sound_step (P := P) (x := (bPair.1, bArgsPair.2))
    (poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params) hc trivial
    fun pOpA2H _ hpOpA2H hc => ?_
  refine bind_sound_step (P := P) (x := (envPtr, cont))
    (poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params) hc trivial
    fun pEnvKH _ hpEnvKH hc => ?_
  have hb1KH := poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params _ env
    (⟨.const Tag.pair, pOpA2H⟩, ⟨.const Tag.pair, pEnvKH⟩) trivial
    (by simpa [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, constraintsHold_nil] using hc)
  simp only [condUnconsPairSpec, poseidonHashPtrsCompactSpec, evalShape_both, evalShape_single,
    evalShape_ptr, Lin.eval_const]
    at hlamPair hclosH hlrPair hrvH hlrEnvH happPair hpArgEnvH hargKH hletPair hpBodyEnvH hletKH
      hifPair hpBEnvH hifKH huPair hunopKH hbPair hbArgsPair hpOpA2H hpEnvKH hb1KH
  have hctrlHash : ctrl.hash.eval env = (Lang.encodeExpr e).hash := by
    have hh : ctrl.hash.eval env = (Lang.encodeControl st.control).hash := congrArg Ptr.hash hctrl
    rw [hh, hctrl_e]; rfl
  have henv' : (⟨envPtr.tag.eval env, envPtr.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeEnv st.env :=
    henv
  have hcont' : (⟨cont.tag.eval env, cont.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeCont st.cont :=
    hcont
  simp only [P, Circuit.output_bind_eq, Circuit.output_pure, evalShape_compoundOuts,
    evalShape_stepOut, evalShape_ptr, Lin.eval_zero, Lin.eval_const]
  cases st with
  | mk sCtrl sEnv sCont =>
    simp only at hctrl_e hcont_ne henv' hcont'
    subst hctrl_e
    have hstep_ne : ∀ (f : Lang.Expr → Option Lang.State) st',
        (match sCont with | .terminal | .error => some ⟨.expr e, sEnv, sCont⟩ | _ => f e) =
          Lang.CEK.step? co ⟨.expr e, sEnv, sCont⟩ →
        f e = some st' → Lang.CEK.step? co ⟨.expr e, sEnv, sCont⟩ = some st' := by
      intro f st' hdef hf
      rw [← hdef]
      cases sCont with
      | terminal => exact absurd rfl hcont_ne.1
      | error => exact absurd rfl hcont_ne.2
      | _ => exact hf
    cases e with
    | val _ | var _ => simp [CompoundSelActive] at hsel
    | lam body =>
      have ⟨h1, _⟩ := hsel
      have ⟨_, hpair⟩ := hlamPair h1
      rw [hctrlHash] at hpair; simp only [Lang.encodeExpr] at hpair
      rcases hashPair_eq_imp_eq_or_collision hpair with ⟨hbody, _⟩ | hcol
      · refine Or.inr ⟨⟨.expr (.val (.closure body sEnv)), sEnv, sCont⟩, ?_, rfl,
          Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hclosH, hbody, henv', hcont',
            Lang.encodeControl, Lang.encodeExpr, Lang.encodeVal, Lang.hashPair, and_self]
      · exact Or.inl hcol
    | letrec fnBody body =>
      have ⟨_, h1, _⟩ := hsel
      have ⟨_, hpair⟩ := hlrPair h1
      rw [hctrlHash] at hpair; simp only [Lang.encodeExpr] at hpair
      rcases hashPair_eq_imp_eq_or_collision hpair with ⟨hfn, hbody⟩ | hcol
      · refine Or.inr ⟨⟨.expr body, .recClosure fnBody sEnv :: sEnv, sCont⟩, ?_, rfl,
          Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hlrEnvH, hrvH, hfn, hbody,
            henv', hcont', Lang.encodeControl, Lang.encodeEnv, Lang.encodeVal, Lang.hashPair,
            and_self]
      · exact Or.inl hcol
    | app fn arg =>
      have ⟨_, _, h1, _⟩ := hsel
      have ⟨_, hpair⟩ := happPair h1
      rw [hctrlHash] at hpair; simp only [Lang.encodeExpr] at hpair
      rcases hashPair_eq_imp_eq_or_collision hpair with ⟨hfn, harg⟩ | hcol
      · refine Or.inr ⟨⟨.expr fn, sEnv, .arg arg sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hargKH, hpArgEnvH, hfn, harg,
            henv', hcont', Lang.encodeControl, Lang.encodeCont, Lang.mkPair, Lang.hashPair,
            and_self]
      · exact Or.inl hcol
    | let_ rhs body =>
      have ⟨_, _, _, h1, _⟩ := hsel
      have ⟨_, hpair⟩ := hletPair h1
      rw [hctrlHash] at hpair; simp only [Lang.encodeExpr] at hpair
      rcases hashPair_eq_imp_eq_or_collision hpair with ⟨hrhs, hbody⟩ | hcol
      · refine Or.inr ⟨⟨.expr rhs, sEnv, .let_ body sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hletKH, hpBodyEnvH, hrhs,
            hbody, henv', hcont', Lang.encodeControl, Lang.encodeCont, Lang.mkPair, Lang.hashPair,
            and_self]
      · exact Or.inl hcol
    | if_ c t el =>
      have ⟨_, _, _, _, h1, _⟩ := hsel
      have ⟨_, hpair⟩ := hifPair h1
      rw [hctrlHash] at hpair; simp only [Lang.encodeExpr] at hpair
      rcases hashPair_eq_imp_eq_or_collision hpair with ⟨hcE, hbr⟩ | hcol
      · refine Or.inr ⟨⟨.expr c, sEnv, .if_ t el sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hifKH, hpBEnvH, hcE, hbr,
            henv', hcont', Lang.encodeControl, Lang.encodeCont, Lang.mkPair, Lang.hashPair,
            and_self]
      · exact Or.inl hcol
    | unop op arg =>
      have ⟨_, _, _, _, _, h1, _⟩ := hsel
      have ⟨_, hpair⟩ := huPair h1
      rw [hctrlHash] at hpair; simp only [Lang.encodeExpr] at hpair
      rcases hashPair_eq_imp_eq_or_collision hpair with ⟨hop, harg⟩ | hcol
      · refine Or.inr ⟨⟨.expr arg, sEnv, .unop op sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hunopKH, hop, harg, henv',
            hcont', Lang.encodeControl, Lang.encodeCont, Lang.hashPair, and_self]
      · exact Or.inl hcol
    | binop op a1 a2 =>
      have ⟨_, _, _, _, _, _, h1⟩ := hsel
      have ⟨_, hpair1⟩ := hbPair h1
      rw [hctrlHash] at hpair1; simp only [Lang.encodeExpr] at hpair1
      rcases hashPair_eq_imp_eq_or_collision hpair1 with ⟨hop, hbArgs⟩ | hcol
      · have ⟨_, hpair2⟩ := hbArgsPair h1
        have hbArgsHash : bPair.2.hash.eval env =
            Lang.hashPair (Lang.encodeExpr a1) (Lang.encodeExpr a2) := by
          have := congrArg Ptr.hash hbArgs
          simpa [Lang.mkPair] using this
        rw [hbArgsHash] at hpair2
        rcases hashPair_eq_imp_eq_or_collision hpair2 with ⟨ha1, ha2⟩ | hcol
        · refine Or.inr ⟨⟨.expr a1, sEnv, .binop1 op a2 sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
          · cases sCont with
            | terminal => exact absurd rfl hcont_ne.1
            | error => exact absurd rfl hcont_ne.2
            | _ => rfl
          · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hb1KH, hpOpA2H, hpEnvKH,
              hop, ha1, ha2, henv', hcont', Lang.encodeControl, Lang.encodeCont, Lang.mkPair,
              Lang.hashPair, and_self]
        · exact Or.inl hcol
      · exact Or.inl hcol

/-- Inactive-branch completeness of `stepCompoundExpr`: whenever all 7 selectors are `0`, an
honest witness ALWAYS satisfies all constraints, for arbitrary inputs and any `h : H`. -/
theorem stepCompoundExpr_complete_inactive (proj : H → Store) (n : Nat) (h : H) (env : Env VestaFp)
    (activeLam activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp)
    (ctrl envPtr cont : Ptr (Lin VestaFp))
    (h0 : activeLam.eval env = 0 ∧ activeLetrec.eval env = 0 ∧ activeApp.eval env = 0 ∧
          activeLet.eval env = 0 ∧ activeIf.eval env = 0 ∧ activeUnop.eval env = 0 ∧
          activeBinop.eval env = 0)
    (hh : Honest h env n
      ((stepCompoundExpr proj activeLam activeLetrec activeApp activeLet activeIf activeUnop
        activeBinop ctrl envPtr cont).ops n)) :
    ConstraintsHold env
      ((stepCompoundExpr proj activeLam activeLetrec activeApp activeLet activeIf activeUnop
        activeBinop ctrl envPtr cont).ops n) := by
  obtain ⟨hLam, hLr, hApp, hLet, hIf, hUnop, hBinop⟩ := h0
  dsimp only [stepCompoundExpr] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  -- lam
  refine bind_complete_step (x := (activeLam, ctrl))
    (condUnconsPair_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.lam) hh
    trivial (Or.inl hLam) fun lamPair _ _ hh => ?_
  refine bind_complete_step (x := (lamPair.1, envPtr))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun _ _ _ hh => ?_
  -- letrec
  refine bind_complete_step (x := (activeLetrec, ctrl))
    (condUnconsPair_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.letrec) hh
    trivial (Or.inl hLr) fun lrPair _ _ hh => ?_
  refine bind_complete_step (x := (lrPair.1, envPtr))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun rvH _ _ hh => ?_
  refine bind_complete_step (x := (⟨.const Tag.recClosure, rvH⟩, envPtr))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun _ _ _ hh => ?_
  -- app
  refine bind_complete_step (x := (activeApp, ctrl))
    (condUnconsPair_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.app) hh
    trivial (Or.inl hApp) fun appPair _ _ hh => ?_
  refine bind_complete_step (x := (appPair.2, envPtr))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun pArgEnvH _ _ hh => ?_
  refine bind_complete_step (x := (⟨.const Tag.pair, pArgEnvH⟩, cont))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun _ _ _ hh => ?_
  -- let_
  refine bind_complete_step (x := (activeLet, ctrl))
    (condUnconsPair_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.let_) hh
    trivial (Or.inl hLet) fun letPair _ _ hh => ?_
  refine bind_complete_step (x := (letPair.2, envPtr))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun pBodyEnvH _ _ hh => ?_
  refine bind_complete_step (x := (⟨.const Tag.pair, pBodyEnvH⟩, cont))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun _ _ _ hh => ?_
  -- ifExpr
  refine bind_complete_step (x := (activeIf, ctrl))
    (condUnconsPair_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.ifExpr) hh
    trivial (Or.inl hIf) fun ifPair _ _ hh => ?_
  refine bind_complete_step (x := (ifPair.2, envPtr))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun pBEnvH _ _ hh => ?_
  refine bind_complete_step (x := (⟨.const Tag.pair, pBEnvH⟩, cont))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun _ _ _ hh => ?_
  -- unopExpr
  refine bind_complete_step (x := (activeUnop, ctrl))
    (condUnconsPair_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.unopExpr) hh
    trivial (Or.inl hUnop) fun uPair _ _ hh => ?_
  refine bind_complete_step (x := (uPair.1, cont))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun _ _ _ hh => ?_
  -- binopExpr
  refine bind_complete_step (x := (activeBinop, ctrl))
    (condUnconsPair_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.binopExpr) hh
    trivial (Or.inl hBinop) fun bPair _ _ hh => ?_
  refine bind_complete_step (x := (activeBinop, bPair.2))
    (condUnconsPair_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.pair) hh
    trivial (Or.inl hBinop) fun bArgsPair _ _ hh => ?_
  refine bind_complete_step (x := (bPair.1, bArgsPair.2))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun pOpA2H _ _ hh => ?_
  refine bind_complete_step (x := (envPtr, cont))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun pEnvKH _ _ hh => ?_
  rw [Circuit.honest_bind_eq] at hh
  simp only [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, constraintsHold_nil, and_true]
  exact poseidonHashPtrsCompact_complete (F := VestaFp) (H := H) Lang.poseidonT5Params _ h env
    (⟨.const Tag.pair, pOpA2H⟩, ⟨.const Tag.pair, pEnvKH⟩) trivial trivial hh.1

/-- Active-branch completeness of `stepCompoundExpr`: when the matching compound selector is `1`
(and the other 6 are `0`) on an encoded non-stutter state `st` whose required pair preimages are
in `proj h`, an honest witness ALWAYS satisfies all constraints AND outputs the exact
`CEK.step? co st` next state with `isErr = 0`. -/
theorem stepCompoundExpr_complete_active (proj : H → Store) (n : Nat) (h : H) (env : Env VestaFp)
    (activeLam activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp)
    (ctrl envPtr cont : Ptr (Lin VestaFp))
    (co : Lang.CommOracle) (st : Lang.State) (e : Lang.Expr)
    (hctrl_e : st.control = .expr e)
    (hcont_ne : st.cont ≠ .terminal ∧ st.cont ≠ .error)
    (hctrl : evalShape (In := Ptr) env ctrl = Lang.encodeControl st.control)
    (henv : evalShape (In := Ptr) env envPtr = Lang.encodeEnv st.env)
    (hcont : evalShape (In := Ptr) env cont = Lang.encodeCont st.cont)
    (hsel : CompoundSelActive
      (activeLam.eval env) (activeLetrec.eval env) (activeApp.eval env) (activeLet.eval env)
      (activeIf.eval env) (activeUnop.eval env) (activeBinop.eval env) e)
    (hstore : CompoundStoreReady (proj h) e)
    (hh : Honest h env n
      ((stepCompoundExpr proj activeLam activeLetrec activeApp activeLet activeIf activeUnop
        activeBinop ctrl envPtr cont).ops n)) :
    ConstraintsHold env
      ((stepCompoundExpr proj activeLam activeLetrec activeApp activeLet activeIf activeUnop
        activeBinop ctrl envPtr cont).ops n) ∧
      ∃ st', Lang.CEK.step? co st = some st' ∧
        (let out := compoundOutForExpr (evalShape (In := CompoundOuts) env
          ((stepCompoundExpr proj activeLam activeLetrec activeApp activeLet activeIf activeUnop
            activeBinop ctrl envPtr cont).output n)) e
         out.isErr = 0 ∧ stepOutMatchesState out st') := by
  have hctrlTag : ctrl.tag.eval env = (Lang.encodeExpr e).tag := by
    have ht : ctrl.tag.eval env = (Lang.encodeControl st.control).tag := congrArg Ptr.tag hctrl
    rw [ht, hctrl_e]; rfl
  have hctrlHash : ctrl.hash.eval env = (Lang.encodeExpr e).hash := by
    have hh : ctrl.hash.eval env = (Lang.encodeControl st.control).hash := congrArg Ptr.hash hctrl
    rw [hh, hctrl_e]; rfl
  have henv' : (⟨envPtr.tag.eval env, envPtr.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeEnv st.env :=
    henv
  have hcont' : (⟨cont.tag.eval env, cont.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeCont st.cont :=
    hcont
  dsimp only [stepCompoundExpr] at hh ⊢
  simp only [honest_scope, constraintsHold_scope, output_scope] at hh ⊢
  let P : CompoundOuts (Lin VestaFp) → Prop := fun res =>
    ∃ st', Lang.CEK.step? co st = some st' ∧
      (let out := compoundOutForExpr (evalShape (In := CompoundOuts) env res) e
       out.isErr = 0 ∧ stepOutMatchesState out st')
  -- Helper advice proofs for each of the 7 top-level `condUnconsPair` calls
  have hLamAdv : activeLam.eval env = 0 ∨
      (activeLam.eval env = 1 ∧ ctrl.tag.eval env = Tag.lam ∧
        ∃ a b, (proj h).pairs[ctrl.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = ctrl.hash.eval env) := by
    cases e with
    | lam body =>
      right
      exact ⟨hsel.1, by rw [hctrlTag]; rfl, Lang.encodeExpr body, nilPtr,
        by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | val _ | var _ => simp [CompoundSelActive] at hsel
    | _ => exact Or.inl hsel.1
  have hLrAdv : activeLetrec.eval env = 0 ∨
      (activeLetrec.eval env = 1 ∧ ctrl.tag.eval env = Tag.letrec ∧
        ∃ a b, (proj h).pairs[ctrl.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = ctrl.hash.eval env) := by
    cases e with
    | letrec fnBody body =>
      right
      exact ⟨hsel.2.1, by rw [hctrlTag]; rfl, Lang.encodeExpr fnBody, Lang.encodeExpr body,
        by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | val _ | var _ => simp [CompoundSelActive] at hsel
    | _ => exact Or.inl hsel.2.1
  have hAppAdv : activeApp.eval env = 0 ∨
      (activeApp.eval env = 1 ∧ ctrl.tag.eval env = Tag.app ∧
        ∃ a b, (proj h).pairs[ctrl.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = ctrl.hash.eval env) := by
    cases e with
    | app fn arg =>
      right
      exact ⟨hsel.2.2.1, by rw [hctrlTag]; rfl, Lang.encodeExpr fn, Lang.encodeExpr arg,
        by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | val _ | var _ => simp [CompoundSelActive] at hsel
    | _ => exact Or.inl hsel.2.2.1
  have hLetAdv : activeLet.eval env = 0 ∨
      (activeLet.eval env = 1 ∧ ctrl.tag.eval env = Tag.let_ ∧
        ∃ a b, (proj h).pairs[ctrl.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = ctrl.hash.eval env) := by
    cases e with
    | let_ rhs body =>
      right
      exact ⟨hsel.2.2.2.1, by rw [hctrlTag]; rfl, Lang.encodeExpr rhs, Lang.encodeExpr body,
        by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | val _ | var _ => simp [CompoundSelActive] at hsel
    | _ => exact Or.inl hsel.2.2.2.1
  have hIfAdv : activeIf.eval env = 0 ∨
      (activeIf.eval env = 1 ∧ ctrl.tag.eval env = Tag.ifExpr ∧
        ∃ a b, (proj h).pairs[ctrl.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = ctrl.hash.eval env) := by
    cases e with
    | if_ c t el =>
      right
      exact ⟨hsel.2.2.2.2.1, by rw [hctrlTag]; rfl, Lang.encodeExpr c,
        Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr el),
        by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | val _ | var _ => simp [CompoundSelActive] at hsel
    | _ => exact Or.inl hsel.2.2.2.2.1
  have hUnopAdv : activeUnop.eval env = 0 ∨
      (activeUnop.eval env = 1 ∧ ctrl.tag.eval env = Tag.unopExpr ∧
        ∃ a b, (proj h).pairs[ctrl.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = ctrl.hash.eval env) := by
    cases e with
    | unop op arg =>
      right
      exact ⟨hsel.2.2.2.2.2.1, by rw [hctrlTag]; rfl, op1Ptr op, Lang.encodeExpr arg,
        by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | val _ | var _ => simp [CompoundSelActive] at hsel
    | _ => exact Or.inl hsel.2.2.2.2.2.1
  have hBinopAdv : activeBinop.eval env = 0 ∨
      (activeBinop.eval env = 1 ∧ ctrl.tag.eval env = Tag.binopExpr ∧
        ∃ a b, (proj h).pairs[ctrl.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = ctrl.hash.eval env) := by
    cases e with
    | binop op a1 a2 =>
      right
      exact ⟨hsel.2.2.2.2.2.2, by rw [hctrlTag]; rfl, op2Ptr op,
        Lang.mkPair (Lang.encodeExpr a1) (Lang.encodeExpr a2),
        by rw [hctrlHash]; exact hstore.1, by rw [hctrlHash]; rfl⟩
    | val _ | var _ => simp [CompoundSelActive] at hsel
    | _ => exact Or.inl hsel.2.2.2.2.2.2
  -- lam
  refine bind_condUnconsPair_honest (P := P) proj Tag.lam hh hLamAdv
    fun lamPair _ hlamOut hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (lamPair.1, envPtr))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun closH _ hclosH hh => ?_
  -- letrec
  refine bind_condUnconsPair_honest (P := P) proj Tag.letrec hh hLrAdv
    fun lrPair _ hlrOut hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (lrPair.1, envPtr))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun rvH _ hrvH hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (⟨.const Tag.recClosure, rvH⟩, envPtr))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun lrEnvH _ hlrEnvH hh => ?_
  -- app
  refine bind_condUnconsPair_honest (P := P) proj Tag.app hh hAppAdv
    fun appPair _ happOut hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (appPair.2, envPtr))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun pArgEnvH _ hpArgEnvH hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (⟨.const Tag.pair, pArgEnvH⟩, cont))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun argKH _ hargKH hh => ?_
  -- let_
  refine bind_condUnconsPair_honest (P := P) proj Tag.let_ hh hLetAdv
    fun letPair _ hletOut hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (letPair.2, envPtr))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun pBodyEnvH _ hpBodyEnvH hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (⟨.const Tag.pair, pBodyEnvH⟩, cont))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun letKH _ hletKH hh => ?_
  -- ifExpr
  refine bind_condUnconsPair_honest (P := P) proj Tag.ifExpr hh hIfAdv
    fun ifPair _ hifOut hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (ifPair.2, envPtr))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun pBEnvH _ hpBEnvH hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (⟨.const Tag.pair, pBEnvH⟩, cont))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun ifKH _ hifKH hh => ?_
  -- unopExpr
  refine bind_condUnconsPair_honest (P := P) proj Tag.unopExpr hh hUnopAdv
    fun uPair _ huOut hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (uPair.1, cont))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun unopKH _ hunopKH hh => ?_
  -- binopExpr
  refine bind_condUnconsPair_honest (P := P) proj Tag.binopExpr hh hBinopAdv
    fun bPair _ hbOut hh => ?_
  have hBinopArgsAdv : activeBinop.eval env = 0 ∨
      (activeBinop.eval env = 1 ∧ bPair.2.tag.eval env = Tag.pair ∧
        ∃ a b, (proj h).pairs[bPair.2.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = bPair.2.hash.eval env) := by
    cases e with
    | binop op a1 a2 =>
      right
      have h1 : activeBinop.eval env = 1 := hsel.2.2.2.2.2.2
      have hpre1 : (proj h).pairs[ctrl.hash.eval env]? =
          some (op2Ptr op, Lang.mkPair (Lang.encodeExpr a1) (Lang.encodeExpr a2)) := by
        rw [hctrlHash]; exact hstore.1
      have ⟨_, hbArgsEq⟩ := hbOut _ _ h1 hpre1
      have hbTag : bPair.2.tag.eval env = Tag.pair := by
        simpa [evalShape_ptr, Lang.mkPair] using congrArg Ptr.tag hbArgsEq
      have hbHash : bPair.2.hash.eval env =
          Lang.hashPair (Lang.encodeExpr a1) (Lang.encodeExpr a2) := by
        simpa [evalShape_ptr, Lang.mkPair] using congrArg Ptr.hash hbArgsEq
      exact ⟨h1, hbTag, Lang.encodeExpr a1, Lang.encodeExpr a2,
        by rw [hbHash]; exact hstore.2, hbHash.symm⟩
    | val _ | var _ => simp [CompoundSelActive] at hsel
    | _ => exact Or.inl hsel.2.2.2.2.2.2
  refine bind_condUnconsPair_honest (P := P) proj Tag.pair hh hBinopArgsAdv
    fun bArgsPair _ hbArgsOut hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (bPair.1, bArgsPair.2))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun pOpA2H _ hpOpA2H hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (envPtr, cont))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun pEnvKH _ hpEnvKH hh => ?_
  rw [Circuit.honest_bind_eq] at hh
  have ⟨hcLast, hb1KH⟩ := poseidonHashPtrsCompact_implements (F := VestaFp) (H := H)
    Lang.poseidonT5Params |>.ofHonest
    (x := (⟨.const Tag.pair, pOpA2H⟩, ⟨.const Tag.pair, pEnvKH⟩)) trivial trivial hh.1
  simp only [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, constraintsHold_nil, and_true,
    Circuit.output_bind_eq, Circuit.output_pure]
  refine ⟨hcLast, ?_⟩
  simp only [poseidonHashPtrsCompactSpec, evalShape_both, evalShape_single, evalShape_ptr,
    Lin.eval_const]
    at hclosH hrvH hlrEnvH hpArgEnvH hargKH hpBodyEnvH hletKH hpBEnvH hifKH hunopKH hpOpA2H hpEnvKH hb1KH
  simp only [P, evalShape_compoundOuts, evalShape_stepOut, evalShape_ptr, Lin.eval_zero,
    Lin.eval_const]
  cases st with
  | mk sCtrl sEnv sCont =>
    simp only at hctrl_e hcont_ne henv' hcont'
    subst hctrl_e
    cases e with
    | val _ | var _ => simp [CompoundSelActive] at hsel
    | lam body =>
      have ⟨hbody, _⟩ := hlamOut (Lang.encodeExpr body) nilPtr hsel.1
        (by rw [hctrlHash]; exact hstore)
      refine ⟨⟨.expr (.val (.closure body sEnv)), sEnv, sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
      · cases sCont with
        | terminal => exact absurd rfl hcont_ne.1
        | error => exact absurd rfl hcont_ne.2
        | _ => rfl
      · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hclosH, henv', hcont',
          Lang.encodeControl, Lang.encodeExpr, Lang.encodeVal, Lang.hashPair, and_true]
        rw [show (⟨lamPair.1.tag.eval env, lamPair.1.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr body from hbody]
    | letrec fnBody body =>
      have ⟨hfn, hbody⟩ := hlrOut (Lang.encodeExpr fnBody) (Lang.encodeExpr body) hsel.2.1
        (by rw [hctrlHash]; exact hstore)
      refine ⟨⟨.expr body, .recClosure fnBody sEnv :: sEnv, sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
      · cases sCont with
        | terminal => exact absurd rfl hcont_ne.1
        | error => exact absurd rfl hcont_ne.2
        | _ => rfl
      · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hlrEnvH, hrvH, henv', hcont',
          Lang.encodeControl, Lang.encodeEnv, Lang.encodeVal, Lang.hashPair, and_true]
        rw [show (⟨lrPair.1.tag.eval env, lrPair.1.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr fnBody from hfn]
        rw [show (⟨lrPair.2.tag.eval env, lrPair.2.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr body from hbody]
        exact ⟨rfl, rfl⟩
    | app fn arg =>
      have ⟨hfn, harg⟩ := happOut (Lang.encodeExpr fn) (Lang.encodeExpr arg) hsel.2.2.1
        (by rw [hctrlHash]; exact hstore)
      refine ⟨⟨.expr fn, sEnv, .arg arg sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
      · cases sCont with
        | terminal => exact absurd rfl hcont_ne.1
        | error => exact absurd rfl hcont_ne.2
        | _ => rfl
      · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hargKH, hpArgEnvH, henv', hcont',
          Lang.encodeControl, Lang.encodeCont, Lang.mkPair, Lang.hashPair, true_and]
        rw [show (⟨appPair.1.tag.eval env, appPair.1.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr fn from hfn]
        rw [show (⟨appPair.2.tag.eval env, appPair.2.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr arg from harg]
        exact ⟨rfl, rfl⟩
    | let_ rhs body =>
      have ⟨hrhs, hbody⟩ := hletOut (Lang.encodeExpr rhs) (Lang.encodeExpr body) hsel.2.2.2.1
        (by rw [hctrlHash]; exact hstore)
      refine ⟨⟨.expr rhs, sEnv, .let_ body sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
      · cases sCont with
        | terminal => exact absurd rfl hcont_ne.1
        | error => exact absurd rfl hcont_ne.2
        | _ => rfl
      · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hletKH, hpBodyEnvH, henv', hcont',
          Lang.encodeControl, Lang.encodeCont, Lang.mkPair, Lang.hashPair, true_and]
        rw [show (⟨letPair.1.tag.eval env, letPair.1.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr rhs from hrhs]
        rw [show (⟨letPair.2.tag.eval env, letPair.2.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr body from hbody]
        exact ⟨rfl, rfl⟩
    | if_ c t el =>
      have ⟨hcE, hbr⟩ := hifOut (Lang.encodeExpr c)
        (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr el)) hsel.2.2.2.2.1
        (by rw [hctrlHash]; exact hstore)
      refine ⟨⟨.expr c, sEnv, .if_ t el sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
      · cases sCont with
        | terminal => exact absurd rfl hcont_ne.1
        | error => exact absurd rfl hcont_ne.2
        | _ => rfl
      · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hifKH, hpBEnvH, henv', hcont',
          Lang.encodeControl, Lang.encodeCont, Lang.mkPair, Lang.hashPair, true_and]
        rw [show (⟨ifPair.1.tag.eval env, ifPair.1.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr c from hcE]
        rw [show (⟨ifPair.2.tag.eval env, ifPair.2.hash.eval env⟩ : Ptr VestaFp) =
          Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr el) from hbr]
        exact ⟨rfl, rfl⟩
    | unop op arg =>
      have ⟨hop, harg⟩ := huOut (op1Ptr op) (Lang.encodeExpr arg) hsel.2.2.2.2.2.1
        (by rw [hctrlHash]; exact hstore)
      refine ⟨⟨.expr arg, sEnv, .unop op sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
      · cases sCont with
        | terminal => exact absurd rfl hcont_ne.1
        | error => exact absurd rfl hcont_ne.2
        | _ => rfl
      · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hunopKH, henv', hcont',
          Lang.encodeControl, Lang.encodeCont, Lang.hashPair, true_and]
        rw [show (⟨uPair.1.tag.eval env, uPair.1.hash.eval env⟩ : Ptr VestaFp) =
          op1Ptr op from hop]
        rw [show (⟨uPair.2.tag.eval env, uPair.2.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr arg from harg]
        exact ⟨rfl, rfl⟩
    | binop op a1 a2 =>
      have h1 : activeBinop.eval env = 1 := hsel.2.2.2.2.2.2
      have ⟨hop, hbArgs⟩ := hbOut (op2Ptr op)
        (Lang.mkPair (Lang.encodeExpr a1) (Lang.encodeExpr a2)) h1
        (by rw [hctrlHash]; exact hstore.1)
      have hbHash : bPair.2.hash.eval env =
          Lang.hashPair (Lang.encodeExpr a1) (Lang.encodeExpr a2) := by
        simpa [evalShape_ptr, Lang.mkPair] using congrArg Ptr.hash hbArgs
      have ⟨ha1, ha2⟩ := hbArgsOut (Lang.encodeExpr a1) (Lang.encodeExpr a2) h1
        (by rw [hbHash]; exact hstore.2)
      refine ⟨⟨.expr a1, sEnv, .binop1 op a2 sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
      · cases sCont with
        | terminal => exact absurd rfl hcont_ne.1
        | error => exact absurd rfl hcont_ne.2
        | _ => rfl
      · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hb1KH, hpOpA2H, hpEnvKH, henv',
          hcont', Lang.encodeControl, Lang.encodeCont, Lang.mkPair, Lang.hashPair, true_and]
        rw [show (⟨bPair.1.tag.eval env, bPair.1.hash.eval env⟩ : Ptr VestaFp) =
          op2Ptr op from hop]
        rw [show (⟨bArgsPair.1.tag.eval env, bArgsPair.1.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr a1 from ha1]
        rw [show (⟨bArgsPair.2.tag.eval env, bArgsPair.2.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr a2 from ha2]
        exact ⟨rfl, rfl⟩

/-- Unified completeness of `stepCompoundExpr`: succeeds both when all 7 selectors are `0` (for
arbitrary inputs and store) and when the matching selector is `1` on an encoded non-stutter state
with ready pair preimages. -/
theorem stepCompoundExpr_complete (proj : H → Store) (n : Nat) (h : H) (env : Env VestaFp)
    (activeLam activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp)
    (ctrl envPtr cont : Ptr (Lin VestaFp))
    (hcase :
      (activeLam.eval env = 0 ∧ activeLetrec.eval env = 0 ∧ activeApp.eval env = 0 ∧
       activeLet.eval env = 0 ∧ activeIf.eval env = 0 ∧ activeUnop.eval env = 0 ∧
       activeBinop.eval env = 0) ∨
      ∃ (st : Lang.State) (e : Lang.Expr),
        st.control = .expr e ∧ (st.cont ≠ .terminal ∧ st.cont ≠ .error) ∧
        evalShape (In := Ptr) env ctrl = Lang.encodeControl st.control ∧
        evalShape (In := Ptr) env envPtr = Lang.encodeEnv st.env ∧
        evalShape (In := Ptr) env cont = Lang.encodeCont st.cont ∧
        CompoundSelActive
          (activeLam.eval env) (activeLetrec.eval env) (activeApp.eval env) (activeLet.eval env)
          (activeIf.eval env) (activeUnop.eval env) (activeBinop.eval env) e ∧
        CompoundStoreReady (proj h) e)
    (hh : Honest h env n
      ((stepCompoundExpr proj activeLam activeLetrec activeApp activeLet activeIf activeUnop
        activeBinop ctrl envPtr cont).ops n)) :
    ConstraintsHold env
      ((stepCompoundExpr proj activeLam activeLetrec activeApp activeLet activeIf activeUnop
        activeBinop ctrl envPtr cont).ops n) := by
  rcases hcase with h0 | ⟨st, e, hce, hne, hctrl, henv, hcont, hsel, hstore⟩
  · exact stepCompoundExpr_complete_inactive proj n h env activeLam activeLetrec activeApp
      activeLet activeIf activeUnop activeBinop ctrl envPtr cont h0 hh
  · exact (stepCompoundExpr_complete_active proj n h env activeLam activeLetrec activeApp
      activeLet activeIf activeUnop activeBinop ctrl envPtr cont (fun _ => none) st e hce hne
      hctrl henv hcont hsel hstore hh).1

/-- Witness causality (`GadgetCausal`) for `stepCompoundExpr proj`. -/
theorem stepCompoundExpr_causal (proj : H → Store) :
    GadgetCausal (F := VestaFp) (H := H)
      (In := Both (Vec 7) (Triple Ptr Ptr Ptr)) (Out := CompoundOuts)
      (fun inp => stepCompoundExpr proj
        inp.1[0] inp.1[1] inp.1[2] inp.1[3] inp.1[4] inp.1[5] inp.1[6]
        inp.2.1 inp.2.2.1 inp.2.2.2) := by
  intro n ⟨sels, ⟨ctrl, envPtr, cont⟩⟩ hinp
  simp only [stepCompoundExpr, allWires_both, allWires_vecOf, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at hinp ⊢
  obtain ⟨hsels, ⟨hctrl, henv, hcont⟩⟩ := hinp
  have hs0 : sels[0].auxBelow n := hsels 0 (by omega)
  have hs1 : sels[1].auxBelow n := hsels 1 (by omega)
  have hs2 : sels[2].auxBelow n := hsels 2 (by omega)
  have hs3 : sels[3].auxBelow n := hsels 3 (by omega)
  have hs4 : sels[4].auxBelow n := hsels 4 (by omega)
  have hs5 : sels[5].auxBelow n := hsels 5 (by omega)
  have hs6 : sels[6].auxBelow n := hsels 6 (by omega)
  let Qout : Nat → CompoundOuts (Lin VestaFp) → Prop := fun m out =>
    AllWires.all (T := CompoundOuts) (Lin.auxBelow m) out
  -- lam
  refine causal_bind_ptr_pair (Q := Qout)
    (condUnconsPair_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.lam n
      (sels[0], ctrl) ⟨hs0, hctrl⟩)
    fun m1 lamPair h01 hlamPair => ?_
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m1
      (lamPair.1, envPtr) ⟨hlamPair.1, ptr_auxBelow_mono henv h01⟩)
    fun m2 closH h12 hclosH => ?_
  have h02 : n ≤ m2 := Nat.le_trans h01 h12
  -- letrec
  refine causal_bind_ptr_pair (Q := Qout)
    (condUnconsPair_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.letrec m2
      (sels[1], ctrl) ⟨hs1.mono h02, ptr_auxBelow_mono hctrl h02⟩)
    fun m3 lrPair h23 hlrPair => ?_
  have h03 : n ≤ m3 := Nat.le_trans h02 h23
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m3
      (lrPair.1, envPtr) ⟨hlrPair.1, ptr_auxBelow_mono henv h03⟩)
    fun m4 rvH h34 hrvH => ?_
  have h04 : n ≤ m4 := Nat.le_trans h03 h34
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m4
      (⟨.const Tag.recClosure, rvH⟩, envPtr) ⟨⟨trivial, hrvH⟩, ptr_auxBelow_mono henv h04⟩)
    fun m5 lrEnvH h45 hlrEnvH => ?_
  have h05 : n ≤ m5 := Nat.le_trans h04 h45
  -- app
  refine causal_bind_ptr_pair (Q := Qout)
    (condUnconsPair_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.app m5
      (sels[2], ctrl) ⟨hs2.mono h05, ptr_auxBelow_mono hctrl h05⟩)
    fun m6 appPair h56 happPair => ?_
  have h06 : n ≤ m6 := Nat.le_trans h05 h56
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m6
      (appPair.2, envPtr) ⟨happPair.2, ptr_auxBelow_mono henv h06⟩)
    fun m7 pArgEnvH h67 hpArgEnvH => ?_
  have h07 : n ≤ m7 := Nat.le_trans h06 h67
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m7
      (⟨.const Tag.pair, pArgEnvH⟩, cont) ⟨⟨trivial, hpArgEnvH⟩, ptr_auxBelow_mono hcont h07⟩)
    fun m8 argKH h78 hargKH => ?_
  have h08 : n ≤ m8 := Nat.le_trans h07 h78
  -- let_
  refine causal_bind_ptr_pair (Q := Qout)
    (condUnconsPair_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.let_ m8
      (sels[3], ctrl) ⟨hs3.mono h08, ptr_auxBelow_mono hctrl h08⟩)
    fun m9 letPair h89 hletPair => ?_
  have h09 : n ≤ m9 := Nat.le_trans h08 h89
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m9
      (letPair.2, envPtr) ⟨hletPair.2, ptr_auxBelow_mono henv h09⟩)
    fun m10 pBodyEnvH h910 hpBodyEnvH => ?_
  have h010 : n ≤ m10 := Nat.le_trans h09 h910
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m10
      (⟨.const Tag.pair, pBodyEnvH⟩, cont) ⟨⟨trivial, hpBodyEnvH⟩, ptr_auxBelow_mono hcont h010⟩)
    fun m11 letKH h1011 hletKH => ?_
  have h011 : n ≤ m11 := Nat.le_trans h010 h1011
  -- ifExpr
  refine causal_bind_ptr_pair (Q := Qout)
    (condUnconsPair_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.ifExpr m11
      (sels[4], ctrl) ⟨hs4.mono h011, ptr_auxBelow_mono hctrl h011⟩)
    fun m12 ifPair h1112 hifPair => ?_
  have h012 : n ≤ m12 := Nat.le_trans h011 h1112
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m12
      (ifPair.2, envPtr) ⟨hifPair.2, ptr_auxBelow_mono henv h012⟩)
    fun m13 pBEnvH h1213 hpBEnvH => ?_
  have h013 : n ≤ m13 := Nat.le_trans h012 h1213
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m13
      (⟨.const Tag.pair, pBEnvH⟩, cont) ⟨⟨trivial, hpBEnvH⟩, ptr_auxBelow_mono hcont h013⟩)
    fun m14 ifKH h1314 hifKH => ?_
  have h014 : n ≤ m14 := Nat.le_trans h013 h1314
  -- unopExpr
  refine causal_bind_ptr_pair (Q := Qout)
    (condUnconsPair_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.unopExpr m14
      (sels[5], ctrl) ⟨hs5.mono h014, ptr_auxBelow_mono hctrl h014⟩)
    fun m15 uPair h1415 huPair => ?_
  have h015 : n ≤ m15 := Nat.le_trans h014 h1415
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m15
      (uPair.1, cont) ⟨huPair.1, ptr_auxBelow_mono hcont h015⟩)
    fun m16 unopKH h1516 hunopKH => ?_
  have h016 : n ≤ m16 := Nat.le_trans h015 h1516
  -- binopExpr
  refine causal_bind_ptr_pair (Q := Qout)
    (condUnconsPair_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.binopExpr m16
      (sels[6], ctrl) ⟨hs6.mono h016, ptr_auxBelow_mono hctrl h016⟩)
    fun m17 bPair h1617 hbPair => ?_
  have h017 : n ≤ m17 := Nat.le_trans h016 h1617
  refine causal_bind_ptr_pair (Q := Qout)
    (condUnconsPair_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.pair m17
      (sels[6], bPair.2) ⟨hs6.mono h017, hbPair.2⟩)
    fun m18 bArgsPair h1718 hbArgsPair => ?_
  have h018 : n ≤ m18 := Nat.le_trans h017 h1718
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m18
      (bPair.1, bArgsPair.2) ⟨ptr_auxBelow_mono hbPair.1 h1718, hbArgsPair.2⟩)
    fun m19 pOpA2H h1819 hpOpA2H => ?_
  have h019 : n ≤ m19 := Nat.le_trans h018 h1819
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m19
      (envPtr, cont) ⟨ptr_auxBelow_mono henv h019, ptr_auxBelow_mono hcont h019⟩)
    fun m20 pEnvKH h1920 hpEnvKH => ?_
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m20
      (⟨.const Tag.pair, pOpA2H⟩, ⟨.const Tag.pair, pEnvKH⟩)
      ⟨⟨trivial, hpOpA2H.mono h1920⟩, ⟨trivial, hpEnvKH⟩⟩)
    fun m21 b1KH h2021 hb1KH => ?_
  have h021 : n ≤ m21 := by omega
  have h221 : m2 ≤ m21 := by omega
  have h321 : m3 ≤ m21 := by omega
  have h521 : m5 ≤ m21 := by omega
  have h621 : m6 ≤ m21 := by omega
  have h821 : m8 ≤ m21 := by omega
  have h921 : m9 ≤ m21 := by omega
  have h1121 : m11 ≤ m21 := by omega
  have h1221 : m12 ≤ m21 := by omega
  have h1421 : m14 ≤ m21 := by omega
  have h1521 : m15 ≤ m21 := by omega
  have h1621 : m16 ≤ m21 := by omega
  have h1821 : m18 ≤ m21 := by omega
  have henv21 := ptr_auxBelow_mono henv h021
  have hcont21 := ptr_auxBelow_mono hcont h021
  refine ⟨by simp, ?_⟩
  simp only [Qout, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, allWires_compoundOuts,
    allWires_stepOut, Lin.auxBelow_const, Lin.auxBelow_zero, true_and, and_true]
  exact ⟨⟨hclosH.mono h221, henv21, hcont21⟩,
    ⟨ptr_auxBelow_mono hlrPair.2 h321, hlrEnvH.mono h521, hcont21⟩,
    ⟨ptr_auxBelow_mono happPair.1 h621, henv21, hargKH.mono h821⟩,
    ⟨ptr_auxBelow_mono hletPair.1 h921, henv21, hletKH.mono h1121⟩,
    ⟨ptr_auxBelow_mono hifPair.1 h1221, henv21, hifKH.mono h1421⟩,
    ⟨ptr_auxBelow_mono huPair.2 h1521, henv21, hunopKH.mono h1621⟩,
    ⟨ptr_auxBelow_mono hbArgsPair.1 h1821, henv21, hb1KH⟩⟩

end StepCompoundExprProofs

end LurkProofs.VM
