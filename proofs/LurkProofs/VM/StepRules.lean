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

Single-pass `VMMode` `Std.WP` + `vcgen` verification of `stepVarLookup` (CEK rules 3 & 4) and
`stepCompoundExpr` (CEK rule 5) in `Lurk/VM/StepCircuit.lean`:

1. **`stepVarLookup_vmTriple`** (`@[scoped spec]` in `VMWP`): proves 4-mode query-logged soundness,
   inactive + active completeness, and causal / relocation-safe (`noPub`) wire well-formedness in
   one pass, yielding `stepVarLookup_sound`, `stepVarLookup_complete_inactive`,
   `stepVarLookup_complete_active`, `stepVarLookup_complete`, and `stepVarLookup_causal`.
2. **`stepCompoundExpr_vmTriple`** (`@[scoped spec]` in `VMWP`): proves 4-mode query-logged
   soundness, inactive + active completeness, and causal / relocation-safe (`noPub`) wire
   well-formedness in one pass, yielding `stepCompoundExpr_sound`,
   `stepCompoundExpr_complete_inactive`, `stepCompoundExpr_complete_active`,
   `stepCompoundExpr_complete`, and `stepCompoundExpr_causal`.
-/

set_option experimental.vcgen true

@[expose] public section

namespace LurkProofs.VM

open Lurk Lurk.VM
open scoped Std.WP VMWP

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

/-- Store pair-preimage readiness for a single 4-hop `stepVarLookup` transition on `st`:
up to the first 4 `envCons` cells of `st.env` are recorded in `store`, and if `st.cont` is a
`lookup` continuation its `(savedEnv, origCont)` pair is recorded in `store`. -/
def VarLookupStoreReady (store : Store) (st : Lang.State) : Prop :=
  (∀ k v vs, k < 4 → st.env.drop k = v :: vs →
    storeHasPair store (Lang.encodeVal v) (Lang.encodeEnv vs)) ∧
  (∀ savedEnv origCont, st.cont = .lookup savedEnv origCont →
    storeHasPair store (Lang.encodeEnv savedEnv) (Lang.encodeCont origCont))

/-- Active-branch semantic precondition for `stepVarLookup` on an encoded well-formed non-stutter
state `st`. -/
def StepVarLookupActivePre (env : Env VestaFp) (activeVar activeLookup : Lin VestaFp)
    (ctrl envPtr cont : Ptr (Lin VestaFp)) (st : Lang.State) : Prop :=
  State.WellFormed st ∧ (st.cont ≠ .terminal ∧ st.cont ≠ .error) ∧
  evalShape (In := Ptr) env ctrl = Lang.encodeControl st.control ∧
  evalShape (In := Ptr) env envPtr = Lang.encodeEnv st.env ∧
  evalShape (In := Ptr) env cont = Lang.encodeCont st.cont ∧
  ((activeVar.eval env = 1 ∧ activeLookup.eval env = 0 ∧
      (Lang.encodeControl st.control).tag = Tag.var) ∨
   (activeVar.eval env = 0 ∧ activeLookup.eval env = 1 ∧
      (Lang.encodeControl st.control).tag = Tag.lookupCtrl))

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

/-- Active-branch semantic precondition for `stepCompoundExpr` on an encoded non-stutter state `st`
with `st.control = .expr e`. -/
def StepCompoundActivePre (env : Env VestaFp)
    (activeLam activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp)
    (ctrl envPtr cont : Ptr (Lin VestaFp)) (st : Lang.State) (e : Lang.Expr) : Prop :=
  st.control = .expr e ∧ (st.cont ≠ .terminal ∧ st.cont ≠ .error) ∧
  evalShape (In := Ptr) env ctrl = Lang.encodeControl st.control ∧
  evalShape (In := Ptr) env envPtr = Lang.encodeEnv st.env ∧
  evalShape (In := Ptr) env cont = Lang.encodeCont st.cont ∧
  CompoundSelActive
    (activeLam.eval env) (activeLetrec.eval env) (activeApp.eval env) (activeLet.eval env)
    (activeIf.eval env) (activeUnop.eval env) (activeBinop.eval env) e

/-! ## Private Arithmetic & CEK Helpers -/

section PrivateHelpers

private theorem vestaFp_ofNat_zero : VestaFp.ofNat 0 = 0 := rfl

private theorem vestaFp_ofNat_ge4_ne {idx' k : Nat} (hlt : idx' + 4 < Pasta.q) (hk : k < 4) :
    VestaFp.ofNat (idx' + 4) ≠ VestaFp.ofNat k :=
  vestaFp_ofNat_ne_of_lt hlt (lt_trans hk (by omega)) (by omega)

private theorem cek_step_var (co : Lang.CommOracle) (idx : Nat) (sEnv : Lang.Env)
    (sCont : Lang.Cont) (hne : sCont ≠ .terminal ∧ sCont ≠ .error) :
    Lang.CEK.step? co ⟨.expr (.var idx), sEnv, sCont⟩ =
      match idx, sEnv with
      | 0, v0 :: _ => some ⟨.expr (.val v0), sEnv, sCont⟩
      | 1, _ :: v1 :: _ => some ⟨.expr (.val v1), sEnv, sCont⟩
      | 2, _ :: _ :: v2 :: _ => some ⟨.expr (.val v2), sEnv, sCont⟩
      | 3, _ :: _ :: _ :: v3 :: _ => some ⟨.expr (.val v3), sEnv, sCont⟩
      | idx' + 4, _ :: _ :: _ :: _ :: rest4 => some ⟨.lookup idx', rest4, .lookup sEnv sCont⟩
      | _, _ => some Lang.State.errorState := by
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
        | 0, v0 :: _ => some ⟨.expr (.val v0), savedEnv, origCont⟩
        | 1, _ :: v1 :: _ => some ⟨.expr (.val v1), savedEnv, origCont⟩
        | 2, _ :: _ :: v2 :: _ => some ⟨.expr (.val v2), savedEnv, origCont⟩
        | 3, _ :: _ :: _ :: v3 :: _ => some ⟨.expr (.val v3), savedEnv, origCont⟩
        | idx' + 4, _ :: _ :: _ :: _ :: rest4 => some ⟨.lookup idx', rest4, sCont⟩
        | _, _ => some Lang.State.errorState
      | _ => some Lang.State.errorState := by
  cases sCont with
  | terminal => exact absurd rfl hne.1
  | error => exact absurd rfl hne.2
  | _ => rfl

private theorem vestaFp_ofNat_add4_sub_four (idx' : Nat) :
    VestaFp.ofNat (idx' + 4) - VestaFp.ofNat 4 = VestaFp.ofNat idx' := by
  change (((idx' + 4 : Nat) : VestaFp)) - ((4 : Nat) : VestaFp) = ((idx' : Nat) : VestaFp)
  rw [Nat.cast_add]
  ring

private theorem vestaFp_small_ne {a b : Nat} (ha : a < 4) (hb : b < 4) (hne : a ≠ b) :
    VestaFp.ofNat a ≠ VestaFp.ofNat b :=
  vestaFp_ofNat_ne_of_lt (lt_trans ha (by decide)) (lt_trans hb (by decide)) hne

private theorem isBool_one_sub_var {x : VestaFp} (hx : IsBool x) : IsBool (1 - x) := by
  rcases hx with rfl | rfl <;> simp [IsBool]

private theorem isBool_of_ite {P : Prop} [Decidable P] {x : VestaFp}
    (hx : x = if P then 1 else 0) : IsBool x := by
  rw [hx]; split_ifs <;> simp [IsBool]

private theorem isBool_one_sub_lin' {env : Env VestaFp} {x : Lin VestaFp}
    (hx : IsBool (x.eval env)) : IsBool ((1 - x).eval env) := by
  simpa [Lin.eval_sub, Lin.eval_one] using isBool_one_sub_var hx

private theorem isLt4_isBool (x : VestaFp) :
    IsBool ((if x = 0 then (1 : VestaFp) else 0) +
      (if x = VestaFp.ofNat 1 then 1 else 0) +
      (if x = VestaFp.ofNat 2 then 1 else 0) +
      (if x = VestaFp.ofNat 3 then 1 else 0)) := by
  by_cases h0 : x = 0
  · subst h0
    have h1 : (0 : VestaFp) ≠ VestaFp.ofNat 1 := by
      rw [← vestaFp_ofNat_zero]; exact vestaFp_small_ne (by omega) (by omega) (by omega)
    have h2 : (0 : VestaFp) ≠ VestaFp.ofNat 2 := by
      rw [← vestaFp_ofNat_zero]; exact vestaFp_small_ne (by omega) (by omega) (by omega)
    have h3 : (0 : VestaFp) ≠ VestaFp.ofNat 3 := by
      rw [← vestaFp_ofNat_zero]; exact vestaFp_small_ne (by omega) (by omega) (by omega)
    simp [h1, h2, h3, IsBool]
  · by_cases h1 : x = VestaFp.ofNat 1
    · subst h1
      have h2 : VestaFp.ofNat 1 ≠ VestaFp.ofNat 2 := vestaFp_small_ne (by omega) (by omega) (by omega)
      have h3 : VestaFp.ofNat 1 ≠ VestaFp.ofNat 3 := vestaFp_small_ne (by omega) (by omega) (by omega)
      simp [h0, h2, h3, IsBool]
    · by_cases h2 : x = VestaFp.ofNat 2
      · subst h2
        have h3 : VestaFp.ofNat 2 ≠ VestaFp.ofNat 3 := vestaFp_small_ne (by omega) (by omega) (by omega)
        simp [h0, h1, h3, IsBool]
      · by_cases h3 : x = VestaFp.ofNat 3
        · subst h3; simp [h0, h1, h2, IsBool]
        · simp [h0, h1, h2, h3, IsBool]

private theorem varOk_isBool (x c0 c1 c2 c3 : VestaFp)
    (hc0 : IsBool c0) (hc1 : IsBool c1) (hc2 : IsBool c2) (hc3 : IsBool c3) :
    let i0 : VestaFp := if x = 0 then 1 else 0
    let i1 : VestaFp := if x = VestaFp.ofNat 1 then 1 else 0
    let i2 : VestaFp := if x = VestaFp.ofNat 2 then 1 else 0
    let n1 : VestaFp := if c0 = 1 ∧ 1 - i0 = 1 then 1 else 0
    let o1 : VestaFp := if n1 = 1 ∧ c1 = 1 then 1 else 0
    let n2 : VestaFp := if o1 = 1 ∧ 1 - i1 = 1 then 1 else 0
    let o2 : VestaFp := if n2 = 1 ∧ c2 = 1 then 1 else 0
    let n3 : VestaFp := if o2 = 1 ∧ 1 - i2 = 1 then 1 else 0
    let o3 : VestaFp := if n3 = 1 ∧ c3 = 1 then 1 else 0
    let o0 : VestaFp := if i0 = 1 ∧ c0 = 1 then 1 else 0
    let o1h : VestaFp := if i1 = 1 ∧ o1 = 1 then 1 else 0
    let o2h : VestaFp := if i2 = 1 ∧ o2 = 1 then 1 else 0
    IsBool (o0 + o1h + o2h + o3) := by
  by_cases h0 : x = 0
  · subst h0
    have h1 : (0 : VestaFp) ≠ VestaFp.ofNat 1 := by
      rw [← vestaFp_ofNat_zero]; exact vestaFp_small_ne (by omega) (by omega) (by omega)
    have h2 : (0 : VestaFp) ≠ VestaFp.ofNat 2 := by
      rw [← vestaFp_ofNat_zero]; exact vestaFp_small_ne (by omega) (by omega) (by omega)
    rcases hc0 with rfl | rfl <;> simp [h1, h2, IsBool]
  · by_cases h1 : x = VestaFp.ofNat 1
    · subst h1
      have h2 : VestaFp.ofNat 1 ≠ VestaFp.ofNat 2 := vestaFp_small_ne (by omega) (by omega) (by omega)
      rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> simp [h0, h2, IsBool]
    · by_cases h2 : x = VestaFp.ofNat 2
      · subst h2
        rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
          simp [h0, h1, IsBool]
      · rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
          rcases hc3 with rfl | rfl <;> simp [h0, h1, h2, IsBool]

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

private theorem pairPermInput_mem_envQueries_of_drop {k : Nat} {sEnv : Lang.Env}
    {v : Lang.Val} {vs : Lang.Env} (h : sEnv.drop k = v :: vs) :
    pairPermInput (Lang.encodeVal v) (Lang.encodeEnv vs) ∈ envQueries sEnv := by
  induction k generalizing sEnv with
  | zero => simp only [List.drop_zero] at h; subst h; simp [envQueries]
  | succ k ih =>
    cases sEnv with
    | nil => simp at h
    | cons x xs =>
      simp only [List.drop_succ_cons] at h
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih h))

end PrivateHelpers

/-! ## `stepVarLookup` Single-Pass `VMMode` Verification (Rules 3 & 4) -/

section StepVarLookupVM

variable {H : Type}

/-- Non-dependent result predicate for 4-hop environment traversal. -/
private def FourHopResult (idx : Nat) (sEnv : Lang.Env) (isLt4 varOk : VestaFp)
    (foundVal r3 : Ptr VestaFp) : Prop :=
  match idx, sEnv with
  | 0, a0 :: _ => isLt4 = 1 ∧ varOk = 1 ∧ foundVal = Lang.encodeVal a0
  | 1, _ :: a1 :: _ => isLt4 = 1 ∧ varOk = 1 ∧ foundVal = Lang.encodeVal a1
  | 2, _ :: _ :: a2 :: _ => isLt4 = 1 ∧ varOk = 1 ∧ foundVal = Lang.encodeVal a2
  | 3, _ :: _ :: _ :: a3 :: _ => isLt4 = 1 ∧ varOk = 1 ∧ foundVal = Lang.encodeVal a3
  | _ + 4, _ :: _ :: _ :: _ :: rest4 => isLt4 = 0 ∧ varOk = 1 ∧ r3 = Lang.encodeEnv rest4
  | _, _ => varOk = 0

/-- Core 4-hop resolution lemma shared by `.sound` (`Bad := HasLane1Collision qs`) and `.complete`
(`Bad := False`). -/
private theorem fourHop_resolve {Bad : Prop}
    {idx : Nat} (hidx_lt : idx < Pasta.q) (sEnv : Lang.Env)
    {i0 i1 i2 i3 c0 c1 c2 c3 n1 o1 n2 o2 n3 o3 o0 o1h o2h : VestaFp}
    {v0 r0 v1 r1 v2 r2 v3 r3 foundVal : Ptr VestaFp}
    (hfound : foundVal = weightedSumPtr [(i0, v0), (i1, v1), (i2, v2), (i3, v3)])
    (hi0 : i0 = if VestaFp.ofNat idx = 0 then 1 else 0)
    (hi1 : i1 = if VestaFp.ofNat idx = VestaFp.ofNat 1 then 1 else 0)
    (hi2 : i2 = if VestaFp.ofNat idx = VestaFp.ofNat 2 then 1 else 0)
    (hi3 : i3 = if VestaFp.ofNat idx = VestaFp.ofNat 3 then 1 else 0)
    (hc0 : c0 = if (Lang.encodeEnv sEnv).tag = Tag.envCons then 1 else 0)
    (hc1 : c1 = if r0.tag = Tag.envCons then 1 else 0)
    (hc2 : c2 = if r1.tag = Tag.envCons then 1 else 0)
    (hc3 : c3 = if r2.tag = Tag.envCons then 1 else 0)
    (hn1 : n1 = if c0 = 1 ∧ 1 - i0 = 1 then 1 else 0)
    (ho1 : o1 = if n1 = 1 ∧ c1 = 1 then 1 else 0)
    (hn2 : n2 = if o1 = 1 ∧ 1 - i1 = 1 then 1 else 0)
    (ho2 : o2 = if n2 = 1 ∧ c2 = 1 then 1 else 0)
    (hn3 : n3 = if o2 = 1 ∧ 1 - i2 = 1 then 1 else 0)
    (ho3 : o3 = if n3 = 1 ∧ c3 = 1 then 1 else 0)
    (ho0 : o0 = if i0 = 1 ∧ c0 = 1 then 1 else 0)
    (ho1h : o1h = if i1 = 1 ∧ o1 = 1 then 1 else 0)
    (ho2h : o2h = if i2 = 1 ∧ o2 = 1 then 1 else 0)
    (hu0 : c0 = 1 → ∀ v vs, sEnv = v :: vs → (v0 = Lang.encodeVal v ∧ r0 = Lang.encodeEnv vs) ∨ Bad)
    (hu1 : o1 = 1 → ∀ v vs, sEnv.drop 1 = v :: vs → r0 = Lang.encodeEnv (v :: vs) →
      (v1 = Lang.encodeVal v ∧ r1 = Lang.encodeEnv vs) ∨ Bad)
    (hu2 : o2 = 1 → ∀ v vs, sEnv.drop 2 = v :: vs → r1 = Lang.encodeEnv (v :: vs) →
      (v2 = Lang.encodeVal v ∧ r2 = Lang.encodeEnv vs) ∨ Bad)
    (hu3 : o3 = 1 → ∀ v vs, sEnv.drop 3 = v :: vs → r2 = Lang.encodeEnv (v :: vs) →
      (v3 = Lang.encodeVal v ∧ r3 = Lang.encodeEnv vs) ∨ Bad) :
    Bad ∨ FourHopResult idx sEnv (i0 + i1 + i2 + i3) (o0 + o1h + o2h + o3) foundVal r3 := by
  simp only [FourHopResult]
  have hne01 : VestaFp.ofNat 0 ≠ VestaFp.ofNat 1 := vestaFp_small_ne (by omega) (by omega) (by omega)
  have hne02 : VestaFp.ofNat 0 ≠ VestaFp.ofNat 2 := vestaFp_small_ne (by omega) (by omega) (by omega)
  have hne03 : VestaFp.ofNat 0 ≠ VestaFp.ofNat 3 := vestaFp_small_ne (by omega) (by omega) (by omega)
  have hne10 : VestaFp.ofNat 1 ≠ 0 := by simpa [vestaFp_ofNat_zero] using hne01.symm
  have hne12 : VestaFp.ofNat 1 ≠ VestaFp.ofNat 2 := vestaFp_small_ne (by omega) (by omega) (by omega)
  have hne13 : VestaFp.ofNat 1 ≠ VestaFp.ofNat 3 := vestaFp_small_ne (by omega) (by omega) (by omega)
  have hne20 : VestaFp.ofNat 2 ≠ 0 := by simpa [vestaFp_ofNat_zero] using hne02.symm
  have hne21 : VestaFp.ofNat 2 ≠ VestaFp.ofNat 1 := hne12.symm
  have hne23 : VestaFp.ofNat 2 ≠ VestaFp.ofNat 3 := vestaFp_small_ne (by omega) (by omega) (by omega)
  have hne30 : VestaFp.ofNat 3 ≠ 0 := by simpa [vestaFp_ofNat_zero] using hne03.symm
  have hne31 : VestaFp.ofNat 3 ≠ VestaFp.ofNat 1 := hne13.symm
  have hne32 : VestaFp.ofNat 3 ≠ VestaFp.ofNat 2 := hne23.symm
  match idx with
  | 0 =>
    have e0 : i0 = 1 := by simp [hi0, vestaFp_ofNat_zero]
    have e1 : i1 = 0 := by simp [hi1, hne01]
    have e2 : i2 = 0 := by simp [hi2, hne02]
    have e3 : i3 = 0 := by simp [hi3, hne03]
    have en1 : n1 = 0 := by simp [hn1, e0]
    have eo1 : o1 = 0 := by simp [ho1, en1]
    have en2 : n2 = 0 := by simp [hn2, eo1]
    have eo2 : o2 = 0 := by simp [ho2, en2]
    have en3 : n3 = 0 := by simp [hn3, eo2]
    have eo3 : o3 = 0 := by simp [ho3, en3]
    have eo1h : o1h = 0 := by simp [ho1h, e1]
    have eo2h : o2h = 0 := by simp [ho2h, e2]
    cases sEnv with
    | nil =>
      have ec0 : c0 = 0 := by simp [hc0, Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
      have eo0 : o0 = 0 := by simp [ho0, ec0]
      exact Or.inr (by simp [eo0, eo1h, eo2h, eo3])
    | cons a0 rest0 =>
      have ec0 : c0 = 1 := by simp [hc0, Lang.encodeEnv]
      have eo0 : o0 = 1 := by simp [ho0, e0, ec0]
      rcases hu0 ec0 a0 rest0 rfl with ⟨hv0, _⟩ | hbad
      · exact Or.inr ⟨by simp [e0, e1, e2, e3], by simp [eo0, eo1h, eo2h, eo3],
          by subst hfound; simp [weightedSumPtr, e0, e1, e2, e3, hv0]⟩
      · exact Or.inl hbad
  | 1 =>
    have e0 : i0 = 0 := by simp [hi0, hne10]
    have e1 : i1 = 1 := by simp [hi1]
    have e2 : i2 = 0 := by simp [hi2, hne12]
    have e3 : i3 = 0 := by simp [hi3, hne13]
    have eo0 : o0 = 0 := by simp [ho0, e0]
    have en2 : n2 = 0 := by simp [hn2, e1]
    have eo2 : o2 = 0 := by simp [ho2, en2]
    have en3 : n3 = 0 := by simp [hn3, eo2]
    have eo3 : o3 = 0 := by simp [ho3, en3]
    have eo2h : o2h = 0 := by simp [ho2h, e2]
    cases sEnv with
    | nil =>
      have ec0 : c0 = 0 := by simp [hc0, Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
      have en1 : n1 = 0 := by simp [hn1, ec0]
      have eo1 : o1 = 0 := by simp [ho1, en1]
      have eo1h : o1h = 0 := by simp [ho1h, eo1]
      exact Or.inr (by simp [eo0, eo1h, eo2h, eo3])
    | cons a0 rest0 =>
      have ec0 : c0 = 1 := by simp [hc0, Lang.encodeEnv]
      have en1 : n1 = 1 := by simp [hn1, ec0, e0]
      rcases hu0 ec0 a0 rest0 rfl with ⟨_, hr0⟩ | hbad
      · cases rest0 with
        | nil =>
          have ec1 : c1 = 0 := by simp [hc1, hr0, Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
          have eo1 : o1 = 0 := by simp [ho1, ec1]
          have eo1h : o1h = 0 := by simp [ho1h, eo1]
          exact Or.inr (by simp [eo0, eo1h, eo2h, eo3])
        | cons a1 rest1 =>
          have ec1 : c1 = 1 := by simp [hc1, hr0, Lang.encodeEnv]
          have eo1 : o1 = 1 := by simp [ho1, en1, ec1]
          have eo1h : o1h = 1 := by simp [ho1h, e1, eo1]
          rcases hu1 eo1 a1 rest1 rfl hr0 with ⟨hv1, _⟩ | hbad
          · exact Or.inr ⟨by simp [e0, e1, e2, e3], by simp [eo0, eo1h, eo2h, eo3],
              by subst hfound; simp [weightedSumPtr, e0, e1, e2, e3, hv1]⟩
          · exact Or.inl hbad
      · exact Or.inl hbad
  | 2 =>
    have e0 : i0 = 0 := by simp [hi0, hne20]
    have e1 : i1 = 0 := by simp [hi1, hne21]
    have e2 : i2 = 1 := by simp [hi2]
    have e3 : i3 = 0 := by simp [hi3, hne23]
    have eo0 : o0 = 0 := by simp [ho0, e0]
    have eo1h : o1h = 0 := by simp [ho1h, e1]
    have en3 : n3 = 0 := by simp [hn3, e2]
    have eo3 : o3 = 0 := by simp [ho3, en3]
    cases sEnv with
    | nil =>
      have ec0 : c0 = 0 := by simp [hc0, Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
      have en1 : n1 = 0 := by simp [hn1, ec0]
      have eo1 : o1 = 0 := by simp [ho1, en1]
      have en2 : n2 = 0 := by simp [hn2, eo1]
      have eo2 : o2 = 0 := by simp [ho2, en2]
      have eo2h : o2h = 0 := by simp [ho2h, eo2]
      exact Or.inr (by simp [eo0, eo1h, eo2h, eo3])
    | cons a0 rest0 =>
      have ec0 : c0 = 1 := by simp [hc0, Lang.encodeEnv]
      have en1 : n1 = 1 := by simp [hn1, ec0, e0]
      rcases hu0 ec0 a0 rest0 rfl with ⟨_, hr0⟩ | hbad
      · cases rest0 with
        | nil =>
          have ec1 : c1 = 0 := by simp [hc1, hr0, Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
          have eo1 : o1 = 0 := by simp [ho1, ec1]
          have en2 : n2 = 0 := by simp [hn2, eo1]
          have eo2 : o2 = 0 := by simp [ho2, en2]
          have eo2h : o2h = 0 := by simp [ho2h, eo2]
          exact Or.inr (by simp [eo0, eo1h, eo2h, eo3])
        | cons a1 rest1 =>
          have ec1 : c1 = 1 := by simp [hc1, hr0, Lang.encodeEnv]
          have eo1 : o1 = 1 := by simp [ho1, en1, ec1]
          have en2 : n2 = 1 := by simp [hn2, eo1, e1]
          rcases hu1 eo1 a1 rest1 rfl hr0 with ⟨_, hr1⟩ | hbad
          · cases rest1 with
            | nil =>
              have ec2 : c2 = 0 := by simp [hc2, hr1, Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
              have eo2 : o2 = 0 := by simp [ho2, ec2]
              have eo2h : o2h = 0 := by simp [ho2h, eo2]
              exact Or.inr (by simp [eo0, eo1h, eo2h, eo3])
            | cons a2 rest2 =>
              have ec2 : c2 = 1 := by simp [hc2, hr1, Lang.encodeEnv]
              have eo2 : o2 = 1 := by simp [ho2, en2, ec2]
              have eo2h : o2h = 1 := by simp [ho2h, e2, eo2]
              rcases hu2 eo2 a2 rest2 rfl hr1 with ⟨hv2, _⟩ | hbad
              · exact Or.inr ⟨by simp [e0, e1, e2, e3], by simp [eo0, eo1h, eo2h, eo3],
                  by subst hfound; simp [weightedSumPtr, e0, e1, e2, e3, hv2]⟩
              · exact Or.inl hbad
          · exact Or.inl hbad
      · exact Or.inl hbad
  | 3 =>
    have e0 : i0 = 0 := by simp [hi0, hne30]
    have e1 : i1 = 0 := by simp [hi1, hne31]
    have e2 : i2 = 0 := by simp [hi2, hne32]
    have e3 : i3 = 1 := by simp [hi3]
    have eo0 : o0 = 0 := by simp [ho0, e0]
    have eo1h : o1h = 0 := by simp [ho1h, e1]
    have eo2h : o2h = 0 := by simp [ho2h, e2]
    cases sEnv with
    | nil =>
      have ec0 : c0 = 0 := by simp [hc0, Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
      have en1 : n1 = 0 := by simp [hn1, ec0]
      have eo1 : o1 = 0 := by simp [ho1, en1]
      have en2 : n2 = 0 := by simp [hn2, eo1]
      have eo2 : o2 = 0 := by simp [ho2, en2]
      have en3 : n3 = 0 := by simp [hn3, eo2]
      have eo3 : o3 = 0 := by simp [ho3, en3]
      exact Or.inr (by simp [eo0, eo1h, eo2h, eo3])
    | cons a0 rest0 =>
      have ec0 : c0 = 1 := by simp [hc0, Lang.encodeEnv]
      have en1 : n1 = 1 := by simp [hn1, ec0, e0]
      rcases hu0 ec0 a0 rest0 rfl with ⟨_, hr0⟩ | hbad
      · cases rest0 with
        | nil =>
          have ec1 : c1 = 0 := by simp [hc1, hr0, Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
          have eo1 : o1 = 0 := by simp [ho1, ec1]
          have en2 : n2 = 0 := by simp [hn2, eo1]
          have eo2 : o2 = 0 := by simp [ho2, en2]
          have en3 : n3 = 0 := by simp [hn3, eo2]
          have eo3 : o3 = 0 := by simp [ho3, en3]
          exact Or.inr (by simp [eo0, eo1h, eo2h, eo3])
        | cons a1 rest1 =>
          have ec1 : c1 = 1 := by simp [hc1, hr0, Lang.encodeEnv]
          have eo1 : o1 = 1 := by simp [ho1, en1, ec1]
          have en2 : n2 = 1 := by simp [hn2, eo1, e1]
          rcases hu1 eo1 a1 rest1 rfl hr0 with ⟨_, hr1⟩ | hbad
          · cases rest1 with
            | nil =>
              have ec2 : c2 = 0 := by simp [hc2, hr1, Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
              have eo2 : o2 = 0 := by simp [ho2, ec2]
              have en3 : n3 = 0 := by simp [hn3, eo2]
              have eo3 : o3 = 0 := by simp [ho3, en3]
              exact Or.inr (by simp [eo0, eo1h, eo2h, eo3])
            | cons a2 rest2 =>
              have ec2 : c2 = 1 := by simp [hc2, hr1, Lang.encodeEnv]
              have eo2 : o2 = 1 := by simp [ho2, en2, ec2]
              have en3 : n3 = 1 := by simp [hn3, eo2, e2]
              rcases hu2 eo2 a2 rest2 rfl hr1 with ⟨_, hr2⟩ | hbad
              · cases rest2 with
                | nil =>
                  have ec3 : c3 = 0 := by simp [hc3, hr2, Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
                  have eo3 : o3 = 0 := by simp [ho3, ec3]
                  exact Or.inr (by simp [eo0, eo1h, eo2h, eo3])
                | cons a3 rest3 =>
                  have ec3 : c3 = 1 := by simp [hc3, hr2, Lang.encodeEnv]
                  have eo3 : o3 = 1 := by simp [ho3, en3, ec3]
                  rcases hu3 eo3 a3 rest3 rfl hr2 with ⟨hv3, _⟩ | hbad
                  · exact Or.inr ⟨by simp [e0, e1, e2, e3], by simp [eo0, eo1h, eo2h, eo3],
                      by subst hfound; simp [weightedSumPtr, e0, e1, e2, e3, hv3]⟩
                  · exact Or.inl hbad
              · exact Or.inl hbad
          · exact Or.inl hbad
      · exact Or.inl hbad
  | idx' + 4 =>
    have e0 : i0 = 0 := by
      simp [hi0, ← vestaFp_ofNat_zero, vestaFp_ofNat_ge4_ne hidx_lt (k := 0) (by omega)]
    have e1 : i1 = 0 := by simp [hi1, vestaFp_ofNat_ge4_ne hidx_lt (k := 1) (by omega)]
    have e2 : i2 = 0 := by simp [hi2, vestaFp_ofNat_ge4_ne hidx_lt (k := 2) (by omega)]
    have e3 : i3 = 0 := by simp [hi3, vestaFp_ofNat_ge4_ne hidx_lt (k := 3) (by omega)]
    have eo0 : o0 = 0 := by simp [ho0, e0]
    have eo1h : o1h = 0 := by simp [ho1h, e1]
    have eo2h : o2h = 0 := by simp [ho2h, e2]
    cases sEnv with
    | nil =>
      have ec0 : c0 = 0 := by simp [hc0, Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
      have en1 : n1 = 0 := by simp [hn1, ec0]
      have eo1 : o1 = 0 := by simp [ho1, en1]
      have en2 : n2 = 0 := by simp [hn2, eo1]
      have eo2 : o2 = 0 := by simp [ho2, en2]
      have en3 : n3 = 0 := by simp [hn3, eo2]
      have eo3 : o3 = 0 := by simp [ho3, en3]
      exact Or.inr (by simp [eo0, eo1h, eo2h, eo3])
    | cons a0 rest0 =>
      have ec0 : c0 = 1 := by simp [hc0, Lang.encodeEnv]
      have en1 : n1 = 1 := by simp [hn1, ec0, e0]
      rcases hu0 ec0 a0 rest0 rfl with ⟨_, hr0⟩ | hbad
      · cases rest0 with
        | nil =>
          have ec1 : c1 = 0 := by simp [hc1, hr0, Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
          have eo1 : o1 = 0 := by simp [ho1, ec1]
          have en2 : n2 = 0 := by simp [hn2, eo1]
          have eo2 : o2 = 0 := by simp [ho2, en2]
          have en3 : n3 = 0 := by simp [hn3, eo2]
          have eo3 : o3 = 0 := by simp [ho3, en3]
          exact Or.inr (by simp [eo0, eo1h, eo2h, eo3])
        | cons a1 rest1 =>
          have ec1 : c1 = 1 := by simp [hc1, hr0, Lang.encodeEnv]
          have eo1 : o1 = 1 := by simp [ho1, en1, ec1]
          have en2 : n2 = 1 := by simp [hn2, eo1, e1]
          rcases hu1 eo1 a1 rest1 rfl hr0 with ⟨_, hr1⟩ | hbad
          · cases rest1 with
            | nil =>
              have ec2 : c2 = 0 := by simp [hc2, hr1, Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
              have eo2 : o2 = 0 := by simp [ho2, ec2]
              have en3 : n3 = 0 := by simp [hn3, eo2]
              have eo3 : o3 = 0 := by simp [ho3, en3]
              exact Or.inr (by simp [eo0, eo1h, eo2h, eo3])
            | cons a2 rest2 =>
              have ec2 : c2 = 1 := by simp [hc2, hr1, Lang.encodeEnv]
              have eo2 : o2 = 1 := by simp [ho2, en2, ec2]
              have en3 : n3 = 1 := by simp [hn3, eo2, e2]
              rcases hu2 eo2 a2 rest2 rfl hr1 with ⟨_, hr2⟩ | hbad
              · cases rest2 with
                | nil =>
                  have ec3 : c3 = 0 := by simp [hc3, hr2, Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons]
                  have eo3 : o3 = 0 := by simp [ho3, ec3]
                  exact Or.inr (by simp [eo0, eo1h, eo2h, eo3])
                | cons a3 rest3 =>
                  have ec3 : c3 = 1 := by simp [hc3, hr2, Lang.encodeEnv]
                  have eo3 : o3 = 1 := by simp [ho3, en3, ec3]
                  rcases hu3 eo3 a3 rest3 rfl hr2 with ⟨_, hr3⟩ | hbad
                  · exact Or.inr ⟨by simp [e0, e1, e2, e3], by simp [eo0, eo1h, eo2h, eo3], hr3⟩
                  · exact Or.inl hbad
              · exact Or.inl hbad
          · exact Or.inl hbad
      · exact Or.inl hbad

/-- Complete-mode precondition for `stepVarLookup`: either inactive (`activeVar = 0 ∧ activeLookup = 0`)
or active on a well-formed non-stutter state with `VarLookupStoreReady`. -/
def StepVarLookupCompletePre (proj : H → Store) (h : H) (env : Env VestaFp)
    (activeVar activeLookup : Lin VestaFp) (ctrl envPtr cont : Ptr (Lin VestaFp)) : Prop :=
  (activeVar.eval env = 0 ∧ activeLookup.eval env = 0) ∨
  ∃ st, StepVarLookupActivePre env activeVar activeLookup ctrl envPtr cont st ∧
    VarLookupStoreReady (proj h) st

private theorem stepVarLookupCompletePre_bools {proj : H → Store} {h : H} {env : Env VestaFp}
    {activeVar activeLookup : Lin VestaFp} {ctrl envPtr cont : Ptr (Lin VestaFp)}
    (hpre : StepVarLookupCompletePre proj h env activeVar activeLookup ctrl envPtr cont) :
    IsBool (activeVar.eval env) ∧ IsBool (activeLookup.eval env) ∧
      ¬ (activeVar.eval env = 1 ∧ activeLookup.eval env = 1) := by
  rcases hpre with ⟨h0, h1⟩ | ⟨st, hact, _⟩
  · exact ⟨Or.inl h0, Or.inl h1, fun ⟨hv, _⟩ => zero_ne_one (h0.symm.trans hv)⟩
  · rcases hact.2.2.2.2.2 with ⟨hv, hl, _⟩ | ⟨hv, hl, _⟩
    · exact ⟨Or.inr hv, Or.inl hl, fun ⟨_, h1⟩ => zero_ne_one (hl.symm.trans h1)⟩
    · exact ⟨Or.inl hv, Or.inr hl, fun ⟨h1, _⟩ => zero_ne_one (hv.symm.trans h1)⟩

private theorem stepVarLookup_actAny_isBool {env : Env VestaFp}
    {activeVar activeLookup contIsLookup activeLookupContOk : Lin VestaFp}
    (hav : IsBool (activeVar.eval env)) (_hal : IsBool (activeLookup.eval env))
    (hdisj : ¬ (activeVar.eval env = 1 ∧ activeLookup.eval env = 1))
    (halk : activeLookupContOk.eval env =
      if activeLookup.eval env = 1 ∧ contIsLookup.eval env = 1 then 1 else 0) :
    IsBool ((activeVar + activeLookupContOk).eval env) := by
  rw [Lin.eval_add]
  refine isBool_add_of_disjoint hav (isBool_of_ite halk) ?_
  intro ⟨hv1, halk1⟩
  rw [halk] at halk1
  split_ifs at halk1 with h
  · exact hdisj ⟨hv1, h.1⟩
  · exact zero_ne_one halk1

private theorem stepVarLookup_actOkSum_isBool {env : Env VestaFp}
    {activeVar activeLookup activeVarOk activeLookupOk varOk lookupOk : Lin VestaFp}
    (hdisj : ¬ (activeVar.eval env = 1 ∧ activeLookup.eval env = 1))
    (havo : activeVarOk.eval env = if activeVar.eval env = 1 ∧ varOk.eval env = 1 then 1 else 0)
    (halo : activeLookupOk.eval env = if activeLookup.eval env = 1 ∧ lookupOk.eval env = 1 then 1 else 0) :
    IsBool ((activeVarOk + activeLookupOk).eval env) := by
  rw [Lin.eval_add]
  refine isBool_add_of_disjoint (isBool_of_ite havo) (isBool_of_ite halo) ?_
  intro ⟨h1, h2⟩
  rw [havo] at h1; rw [halo] at h2
  split_ifs at h1 with hc1
  · split_ifs at h2 with hc2
    · exact hdisj ⟨hc1.1, hc2.1⟩
    · exact zero_ne_one h2
  · exact zero_ne_one h1

/-- Shared CEK resolution for `stepVarLookup` (used by `.sound` with `Bad := HasLane1Collision qs`
and `.complete` with `Bad := False`). -/
private theorem stepVarLookup_resolve {Bad : Prop}
    (co : Lang.CommOracle) (st : Lang.State)
    (hwf : State.WellFormed st) (hcont_ne : st.cont ≠ .terminal ∧ st.cont ≠ .error)
    {activeVar activeLookup : VestaFp} {ctrl envPtr cont : Ptr VestaFp}
    (hctrl : ctrl = Lang.encodeControl st.control)
    (henv : envPtr = Lang.encodeEnv st.env)
    (hcont : cont = Lang.encodeCont st.cont)
    (hact :
      (activeVar = 1 ∧ activeLookup = 0 ∧ (Lang.encodeControl st.control).tag = Tag.var) ∨
      (activeVar = 0 ∧ activeLookup = 1 ∧ (Lang.encodeControl st.control).tag = Tag.lookupCtrl))
    {contIsLookup i0 i1 i2 i3 activeLookupContOk c0 c1 c2 c3 n1 o1 n2 o2 n3 o3 o0 o1h o2h
      lookupOk activeLookupOk activeLkCont : VestaFp}
    {v0 r0 v1 r1 v2 r2 v3 r3 savedEnv origCont foundVal varCtrl varEnv varCont lkEnv lkCont : Ptr VestaFp}
    {lkContH : VestaFp}
    (hcontIsLookup : contIsLookup = if cont.tag = Tag.lookupCont then 1 else 0)
    (hi0 : i0 = if ctrl.hash = 0 then 1 else 0)
    (hi1 : i1 = if ctrl.hash = VestaFp.ofNat 1 then 1 else 0)
    (hi2 : i2 = if ctrl.hash = VestaFp.ofNat 2 then 1 else 0)
    (hi3 : i3 = if ctrl.hash = VestaFp.ofNat 3 then 1 else 0)
    (halkContOk : activeLookupContOk = if activeLookup = 1 ∧ contIsLookup = 1 then 1 else 0)
    (hc0 : c0 = if envPtr.tag = Tag.envCons then 1 else 0)
    (hc1 : c1 = if r0.tag = Tag.envCons then 1 else 0)
    (hn1 : n1 = if c0 = 1 ∧ 1 - i0 = 1 then 1 else 0)
    (ho1 : o1 = if n1 = 1 ∧ c1 = 1 then 1 else 0)
    (hc2 : c2 = if r1.tag = Tag.envCons then 1 else 0)
    (hn2 : n2 = if o1 = 1 ∧ 1 - i1 = 1 then 1 else 0)
    (ho2 : o2 = if n2 = 1 ∧ c2 = 1 then 1 else 0)
    (hc3 : c3 = if r2.tag = Tag.envCons then 1 else 0)
    (hn3 : n3 = if o2 = 1 ∧ 1 - i2 = 1 then 1 else 0)
    (ho3 : o3 = if n3 = 1 ∧ c3 = 1 then 1 else 0)
    (ho0 : o0 = if i0 = 1 ∧ c0 = 1 then 1 else 0)
    (ho1h : o1h = if i1 = 1 ∧ o1 = 1 then 1 else 0)
    (ho2h : o2h = if i2 = 1 ∧ o2 = 1 then 1 else 0)
    (hlookupOk : lookupOk = if contIsLookup = 1 ∧ o0 + o1h + o2h + o3 = 1 then 1 else 0)
    (hactiveLookupOk : activeLookupOk = if activeLookup = 1 ∧ lookupOk = 1 then 1 else 0)
    (hactiveLkCont : activeLkCont = if activeLookupOk = 1 ∧ i0 + i1 + i2 + i3 = 1 then 1 else 0)
    (hfound : foundVal = weightedSumPtr [(i0, v0), (i1, v1), (i2, v2), (i3, v3)])
    (hvarCtrl : varCtrl = if i0 + i1 + i2 + i3 = 1 then foundVal
      else ⟨Tag.lookupCtrl, ctrl.hash - VestaFp.ofNat 4⟩)
    (hvarEnv : varEnv = if i0 + i1 + i2 + i3 = 1 then envPtr else r3)
    (hvarCont : varCont = if i0 + i1 + i2 + i3 = 1 then cont else ⟨Tag.lookupCont, lkContH⟩)
    (hlkEnv : lkEnv = if i0 + i1 + i2 + i3 = 1 then savedEnv else r3)
    (hlkCont : lkCont = if i0 + i1 + i2 + i3 = 1 then origCont else cont)
    (hu0 : activeVar + activeLookupContOk = 1 → c0 = 1 → ∀ v vs, st.env = v :: vs →
      (v0 = Lang.encodeVal v ∧ r0 = Lang.encodeEnv vs) ∨ Bad)
    (hu1 : activeVar + activeLookupContOk = 1 → o1 = 1 → ∀ v vs, st.env.drop 1 = v :: vs →
      r0 = Lang.encodeEnv (v :: vs) → (v1 = Lang.encodeVal v ∧ r1 = Lang.encodeEnv vs) ∨ Bad)
    (hu2 : activeVar + activeLookupContOk = 1 → o2 = 1 → ∀ v vs, st.env.drop 2 = v :: vs →
      r1 = Lang.encodeEnv (v :: vs) → (v2 = Lang.encodeVal v ∧ r2 = Lang.encodeEnv vs) ∨ Bad)
    (hu3 : activeVar + activeLookupContOk = 1 → o3 = 1 → ∀ v vs, st.env.drop 3 = v :: vs →
      r2 = Lang.encodeEnv (v :: vs) → (v3 = Lang.encodeVal v ∧ r3 = Lang.encodeEnv vs) ∨ Bad)
    (huCont : activeLkCont = 1 → ∀ s o, st.cont = .lookup s o →
      (savedEnv = Lang.encodeEnv s ∧ origCont = Lang.encodeCont o) ∨ Bad)
    (hlkContH : activeLkCont = 0 → lkContH = Lang.hashPair envPtr cont) :
    Bad ∨ ∃ st', Lang.CEK.step? co st = some st' ∧
      stepOutMatchesState
        (if activeVar = 1 then
          ⟨varCtrl, varEnv, varCont, 1 - (o0 + o1h + o2h + o3)⟩
        else
          ⟨varCtrl, lkEnv, lkCont, 1 - lookupOk⟩) st' := by
  have h4hop : ∀ (idx : Nat), idx < Pasta.q → ctrl.hash = VestaFp.ofNat idx →
      activeVar + activeLookupContOk = 1 →
      Bad ∨ FourHopResult idx st.env (i0 + i1 + i2 + i3) (o0 + o1h + o2h + o3) foundVal r3 := by
    intro idx hlt hx hactAny1
    exact fourHop_resolve hlt st.env hfound
      (by simpa [hx] using hi0) (by simpa [hx] using hi1)
      (by simpa [hx] using hi2) (by simpa [hx] using hi3)
      (by simpa [henv] using hc0) hc1 hc2 hc3 hn1 ho1 hn2 ho2 hn3 ho3 ho0 ho1h ho2h
      (hu0 hactAny1) (hu1 hactAny1) (hu2 hactAny1) (hu3 hactAny1)
  cases st with
  | mk sCtrl sEnv sCont =>
    simp only at hwf hcont_ne hctrl henv hcont hact hu0 hu1 hu2 hu3 huCont h4hop
    rcases hact with ⟨hvar1, hlk0, htagVar⟩ | ⟨hvar0, hlk1, htagLk⟩
    · -- Rule 3: `Tag.var`
      have hne_lk : (Lang.encodeControl sCtrl).tag ≠ Tag.lookupCtrl := by
        rw [htagVar]; intro h'; have := congrArg VestaFp.toNat h'; simp at this
      obtain ⟨e, rfl⟩ := encodeControl_eq_expr_of_ne_lookup hne_lk
      have he_eq : Lang.encodeExpr e = ⟨Tag.var, (Lang.encodeExpr e).hash⟩ := by
        cases h' : Lang.encodeExpr e with
        | mk t hh' => simp only [Lang.encodeControl, h'] at htagVar; subst htagVar; rfl
      obtain ⟨idx, rfl, _⟩ := encodeExpr_eq_var he_eq
      have hidx_lt : idx < Pasta.q := hwf.1
      have hactAny1 : activeVar + activeLookupContOk = 1 := by
        simp [halkContOk, hvar1, hlk0]
      have hx : ctrl.hash = VestaFp.ofNat idx := by
        simpa [Lang.encodeControl, Lang.encodeExpr] using congrArg Ptr.hash hctrl
      simp only [hvar1, ↓reduceIte]
      rcases h4hop idx hidx_lt hx hactAny1 with hbad | hres
      · exact Or.inl hbad
      · right
        have hvarHit : ∀ v, i0 + i1 + i2 + i3 = 1 → o0 + o1h + o2h + o3 = 1 →
            foundVal = Lang.encodeVal v →
            stepOutMatchesState ⟨varCtrl, varEnv, varCont, 1 - (o0 + o1h + o2h + o3)⟩
              ⟨.expr (.val v), sEnv, sCont⟩ := by
          intro v hlt1 hok1' hf
          refine ⟨by simp [hok1', IsBool], ?_⟩
          simp only [hok1', sub_self, zero_ne_one, ↓reduceIte]
          exact ⟨by simpa [hvarCtrl, hlt1, Lang.encodeControl, Lang.encodeExpr] using hf,
                 by simpa [hvarEnv, hlt1] using henv,
                 by simpa [hvarCont, hlt1] using hcont⟩
        have hvarErr : o0 + o1h + o2h + o3 = 0 →
            stepOutMatchesState ⟨varCtrl, varEnv, varCont, 1 - (o0 + o1h + o2h + o3)⟩
              Lang.State.errorState := by
          intro hok0'; simp [stepOutMatchesState, hok0', IsBool]
        rw [cek_step_var co idx sEnv sCont hcont_ne]
        simp only [FourHopResult] at hres
        match idx, sEnv with
        | 0, a0 :: _ => exact ⟨_, rfl, hvarHit a0 hres.1 hres.2.1 hres.2.2⟩
        | 1, _ :: a1 :: _ => exact ⟨_, rfl, hvarHit a1 hres.1 hres.2.1 hres.2.2⟩
        | 2, _ :: _ :: a2 :: _ => exact ⟨_, rfl, hvarHit a2 hres.1 hres.2.1 hres.2.2⟩
        | 3, _ :: _ :: _ :: a3 :: _ => exact ⟨_, rfl, hvarHit a3 hres.1 hres.2.1 hres.2.2⟩
        | idx' + 4, a0 :: a1 :: a2 :: a3 :: rest4 =>
          have ⟨hlt0, hok1', hr3⟩ := hres
          have halc0 : activeLkCont = 0 := by simp [hactiveLkCont, hactiveLookupOk, hlk0]
          refine ⟨_, rfl, by simp [hok1', IsBool], ?_⟩
          simp only [hok1', sub_self, zero_ne_one, ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · rw [hvarCtrl, hlt0]
            simp only [zero_ne_one, ↓reduceIte, hx, Lang.encodeControl, vestaFp_ofNat_add4_sub_four]
          · simpa [hvarEnv, hlt0] using hr3
          · rw [hvarCont, hlt0]
            simp only [zero_ne_one, ↓reduceIte, hlkContH halc0, Lang.encodeCont, henv, hcont]
        | 0, [] | 1, [] | 1, [_] | 2, [] | 2, [_] | 2, [_, _]
        | 3, [] | 3, [_] | 3, [_, _] | 3, [_, _, _]
        | _ + 4, [] | _ + 4, [_] | _ + 4, [_, _] | _ + 4, [_, _, _] =>
          exact ⟨_, rfl, hvarErr hres⟩
    · -- Rule 4: `Tag.lookupCtrl`
      have hctrl_eq : Lang.encodeControl sCtrl = ⟨Tag.lookupCtrl, (Lang.encodeControl sCtrl).hash⟩ := by
        cases h' : Lang.encodeControl sCtrl with
        | mk t hh' => rw [h'] at htagLk; simp only at htagLk; subst htagLk; rfl
      obtain ⟨idx, rfl, _⟩ := encodeControl_eq_lookup hctrl_eq
      have hidx_lt : idx < Pasta.q := hwf.1
      have hx : ctrl.hash = VestaFp.ofNat idx := by
        simpa [Lang.encodeControl] using congrArg Ptr.hash hctrl
      simp only [hvar0, zero_ne_one, ↓reduceIte]
      by_cases hkLk : ∃ savedEnv' origCont', sCont = .lookup savedEnv' origCont'
      · obtain ⟨savedEnv', origCont', rfl⟩ := hkLk
        have hcont1 : contIsLookup = 1 := by
          rw [hcontIsLookup, congrArg Ptr.tag hcont]; simp [Lang.encodeCont]
        have hactAny1 : activeVar + activeLookupContOk = 1 := by
          simp [halkContOk, hvar0, hlk1, hcont1]
        rcases h4hop idx hidx_lt hx hactAny1 with hbad | hres
        · exact Or.inl hbad
        · have hlkHit : ∀ v, i0 + i1 + i2 + i3 = 1 → o0 + o1h + o2h + o3 = 1 →
              foundVal = Lang.encodeVal v →
              Bad ∨ stepOutMatchesState ⟨varCtrl, lkEnv, lkCont, 1 - lookupOk⟩
                ⟨.expr (.val v), savedEnv', origCont'⟩ := by
            intro v hlt1 hok1' hf
            have hlkOk1 : lookupOk = 1 := by simp [hlookupOk, hcont1, hok1']
            have halc1 : activeLkCont = 1 := by
              simp [hactiveLkCont, hactiveLookupOk, hlk1, hlkOk1, hlt1]
            rcases huCont halc1 savedEnv' origCont' rfl with ⟨hsaved_eq, horig_eq⟩ | hbad
            · refine Or.inr ⟨by simp [hlkOk1, IsBool], ?_⟩
              simp only [hlkOk1, sub_self, zero_ne_one, ↓reduceIte]
              exact ⟨by simpa [hvarCtrl, hlt1, Lang.encodeControl, Lang.encodeExpr] using hf,
                     by simpa [hlkEnv, hlt1] using hsaved_eq,
                     by simpa [hlkCont, hlt1] using horig_eq⟩
            · exact Or.inl hbad
          have hlkErr : o0 + o1h + o2h + o3 = 0 →
              stepOutMatchesState ⟨varCtrl, lkEnv, lkCont, 1 - lookupOk⟩
                Lang.State.errorState := by
            intro hok0'
            have hlkOk0 : lookupOk = 0 := by simp [hlookupOk, hok0']
            simp [stepOutMatchesState, hlkOk0, IsBool]
          rw [cek_step_lookup co idx sEnv (.lookup savedEnv' origCont') hcont_ne]
          simp only [FourHopResult] at hres
          match idx, sEnv with
          | 0, a0 :: _ =>
            rcases hlkHit a0 hres.1 hres.2.1 hres.2.2 with hbad | hm
            · exact Or.inl hbad
            · exact Or.inr ⟨_, rfl, hm⟩
          | 1, _ :: a1 :: _ =>
            rcases hlkHit a1 hres.1 hres.2.1 hres.2.2 with hbad | hm
            · exact Or.inl hbad
            · exact Or.inr ⟨_, rfl, hm⟩
          | 2, _ :: _ :: a2 :: _ =>
            rcases hlkHit a2 hres.1 hres.2.1 hres.2.2 with hbad | hm
            · exact Or.inl hbad
            · exact Or.inr ⟨_, rfl, hm⟩
          | 3, _ :: _ :: _ :: a3 :: _ =>
            rcases hlkHit a3 hres.1 hres.2.1 hres.2.2 with hbad | hm
            · exact Or.inl hbad
            · exact Or.inr ⟨_, rfl, hm⟩
          | idx' + 4, _ :: _ :: _ :: _ :: rest4 =>
            have ⟨hlt0, hok1', hr3⟩ := hres
            have hlkOk1 : lookupOk = 1 := by simp [hlookupOk, hcont1, hok1']
            refine Or.inr ⟨_, rfl, by simp [hlkOk1, IsBool], ?_⟩
            simp only [hlkOk1, sub_self, zero_ne_one, ↓reduceIte]
            refine ⟨?_, ?_, ?_⟩
            · rw [hvarCtrl, hlt0]
              simp only [zero_ne_one, ↓reduceIte, hx, Lang.encodeControl, vestaFp_ofNat_add4_sub_four]
            · simpa [hlkEnv, hlt0] using hr3
            · simpa [hlkCont, hlt0] using hcont
          | 0, [] | 1, [] | 1, [_] | 2, [] | 2, [_] | 2, [_, _]
          | 3, [] | 3, [_] | 3, [_, _] | 3, [_, _, _]
          | _ + 4, [] | _ + 4, [_] | _ + 4, [_, _] | _ + 4, [_, _, _] =>
            exact Or.inr ⟨_, rfl, hlkErr hres⟩
      · have hnotLk : ∀ s o, sCont ≠ .lookup s o := fun s o h' => hkLk ⟨s, o, h'⟩
        have hcont0 : contIsLookup = 0 := by
          rw [hcontIsLookup, congrArg Ptr.tag hcont]
          simp [encodeCont_tag_ne_lookupCont hnotLk]
        have hlkOk0 : lookupOk = 0 := by simp [hlookupOk, hcont0]
        refine Or.inr ⟨Lang.State.errorState, ?_, by simp [stepOutMatchesState, hlkOk0, IsBool]⟩
        rw [cek_step_lookup co idx sEnv sCont hcont_ne]
        cases sCont with
        | lookup s o => exact absurd rfl (hnotLk s o)
        | _ => rfl

/-- Intermediate wires from hops 0–1 of `stepVarLookup`. -/
private structure VarLookupP1 where
  contIsLookup : Lin VestaFp
  is0 : Lin VestaFp
  is1 : Lin VestaFp
  is2 : Lin VestaFp
  is3 : Lin VestaFp
  activeLookupContOk : Lin VestaFp
  c0 : Lin VestaFp
  act0 : Lin VestaFp
  v0 : Ptr (Lin VestaFp)
  r0 : Ptr (Lin VestaFp)
  c1 : Lin VestaFp
  need1 : Lin VestaFp
  ok1 : Lin VestaFp
  act1 : Lin VestaFp
  v1 : Ptr (Lin VestaFp)
  r1 : Ptr (Lin VestaFp)

private def VarLookupP1.wfBelow (b : Bool) (m : Nat) (p : VarLookupP1) : Prop :=
  p.contIsLookup.wfBelow b m ∧ p.is0.wfBelow b m ∧ p.is1.wfBelow b m ∧ p.is2.wfBelow b m ∧
  p.is3.wfBelow b m ∧ p.activeLookupContOk.wfBelow b m ∧ p.c0.wfBelow b m ∧
  p.act0.wfBelow b m ∧ p.v0.tag.wfBelow b m ∧ p.v0.hash.wfBelow b m ∧
  p.r0.tag.wfBelow b m ∧ p.r0.hash.wfBelow b m ∧ p.c1.wfBelow b m ∧
  p.need1.wfBelow b m ∧ p.ok1.wfBelow b m ∧ p.act1.wfBelow b m ∧
  p.v1.tag.wfBelow b m ∧ p.v1.hash.wfBelow b m ∧ p.r1.tag.wfBelow b m ∧ p.r1.hash.wfBelow b m

private def VarLookupP1.Eval (env : Env VestaFp) (activeVar activeLookup : Lin VestaFp)
    (ctrl envPtr cont : Ptr (Lin VestaFp)) (p : VarLookupP1) : Prop :=
  p.contIsLookup.eval env = (if cont.tag.eval env = Tag.lookupCont then 1 else 0) ∧
  p.is0.eval env = (if ctrl.hash.eval env = 0 then 1 else 0) ∧
  p.is1.eval env = (if ctrl.hash.eval env = VestaFp.ofNat 1 then 1 else 0) ∧
  p.is2.eval env = (if ctrl.hash.eval env = VestaFp.ofNat 2 then 1 else 0) ∧
  p.is3.eval env = (if ctrl.hash.eval env = VestaFp.ofNat 3 then 1 else 0) ∧
  p.activeLookupContOk.eval env =
    (if activeLookup.eval env = 1 ∧ p.contIsLookup.eval env = 1 then 1 else 0) ∧
  p.c0.eval env = (if envPtr.tag.eval env = Tag.envCons then 1 else 0) ∧
  p.act0.eval env =
    (if (activeVar + p.activeLookupContOk).eval env = 1 ∧ p.c0.eval env = 1 then 1 else 0) ∧
  p.c1.eval env = (if p.r0.tag.eval env = Tag.envCons then 1 else 0) ∧
  p.need1.eval env = (if p.c0.eval env = 1 ∧ (1 - p.is0).eval env = 1 then 1 else 0) ∧
  p.ok1.eval env = (if p.need1.eval env = 1 ∧ p.c1.eval env = 1 then 1 else 0) ∧
  p.act1.eval env =
    (if (activeVar + p.activeLookupContOk).eval env = 1 ∧ p.ok1.eval env = 1 then 1 else 0)

private def VarLookupP1.SoundOpen (env : Env VestaFp) (qs : List (Vector VestaFp 5))
    (envPtr : Ptr (Lin VestaFp)) (p : VarLookupP1) : Prop :=
  (p.act0.eval env = 1 →
    Lang.hashPair (evalShape (In := Ptr) env p.v0) (evalShape (In := Ptr) env p.r0) = envPtr.hash.eval env) ∧
  pairPermInput (evalShape (In := Ptr) env p.v0) (evalShape (In := Ptr) env p.r0) ∈ qs ∧
  (p.act1.eval env = 1 →
    Lang.hashPair (evalShape (In := Ptr) env p.v1) (evalShape (In := Ptr) env p.r1) = p.r0.hash.eval env) ∧
  pairPermInput (evalShape (In := Ptr) env p.v1) (evalShape (In := Ptr) env p.r1) ∈ qs

private def VarLookupP1.HonestOpen (proj : H → Store) (h : H) (env : Env VestaFp)
    (envPtr : Ptr (Lin VestaFp)) (p : VarLookupP1) : Prop :=
  (∀ a b, p.act0.eval env = 1 → (proj h).pairs[envPtr.hash.eval env]? = some (a, b) →
    evalShape (In := Ptr) env p.v0 = a ∧ evalShape (In := Ptr) env p.r0 = b) ∧
  (∀ a b, p.act1.eval env = 1 → (proj h).pairs[p.r0.hash.eval env]? = some (a, b) →
    evalShape (In := Ptr) env p.v1 = a ∧ evalShape (In := Ptr) env p.r1 = b)

private theorem varLookup_hop0_adv {proj : H → Store} {h : H} {env : Env VestaFp}
    {activeVar activeLookup contIsLookup activeLookupContOk c0 act0 : Lin VestaFp}
    {ctrl envPtr cont : Ptr (Lin VestaFp)}
    (hpre : StepVarLookupCompletePre proj h env activeVar activeLookup ctrl envPtr cont)
    (halk : activeLookupContOk.eval env =
      if activeLookup.eval env = 1 ∧ contIsLookup.eval env = 1 then 1 else 0)
    (hc0 : c0.eval env = if envPtr.tag.eval env = Tag.envCons then 1 else 0)
    (hact0 : act0.eval env =
      if (activeVar + activeLookupContOk).eval env = 1 ∧ c0.eval env = 1 then 1 else 0) :
    act0.eval env = 0 ∨
      (act0.eval env = 1 ∧ ∃ a b, (proj h).pairs[envPtr.hash.eval env]? = some (a, b) ∧
        Lang.hashPair a b = envPtr.hash.eval env) := by
  by_cases h1 : act0.eval env = 1
  · right
    have ⟨hactAny1, hc01⟩ : (activeVar + activeLookupContOk).eval env = 1 ∧ c0.eval env = 1 := by
      rw [hact0] at h1; split_ifs at h1 with hc; exact hc; exact absurd h1 zero_ne_one
    rcases hpre with ⟨hv0, hl0⟩ | ⟨st, hact, hstore⟩
    · have h0 : (activeVar + activeLookupContOk).eval env = 0 := by
        simp [Lin.eval_add, hv0, halk, hl0]
      exact absurd (h0.symm.trans hactAny1) zero_ne_one
    · have henvTag : envPtr.tag.eval env = (Lang.encodeEnv st.env).tag := congrArg Ptr.tag hact.2.2.2.1
      have henvHash : envPtr.hash.eval env = (Lang.encodeEnv st.env).hash := congrArg Ptr.hash hact.2.2.2.1
      cases hE0 : st.env with
      | nil =>
        rw [henvTag, hE0] at hc0
        simp [Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons] at hc0
        exact absurd (hc01.symm.trans hc0) one_ne_zero
      | cons a0 rest0 =>
        refine ⟨h1, Lang.encodeVal a0, Lang.encodeEnv rest0, ?_, ?_⟩
        · rw [henvHash, hE0]; exact hstore.1 0 a0 rest0 (by omega) (by simp [hE0])
        · rw [henvHash, hE0]; rfl
  · exact Or.inl ((isBool_of_ite hact0).resolve_right h1)

private theorem varLookup_hop1_adv {proj : H → Store} {h : H} {env : Env VestaFp}
    {activeVar activeLookup contIsLookup activeLookupContOk c0 act0 c1 need1 ok1 act1 is0 : Lin VestaFp}
    {ctrl envPtr cont v0 r0 : Ptr (Lin VestaFp)}
    (hpre : StepVarLookupCompletePre proj h env activeVar activeLookup ctrl envPtr cont)
    (halk : activeLookupContOk.eval env =
      if activeLookup.eval env = 1 ∧ contIsLookup.eval env = 1 then 1 else 0)
    (hc0 : c0.eval env = if envPtr.tag.eval env = Tag.envCons then 1 else 0)
    (hact0 : act0.eval env =
      if (activeVar + activeLookupContOk).eval env = 1 ∧ c0.eval env = 1 then 1 else 0)
    (hp0 : ∀ a b, act0.eval env = 1 → (proj h).pairs[envPtr.hash.eval env]? = some (a, b) →
      evalShape (In := Ptr) env v0 = a ∧ evalShape (In := Ptr) env r0 = b)
    (hc1 : c1.eval env = if r0.tag.eval env = Tag.envCons then 1 else 0)
    (hneed1 : need1.eval env = if c0.eval env = 1 ∧ (1 - is0).eval env = 1 then 1 else 0)
    (hok1 : ok1.eval env = if need1.eval env = 1 ∧ c1.eval env = 1 then 1 else 0)
    (hact1 : act1.eval env =
      if (activeVar + activeLookupContOk).eval env = 1 ∧ ok1.eval env = 1 then 1 else 0) :
    act1.eval env = 0 ∨
      (act1.eval env = 1 ∧ ∃ a b, (proj h).pairs[r0.hash.eval env]? = some (a, b) ∧
        Lang.hashPair a b = r0.hash.eval env) := by
  by_cases h1 : act1.eval env = 1
  · right
    have ⟨hactAny1, hok11⟩ : (activeVar + activeLookupContOk).eval env = 1 ∧ ok1.eval env = 1 := by
      rw [hact1] at h1; split_ifs at h1 with hc; exact hc; exact absurd h1 zero_ne_one
    have ⟨hneed11, hc11⟩ : need1.eval env = 1 ∧ c1.eval env = 1 := by
      rw [hok1] at hok11; split_ifs at hok11 with hc; exact hc; exact absurd hok11 zero_ne_one
    have hc01 : c0.eval env = 1 := by
      rw [hneed1] at hneed11; split_ifs at hneed11 with hc; exact hc.1; exact absurd hneed11 zero_ne_one
    have hact01 : act0.eval env = 1 := by simp [hact0, hactAny1, hc01]
    rcases hpre with ⟨hv0, hl0⟩ | ⟨st, hact, hstore⟩
    · have h0 : (activeVar + activeLookupContOk).eval env = 0 := by
        simp [Lin.eval_add, hv0, halk, hl0]
      exact absurd (h0.symm.trans hactAny1) zero_ne_one
    · have henvTag : envPtr.tag.eval env = (Lang.encodeEnv st.env).tag := congrArg Ptr.tag hact.2.2.2.1
      have henvHash : envPtr.hash.eval env = (Lang.encodeEnv st.env).hash := congrArg Ptr.hash hact.2.2.2.1
      cases hE0 : st.env with
      | nil =>
        rw [henvTag, hE0] at hc0
        simp [Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons] at hc0
        exact absurd (hc01.symm.trans hc0) one_ne_zero
      | cons a0 rest0 =>
        have hpre0 : (proj h).pairs[envPtr.hash.eval env]? =
            some (Lang.encodeVal a0, Lang.encodeEnv rest0) := by
          rw [henvHash, hE0]; exact hstore.1 0 a0 rest0 (by omega) (by simp [hE0])
        have hr0 := (hp0 _ _ hact01 hpre0).2
        cases hE1 : rest0 with
        | nil =>
          have htag : r0.tag.eval env = Tag.envEmpty := by
            simpa [hE1, Lang.encodeEnv, envEmptyPtr] using congrArg Ptr.tag hr0
          rw [htag] at hc1; simp [tag_envEmpty_ne_envCons] at hc1
          exact absurd (hc11.symm.trans hc1) one_ne_zero
        | cons a1 rest1 =>
          have hhash : r0.hash.eval env = (Lang.encodeEnv (a1 :: rest1)).hash := by
            simpa [hE1] using congrArg Ptr.hash hr0
          refine ⟨h1, Lang.encodeVal a1, Lang.encodeEnv rest1, ?_, ?_⟩
          · rw [hhash]; exact hstore.1 1 a1 rest1 (by omega) (by simp [hE0, hE1])
          · rw [hhash]; rfl
  · exact Or.inl ((isBool_of_ite hact1).resolve_right h1)

/-- Intermediate wires from hops 2–3 of `stepVarLookup`. -/
private structure VarLookupP2 where
  c2 : Lin VestaFp
  need2 : Lin VestaFp
  ok2 : Lin VestaFp
  act2 : Lin VestaFp
  v2 : Ptr (Lin VestaFp)
  r2 : Ptr (Lin VestaFp)
  c3 : Lin VestaFp
  need3 : Lin VestaFp
  ok3 : Lin VestaFp
  act3 : Lin VestaFp
  v3 : Ptr (Lin VestaFp)
  r3 : Ptr (Lin VestaFp)

private def VarLookupP2.wfBelow (b : Bool) (m : Nat) (p : VarLookupP2) : Prop :=
  p.c2.wfBelow b m ∧ p.need2.wfBelow b m ∧ p.ok2.wfBelow b m ∧ p.act2.wfBelow b m ∧
  p.v2.tag.wfBelow b m ∧ p.v2.hash.wfBelow b m ∧ p.r2.tag.wfBelow b m ∧ p.r2.hash.wfBelow b m ∧
  p.c3.wfBelow b m ∧ p.need3.wfBelow b m ∧ p.ok3.wfBelow b m ∧ p.act3.wfBelow b m ∧
  p.v3.tag.wfBelow b m ∧ p.v3.hash.wfBelow b m ∧ p.r3.tag.wfBelow b m ∧ p.r3.hash.wfBelow b m

private def VarLookupP2.Eval (env : Env VestaFp) (activeVar : Lin VestaFp)
    (p1 : VarLookupP1) (p2 : VarLookupP2) : Prop :=
  p2.c2.eval env = (if p1.r1.tag.eval env = Tag.envCons then 1 else 0) ∧
  p2.need2.eval env = (if p1.ok1.eval env = 1 ∧ (1 - p1.is1).eval env = 1 then 1 else 0) ∧
  p2.ok2.eval env = (if p2.need2.eval env = 1 ∧ p2.c2.eval env = 1 then 1 else 0) ∧
  p2.act2.eval env =
    (if (activeVar + p1.activeLookupContOk).eval env = 1 ∧ p2.ok2.eval env = 1 then 1 else 0) ∧
  p2.c3.eval env = (if p2.r2.tag.eval env = Tag.envCons then 1 else 0) ∧
  p2.need3.eval env = (if p2.ok2.eval env = 1 ∧ (1 - p1.is2).eval env = 1 then 1 else 0) ∧
  p2.ok3.eval env = (if p2.need3.eval env = 1 ∧ p2.c3.eval env = 1 then 1 else 0) ∧
  p2.act3.eval env =
    (if (activeVar + p1.activeLookupContOk).eval env = 1 ∧ p2.ok3.eval env = 1 then 1 else 0)

private def VarLookupP2.SoundOpen (env : Env VestaFp) (qs : List (Vector VestaFp 5))
    (p1 : VarLookupP1) (p2 : VarLookupP2) : Prop :=
  (p2.act2.eval env = 1 →
    Lang.hashPair (evalShape (In := Ptr) env p2.v2) (evalShape (In := Ptr) env p2.r2) = p1.r1.hash.eval env) ∧
  pairPermInput (evalShape (In := Ptr) env p2.v2) (evalShape (In := Ptr) env p2.r2) ∈ qs ∧
  (p2.act3.eval env = 1 →
    Lang.hashPair (evalShape (In := Ptr) env p2.v3) (evalShape (In := Ptr) env p2.r3) = p2.r2.hash.eval env) ∧
  pairPermInput (evalShape (In := Ptr) env p2.v3) (evalShape (In := Ptr) env p2.r3) ∈ qs

private def VarLookupP2.HonestOpen (proj : H → Store) (h : H) (env : Env VestaFp)
    (p1 : VarLookupP1) (p2 : VarLookupP2) : Prop :=
  (∀ a b, p2.act2.eval env = 1 → (proj h).pairs[p1.r1.hash.eval env]? = some (a, b) →
    evalShape (In := Ptr) env p2.v2 = a ∧ evalShape (In := Ptr) env p2.r2 = b) ∧
  (∀ a b, p2.act3.eval env = 1 → (proj h).pairs[p2.r2.hash.eval env]? = some (a, b) →
    evalShape (In := Ptr) env p2.v3 = a ∧ evalShape (In := Ptr) env p2.r3 = b)

private theorem varLookup_hop2_adv {proj : H → Store} {h : H} {env : Env VestaFp}
    {activeVar activeLookup : Lin VestaFp} {ctrl envPtr cont : Ptr (Lin VestaFp)}
    {p1 : VarLookupP1} {c2 need2 ok2 act2 : Lin VestaFp}
    (hpre : StepVarLookupCompletePre proj h env activeVar activeLookup ctrl envPtr cont)
    (hp1E : p1.Eval env activeVar activeLookup ctrl envPtr cont)
    (hp1H : p1.HonestOpen proj h env envPtr)
    (hc2 : c2.eval env = if p1.r1.tag.eval env = Tag.envCons then 1 else 0)
    (hneed2 : need2.eval env = if p1.ok1.eval env = 1 ∧ (1 - p1.is1).eval env = 1 then 1 else 0)
    (hok2 : ok2.eval env = if need2.eval env = 1 ∧ c2.eval env = 1 then 1 else 0)
    (hact2 : act2.eval env =
      if (activeVar + p1.activeLookupContOk).eval env = 1 ∧ ok2.eval env = 1 then 1 else 0) :
    act2.eval env = 0 ∨
      (act2.eval env = 1 ∧ ∃ a b, (proj h).pairs[p1.r1.hash.eval env]? = some (a, b) ∧
        Lang.hashPair a b = p1.r1.hash.eval env) := by
  by_cases h1 : act2.eval env = 1
  · right
    obtain ⟨_, _, _, _, _, halk, hc0, hact0, hc1, hneed1, hok1, hact1⟩ := hp1E
    have ⟨hactAny1, hok21⟩ : (activeVar + p1.activeLookupContOk).eval env = 1 ∧ ok2.eval env = 1 := by
      rw [hact2] at h1; split_ifs at h1 with hc; exact hc; exact absurd h1 zero_ne_one
    have ⟨hneed21, hc21⟩ : need2.eval env = 1 ∧ c2.eval env = 1 := by
      rw [hok2] at hok21; split_ifs at hok21 with hc; exact hc; exact absurd hok21 zero_ne_one
    have hok11 : p1.ok1.eval env = 1 := by
      rw [hneed2] at hneed21; split_ifs at hneed21 with hc; exact hc.1; exact absurd hneed21 zero_ne_one
    have ⟨hneed11, hc11⟩ : p1.need1.eval env = 1 ∧ p1.c1.eval env = 1 := by
      rw [hok1] at hok11; split_ifs at hok11 with hc; exact hc; exact absurd hok11 zero_ne_one
    have hc01 : p1.c0.eval env = 1 := by
      rw [hneed1] at hneed11; split_ifs at hneed11 with hc; exact hc.1; exact absurd hneed11 zero_ne_one
    have hact01 : p1.act0.eval env = 1 := by simp [hact0, hactAny1, hc01]
    have hact11 : p1.act1.eval env = 1 := by simp [hact1, hactAny1, hok11]
    rcases hpre with ⟨hv0, hl0⟩ | ⟨st, hact, hstore⟩
    · have h0 : (activeVar + p1.activeLookupContOk).eval env = 0 := by
        simp [Lin.eval_add, hv0, halk, hl0]
      exact absurd (h0.symm.trans hactAny1) zero_ne_one
    · have henvTag : envPtr.tag.eval env = (Lang.encodeEnv st.env).tag := congrArg Ptr.tag hact.2.2.2.1
      have henvHash : envPtr.hash.eval env = (Lang.encodeEnv st.env).hash := congrArg Ptr.hash hact.2.2.2.1
      cases hE0 : st.env with
      | nil =>
        rw [henvTag, hE0] at hc0; simp [Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons] at hc0
        exact absurd (hc01.symm.trans hc0) one_ne_zero
      | cons a0 rest0 =>
        have hr0 := (hp1H.1 _ _ hact01 (by rw [henvHash, hE0]; exact hstore.1 0 a0 rest0 (by omega) (by simp [hE0]))).2
        cases hE1 : rest0 with
        | nil =>
          have htag : p1.r0.tag.eval env = Tag.envEmpty := by
            simpa [hE1, Lang.encodeEnv, envEmptyPtr] using congrArg Ptr.tag hr0
          rw [htag] at hc1; simp [tag_envEmpty_ne_envCons] at hc1
          exact absurd (hc11.symm.trans hc1) one_ne_zero
        | cons a1 rest1 =>
          have hhash1 : p1.r0.hash.eval env = (Lang.encodeEnv (a1 :: rest1)).hash := by
            simpa [hE1] using congrArg Ptr.hash hr0
          have hr1 := (hp1H.2 _ _ hact11 (by rw [hhash1]; exact hstore.1 1 a1 rest1 (by omega) (by simp [hE0, hE1]))).2
          cases hE2 : rest1 with
          | nil =>
            have htag : p1.r1.tag.eval env = Tag.envEmpty := by
              simpa [hE2, Lang.encodeEnv, envEmptyPtr] using congrArg Ptr.tag hr1
            rw [htag] at hc2; simp [tag_envEmpty_ne_envCons] at hc2
            exact absurd (hc21.symm.trans hc2) one_ne_zero
          | cons a2 rest2 =>
            have hhash2 : p1.r1.hash.eval env = (Lang.encodeEnv (a2 :: rest2)).hash := by
              simpa [hE2] using congrArg Ptr.hash hr1
            refine ⟨h1, Lang.encodeVal a2, Lang.encodeEnv rest2, ?_, ?_⟩
            · rw [hhash2]; exact hstore.1 2 a2 rest2 (by omega) (by simp [hE0, hE1, hE2])
            · rw [hhash2]; rfl
  · exact Or.inl ((isBool_of_ite hact2).resolve_right h1)

private theorem varLookup_hop3_adv {proj : H → Store} {h : H} {env : Env VestaFp}
    {activeVar activeLookup : Lin VestaFp} {ctrl envPtr cont : Ptr (Lin VestaFp)}
    {p1 : VarLookupP1} {c2 need2 ok2 act2 c3 need3 ok3 act3 : Lin VestaFp}
    {v2 r2 : Ptr (Lin VestaFp)}
    (hpre : StepVarLookupCompletePre proj h env activeVar activeLookup ctrl envPtr cont)
    (hp1E : p1.Eval env activeVar activeLookup ctrl envPtr cont)
    (hp1H : p1.HonestOpen proj h env envPtr)
    (hc2 : c2.eval env = if p1.r1.tag.eval env = Tag.envCons then 1 else 0)
    (hneed2 : need2.eval env = if p1.ok1.eval env = 1 ∧ (1 - p1.is1).eval env = 1 then 1 else 0)
    (hok2 : ok2.eval env = if need2.eval env = 1 ∧ c2.eval env = 1 then 1 else 0)
    (hact2 : act2.eval env =
      if (activeVar + p1.activeLookupContOk).eval env = 1 ∧ ok2.eval env = 1 then 1 else 0)
    (hp2 : ∀ a b, act2.eval env = 1 → (proj h).pairs[p1.r1.hash.eval env]? = some (a, b) →
      evalShape (In := Ptr) env v2 = a ∧ evalShape (In := Ptr) env r2 = b)
    (hc3 : c3.eval env = if r2.tag.eval env = Tag.envCons then 1 else 0)
    (hneed3 : need3.eval env = if ok2.eval env = 1 ∧ (1 - p1.is2).eval env = 1 then 1 else 0)
    (hok3 : ok3.eval env = if need3.eval env = 1 ∧ c3.eval env = 1 then 1 else 0)
    (hact3 : act3.eval env =
      if (activeVar + p1.activeLookupContOk).eval env = 1 ∧ ok3.eval env = 1 then 1 else 0) :
    act3.eval env = 0 ∨
      (act3.eval env = 1 ∧ ∃ a b, (proj h).pairs[r2.hash.eval env]? = some (a, b) ∧
        Lang.hashPair a b = r2.hash.eval env) := by
  by_cases h1 : act3.eval env = 1
  · right
    obtain ⟨_, _, _, _, _, halk, hc0, hact0, hc1, hneed1, hok1, hact1⟩ := hp1E
    have ⟨hactAny1, hok31⟩ : (activeVar + p1.activeLookupContOk).eval env = 1 ∧ ok3.eval env = 1 := by
      rw [hact3] at h1; split_ifs at h1 with hc; exact hc; exact absurd h1 zero_ne_one
    have ⟨hneed31, hc31⟩ : need3.eval env = 1 ∧ c3.eval env = 1 := by
      rw [hok3] at hok31; split_ifs at hok31 with hc; exact hc; exact absurd hok31 zero_ne_one
    have hok21 : ok2.eval env = 1 := by
      rw [hneed3] at hneed31; split_ifs at hneed31 with hc; exact hc.1; exact absurd hneed31 zero_ne_one
    have ⟨hneed21, hc21⟩ : need2.eval env = 1 ∧ c2.eval env = 1 := by
      rw [hok2] at hok21; split_ifs at hok21 with hc; exact hc; exact absurd hok21 zero_ne_one
    have hok11 : p1.ok1.eval env = 1 := by
      rw [hneed2] at hneed21; split_ifs at hneed21 with hc; exact hc.1; exact absurd hneed21 zero_ne_one
    have ⟨hneed11, hc11⟩ : p1.need1.eval env = 1 ∧ p1.c1.eval env = 1 := by
      rw [hok1] at hok11; split_ifs at hok11 with hc; exact hc; exact absurd hok11 zero_ne_one
    have hc01 : p1.c0.eval env = 1 := by
      rw [hneed1] at hneed11; split_ifs at hneed11 with hc; exact hc.1; exact absurd hneed11 zero_ne_one
    have hact01 : p1.act0.eval env = 1 := by simp [hact0, hactAny1, hc01]
    have hact11 : p1.act1.eval env = 1 := by simp [hact1, hactAny1, hok11]
    have hact21 : act2.eval env = 1 := by simp [hact2, hactAny1, hok21]
    rcases hpre with ⟨hv0, hl0⟩ | ⟨st, hact, hstore⟩
    · have h0 : (activeVar + p1.activeLookupContOk).eval env = 0 := by
        simp [Lin.eval_add, hv0, halk, hl0]
      exact absurd (h0.symm.trans hactAny1) zero_ne_one
    · have henvTag : envPtr.tag.eval env = (Lang.encodeEnv st.env).tag := congrArg Ptr.tag hact.2.2.2.1
      have henvHash : envPtr.hash.eval env = (Lang.encodeEnv st.env).hash := congrArg Ptr.hash hact.2.2.2.1
      cases hE0 : st.env with
      | nil =>
        rw [henvTag, hE0] at hc0; simp [Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons] at hc0
        exact absurd (hc01.symm.trans hc0) one_ne_zero
      | cons a0 rest0 =>
        have hr0 := (hp1H.1 _ _ hact01 (by rw [henvHash, hE0]; exact hstore.1 0 a0 rest0 (by omega) (by simp [hE0]))).2
        cases hE1 : rest0 with
        | nil =>
          have htag : p1.r0.tag.eval env = Tag.envEmpty := by
            simpa [hE1, Lang.encodeEnv, envEmptyPtr] using congrArg Ptr.tag hr0
          rw [htag] at hc1; simp [tag_envEmpty_ne_envCons] at hc1
          exact absurd (hc11.symm.trans hc1) one_ne_zero
        | cons a1 rest1 =>
          have hhash1 : p1.r0.hash.eval env = (Lang.encodeEnv (a1 :: rest1)).hash := by
            simpa [hE1] using congrArg Ptr.hash hr0
          have hr1 := (hp1H.2 _ _ hact11 (by rw [hhash1]; exact hstore.1 1 a1 rest1 (by omega) (by simp [hE0, hE1]))).2
          cases hE2 : rest1 with
          | nil =>
            have htag : p1.r1.tag.eval env = Tag.envEmpty := by
              simpa [hE2, Lang.encodeEnv, envEmptyPtr] using congrArg Ptr.tag hr1
            rw [htag] at hc2; simp [tag_envEmpty_ne_envCons] at hc2
            exact absurd (hc21.symm.trans hc2) one_ne_zero
          | cons a2 rest2 =>
            have hhash2 : p1.r1.hash.eval env = (Lang.encodeEnv (a2 :: rest2)).hash := by
              simpa [hE2] using congrArg Ptr.hash hr1
            have hr2 := (hp2 _ _ hact21 (by rw [hhash2]; exact hstore.1 2 a2 rest2 (by omega) (by simp [hE0, hE1, hE2]))).2
            cases hE3 : rest2 with
            | nil =>
              have htag : r2.tag.eval env = Tag.envEmpty := by
                simpa [hE3, Lang.encodeEnv, envEmptyPtr] using congrArg Ptr.tag hr2
              rw [htag] at hc3; simp [tag_envEmpty_ne_envCons] at hc3
              exact absurd (hc31.symm.trans hc3) one_ne_zero
            | cons a3 rest3 =>
              have hhash3 : r2.hash.eval env = (Lang.encodeEnv (a3 :: rest3)).hash := by
                simpa [hE3] using congrArg Ptr.hash hr2
              refine ⟨h1, Lang.encodeVal a3, Lang.encodeEnv rest3, ?_, ?_⟩
              · rw [hhash3]; exact hstore.1 3 a3 rest3 (by omega) (by simp [hE0, hE1, hE2, hE3])
              · rw [hhash3]; rfl
  · exact Or.inl ((isBool_of_ite hact3).resolve_right h1)

private theorem varLookup_varOk_isBool {env : Env VestaFp}
    {activeVar activeLookup : Lin VestaFp} {ctrl envPtr cont : Ptr (Lin VestaFp)}
    {p1 : VarLookupP1} {p2 : VarLookupP2} {ok0 ok1Hit ok2Hit : Lin VestaFp}
    (hp1E : p1.Eval env activeVar activeLookup ctrl envPtr cont)
    (hp2E : p2.Eval env activeVar p1)
    (hok0 : ok0.eval env = if p1.is0.eval env = 1 ∧ p1.c0.eval env = 1 then 1 else 0)
    (hok1Hit : ok1Hit.eval env = if p1.is1.eval env = 1 ∧ p1.ok1.eval env = 1 then 1 else 0)
    (hok2Hit : ok2Hit.eval env = if p1.is2.eval env = 1 ∧ p2.ok2.eval env = 1 then 1 else 0) :
    IsBool ((ok0 + ok1Hit + ok2Hit + p2.ok3).eval env) := by
  obtain ⟨_, hi0, hi1, hi2, _, _, hc0, _, hc1, hn1, ho1, _⟩ := hp1E
  obtain ⟨hc2, hn2, ho2, _, hc3, hn3, ho3, _⟩ := hp2E
  have h1 := varOk_isBool (ctrl.hash.eval env) (p1.c0.eval env) (p1.c1.eval env)
    (p2.c2.eval env) (p2.c3.eval env)
    (isBool_of_ite hc0) (isBool_of_ite hc1) (isBool_of_ite hc2) (isBool_of_ite hc3)
  simp only [Lin.eval_add, hok0, hok1Hit, hok2Hit, ho3, hn3, ho2, hn2, ho1, hn1,
    Lin.eval_sub, Lin.eval_one, hi0, hi1, hi2]
  exact h1

private theorem varLookup_isLt4_isBool {env : Env VestaFp}
    {activeVar activeLookup : Lin VestaFp} {ctrl envPtr cont : Ptr (Lin VestaFp)}
    {p1 : VarLookupP1}
    (hp1E : p1.Eval env activeVar activeLookup ctrl envPtr cont) :
    IsBool ((p1.is0 + p1.is1 + p1.is2 + p1.is3).eval env) := by
  obtain ⟨_, hi0, hi1, hi2, hi3, _⟩ := hp1E
  simp only [Lin.eval_add, hi0, hi1, hi2, hi3]
  exact isLt4_isBool _

private theorem varLookup_cont_adv {proj : H → Store} {h : H} {env : Env VestaFp}
    {activeVar activeLookup : Lin VestaFp} {ctrl envPtr cont : Ptr (Lin VestaFp)}
    {p1 : VarLookupP1} {varOk lookupOk activeLookupOk activeLkCont : Lin VestaFp}
    (hpre : StepVarLookupCompletePre proj h env activeVar activeLookup ctrl envPtr cont)
    (hp1E : p1.Eval env activeVar activeLookup ctrl envPtr cont)
    (hlookupOk : lookupOk.eval env = if p1.contIsLookup.eval env = 1 ∧ varOk.eval env = 1 then 1 else 0)
    (hactLkOk : activeLookupOk.eval env = if activeLookup.eval env = 1 ∧ lookupOk.eval env = 1 then 1 else 0)
    (hactLkCont : activeLkCont.eval env =
      if activeLookupOk.eval env = 1 ∧ (p1.is0 + p1.is1 + p1.is2 + p1.is3).eval env = 1 then 1 else 0) :
    IsBool (activeLkCont.eval env) ∧
    (activeLkCont.eval env = 0 ∨
      (activeLkCont.eval env = 1 ∧ ∃ x y, (proj h).pairs[cont.hash.eval env]? = some (x, y) ∧
        Lang.hashPair x y = cont.hash.eval env)) := by
  have hB : IsBool (activeLkCont.eval env) := isBool_of_ite hactLkCont
  refine ⟨hB, ?_⟩
  by_cases h1 : activeLkCont.eval env = 1
  · right
    have hactLkOk1 : activeLookupOk.eval env = 1 := by
      rw [hactLkCont] at h1; split_ifs at h1 with hc; exact hc.1; exact absurd h1 zero_ne_one
    have ⟨hlk1, hlkOk1⟩ : activeLookup.eval env = 1 ∧ lookupOk.eval env = 1 := by
      rw [hactLkOk] at hactLkOk1; split_ifs at hactLkOk1 with hc; exact hc; exact absurd hactLkOk1 zero_ne_one
    have hcont1 : p1.contIsLookup.eval env = 1 := by
      rw [hlookupOk] at hlkOk1; split_ifs at hlkOk1 with hc; exact hc.1; exact absurd hlkOk1 zero_ne_one
    rcases hpre with ⟨_, hl0⟩ | ⟨st, hact, hstore⟩
    · exact absurd (hl0.symm.trans hlk1) zero_ne_one
    · have hcontEq : evalShape (In := Ptr) env cont = Lang.encodeCont st.cont := hact.2.2.2.2.1
      have hcontTag : cont.tag.eval env = Tag.lookupCont := by
        have hc := hp1E.1; rw [hc] at hcont1; split_ifs at hcont1 with heq; exact heq; exact absurd hcont1 zero_ne_one
      have hcontEnc : Lang.encodeCont st.cont = ⟨Tag.lookupCont, (Lang.encodeCont st.cont).hash⟩ := by
        cases h' : Lang.encodeCont st.cont with
        | mk t hh' =>
          have ht : t = Tag.lookupCont := by
            have := congrArg Ptr.tag hcontEq; rw [h'] at this; exact this.symm.trans hcontTag
          subst ht; rfl
      obtain ⟨savedEnv, origCont, hstCont, _⟩ := encodeCont_eq_lookup hcontEnc
      have hcontHash : cont.hash.eval env = Lang.hashPair (Lang.encodeEnv savedEnv) (Lang.encodeCont origCont) := by
        have := congrArg Ptr.hash hcontEq; simpa [hstCont, Lang.encodeCont] using this
      refine ⟨h1, Lang.encodeEnv savedEnv, Lang.encodeCont origCont, ?_, hcontHash.symm⟩
      rw [hcontHash]; exact hstore.2 savedEnv origCont hstCont
  · exact Or.inl (hB.resolve_right h1)

private theorem varLookup_honest_hops {proj : H → Store} {h : H} {env : Env VestaFp}
    {activeVar activeLookup : Lin VestaFp} {ctrl envPtr cont : Ptr (Lin VestaFp)}
    {p1 : VarLookupP1} {p2 : VarLookupP2} {st : Lang.State}
    (hact : StepVarLookupActivePre env activeVar activeLookup ctrl envPtr cont st)
    (hstore : VarLookupStoreReady (proj h) st)
    (hp1E : p1.Eval env activeVar activeLookup ctrl envPtr cont)
    (hp1H : p1.HonestOpen proj h env envPtr)
    (hp2E : p2.Eval env activeVar p1)
    (hp2H : p2.HonestOpen proj h env p1) :
    ((activeVar + p1.activeLookupContOk).eval env = 1 → p1.c0.eval env = 1 →
      ∀ v vs, st.env = v :: vs →
        (evalShape (In := Ptr) env p1.v0 = Lang.encodeVal v ∧
         evalShape (In := Ptr) env p1.r0 = Lang.encodeEnv vs) ∨ False) ∧
    ((activeVar + p1.activeLookupContOk).eval env = 1 → p1.ok1.eval env = 1 →
      ∀ v vs, st.env.drop 1 = v :: vs →
        evalShape (In := Ptr) env p1.r0 = Lang.encodeEnv (v :: vs) →
        (evalShape (In := Ptr) env p1.v1 = Lang.encodeVal v ∧
         evalShape (In := Ptr) env p1.r1 = Lang.encodeEnv vs) ∨ False) ∧
    ((activeVar + p1.activeLookupContOk).eval env = 1 → p2.ok2.eval env = 1 →
      ∀ v vs, st.env.drop 2 = v :: vs →
        evalShape (In := Ptr) env p1.r1 = Lang.encodeEnv (v :: vs) →
        (evalShape (In := Ptr) env p2.v2 = Lang.encodeVal v ∧
         evalShape (In := Ptr) env p2.r2 = Lang.encodeEnv vs) ∨ False) ∧
    ((activeVar + p1.activeLookupContOk).eval env = 1 → p2.ok3.eval env = 1 →
      ∀ v vs, st.env.drop 3 = v :: vs →
        evalShape (In := Ptr) env p2.r2 = Lang.encodeEnv (v :: vs) →
        (evalShape (In := Ptr) env p2.v3 = Lang.encodeVal v ∧
         evalShape (In := Ptr) env p2.r3 = Lang.encodeEnv vs) ∨ False) := by
  have henvHash : envPtr.hash.eval env = (Lang.encodeEnv st.env).hash := congrArg Ptr.hash hact.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hactAny1 hc01 v vs hE
    have hact01 : p1.act0.eval env = 1 := by simp [hp1E.2.2.2.2.2.2.2.1, hactAny1, hc01]
    exact Or.inl (hp1H.1 _ _ hact01 (by rw [henvHash, hE]; exact hstore.1 0 v vs (by omega) (by simp [hE])))
  · intro hactAny1 hok11 v vs hE hr0
    have hact11 : p1.act1.eval env = 1 := by simp [hp1E.2.2.2.2.2.2.2.2.2.2.2, hactAny1, hok11]
    have hh : p1.r0.hash.eval env = Lang.hashPair (Lang.encodeVal v) (Lang.encodeEnv vs) :=
      congrArg Ptr.hash hr0
    exact Or.inl (hp1H.2 _ _ hact11 (by rw [hh]; exact hstore.1 1 v vs (by omega) hE))
  · intro hactAny1 hok21 v vs hE hr1
    have hact21 : p2.act2.eval env = 1 := by simp [hp2E.2.2.2.1, hactAny1, hok21]
    have hh : p1.r1.hash.eval env = Lang.hashPair (Lang.encodeVal v) (Lang.encodeEnv vs) :=
      congrArg Ptr.hash hr1
    exact Or.inl (hp2H.1 _ _ hact21 (by rw [hh]; exact hstore.1 2 v vs (by omega) hE))
  · intro hactAny1 hok31 v vs hE hr2
    have hact31 : p2.act3.eval env = 1 := by simp [hp2E.2.2.2.2.2.2.2, hactAny1, hok31]
    have hh : p2.r2.hash.eval env = Lang.hashPair (Lang.encodeVal v) (Lang.encodeEnv vs) :=
      congrArg Ptr.hash hr2
    exact Or.inl (hp2H.2 _ _ hact31 (by rw [hh]; exact hstore.1 3 v vs (by omega) hE))

private theorem varLookup_foundVal_tag {proj : H → Store} {h : H} {env : Env VestaFp}
    {activeVar activeLookup : Lin VestaFp} {ctrl envPtr cont : Ptr (Lin VestaFp)}
    {p1 : VarLookupP1} {p2 : VarLookupP2}
    {ok0 ok1Hit ok2Hit lookupOk activeLookupOk activeVarOk activeVarFound : Lin VestaFp}
    {foundVal : Ptr (Lin VestaFp)}
    (hpre : StepVarLookupCompletePre proj h env activeVar activeLookup ctrl envPtr cont)
    (hp1E : p1.Eval env activeVar activeLookup ctrl envPtr cont)
    (hp1H : p1.HonestOpen proj h env envPtr)
    (hp2E : p2.Eval env activeVar p1)
    (hp2H : p2.HonestOpen proj h env p1)
    (hok0 : ok0.eval env = if p1.is0.eval env = 1 ∧ p1.c0.eval env = 1 then 1 else 0)
    (hok1Hit : ok1Hit.eval env = if p1.is1.eval env = 1 ∧ p1.ok1.eval env = 1 then 1 else 0)
    (hok2Hit : ok2Hit.eval env = if p1.is2.eval env = 1 ∧ p2.ok2.eval env = 1 then 1 else 0)
    (hlookupOk : lookupOk.eval env =
      if p1.contIsLookup.eval env = 1 ∧ (ok0 + ok1Hit + ok2Hit + p2.ok3).eval env = 1 then 1 else 0)
    (hactLkOk : activeLookupOk.eval env =
      if activeLookup.eval env = 1 ∧ lookupOk.eval env = 1 then 1 else 0)
    (hfoundVal : evalShape (In := Ptr) env foundVal =
      weightedSumPtr [(p1.is0.eval env, evalShape (In := Ptr) env p1.v0),
        (p1.is1.eval env, evalShape (In := Ptr) env p1.v1),
        (p1.is2.eval env, evalShape (In := Ptr) env p2.v2),
        (p1.is3.eval env, evalShape (In := Ptr) env p2.v3)])
    (hactVarOk : activeVarOk.eval env =
      if activeVar.eval env = 1 ∧ (ok0 + ok1Hit + ok2Hit + p2.ok3).eval env = 1 then 1 else 0)
    (hactVarFound : activeVarFound.eval env =
      if (activeVarOk + activeLookupOk).eval env = 1 ∧
         (p1.is0 + p1.is1 + p1.is2 + p1.is3).eval env = 1 then 1 else 0) :
    IsBool (activeVarFound.eval env) ∧
    (activeVarFound.eval env = 1 → (foundVal.tag.eval env).toNat < 8) := by
  refine ⟨isBool_of_ite hactVarFound, ?_⟩
  intro hf1
  have ⟨hsum1, hlt4_1⟩ : (activeVarOk + activeLookupOk).eval env = 1 ∧
      (p1.is0 + p1.is1 + p1.is2 + p1.is3).eval env = 1 := by
    rw [hactVarFound] at hf1; split_ifs at hf1 with hc; exact hc; exact absurd hf1 zero_ne_one
  rcases hpre with ⟨hv0, hl0⟩ | ⟨st, hact, hstore⟩
  · have hs0 : (activeVarOk + activeLookupOk).eval env = 0 := by
      simp [Lin.eval_add, hactVarOk, hactLkOk, hv0, hl0]
    exact absurd (hs0.symm.trans hsum1) zero_ne_one
  · have ⟨havB, halB, hdisj⟩ := stepVarLookupCompletePre_bools (Or.inr ⟨st, hact, hstore⟩)
    have ⟨hu0, hu1, hu2, hu3⟩ := varLookup_honest_hops hact hstore hp1E hp1H hp2E hp2H
    have hfound_val : ∀ (idx : Nat), idx < Pasta.q → ctrl.hash.eval env = VestaFp.ofNat idx →
        (activeVar + p1.activeLookupContOk).eval env = 1 →
        ok0.eval env + ok1Hit.eval env + ok2Hit.eval env + p2.ok3.eval env = 1 →
        (foundVal.tag.eval env).toNat < 8 := by
      intro idx hlt hx hactAny1 hok1'
      have h4 := fourHop_resolve (Bad := False) hlt st.env hfoundVal
        (by simpa [hx] using hp1E.2.1) (by simpa [hx] using hp1E.2.2.1)
        (by simpa [hx] using hp1E.2.2.2.1) (by simpa [hx] using hp1E.2.2.2.2.1)
        (by simpa [evalShape_ptr] using congrArg Ptr.tag hact.2.2.2.1 ▸ hp1E.2.2.2.2.2.2.1)
        hp1E.2.2.2.2.2.2.2.2.1
        hp2E.1 hp2E.2.2.2.2.1
        (by simpa [Lin.eval_sub, Lin.eval_one] using hp1E.2.2.2.2.2.2.2.2.2.1)
        hp1E.2.2.2.2.2.2.2.2.2.2.1
        (by simpa [Lin.eval_sub, Lin.eval_one] using hp2E.2.1)
        hp2E.2.2.1
        (by simpa [Lin.eval_sub, Lin.eval_one] using hp2E.2.2.2.2.2.1)
        hp2E.2.2.2.2.2.2.1
        hok0 hok1Hit hok2Hit
        (hu0 hactAny1) (hu1 hactAny1) (hu2 hactAny1) (hu3 hactAny1)
      have hres := h4.resolve_left id
      simp only [FourHopResult] at hres
      simp only [Lin.eval_add] at hlt4_1
      revert hres
      match idx, st.env with
      | 0, a0 :: _ =>
        intro hres
        rw [show foundVal.tag.eval env = (evalShape (In := Ptr) env foundVal).tag from rfl, hres.2.2]
        exact (encodeVal_wellFormedVal a0).1
      | 1, _ :: a1 :: _ =>
        intro hres
        rw [show foundVal.tag.eval env = (evalShape (In := Ptr) env foundVal).tag from rfl, hres.2.2]
        exact (encodeVal_wellFormedVal a1).1
      | 2, _ :: _ :: a2 :: _ =>
        intro hres
        rw [show foundVal.tag.eval env = (evalShape (In := Ptr) env foundVal).tag from rfl, hres.2.2]
        exact (encodeVal_wellFormedVal a2).1
      | 3, _ :: _ :: _ :: a3 :: _ =>
        intro hres
        rw [show foundVal.tag.eval env = (evalShape (In := Ptr) env foundVal).tag from rfl, hres.2.2]
        exact (encodeVal_wellFormedVal a3).1
      | _ + 4, _ :: _ :: _ :: _ :: _ =>
        intro hres; exact absurd (hres.1.symm.trans hlt4_1) zero_ne_one
      | 0, [] | 1, [] | 1, [_] | 2, [] | 2, [_] | 2, [_, _]
      | 3, [] | 3, [_] | 3, [_, _] | 3, [_, _, _]
      | _ + 4, [] | _ + 4, [_] | _ + 4, [_, _] | _ + 4, [_, _, _] =>
        intro hres; exact absurd (hres.symm.trans hok1') zero_ne_one
    have hdisjOk : ¬ (activeVarOk.eval env = 1 ∧ activeLookupOk.eval env = 1) := by
      intro ⟨h1, h2⟩
      rw [hactVarOk] at h1; rw [hactLkOk] at h2
      split_ifs at h1 with hc1
      · split_ifs at h2 with hc2
        · exact hdisj ⟨hc1.1, hc2.1⟩
        · exact zero_ne_one h2
      · exact zero_ne_one h1
    rcases (isBool_eq_one_add_of_disjoint (isBool_of_ite hactVarOk) (isBool_of_ite hactLkOk)
      hdisjOk).mp (by simpa [Lin.eval_add] using hsum1) with hv1 | hl1
    · have ⟨hvar1, hok1'⟩ : activeVar.eval env = 1 ∧
          (ok0 + ok1Hit + ok2Hit + p2.ok3).eval env = 1 := by
        rw [hactVarOk] at hv1; split_ifs at hv1 with hc; exact hc; exact absurd hv1 zero_ne_one
      rcases hact.2.2.2.2.2 with ⟨_, hlk0, htagVar⟩ | ⟨hvar0, _, _⟩
      · have hne_lk : (Lang.encodeControl st.control).tag ≠ Tag.lookupCtrl := by
          rw [htagVar]; intro h'; have := congrArg VestaFp.toNat h'; simp at this
        obtain ⟨e, he⟩ := encodeControl_eq_expr_of_ne_lookup hne_lk
        have he_eq : Lang.encodeExpr e = ⟨Tag.var, (Lang.encodeExpr e).hash⟩ := by
          cases h' : Lang.encodeExpr e; rw [he] at htagVar; simp [Lang.encodeControl, h'] at htagVar; subst htagVar; rfl
        obtain ⟨idx, rfl, _⟩ := encodeExpr_eq_var he_eq
        have hidx_lt : idx < Pasta.q := by simpa [State.WellFormed, Control.WellFormed, Lang.Expr.WellFormed, he] using hact.1.1
        have hx : ctrl.hash.eval env = VestaFp.ofNat idx := by
          have := congrArg Ptr.hash hact.2.2.1; simpa [he, Lang.encodeControl, Lang.encodeExpr] using this
        have hactAny1 : (activeVar + p1.activeLookupContOk).eval env = 1 := by
          simp [Lin.eval_add, hvar1, hp1E.2.2.2.2.2.1, hlk0]
        exact hfound_val idx hidx_lt hx hactAny1 (by simpa [Lin.eval_add] using hok1')
      · exact absurd (hvar0.symm.trans hvar1) zero_ne_one
    · have ⟨hlk1, hlkOk1⟩ : activeLookup.eval env = 1 ∧ lookupOk.eval env = 1 := by
        rw [hactLkOk] at hl1; split_ifs at hl1 with hc; exact hc; exact absurd hl1 zero_ne_one
      have ⟨hcont1, hok1'⟩ : p1.contIsLookup.eval env = 1 ∧
          (ok0 + ok1Hit + ok2Hit + p2.ok3).eval env = 1 := by
        rw [hlookupOk] at hlkOk1; split_ifs at hlkOk1 with hc; exact hc; exact absurd hlkOk1 zero_ne_one
      rcases hact.2.2.2.2.2 with ⟨_, hlk0, _⟩ | ⟨hvar0, _, htagLk⟩
      · exact absurd (hlk0.symm.trans hlk1) zero_ne_one
      · have hctrl_eq : Lang.encodeControl st.control = ⟨Tag.lookupCtrl, (Lang.encodeControl st.control).hash⟩ := by
          cases h' : Lang.encodeControl st.control; rw [h'] at htagLk; simp at htagLk; subst htagLk; rfl
        obtain ⟨idx, hctrlLk, _⟩ := encodeControl_eq_lookup hctrl_eq
        have hidx_lt : idx < Pasta.q := by simpa [State.WellFormed, Control.WellFormed, hctrlLk] using hact.1.1
        have hx : ctrl.hash.eval env = VestaFp.ofNat idx := by
          have := congrArg Ptr.hash hact.2.2.1; simpa [hctrlLk, Lang.encodeControl] using this
        have hactAny1 : (activeVar + p1.activeLookupContOk).eval env = 1 := by
          simp [Lin.eval_add, hvar0, hp1E.2.2.2.2.2.1, hlk1, hcont1]
        exact hfound_val idx hidx_lt hx hactAny1 (by simpa [Lin.eval_add] using hok1')

private theorem varLookup_sound_hops {env : Env VestaFp} {qs : List (Vector VestaFp 5)}
    {activeVar activeLookup : Lin VestaFp} {ctrl envPtr cont : Ptr (Lin VestaFp)}
    {p1 : VarLookupP1} {p2 : VarLookupP2} {st : Lang.State}
    (hact : StepVarLookupActivePre env activeVar activeLookup ctrl envPtr cont st)
    (hqs : QuerySub (stateQueries st) qs)
    (hp1E : p1.Eval env activeVar activeLookup ctrl envPtr cont)
    (hp1S : p1.SoundOpen env qs envPtr)
    (hp2E : p2.Eval env activeVar p1)
    (hp2S : p2.SoundOpen env qs p1) :
    ((activeVar + p1.activeLookupContOk).eval env = 1 → p1.c0.eval env = 1 →
      ∀ v vs, st.env = v :: vs →
        (evalShape (In := Ptr) env p1.v0 = Lang.encodeVal v ∧
         evalShape (In := Ptr) env p1.r0 = Lang.encodeEnv vs) ∨ HasLane1Collision qs) ∧
    ((activeVar + p1.activeLookupContOk).eval env = 1 → p1.ok1.eval env = 1 →
      ∀ v vs, st.env.drop 1 = v :: vs →
        evalShape (In := Ptr) env p1.r0 = Lang.encodeEnv (v :: vs) →
        (evalShape (In := Ptr) env p1.v1 = Lang.encodeVal v ∧
         evalShape (In := Ptr) env p1.r1 = Lang.encodeEnv vs) ∨ HasLane1Collision qs) ∧
    ((activeVar + p1.activeLookupContOk).eval env = 1 → p2.ok2.eval env = 1 →
      ∀ v vs, st.env.drop 2 = v :: vs →
        evalShape (In := Ptr) env p1.r1 = Lang.encodeEnv (v :: vs) →
        (evalShape (In := Ptr) env p2.v2 = Lang.encodeVal v ∧
         evalShape (In := Ptr) env p2.r2 = Lang.encodeEnv vs) ∨ HasLane1Collision qs) ∧
    ((activeVar + p1.activeLookupContOk).eval env = 1 → p2.ok3.eval env = 1 →
      ∀ v vs, st.env.drop 3 = v :: vs →
        evalShape (In := Ptr) env p2.r2 = Lang.encodeEnv (v :: vs) →
        (evalShape (In := Ptr) env p2.v3 = Lang.encodeVal v ∧
         evalShape (In := Ptr) env p2.r3 = Lang.encodeEnv vs) ∨ HasLane1Collision qs) := by
  have henvHash : envPtr.hash.eval env = (Lang.encodeEnv st.env).hash :=
    by simpa [evalShape_ptr] using congrArg Ptr.hash hact.2.2.2.1
  have hEnvMem : ∀ k v vs, st.env.drop k = v :: vs →
      pairPermInput (Lang.encodeVal v) (Lang.encodeEnv vs) ∈ qs := fun k v vs hdrop =>
    hqs _ (by simp only [stateQueries, List.mem_append]; left; right; exact pairPermInput_mem_envQueries_of_drop hdrop)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hactAny1 hc01 v vs hE
    have hact01 : p1.act0.eval env = 1 := by simp [hp1E.2.2.2.2.2.2.2.1, hactAny1, hc01]
    have hpair := hp1S.1 hact01
    rw [henvHash, hE] at hpair
    rcases hashPair_eq_imp_eq_or_collision hpair with heq | hcol
    · exact Or.inl heq
    · exact Or.inr (HasLane1Collision.of_two hp1S.2.1 (hEnvMem 0 v vs (by simp [hE])) hcol)
  · intro hactAny1 hok11 v vs hE hr0
    have hact11 : p1.act1.eval env = 1 := by simp [hp1E.2.2.2.2.2.2.2.2.2.2.2, hactAny1, hok11]
    have hpair := hp1S.2.2.1 hact11
    have hr0h : p1.r0.hash.eval env = (Lang.encodeEnv (v :: vs)).hash := by
      simpa [evalShape_ptr] using congrArg Ptr.hash hr0
    rw [hr0h] at hpair
    rcases hashPair_eq_imp_eq_or_collision hpair with heq | hcol
    · exact Or.inl heq
    · exact Or.inr (HasLane1Collision.of_two hp1S.2.2.2 (hEnvMem 1 v vs hE) hcol)
  · intro hactAny1 hok21 v vs hE hr1
    have hact21 : p2.act2.eval env = 1 := by simp [hp2E.2.2.2.1, hactAny1, hok21]
    have hpair := hp2S.1 hact21
    have hr1h : p1.r1.hash.eval env = (Lang.encodeEnv (v :: vs)).hash := by
      simpa [evalShape_ptr] using congrArg Ptr.hash hr1
    rw [hr1h] at hpair
    rcases hashPair_eq_imp_eq_or_collision hpair with heq | hcol
    · exact Or.inl heq
    · exact Or.inr (HasLane1Collision.of_two hp2S.2.1 (hEnvMem 2 v vs hE) hcol)
  · intro hactAny1 hok31 v vs hE hr2
    have hact31 : p2.act3.eval env = 1 := by simp [hp2E.2.2.2.2.2.2.2, hactAny1, hok31]
    have hpair := hp2S.2.2.1 hact31
    have hr2h : p2.r2.hash.eval env = (Lang.encodeEnv (v :: vs)).hash := by
      simpa [evalShape_ptr] using congrArg Ptr.hash hr2
    rw [hr2h] at hpair
    rcases hashPair_eq_imp_eq_or_collision hpair with heq | hcol
    · exact Or.inl heq
    · exact Or.inr (HasLane1Collision.of_two hp2S.2.2.2 (hEnvMem 3 v vs hE) hcol)

/-- Unified `.sound` postcondition of `stepVarLookup`. -/
def StepVarLookupSoundPost (env : Env VestaFp) (qs : List (Vector VestaFp 5))
    (activeVar activeLookup : Lin VestaFp) (ctrl envPtr cont : Ptr (Lin VestaFp))
    (out : StepOut (Lin VestaFp) × StepOut (Lin VestaFp)) : Prop :=
  IsBool (out.1.isErr.eval env) ∧ IsBool (out.2.isErr.eval env) ∧
  ∀ co st, StepVarLookupActivePre env activeVar activeLookup ctrl envPtr cont st →
    QuerySub (stateQueries st) qs →
    HasLane1Collision qs ∨
      ∃ st', Lang.CEK.step? co st = some st' ∧
        stepOutMatchesState
          (if activeVar.eval env = 1 then evalShape (In := StepOut) env out.1
           else evalShape (In := StepOut) env out.2) st'

/-- Unified `.complete` postcondition of `stepVarLookup`. -/
def StepVarLookupCompletePost (proj : H → Store) (h : H) (env : Env VestaFp)
    (activeVar activeLookup : Lin VestaFp) (ctrl envPtr cont : Ptr (Lin VestaFp))
    (out : StepOut (Lin VestaFp) × StepOut (Lin VestaFp)) : Prop :=
  IsBool (out.1.isErr.eval env) ∧ IsBool (out.2.isErr.eval env) ∧
  ∀ co st, StepVarLookupActivePre env activeVar activeLookup ctrl envPtr cont st →
    VarLookupStoreReady (proj h) st →
    ∃ st', Lang.CEK.step? co st = some st' ∧
      stepOutMatchesState
        (if activeVar.eval env = 1 then evalShape (In := StepOut) env out.1
         else evalShape (In := StepOut) env out.2) st'

/-- Intermediate wires from hop 0 of `stepVarLookup`. -/
private structure VarLookupH0 where
  contIsLookup : Lin VestaFp
  is0 : Lin VestaFp
  is1 : Lin VestaFp
  is2 : Lin VestaFp
  is3 : Lin VestaFp
  activeLookupContOk : Lin VestaFp
  c0 : Lin VestaFp
  act0 : Lin VestaFp
  v0 : Ptr (Lin VestaFp)
  r0 : Ptr (Lin VestaFp)

private def VarLookupH0.wfBelow (b : Bool) (m : Nat) (h0 : VarLookupH0) : Prop :=
  h0.contIsLookup.wfBelow b m ∧ h0.is0.wfBelow b m ∧ h0.is1.wfBelow b m ∧ h0.is2.wfBelow b m ∧
  h0.is3.wfBelow b m ∧ h0.activeLookupContOk.wfBelow b m ∧ h0.c0.wfBelow b m ∧
  h0.act0.wfBelow b m ∧ h0.v0.tag.wfBelow b m ∧ h0.v0.hash.wfBelow b m ∧
  h0.r0.tag.wfBelow b m ∧ h0.r0.hash.wfBelow b m

private def VarLookupH0.Eval (env : Env VestaFp) (activeVar activeLookup : Lin VestaFp)
    (ctrl envPtr cont : Ptr (Lin VestaFp)) (h0 : VarLookupH0) : Prop :=
  h0.contIsLookup.eval env = (if cont.tag.eval env = Tag.lookupCont then 1 else 0) ∧
  h0.is0.eval env = (if ctrl.hash.eval env = 0 then 1 else 0) ∧
  h0.is1.eval env = (if ctrl.hash.eval env = VestaFp.ofNat 1 then 1 else 0) ∧
  h0.is2.eval env = (if ctrl.hash.eval env = VestaFp.ofNat 2 then 1 else 0) ∧
  h0.is3.eval env = (if ctrl.hash.eval env = VestaFp.ofNat 3 then 1 else 0) ∧
  h0.activeLookupContOk.eval env =
    (if activeLookup.eval env = 1 ∧ h0.contIsLookup.eval env = 1 then 1 else 0) ∧
  h0.c0.eval env = (if envPtr.tag.eval env = Tag.envCons then 1 else 0) ∧
  h0.act0.eval env =
    (if (activeVar + h0.activeLookupContOk).eval env = 1 ∧ h0.c0.eval env = 1 then 1 else 0)

private def VarLookupH0.SoundOpen (env : Env VestaFp) (qs : List (Vector VestaFp 5))
    (envPtr : Ptr (Lin VestaFp)) (h0 : VarLookupH0) : Prop :=
  (h0.act0.eval env = 1 →
    Lang.hashPair (evalShape (In := Ptr) env h0.v0) (evalShape (In := Ptr) env h0.r0) = envPtr.hash.eval env) ∧
  pairPermInput (evalShape (In := Ptr) env h0.v0) (evalShape (In := Ptr) env h0.r0) ∈ qs

private def VarLookupH0.HonestOpen (proj : H → Store) (h : H) (env : Env VestaFp)
    (envPtr : Ptr (Lin VestaFp)) (h0 : VarLookupH0) : Prop :=
  ∀ a b, h0.act0.eval env = 1 → (proj h).pairs[envPtr.hash.eval env]? = some (a, b) →
    evalShape (In := Ptr) env h0.v0 = a ∧ evalShape (In := Ptr) env h0.r0 = b

/-- Intermediate wires from validity + `condUnconsOrHash` of `stepVarLookup`. -/
private structure VarLookupP3 where
  ok0 : Lin VestaFp
  ok1Hit : Lin VestaFp
  ok2Hit : Lin VestaFp
  lookupOk : Lin VestaFp
  activeLookupOk : Lin VestaFp
  activeLookupContUnpack : Lin VestaFp
  savedEnv : Ptr (Lin VestaFp)
  origCont : Ptr (Lin VestaFp)
  lkContH : Lin VestaFp

private def VarLookupP3.wfBelow (b : Bool) (m : Nat) (p3 : VarLookupP3) : Prop :=
  p3.ok0.wfBelow b m ∧ p3.ok1Hit.wfBelow b m ∧ p3.ok2Hit.wfBelow b m ∧
  p3.lookupOk.wfBelow b m ∧ p3.activeLookupOk.wfBelow b m ∧
  p3.activeLookupContUnpack.wfBelow b m ∧
  p3.savedEnv.tag.wfBelow b m ∧ p3.savedEnv.hash.wfBelow b m ∧
  p3.origCont.tag.wfBelow b m ∧ p3.origCont.hash.wfBelow b m ∧
  p3.lkContH.wfBelow b m

private def VarLookupP3.Eval (env : Env VestaFp) (activeLookup : Lin VestaFp)
    (p1 : VarLookupP1) (p2 : VarLookupP2) (p3 : VarLookupP3) : Prop :=
  p3.ok0.eval env = (if p1.is0.eval env = 1 ∧ p1.c0.eval env = 1 then 1 else 0) ∧
  p3.ok1Hit.eval env = (if p1.is1.eval env = 1 ∧ p1.ok1.eval env = 1 then 1 else 0) ∧
  p3.ok2Hit.eval env = (if p1.is2.eval env = 1 ∧ p2.ok2.eval env = 1 then 1 else 0) ∧
  p3.lookupOk.eval env =
    (if p1.contIsLookup.eval env = 1 ∧ (p3.ok0 + p3.ok1Hit + p3.ok2Hit + p2.ok3).eval env = 1 then 1 else 0) ∧
  p3.activeLookupOk.eval env =
    (if activeLookup.eval env = 1 ∧ p3.lookupOk.eval env = 1 then 1 else 0) ∧
  p3.activeLookupContUnpack.eval env =
    (if p3.activeLookupOk.eval env = 1 ∧ (p1.is0 + p1.is1 + p1.is2 + p1.is3).eval env = 1 then 1 else 0)

private def VarLookupP3.SoundOpen (env : Env VestaFp) (qs : List (Vector VestaFp 5))
    (envPtr cont : Ptr (Lin VestaFp)) (p3 : VarLookupP3) : Prop :=
  (p3.activeLookupContUnpack.eval env = 1 →
    Lang.hashPair (evalShape (In := Ptr) env p3.savedEnv) (evalShape (In := Ptr) env p3.origCont) = cont.hash.eval env) ∧
  (p3.activeLookupContUnpack.eval env = 0 →
    p3.lkContH.eval env = Lang.hashPair (evalShape (In := Ptr) env envPtr) (evalShape (In := Ptr) env cont)) ∧
  (p3.activeLookupContUnpack.eval env = 1 →
    pairPermInput (evalShape (In := Ptr) env p3.savedEnv) (evalShape (In := Ptr) env p3.origCont) ∈ qs)

private def VarLookupP3.HonestOpen (proj : H → Store) (h : H) (env : Env VestaFp)
    (envPtr cont : Ptr (Lin VestaFp)) (p3 : VarLookupP3) : Prop :=
  (p3.activeLookupContUnpack.eval env = 0 →
    p3.lkContH.eval env = Lang.hashPair (evalShape (In := Ptr) env envPtr) (evalShape (In := Ptr) env cont)) ∧
  (∀ x y, p3.activeLookupContUnpack.eval env = 1 →
    (proj h).pairs[cont.hash.eval env]? = some (x, y) →
    evalShape (In := Ptr) env p3.savedEnv = x ∧ evalShape (In := Ptr) env p3.origCont = y)

private def stepVarLookupTail (activeVar : Lin VestaFp)
    (ctrl env cont : Ptr (Lin VestaFp)) (p1 : VarLookupP1) (p2 : VarLookupP2) (p3 : VarLookupP3) :
    Circuit VestaFp H (StepOut (Lin VestaFp) × StepOut (Lin VestaFp)) := do
  let isLt4 := p1.is0 + p1.is1 + p1.is2 + p1.is3
  let varOk := p3.ok0 + p3.ok1Hit + p3.ok2Hit + p2.ok3
  let lkContNew : Ptr (Lin VestaFp) := ⟨.const Tag.lookupCont, p3.lkContH⟩
  let foundVal ← caseSelectPtr [(p1.is0, p1.v0), (p1.is1, p1.v1), (p1.is2, p2.v2), (p1.is3, p2.v3)]
  let activeVarOk ← boolAnd activeVar varOk
  let activeVarFound ← boolAnd (activeVarOk + p3.activeLookupOk) isLt4
  condAssertValTag activeVarFound foundVal.tag
  let decIdxCtrl : Ptr (Lin VestaFp) := ⟨.const Tag.lookupCtrl, ctrl.hash - .const (VestaFp.ofNat 4)⟩
  let varCtrl ← VM.selectPtr isLt4 foundVal decIdxCtrl
  let varEnv ← VM.selectPtr isLt4 env p2.r3
  let varCont ← VM.selectPtr isLt4 cont lkContNew
  let varOut : StepOut (Lin VestaFp) := ⟨varCtrl, varEnv, varCont, 1 - varOk⟩
  let lkEnv ← VM.selectPtr isLt4 p3.savedEnv p2.r3
  let lkCont ← VM.selectPtr isLt4 p3.origCont cont
  let lookupOut : StepOut (Lin VestaFp) := ⟨varCtrl, lkEnv, lkCont, 1 - p3.lookupOk⟩
  pure (varOut, lookupOut)

private def stepVarLookupP3 (proj : H → Store) (activeVar activeLookup : Lin VestaFp)
    (ctrl env cont : Ptr (Lin VestaFp)) (p1 : VarLookupP1) (p2 : VarLookupP2) :
    Circuit VestaFp H (StepOut (Lin VestaFp) × StepOut (Lin VestaFp)) := do
  let isLt4 := p1.is0 + p1.is1 + p1.is2 + p1.is3
  let ok0 ← boolAnd p1.is0 p1.c0
  let ok1Hit ← boolAnd p1.is1 p1.ok1
  let ok2Hit ← boolAnd p1.is2 p2.ok2
  let varOk := ok0 + ok1Hit + ok2Hit + p2.ok3
  let lookupOk ← boolAnd p1.contIsLookup varOk
  let activeLookupOk ← boolAnd activeLookup lookupOk
  let activeLookupContUnpack ← boolAnd activeLookupOk isLt4
  let (savedEnv, origCont, lkContH) ←
    condUnconsOrHash proj Lang.poseidonT5Params activeLookupContUnpack cont.hash env cont
  stepVarLookupTail activeVar ctrl env cont p1 p2
    { ok0, ok1Hit, ok2Hit, lookupOk, activeLookupOk, activeLookupContUnpack, savedEnv, origCont, lkContH }

private def stepVarLookupP2 (proj : H → Store) (activeVar activeLookup : Lin VestaFp)
    (ctrl env cont : Ptr (Lin VestaFp)) (p1 : VarLookupP1) :
    Circuit VestaFp H (StepOut (Lin VestaFp) × StepOut (Lin VestaFp)) := do
  let activeAny := activeVar + p1.activeLookupContOk
  let c2 ← isEqual p1.r1.tag (.const Tag.envCons)
  let need2 ← boolAnd p1.ok1 (1 - p1.is1)
  let ok2 ← boolAnd need2 c2
  let act2 ← boolAnd activeAny ok2
  let (v2, r2) ← condUnconsHash proj Lang.poseidonT5Params act2 p1.r1.hash
  let c3 ← isEqual r2.tag (.const Tag.envCons)
  let need3 ← boolAnd ok2 (1 - p1.is2)
  let ok3 ← boolAnd need3 c3
  let act3 ← boolAnd activeAny ok3
  let (v3, r3) ← condUnconsHash proj Lang.poseidonT5Params act3 r2.hash
  stepVarLookupP3 proj activeVar activeLookup ctrl env cont p1
    { c2, need2, ok2, act2, v2, r2, c3, need3, ok3, act3, v3, r3 }

private def stepVarLookupHop1 (proj : H → Store) (activeVar activeLookup : Lin VestaFp)
    (ctrl env cont : Ptr (Lin VestaFp)) (h0 : VarLookupH0) :
    Circuit VestaFp H (StepOut (Lin VestaFp) × StepOut (Lin VestaFp)) := do
  let activeAny := activeVar + h0.activeLookupContOk
  let c1 ← isEqual h0.r0.tag (.const Tag.envCons)
  let need1 ← boolAnd h0.c0 (1 - h0.is0)
  let ok1 ← boolAnd need1 c1
  let act1 ← boolAnd activeAny ok1
  let (v1, r1) ← condUnconsHash proj Lang.poseidonT5Params act1 h0.r0.hash
  stepVarLookupP2 proj activeVar activeLookup ctrl env cont
    { contIsLookup := h0.contIsLookup, is0 := h0.is0, is1 := h0.is1, is2 := h0.is2, is3 := h0.is3,
      activeLookupContOk := h0.activeLookupContOk, c0 := h0.c0, act0 := h0.act0, v0 := h0.v0,
      r0 := h0.r0, c1, need1, ok1, act1, v1, r1 }

private def stepVarLookupHop0 (proj : H → Store) (activeVar activeLookup : Lin VestaFp)
    (ctrl env cont : Ptr (Lin VestaFp)) :
    Circuit VestaFp H (StepOut (Lin VestaFp) × StepOut (Lin VestaFp)) := do
  let params := Lang.poseidonT5Params
  let contIsLookup ← isEqual cont.tag (.const Tag.lookupCont)
  let is0 ← isZero ctrl.hash
  let is1 ← isEqual ctrl.hash (.const (VestaFp.ofNat 1))
  let is2 ← isEqual ctrl.hash (.const (VestaFp.ofNat 2))
  let is3 ← isEqual ctrl.hash (.const (VestaFp.ofNat 3))
  let activeLookupContOk ← boolAnd activeLookup contIsLookup
  let activeAny := activeVar + activeLookupContOk
  let c0 ← isEqual env.tag (.const Tag.envCons)
  let act0 ← boolAnd activeAny c0
  let (v0, r0) ← condUnconsHash proj params act0 env.hash
  stepVarLookupHop1 proj activeVar activeLookup ctrl env cont
    { contIsLookup, is0, is1, is2, is3, activeLookupContOk, c0, act0, v0, r0 }

private theorem stepVarLookup_eq_split (proj : H → Store) (activeVar activeLookup : Lin VestaFp)
    (ctrl env cont : Ptr (Lin VestaFp)) :
    stepVarLookup proj activeVar activeLookup ctrl env cont =
      scope "stepVarLookup" (stepVarLookupHop0 proj activeVar activeLookup ctrl env cont) := rfl

private theorem varLookup_honest_cont {proj : H → Store} {h : H} {env : Env VestaFp}
    {activeVar activeLookup : Lin VestaFp} {ctrl envPtr cont : Ptr (Lin VestaFp)}
    {p3 : VarLookupP3} {st : Lang.State}
    (hact : StepVarLookupActivePre env activeVar activeLookup ctrl envPtr cont st)
    (hstore : VarLookupStoreReady (proj h) st)
    (hp3H : p3.HonestOpen proj h env envPtr cont) :
    p3.activeLookupContUnpack.eval env = 1 → ∀ s o, st.cont = .lookup s o →
      (evalShape (In := Ptr) env p3.savedEnv = Lang.encodeEnv s ∧
       evalShape (In := Ptr) env p3.origCont = Lang.encodeCont o) ∨ False := by
  intro halc1 s o hstCont
  have hcontHash : cont.hash.eval env = Lang.hashPair (Lang.encodeEnv s) (Lang.encodeCont o) := by
    have := congrArg Ptr.hash hact.2.2.2.2.1; simpa [evalShape_ptr, hstCont, Lang.encodeCont] using this
  exact Or.inl (hp3H.2 _ _ halc1 (by rw [hcontHash]; exact hstore.2 s o hstCont))

private theorem varLookup_sound_cont {env : Env VestaFp} {qs : List (Vector VestaFp 5)}
    {activeVar activeLookup : Lin VestaFp} {ctrl envPtr cont : Ptr (Lin VestaFp)}
    {p3 : VarLookupP3} {st : Lang.State}
    (hact : StepVarLookupActivePre env activeVar activeLookup ctrl envPtr cont st)
    (hqs : QuerySub (stateQueries st) qs)
    (hp3S : p3.SoundOpen env qs envPtr cont) :
    p3.activeLookupContUnpack.eval env = 1 → ∀ s o, st.cont = .lookup s o →
      (evalShape (In := Ptr) env p3.savedEnv = Lang.encodeEnv s ∧
       evalShape (In := Ptr) env p3.origCont = Lang.encodeCont o) ∨ HasLane1Collision qs := by
  intro halc1 s o hstCont
  have hpair := hp3S.1 halc1
  have hcontHash : cont.hash.eval env = Lang.hashPair (Lang.encodeEnv s) (Lang.encodeCont o) := by
    have := congrArg Ptr.hash hact.2.2.2.2.1; simpa [evalShape_ptr, hstCont, Lang.encodeCont] using this
  rw [hcontHash] at hpair
  rcases hashPair_eq_imp_eq_or_collision hpair with heq | hcol
  · exact Or.inl heq
  · have hmem2 : pairPermInput (Lang.encodeEnv s) (Lang.encodeCont o) ∈ qs :=
      hqs _ (by simp [stateQueries, hstCont, contQueries])
    exact Or.inr (HasLane1Collision.of_two (hp3S.2.2 halc1) hmem2 hcol)

private theorem stepVarLookupTail_vmTriple (proj : H → Store)
    (activeVar activeLookup : Lin VestaFp) (ctrl envPtr cont : Ptr (Lin VestaFp))
    (p1 : VarLookupP1) (p2 : VarLookupP2) (p3 : VarLookupP3)
    (post : StepOut (Lin VestaFp) × StepOut (Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepVarLookupTail activeVar ctrl envPtr cont p1 p2 p3)
      (fun mode n =>
        (match mode with
          | .sound env qs =>
              IsBool (activeVar.eval env) ∧ IsBool (activeLookup.eval env) ∧
              ¬ (activeVar.eval env = 1 ∧ activeLookup.eval env = 1) ∧
              p1.Eval env activeVar activeLookup ctrl envPtr cont ∧
              p1.SoundOpen env qs envPtr ∧
              p2.Eval env activeVar p1 ∧
              p2.SoundOpen env qs p1 ∧
              p3.Eval env activeLookup p1 p2 ∧
              p3.SoundOpen env qs envPtr cont
          | .complete h env =>
              StepVarLookupCompletePre proj h env activeVar activeLookup ctrl envPtr cont ∧
              p1.Eval env activeVar activeLookup ctrl envPtr cont ∧
              p1.HonestOpen proj h env envPtr ∧
              p2.Eval env activeVar p1 ∧
              p2.HonestOpen proj h env p1 ∧
              p3.Eval env activeLookup p1 p2 ∧
              p3.HonestOpen proj h env envPtr cont
          | .causal b =>
              activeVar.wfBelow b n ∧ activeLookup.wfBelow b n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) ctrl ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) cont ∧
              p1.wfBelow b n ∧ p2.wfBelow b n ∧ p3.wfBelow b n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs =>
                StepVarLookupSoundPost env qs activeVar activeLookup ctrl envPtr cont out
            | .complete h env =>
                StepVarLookupCompletePost proj h env activeVar activeLookup ctrl envPtr cont out
            | .causal b =>
                AllWires.all (T := Both StepOut StepOut) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold stepVarLookupTail
  sym =>
    vcgen
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (try (apply hcont_in _ _ (by omega))
           try dsimp only [varOut]
           try dsimp only [lookupOut]
           try dsimp only [lkContNew]
           try dsimp only [decIdxCtrl]
           try dsimp only [isLt4]
           try dsimp only [varOk]
           try simp only [VarLookupP1.wfBelow, VarLookupP2.wfBelow, VarLookupP3.wfBelow,
             List.mem_cons, List.mem_nil_iff, or_false] at *
           first
           | (intro _ hmem; rcases hmem with rfl | rfl | rfl | rfl <;> (dsimp only; destruct_wf; solve_wfBelow_atom))
           | (destruct_wf; solve_wfBelow_atom))
        | (simp only [StepVarLookupSoundPost, StepVarLookupCompletePost] at *
           first
           | (have hP := (by assumption : StepVarLookupCompletePre proj _ _ activeVar activeLookup ctrl envPtr cont ∧ _)
              obtain ⟨hpre, hp1E, hp1H, hp2E, hp2H, hp3E, hp3H⟩ := hP
              have ⟨havB, _, hdisj⟩ := stepVarLookupCompletePre_bools hpre
              first
              | exact ⟨⟨havB, varLookup_varOk_isBool hp1E hp2E hp3E.1 hp3E.2.1 hp3E.2.2.1⟩, trivial⟩
              | exact ⟨⟨stepVarLookup_actOkSum_isBool hdisj (by assumption) hp3E.2.2.2.2.1,
                  varLookup_isLt4_isBool hp1E⟩, trivial⟩
              | (have hfv := (by assumption : _ = weightedSumPtr _)
                 have havo := (by assumption : activeVarOk.eval _ = _)
                 have havf := (by assumption : activeVarFound.eval _ = _)
                 exact varLookup_foundVal_tag hpre hp1E hp1H hp2E hp2H
                   hp3E.1 hp3E.2.1 hp3E.2.2.1 hp3E.2.2.2.1 hp3E.2.2.2.2.1
                   (by simpa [evalShape_ptr, List.map_cons, List.map_nil] using hfv)
                   (by simpa [varOk] using havo) (by simpa [isLt4] using havf))
              | exact ⟨varLookup_isLt4_isBool hp1E, trivial⟩
              | (apply hcont_in _ _ (by omega)
                 refine ⟨isBool_one_sub_lin' (varLookup_varOk_isBool hp1E hp2E hp3E.1 hp3E.2.1 hp3E.2.2.1),
                         isBool_one_sub_lin' (isBool_of_ite hp3E.2.2.2.1), ?_⟩
                 intro co st hact hstore
                 have ⟨hu0, hu1, hu2, hu3⟩ := varLookup_honest_hops hact hstore hp1E hp1H hp2E hp2H
                 have huCont := varLookup_honest_cont hact hstore hp3H
                 have hfv := (by assumption : _ = weightedSumPtr _)
                 have hres := stepVarLookup_resolve (Bad := False) co st hact.1 hact.2.1
                   hact.2.2.1 hact.2.2.2.1 hact.2.2.2.2.1 hact.2.2.2.2.2
                   hp1E.1 hp1E.2.1 hp1E.2.2.1 hp1E.2.2.2.1 hp1E.2.2.2.2.1 hp1E.2.2.2.2.2.1
                   hp1E.2.2.2.2.2.2.1 hp1E.2.2.2.2.2.2.2.2.1
                   (by simpa [Lin.eval_sub, Lin.eval_one] using hp1E.2.2.2.2.2.2.2.2.2.1)
                   hp1E.2.2.2.2.2.2.2.2.2.2.1 hp2E.1
                   (by simpa [Lin.eval_sub, Lin.eval_one] using hp2E.2.1)
                   hp2E.2.2.1 hp2E.2.2.2.2.1
                   (by simpa [Lin.eval_sub, Lin.eval_one] using hp2E.2.2.2.2.2.1)
                   hp2E.2.2.2.2.2.2.1
                   hp3E.1 hp3E.2.1 hp3E.2.2.1
                   (by rw [hp3E.2.2.2.1]; simp only [Lin.eval_add]; split_ifs with h1 <;> simp [h1])
                   hp3E.2.2.2.2.1
                   (by rw [hp3E.2.2.2.2.2]; simp only [Lin.eval_add]; split_ifs with h1 <;> simp [h1])
                   (by simpa [evalShape_ptr, List.map_cons, List.map_nil] using hfv)
                   (by simpa [isLt4, decIdxCtrl, Lin.eval_add, Lin.eval_sub, Lin.eval_const, evalShape_ptr] using (by assumption : { tag := varCtrl.tag.eval _, hash := varCtrl.hash.eval _ } = _))
                   (by simpa [isLt4, Lin.eval_add, evalShape_ptr] using (by assumption : { tag := varEnv.tag.eval _, hash := varEnv.hash.eval _ } = _))
                   (by simpa [isLt4, lkContNew, Lin.eval_add, Lin.eval_const, evalShape_ptr] using (by assumption : { tag := varCont.tag.eval _, hash := varCont.hash.eval _ } = _))
                   (by simpa [isLt4, Lin.eval_add, evalShape_ptr] using (by assumption : { tag := lkEnv.tag.eval _, hash := lkEnv.hash.eval _ } = _))
                   (by simpa [isLt4, Lin.eval_add, evalShape_ptr] using (by assumption : { tag := lkCont.tag.eval _, hash := lkCont.hash.eval _ } = _))
                   (by simpa [Lin.eval_add] using hu0) (by simpa [Lin.eval_add] using hu1)
                   (by simpa [Lin.eval_add] using hu2) (by simpa [Lin.eval_add] using hu3)
                   huCont hp3H.1
                 simpa [varOut, lookupOut, varOk, evalShape_stepOut, evalShape_ptr, Lin.eval_sub, Lin.eval_one, Lin.eval_add] using
                   hres.resolve_left id))
           | (have hS := (by assumption : IsBool (activeVar.eval _) ∧ IsBool (activeLookup.eval _) ∧ _)
              obtain ⟨havB, _, hdisj, hp1E, hp1S, hp2E, hp2S, hp3E, hp3S⟩ := hS
              first
              | exact ⟨havB, varLookup_varOk_isBool hp1E hp2E hp3E.1 hp3E.2.1 hp3E.2.2.1⟩
              | exact ⟨stepVarLookup_actOkSum_isBool hdisj (by assumption) hp3E.2.2.2.2.1,
                  varLookup_isLt4_isBool hp1E⟩
              | exact isBool_of_ite (by assumption)
              | exact varLookup_isLt4_isBool hp1E
              | (apply hcont_in _ _ (by omega)
                 refine ⟨isBool_one_sub_lin' (varLookup_varOk_isBool hp1E hp2E hp3E.1 hp3E.2.1 hp3E.2.2.1),
                         isBool_one_sub_lin' (isBool_of_ite hp3E.2.2.2.1), ?_⟩
                 intro co st hact hqs
                 have ⟨hu0, hu1, hu2, hu3⟩ := varLookup_sound_hops hact hqs hp1E hp1S hp2E hp2S
                 have huCont := varLookup_sound_cont hact hqs hp3S
                 have hfv := (by assumption : _ = weightedSumPtr _)
                 have hres := stepVarLookup_resolve co st hact.1 hact.2.1
                   hact.2.2.1 hact.2.2.2.1 hact.2.2.2.2.1 hact.2.2.2.2.2
                   hp1E.1 hp1E.2.1 hp1E.2.2.1 hp1E.2.2.2.1 hp1E.2.2.2.2.1 hp1E.2.2.2.2.2.1
                   hp1E.2.2.2.2.2.2.1 hp1E.2.2.2.2.2.2.2.2.1
                   (by simpa [Lin.eval_sub, Lin.eval_one] using hp1E.2.2.2.2.2.2.2.2.2.1)
                   hp1E.2.2.2.2.2.2.2.2.2.2.1 hp2E.1
                   (by simpa [Lin.eval_sub, Lin.eval_one] using hp2E.2.1)
                   hp2E.2.2.1 hp2E.2.2.2.2.1
                   (by simpa [Lin.eval_sub, Lin.eval_one] using hp2E.2.2.2.2.2.1)
                   hp2E.2.2.2.2.2.2.1
                   hp3E.1 hp3E.2.1 hp3E.2.2.1
                   (by rw [hp3E.2.2.2.1]; simp only [Lin.eval_add]; split_ifs with h1 <;> simp [h1])
                   hp3E.2.2.2.2.1
                   (by rw [hp3E.2.2.2.2.2]; simp only [Lin.eval_add]; split_ifs with h1 <;> simp [h1])
                   (by simpa [evalShape_ptr, List.map_cons, List.map_nil] using hfv)
                   (by simpa [isLt4, decIdxCtrl, Lin.eval_add, Lin.eval_sub, Lin.eval_const, evalShape_ptr] using (by assumption : { tag := varCtrl.tag.eval _, hash := varCtrl.hash.eval _ } = _))
                   (by simpa [isLt4, Lin.eval_add, evalShape_ptr] using (by assumption : { tag := varEnv.tag.eval _, hash := varEnv.hash.eval _ } = _))
                   (by simpa [isLt4, lkContNew, Lin.eval_add, Lin.eval_const, evalShape_ptr] using (by assumption : { tag := varCont.tag.eval _, hash := varCont.hash.eval _ } = _))
                   (by simpa [isLt4, Lin.eval_add, evalShape_ptr] using (by assumption : { tag := lkEnv.tag.eval _, hash := lkEnv.hash.eval _ } = _))
                   (by simpa [isLt4, Lin.eval_add, evalShape_ptr] using (by assumption : { tag := lkCont.tag.eval _, hash := lkCont.hash.eval _ } = _))
                   (by simpa [Lin.eval_add] using hu0) (by simpa [Lin.eval_add] using hu1)
                   (by simpa [Lin.eval_add] using hu2) (by simpa [Lin.eval_add] using hu3)
                   huCont hp3S.2.1
                 simpa [varOut, lookupOut, varOk, evalShape_stepOut, evalShape_ptr, Lin.eval_sub, Lin.eval_one, Lin.eval_add] using hres)))

private theorem stepVarLookupP3_vmTriple (proj : H → Store)
    (activeVar activeLookup : Lin VestaFp) (ctrl envPtr cont : Ptr (Lin VestaFp))
    (p1 : VarLookupP1) (p2 : VarLookupP2)
    (post : StepOut (Lin VestaFp) × StepOut (Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepVarLookupP3 proj activeVar activeLookup ctrl envPtr cont p1 p2)
      (fun mode n =>
        (match mode with
          | .sound env qs =>
              IsBool (activeVar.eval env) ∧ IsBool (activeLookup.eval env) ∧
              ¬ (activeVar.eval env = 1 ∧ activeLookup.eval env = 1) ∧
              p1.Eval env activeVar activeLookup ctrl envPtr cont ∧
              p1.SoundOpen env qs envPtr ∧
              p2.Eval env activeVar p1 ∧
              p2.SoundOpen env qs p1
          | .complete h env =>
              StepVarLookupCompletePre proj h env activeVar activeLookup ctrl envPtr cont ∧
              p1.Eval env activeVar activeLookup ctrl envPtr cont ∧
              p1.HonestOpen proj h env envPtr ∧
              p2.Eval env activeVar p1 ∧
              p2.HonestOpen proj h env p1
          | .causal b =>
              activeVar.wfBelow b n ∧ activeLookup.wfBelow b n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) ctrl ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) cont ∧
              p1.wfBelow b n ∧ p2.wfBelow b n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs =>
                StepVarLookupSoundPost env qs activeVar activeLookup ctrl envPtr cont out
            | .complete h env =>
                StepVarLookupCompletePost proj h env activeVar activeLookup ctrl envPtr cont out
            | .causal b =>
                AllWires.all (T := Both StepOut StepOut) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold stepVarLookupP3
  sym =>
    vcgen [stepVarLookupTail_vmTriple proj activeVar activeLookup ctrl envPtr cont p1 p2]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (apply hcont_in _ _ (by omega); assumption)
        | (try dsimp only [isLt4]
           try dsimp only [varOk]
           try simp only [VarLookupP1.wfBelow, VarLookupP2.wfBelow, VarLookupP3.wfBelow] at *
           destruct_wf; solve_wfBelow_atom)
        | (try simp only [VarLookupP3.Eval, VarLookupP3.SoundOpen, VarLookupP3.HonestOpen, evalShape_ptr] at *
           first
           | (have hP := (by assumption : StepVarLookupCompletePre proj _ _ activeVar activeLookup ctrl envPtr cont ∧ _)
              obtain ⟨hpre, hp1E, hp1H, hp2E, hp2H⟩ := hP
              have ⟨_, halB, _⟩ := stepVarLookupCompletePre_bools hpre
              first
              | exact ⟨⟨isBool_of_ite hp1E.2.1, isBool_of_ite hp1E.2.2.2.2.2.2.1⟩, trivial⟩
              | exact ⟨⟨isBool_of_ite hp1E.2.2.1, isBool_of_ite hp1E.2.2.2.2.2.2.2.2.2.2.1⟩, trivial⟩
              | exact ⟨⟨isBool_of_ite hp1E.2.2.2.1, isBool_of_ite hp2E.2.2.1⟩, trivial⟩
              | exact ⟨⟨isBool_of_ite hp1E.1, varLookup_varOk_isBool hp1E hp2E (by assumption) (by assumption) (by assumption)⟩, trivial⟩
              | exact ⟨⟨halB, isBool_of_ite (by assumption)⟩, trivial⟩
              | exact ⟨⟨isBool_of_ite (by assumption), varLookup_isLt4_isBool hp1E⟩, trivial⟩
              | exact varLookup_cont_adv hpre hp1E (by assumption) (by assumption) (by assumption)
              | (have hUC := (by assumption : (_ → Lang.hashPair _ _ = cont.hash.eval _) ∧ _)
                 exact ⟨hpre, hp1E, hp1H, hp2E, hp2H,
                   ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩,
                   ⟨hUC.2.1, hUC.2.2⟩⟩))
           | (have hS := (by assumption : IsBool (activeVar.eval _) ∧ IsBool (activeLookup.eval _) ∧ _)
              obtain ⟨havB, halB, hdisj, hp1E, hp1S, hp2E, hp2S⟩ := hS
              first
              | exact ⟨isBool_of_ite hp1E.2.1, isBool_of_ite hp1E.2.2.2.2.2.2.1⟩
              | exact ⟨isBool_of_ite hp1E.2.2.1, isBool_of_ite hp1E.2.2.2.2.2.2.2.2.2.2.1⟩
              | exact ⟨isBool_of_ite hp1E.2.2.2.1, isBool_of_ite hp2E.2.2.1⟩
              | exact ⟨isBool_of_ite hp1E.1, varLookup_varOk_isBool hp1E hp2E (by assumption) (by assumption) (by assumption)⟩
              | exact ⟨halB, isBool_of_ite (by assumption)⟩
              | exact ⟨isBool_of_ite (by assumption), varLookup_isLt4_isBool hp1E⟩
              | exact isBool_of_ite (by assumption)
              | (have hUC := (by assumption : (_ → Lang.hashPair _ _ = cont.hash.eval _) ∧ _)
                 exact ⟨havB, halB, hdisj, hp1E, hp1S, hp2E, hp2S,
                   ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩,
                   ⟨hUC.1, hUC.2.1, hUC.2.2⟩⟩)))

private theorem stepVarLookupP2_vmTriple (proj : H → Store)
    (activeVar activeLookup : Lin VestaFp) (ctrl envPtr cont : Ptr (Lin VestaFp))
    (p1 : VarLookupP1)
    (post : StepOut (Lin VestaFp) × StepOut (Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepVarLookupP2 proj activeVar activeLookup ctrl envPtr cont p1)
      (fun mode n =>
        (match mode with
          | .sound env qs =>
              IsBool (activeVar.eval env) ∧ IsBool (activeLookup.eval env) ∧
              ¬ (activeVar.eval env = 1 ∧ activeLookup.eval env = 1) ∧
              p1.Eval env activeVar activeLookup ctrl envPtr cont ∧
              p1.SoundOpen env qs envPtr
          | .complete h env =>
              StepVarLookupCompletePre proj h env activeVar activeLookup ctrl envPtr cont ∧
              p1.Eval env activeVar activeLookup ctrl envPtr cont ∧
              p1.HonestOpen proj h env envPtr
          | .causal b =>
              activeVar.wfBelow b n ∧ activeLookup.wfBelow b n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) ctrl ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) cont ∧
              p1.wfBelow b n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs =>
                StepVarLookupSoundPost env qs activeVar activeLookup ctrl envPtr cont out
            | .complete h env =>
                StepVarLookupCompletePost proj h env activeVar activeLookup ctrl envPtr cont out
            | .causal b =>
                AllWires.all (T := Both StepOut StepOut) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold stepVarLookupP2
  sym =>
    vcgen [stepVarLookupP3_vmTriple proj activeVar activeLookup ctrl envPtr cont p1]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (apply hcont_in _ _ (by omega); assumption)
        | (try dsimp only [activeAny]
           try simp only [VarLookupP1.wfBelow, VarLookupP2.wfBelow] at *
           destruct_wf; solve_wfBelow_atom)
        | (simp only [VarLookupP2.Eval, VarLookupP2.SoundOpen, VarLookupP2.HonestOpen,
            Lin.eval_const, evalShape_ptr] at *
           first
           | (have hP := (by assumption : StepVarLookupCompletePre proj _ _ activeVar activeLookup ctrl envPtr cont ∧ _)
              obtain ⟨hpre, hp1E, hp1H⟩ := hP
              have ⟨havB, halB, hdisj⟩ := stepVarLookupCompletePre_bools hpre
              have hactAnyB := stepVarLookup_actAny_isBool havB halB hdisj hp1E.2.2.2.2.2.1
              have hok1B := isBool_of_ite hp1E.2.2.2.2.2.2.2.2.2.2.1
              have his1B := isBool_of_ite hp1E.2.2.1
              have his2B := isBool_of_ite hp1E.2.2.2.1
              first
              | exact ⟨⟨hok1B, isBool_one_sub_lin' his1B⟩, trivial⟩
              | exact ⟨⟨isBool_of_ite (by assumption), isBool_of_ite (by assumption)⟩, trivial⟩
              | exact ⟨⟨hactAnyB, isBool_of_ite (by assumption)⟩, trivial⟩
              | exact varLookup_hop2_adv hpre hp1E hp1H (by assumption) (by assumption) (by assumption) (by assumption)
              | exact ⟨⟨isBool_of_ite (by assumption), isBool_one_sub_lin' his2B⟩, trivial⟩
              | (have hU2 := (by assumption : (_ → Lang.hashPair _ _ = p1.r1.hash.eval _) ∧ _)
                 exact varLookup_hop3_adv hpre hp1E hp1H (by assumption) (by assumption) (by assumption)
                   (by assumption) (by simpa [evalShape_ptr] using hU2.2) (by assumption) (by assumption)
                   (by assumption) (by assumption))
              | (have hU2 := (by assumption : (_ → Lang.hashPair _ _ = p1.r1.hash.eval _) ∧ _)
                 have hU3 := (by assumption : (act3.eval _ = 1 → _) ∧ _)
                 exact ⟨hpre, hp1E, hp1H,
                   ⟨by assumption, by assumption, by assumption, by assumption,
                    by assumption, by assumption, by assumption, by assumption⟩,
                   ⟨hU2.2, hU3.2⟩⟩))
           | (have hS := (by assumption : IsBool (activeVar.eval _) ∧ IsBool (activeLookup.eval _) ∧ _)
              obtain ⟨havB, halB, hdisj, hp1E, hp1S⟩ := hS
              have hactAnyB := stepVarLookup_actAny_isBool havB halB hdisj hp1E.2.2.2.2.2.1
              have hok1B := isBool_of_ite hp1E.2.2.2.2.2.2.2.2.2.2.1
              have his1B := isBool_of_ite hp1E.2.2.1
              have his2B := isBool_of_ite hp1E.2.2.2.1
              first
              | exact ⟨hok1B, isBool_one_sub_lin' his1B⟩
              | exact ⟨isBool_of_ite (by assumption), isBool_of_ite (by assumption)⟩
              | exact ⟨hactAnyB, isBool_of_ite (by assumption)⟩
              | exact ⟨isBool_of_ite (by assumption), isBool_one_sub_lin' his2B⟩
              | (have hU2 := (by assumption : (_ → Lang.hashPair _ _ = p1.r1.hash.eval _) ∧ _)
                 have hU3 := (by assumption : (act3.eval _ = 1 → _) ∧ _)
                 exact ⟨havB, halB, hdisj, hp1E, hp1S,
                   ⟨by assumption, by assumption, by assumption, by assumption,
                    by assumption, by assumption, by assumption, by assumption⟩,
                   ⟨hU2.1, hU2.2, hU3.1, hU3.2⟩⟩)))

private theorem stepVarLookupHop1_vmTriple (proj : H → Store)
    (activeVar activeLookup : Lin VestaFp) (ctrl envPtr cont : Ptr (Lin VestaFp))
    (h0 : VarLookupH0)
    (post : StepOut (Lin VestaFp) × StepOut (Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepVarLookupHop1 proj activeVar activeLookup ctrl envPtr cont h0)
      (fun mode n =>
        (match mode with
          | .sound env qs =>
              IsBool (activeVar.eval env) ∧ IsBool (activeLookup.eval env) ∧
              ¬ (activeVar.eval env = 1 ∧ activeLookup.eval env = 1) ∧
              h0.Eval env activeVar activeLookup ctrl envPtr cont ∧
              h0.SoundOpen env qs envPtr
          | .complete h env =>
              StepVarLookupCompletePre proj h env activeVar activeLookup ctrl envPtr cont ∧
              h0.Eval env activeVar activeLookup ctrl envPtr cont ∧
              h0.HonestOpen proj h env envPtr
          | .causal b =>
              activeVar.wfBelow b n ∧ activeLookup.wfBelow b n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) ctrl ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) cont ∧
              h0.wfBelow b n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs =>
                StepVarLookupSoundPost env qs activeVar activeLookup ctrl envPtr cont out
            | .complete h env =>
                StepVarLookupCompletePost proj h env activeVar activeLookup ctrl envPtr cont out
            | .causal b =>
                AllWires.all (T := Both StepOut StepOut) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold stepVarLookupHop1
  sym =>
    vcgen [stepVarLookupP2_vmTriple proj activeVar activeLookup ctrl envPtr cont]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (apply hcont_in _ _ (by omega); assumption)
        | (try dsimp only [activeAny]
           try simp only [VarLookupH0.wfBelow, VarLookupP1.wfBelow] at *
           destruct_wf; solve_wfBelow_atom)
        | (simp only [VarLookupP1.Eval, VarLookupP1.SoundOpen, VarLookupP1.HonestOpen,
            VarLookupH0.HonestOpen, Lin.eval_const, evalShape_ptr] at *
           first
           | (have hP := (by assumption : StepVarLookupCompletePre proj _ _ activeVar activeLookup ctrl envPtr cont ∧ _)
              obtain ⟨hpre, hh0E, hh0H⟩ := hP
              have ⟨havB, halB, hdisj⟩ := stepVarLookupCompletePre_bools hpre
              have hactAnyB := stepVarLookup_actAny_isBool havB halB hdisj hh0E.2.2.2.2.2.1
              first
              | exact ⟨⟨isBool_of_ite hh0E.2.2.2.2.2.2.1, isBool_one_sub_lin' (isBool_of_ite hh0E.2.1)⟩, trivial⟩
              | exact ⟨⟨isBool_of_ite (by assumption), isBool_of_ite (by assumption)⟩, trivial⟩
              | exact ⟨⟨hactAnyB, isBool_of_ite (by assumption)⟩, trivial⟩
              | exact varLookup_hop1_adv hpre hh0E.2.2.2.2.2.1 hh0E.2.2.2.2.2.2.1 hh0E.2.2.2.2.2.2.2
                  hh0H (by assumption) (by assumption) (by assumption) (by assumption)
              | (have hU1 := (by assumption : (_ → Lang.hashPair _ _ = h0.r0.hash.eval _) ∧ _)
                 exact ⟨hpre,
                   ⟨hh0E.1, hh0E.2.1, hh0E.2.2.1, hh0E.2.2.2.1, hh0E.2.2.2.2.1, hh0E.2.2.2.2.2.1,
                    hh0E.2.2.2.2.2.2.1, hh0E.2.2.2.2.2.2.2, by assumption, by assumption,
                    by assumption, by assumption⟩,
                   ⟨by simpa [evalShape_ptr] using hh0H, hU1.2⟩⟩))
           | (have hS := (by assumption : IsBool (activeVar.eval _) ∧ IsBool (activeLookup.eval _) ∧ _)
              obtain ⟨havB, halB, hdisj, hh0E, hh0S⟩ := hS
              have hactAnyB := stepVarLookup_actAny_isBool havB halB hdisj hh0E.2.2.2.2.2.1
              first
              | exact ⟨isBool_of_ite hh0E.2.2.2.2.2.2.1, isBool_one_sub_lin' (isBool_of_ite hh0E.2.1)⟩
              | exact ⟨isBool_of_ite (by assumption), isBool_of_ite (by assumption)⟩
              | exact ⟨hactAnyB, isBool_of_ite (by assumption)⟩
              | (have hU1 := (by assumption : (_ → Lang.hashPair _ _ = h0.r0.hash.eval _) ∧ _)
                 exact ⟨havB, halB, hdisj,
                   ⟨hh0E.1, hh0E.2.1, hh0E.2.2.1, hh0E.2.2.2.1, hh0E.2.2.2.2.1, hh0E.2.2.2.2.2.1,
                    hh0E.2.2.2.2.2.2.1, hh0E.2.2.2.2.2.2.2, by assumption, by assumption,
                    by assumption, by assumption⟩,
                   ⟨by simpa [evalShape_ptr] using hh0S.1, by simpa [evalShape_ptr] using hh0S.2,
                    hU1.1, hU1.2⟩⟩)))

private theorem stepVarLookupHop0_vmTriple (proj : H → Store)
    (activeVar activeLookup : Lin VestaFp) (ctrl envPtr cont : Ptr (Lin VestaFp))
    (post : StepOut (Lin VestaFp) × StepOut (Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepVarLookupHop0 proj activeVar activeLookup ctrl envPtr cont)
      (fun mode n =>
        (match mode with
          | .sound env _ =>
              IsBool (activeVar.eval env) ∧ IsBool (activeLookup.eval env) ∧
              ¬ (activeVar.eval env = 1 ∧ activeLookup.eval env = 1)
          | .complete h env =>
              StepVarLookupCompletePre proj h env activeVar activeLookup ctrl envPtr cont
          | .causal b =>
              activeVar.wfBelow b n ∧ activeLookup.wfBelow b n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) ctrl ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) cont) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs =>
                StepVarLookupSoundPost env qs activeVar activeLookup ctrl envPtr cont out
            | .complete h env =>
                StepVarLookupCompletePost proj h env activeVar activeLookup ctrl envPtr cont out
            | .causal b =>
                AllWires.all (T := Both StepOut StepOut) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold stepVarLookupHop0
  sym =>
    vcgen [stepVarLookupHop1_vmTriple proj activeVar activeLookup ctrl envPtr cont]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (apply hcont_in _ _ (by omega); assumption)
        | (try dsimp only [activeAny]
           try simp only [VarLookupH0.wfBelow] at *
           destruct_wf; solve_wfBelow_atom)
        | (simp only [VarLookupH0.Eval, VarLookupH0.SoundOpen, VarLookupH0.HonestOpen,
            Lin.eval_const, evalShape_ptr] at *
           first
           | (have hP := (by assumption : StepVarLookupCompletePre proj _ _ activeVar activeLookup ctrl envPtr cont)
              have ⟨havB, halB, hdisj⟩ := stepVarLookupCompletePre_bools hP
              first
              | exact ⟨⟨halB, isBool_of_ite (by assumption)⟩, trivial⟩
              | exact ⟨⟨stepVarLookup_actAny_isBool havB halB hdisj (by assumption),
                  isBool_of_ite (by assumption)⟩, trivial⟩
              | exact varLookup_hop0_adv hP (by assumption) (by assumption) (by assumption)
              | (have hU0 := (by assumption : (_ → Lang.hashPair _ _ = envPtr.hash.eval _) ∧ _)
                 exact ⟨hP,
                   ⟨by assumption, by assumption, by assumption, by assumption, by assumption,
                    by assumption, by assumption, by assumption⟩,
                   hU0.2⟩))
           | (have hS := (by assumption : IsBool (activeVar.eval _) ∧ IsBool (activeLookup.eval _) ∧ _)
              first
              | exact ⟨hS.2.1, isBool_of_ite (by assumption)⟩
              | exact ⟨stepVarLookup_actAny_isBool hS.1 hS.2.1 hS.2.2 (by assumption),
                  isBool_of_ite (by assumption)⟩
              | (have hU0 := (by assumption : (_ → Lang.hashPair _ _ = envPtr.hash.eval _) ∧ _)
                 exact ⟨hS.1, hS.2.1, hS.2.2,
                   ⟨by assumption, by assumption, by assumption, by assumption, by assumption,
                    by assumption, by assumption, by assumption⟩,
                   ⟨hU0.1, hU0.2⟩⟩)))

namespace VMWP

/-- Single-pass 4-mode `Std.WP.Triple` for `stepVarLookup`, registered as `@[scoped spec]` in
`VMWP` for compositional use inside `lurkStepBody`. -/
@[scoped spec] theorem stepVarLookup_vmTriple {H : Type} (proj : H → Store)
    (activeVar activeLookup : Lin VestaFp) (ctrl envPtr cont : Ptr (Lin VestaFp))
    (post : StepOut (Lin VestaFp) × StepOut (Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepVarLookup proj activeVar activeLookup ctrl envPtr cont)
      (fun mode n =>
        (match mode with
          | .sound env _ =>
              IsBool (activeVar.eval env) ∧ IsBool (activeLookup.eval env) ∧
              ¬ (activeVar.eval env = 1 ∧ activeLookup.eval env = 1)
          | .complete h env =>
              StepVarLookupCompletePre proj h env activeVar activeLookup ctrl envPtr cont
          | .causal b =>
              activeVar.wfBelow b n ∧ activeLookup.wfBelow b n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) ctrl ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) cont) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs =>
                StepVarLookupSoundPost env qs activeVar activeLookup ctrl envPtr cont out
            | .complete h env =>
                StepVarLookupCompletePost proj h env activeVar activeLookup ctrl envPtr cont out
            | .causal b =>
                AllWires.all (T := Both StepOut StepOut) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  rw [stepVarLookup_eq_split]
  sym =>
    vcgen [stepVarLookupHop0_vmTriple proj activeVar activeLookup ctrl envPtr cont]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | exact hpre_in
        | (apply hcont_in _ _ (by omega); assumption)

end VMWP

/-- Soundness of `stepVarLookup` for CEK rules 3 & 4 (`AUD-27`). -/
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
    HasLane1Collision
        (stateQueries st ++
          circuitPoseidonQueries env
            ((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).ops n)) ∨
      ∃ st', Lang.CEK.step? co st = some st' ∧
        (let out := evalShape (In := Both StepOut StepOut) env
          ((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).output n)
         stepOutMatchesState (if activeVar.eval env = 1 then out.1 else out.2) st') := by
  let qs := stateQueries st ++
    circuitPoseidonQueries env
      ((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).ops n)
  have hbools : IsBool (activeVar.eval env) ∧ IsBool (activeLookup.eval env) ∧
      ¬ (activeVar.eval env = 1 ∧ activeLookup.eval env = 1) := by
    rcases hact with ⟨h1, h0, _⟩ | ⟨h0, h1, _⟩
    · exact ⟨Or.inr h1, Or.inl h0, fun ⟨_, hl⟩ => zero_ne_one (h0.symm.trans hl)⟩
    · exact ⟨Or.inl h0, Or.inr h1, fun ⟨hv, _⟩ => zero_ne_one (h0.symm.trans hv)⟩
  have ht := (VMWP.stepVarLookup_vmTriple (H := H) proj activeVar activeLookup ctrl envPtr cont
    (fun out mode _ => match mode with
      | .sound env' qs' => StepVarLookupSoundPost env' qs' activeVar activeLookup ctrl envPtr cont out
      | _ => True) Std.WP.EStackEnd.mk).1 (.sound env qs) n
  rw [VMWP.wp_vm_eq] at ht
  have hpost := ht ⟨hbools, fun _ _ _ hp => hp⟩ hc (fun _ hq => List.mem_append_right _ hq)
  exact hpost.2.2 co st ⟨hwf, hcont_ne, hctrl, henv, hcont, hact⟩ (fun _ hq => List.mem_append_left _ hq)

/-- Inactive-branch completeness of `stepVarLookup`: whenever `activeVar = 0 ∧ activeLookup = 0`,
an honest witness ALWAYS satisfies all constraints, for arbitrary inputs and any `h : H`. -/
theorem stepVarLookup_complete_inactive (proj : H → Store) (n : Nat) (h : H) (env : Env VestaFp)
    (activeVar activeLookup : Lin VestaFp) (ctrl envPtr cont : Ptr (Lin VestaFp))
    (hvar0 : activeVar.eval env = 0) (hlk0 : activeLookup.eval env = 0)
    (hh : Honest h env n
      ((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).ops n)) :
    ConstraintsHold env
      ((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).ops n) := by
  have ht := (VMWP.stepVarLookup_vmTriple (H := H) proj activeVar activeLookup ctrl envPtr cont
    (fun _ _ _ => True) Std.WP.EStackEnd.mk).1 (.complete h env) n
  rw [VMWP.wp_vm_eq] at ht
  exact (ht ⟨Or.inl ⟨hvar0, hlk0⟩, fun _ _ _ _ => trivial⟩ hh).1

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
  have ht := (VMWP.stepVarLookup_vmTriple (H := H) proj activeVar activeLookup ctrl envPtr cont
    (fun out mode _ => match mode with
      | .complete h' env' => StepVarLookupCompletePost proj h' env' activeVar activeLookup ctrl envPtr cont out
      | _ => True) Std.WP.EStackEnd.mk).1 (.complete h env) n
  rw [VMWP.wp_vm_eq] at ht
  have ⟨hc, hpost⟩ := ht ⟨Or.inr ⟨st, ⟨hwf, hcont_ne, hctrl, henv, hcont, hact⟩, hstore⟩,
    fun _ _ _ hp => hp⟩ hh
  exact ⟨hc, hpost.2.2 co st ⟨hwf, hcont_ne, hctrl, henv, hcont, hact⟩ hstore⟩

/-- Unified completeness of `stepVarLookup`. -/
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
  simp only [allWires_both, allWires_single, allWires_ptr] at hinp
  have ht := (VMWP.stepVarLookup_vmTriple (H := H) proj activeVar activeLookup ctrl envPtr cont
    (fun out _ m => AllWires.all (T := Both StepOut StepOut) (Lin.auxBelow m) out)
    Std.WP.EStackEnd.mk).1 (.causal false) n
  rw [VMWP.wp_vm_eq] at ht
  exact ht ⟨⟨⟨trivial, hinp.1.1⟩, ⟨trivial, hinp.1.2⟩,
    ⟨⟨trivial, hinp.2.1.1⟩, ⟨trivial, hinp.2.1.2⟩⟩,
    ⟨⟨trivial, hinp.2.2.1.1⟩, ⟨trivial, hinp.2.2.1.2⟩⟩,
    ⟨⟨trivial, hinp.2.2.2.1⟩, ⟨trivial, hinp.2.2.2.2⟩⟩⟩,
    fun _ _ _ hp => by simpa [allWires_both, allWires_stepOut, allWires_ptr, allWires_single, Lin.wfBelow] using hp⟩

end StepVarLookupVM

/-! ## `stepCompoundExpr` Single-Pass `VMMode` Verification (Rule 5) -/

section StepCompoundExprVM

variable {H : Type}

private theorem compoundSelActive_bools {sLam sLetrec sApp sLet sIf sUnop sBinop : VestaFp}
    {e : Lang.Expr} (hsel : CompoundSelActive sLam sLetrec sApp sLet sIf sUnop sBinop e) :
    sLam + sLetrec + sApp + sLet + sIf + sUnop + sBinop = 1 ∧
    IsBool (sApp + sLet + sIf) ∧
    IsBool sUnop ∧
    IsBool sBinop ∧
    IsBool sLetrec := by
  cases e with
  | val _ | var _ => simp [CompoundSelActive] at hsel
  | lam _ | letrec _ _ | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
    simp only [CompoundSelActive] at hsel
    rcases hsel with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [IsBool]

/-- Expected top-level `(c1, c2)` pair encoded by a compound expression `e`. -/
private def compPairForExpr : Lang.Expr → Ptr VestaFp × Ptr VestaFp
  | .lam body => (Lang.encodeExpr body, nilPtr)
  | .letrec fnBody body => (Lang.encodeExpr fnBody, Lang.encodeExpr body)
  | .app fn arg => (Lang.encodeExpr fn, Lang.encodeExpr arg)
  | .let_ rhs body => (Lang.encodeExpr rhs, Lang.encodeExpr body)
  | .if_ c t el => (Lang.encodeExpr c, Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr el))
  | .unop op arg => (op1Ptr op, Lang.encodeExpr arg)
  | .binop op a1 a2 => (op2Ptr op, Lang.mkPair (Lang.encodeExpr a1) (Lang.encodeExpr a2))
  | _ => (nilPtr, nilPtr)

/-- Complete-mode precondition for `stepCompoundExpr`: either all 7 selectors are `0` or
active on an encoded non-stutter state with `CompoundStoreReady`. -/
def StepCompoundCompletePre (proj : H → Store) (h : H) (env : Env VestaFp)
    (activeLam activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp)
    (ctrl envPtr cont : Ptr (Lin VestaFp)) : Prop :=
  (activeLam.eval env = 0 ∧ activeLetrec.eval env = 0 ∧ activeApp.eval env = 0 ∧
   activeLet.eval env = 0 ∧ activeIf.eval env = 0 ∧ activeUnop.eval env = 0 ∧
   activeBinop.eval env = 0) ∨
  ∃ st e, StepCompoundActivePre env activeLam activeLetrec activeApp activeLet activeIf
    activeUnop activeBinop ctrl envPtr cont st e ∧ CompoundStoreReady (proj h) e

/-- Sound-mode selector boolean precondition for `stepCompoundExpr`. -/
def StepCompoundSoundPre (env : Env VestaFp)
    (activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp) : Prop :=
  IsBool ((activeApp + activeLet + activeIf).eval env) ∧
  IsBool (activeUnop.eval env) ∧
  IsBool (activeBinop.eval env) ∧
  IsBool (activeLetrec.eval env)

private theorem stepCompoundCompletePre_bools {proj : H → Store} {h : H} {env : Env VestaFp}
    {activeLam activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp}
    {ctrl envPtr cont : Ptr (Lin VestaFp)}
    (hpre : StepCompoundCompletePre proj h env activeLam activeLetrec activeApp activeLet activeIf
      activeUnop activeBinop ctrl envPtr cont) :
    StepCompoundSoundPre env activeLetrec activeApp activeLet activeIf activeUnop activeBinop := by
  rcases hpre with ⟨_, hLr, hApp, hLet, hIf, hUnop, hBinop⟩ | ⟨_, _, hact, _⟩
  · exact ⟨Or.inl (by simp [Lin.eval_add, hApp, hLet, hIf]), Or.inl hUnop, Or.inl hBinop, Or.inl hLr⟩
  · have ⟨_, h1, h2, h3, h4⟩ := compoundSelActive_bools hact.2.2.2.2.2
    exact ⟨by simpa [Lin.eval_add] using h1, h2, h3, h4⟩

private theorem stepCompound_u1_adv {proj : H → Store} {h : H} {env : Env VestaFp}
    {activeLam activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp}
    {ctrl envPtr cont : Ptr (Lin VestaFp)}
    (hpre : StepCompoundCompletePre proj h env activeLam activeLetrec activeApp activeLet activeIf
      activeUnop activeBinop ctrl envPtr cont) :
    (activeLam + activeLetrec + activeApp + activeLet + activeIf + activeUnop + activeBinop).eval env = 0 ∨
    ((activeLam + activeLetrec + activeApp + activeLet + activeIf + activeUnop + activeBinop).eval env = 1 ∧
      ∃ a b, (proj h).pairs[ctrl.hash.eval env]? = some (a, b) ∧
        Lang.hashPair a b = ctrl.hash.eval env) := by
  rcases hpre with ⟨hLam, hLr, hApp, hLet, hIf, hUnop, hBinop⟩ | ⟨st, e, hact, hstore⟩
  · exact Or.inl (by simp [Lin.eval_add, hLam, hLr, hApp, hLet, hIf, hUnop, hBinop])
  · right
    have ⟨hSum1, _⟩ := compoundSelActive_bools hact.2.2.2.2.2
    have hctrlHash : ctrl.hash.eval env = (Lang.encodeExpr e).hash := by
      have := congrArg Ptr.hash hact.2.2.1; simpa [evalShape_ptr, hact.1, Lang.encodeControl] using this
    refine ⟨by simpa [Lin.eval_add] using hSum1, ?_⟩
    cases e with
    | val _ | var _ => simp [StepCompoundActivePre, CompoundSelActive] at hact
    | lam body => exact ⟨Lang.encodeExpr body, nilPtr, by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | letrec fnBody body => exact ⟨Lang.encodeExpr fnBody, Lang.encodeExpr body, by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | app fn arg => exact ⟨Lang.encodeExpr fn, Lang.encodeExpr arg, by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | let_ rhs body => exact ⟨Lang.encodeExpr rhs, Lang.encodeExpr body, by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | if_ c t el => exact ⟨Lang.encodeExpr c, Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr el), by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | unop op arg => exact ⟨op1Ptr op, Lang.encodeExpr arg, by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | binop op a1 a2 => exact ⟨op2Ptr op, Lang.mkPair (Lang.encodeExpr a1) (Lang.encodeExpr a2), by rw [hctrlHash]; exact hstore.1, by rw [hctrlHash]; rfl⟩

private theorem stepCompound_u2_adv {proj : H → Store} {h : H} {env : Env VestaFp}
    {activeLam activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp}
    {ctrl envPtr cont c1 c2 : Ptr (Lin VestaFp)}
    (hpre : StepCompoundCompletePre proj h env activeLam activeLetrec activeApp activeLet activeIf
      activeUnop activeBinop ctrl envPtr cont)
    (hcOut : ∀ a b,
      (activeLam + activeLetrec + activeApp + activeLet + activeIf + activeUnop + activeBinop).eval env = 1 →
      (proj h).pairs[ctrl.hash.eval env]? = some (a, b) →
      evalShape (In := Ptr) env c1 = a ∧ evalShape (In := Ptr) env c2 = b) :
    activeBinop.eval env = 0 ∨
    (activeBinop.eval env = 1 ∧ c2.tag.eval env = Tag.pair ∧
      ∃ a b, (proj h).pairs[c2.hash.eval env]? = some (a, b) ∧
        Lang.hashPair a b = c2.hash.eval env) := by
  rcases hpre with ⟨_, _, _, _, _, _, hBinop⟩ | ⟨st, e, hact, hstore⟩
  · exact Or.inl hBinop
  · have ⟨hSum1, _⟩ := compoundSelActive_bools hact.2.2.2.2.2
    have hctrlHash : ctrl.hash.eval env = (Lang.encodeExpr e).hash := by
      have := congrArg Ptr.hash hact.2.2.1; simpa [evalShape_ptr, hact.1, Lang.encodeControl] using this
    cases e with
    | binop op a1 a2 =>
      right
      have h1 : activeBinop.eval env = 1 := hact.2.2.2.2.2.2.2.2.2.2.2
      have hpre1 : (proj h).pairs[ctrl.hash.eval env]? =
          some (op2Ptr op, Lang.mkPair (Lang.encodeExpr a1) (Lang.encodeExpr a2)) := by
        rw [hctrlHash]; exact hstore.1
      have ⟨_, hbArgsEq⟩ := hcOut _ _ (by simpa [Lin.eval_add] using hSum1) hpre1
      have hbTag : c2.tag.eval env = Tag.pair := by
        simpa [evalShape_ptr, Lang.mkPair] using congrArg Ptr.tag hbArgsEq
      have hbHash : c2.hash.eval env = Lang.hashPair (Lang.encodeExpr a1) (Lang.encodeExpr a2) := by
        simpa [evalShape_ptr, Lang.mkPair] using congrArg Ptr.hash hbArgsEq
      exact ⟨h1, hbTag, Lang.encodeExpr a1, Lang.encodeExpr a2, by rw [hbHash]; exact hstore.2, hbHash.symm⟩
    | val _ | var _ => simp [StepCompoundActivePre, CompoundSelActive] at hact
    | _ => exact Or.inl hact.2.2.2.2.2.2.2.2.2.2.2

/-- Shared CEK resolution for `stepCompoundExpr` (used by `.sound` with `Bad := HasLane1Collision qs`
and `.complete` with `Bad := False`). -/
private theorem stepCompoundExpr_resolve {Bad : Prop}
    (co : Lang.CommOracle) (st : Lang.State) (e : Lang.Expr)
    (hctrl_e : st.control = .expr e)
    (hcont_ne : st.cont ≠ .terminal ∧ st.cont ≠ .error)
    {sLam sLetrec sApp sLet sIf sUnop sBinop : VestaFp}
    {envPtr cont c1 c2 bArg1 bArg2 h1A h1B0 h1B h2A h2B : Ptr VestaFp}
    {h1 h2 h3 : VestaFp}
    (henv : envPtr = Lang.encodeEnv st.env)
    (hcont : cont = Lang.encodeCont st.cont)
    (hsel : CompoundSelActive sLam sLetrec sApp sLet sIf sUnop sBinop e)
    (hh1A : h1A = if sApp + sLet + sIf = 1 then c2 else c1)
    (hh1B0 : h1B0 = if sUnop = 1 then cont else envPtr)
    (hh1B : h1B = if sBinop = 1 then bArg2 else h1B0)
    (hh1 : h1 = Lang.hashPair h1A h1B)
    (hh2A : h2A = if sBinop = 1 then envPtr
      else ⟨Tag.pair + Tag.recClosure * sLetrec - Tag.pair * sLetrec, h1⟩)
    (hh2B : h2B = if sLetrec = 1 then envPtr else cont)
    (hh2 : h2 = Lang.hashPair h2A h2B)
    (hh3 : h3 = Lang.hashPair ⟨Tag.pair, h1⟩ ⟨Tag.pair, h2⟩)
    (huCtrl : (c1 = (compPairForExpr e).1 ∧ c2 = (compPairForExpr e).2) ∨ Bad)
    (huBinop : ∀ op a1 a2, e = .binop op a1 a2 →
      c2 = Lang.mkPair (Lang.encodeExpr a1) (Lang.encodeExpr a2) →
      (bArg1 = Lang.encodeExpr a1 ∧ bArg2 = Lang.encodeExpr a2) ∨ Bad) :
    Bad ∨ ∃ st', Lang.CEK.step? co st = some st' ∧
      (let out := compoundOutForExpr
        ({ lam       := ⟨⟨Tag.closure, h1⟩, envPtr, cont, 0⟩
           letrec    := ⟨c2, ⟨Tag.envCons, h2⟩, cont, 0⟩
           app       := ⟨c1, envPtr, ⟨Tag.argCont, h2⟩, 0⟩
           let_      := ⟨c1, envPtr, ⟨Tag.letCont, h2⟩, 0⟩
           ifExpr    := ⟨c1, envPtr, ⟨Tag.ifCont, h2⟩, 0⟩
           unopExpr  := ⟨c2, envPtr, ⟨Tag.unopCont, h1⟩, 0⟩
           binopExpr := ⟨bArg1, envPtr, ⟨Tag.binop1Cont, h3⟩, 0⟩ } : CompoundOuts VestaFp) e
       out.isErr = 0 ∧ stepOutMatchesState out st') := by
  cases st with
  | mk sCtrl sEnv sCont =>
    simp only at hctrl_e hcont_ne henv hcont
    subst hctrl_e
    rcases huCtrl with ⟨hc1, hc2⟩ | hbad
    · cases e with
      | val _ | var _ => simp [CompoundSelActive] at hsel
      | lam body =>
        rcases hsel with ⟨hLam1, hLr0, hApp0, hLet0, hIf0, hUnop0, hBinop0⟩
        simp only [compPairForExpr] at hc1 hc2
        refine Or.inr ⟨⟨.expr (.val (.closure body sEnv)), sEnv, sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh1, hh1A, hh1B, hh1B0,
            hApp0, hLet0, hIf0, hUnop0, hBinop0, add_zero, hc1, henv, hcont,
            Lang.encodeControl, Lang.encodeExpr, Lang.encodeVal, and_self]
      | letrec fnBody body =>
        rcases hsel with ⟨hLam0, hLr1, hApp0, hLet0, hIf0, hUnop0, hBinop0⟩
        simp only [compPairForExpr] at hc1 hc2
        refine Or.inr ⟨⟨.expr body, .recClosure fnBody sEnv :: sEnv, sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · have htag : Tag.pair + Tag.recClosure * 1 - Tag.pair * 1 = Tag.recClosure := by ring
          simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh2, hh2A, hh2B, hh1, hh1A,
            hh1B, hh1B0, hLr1, hApp0, hLet0, hIf0, hUnop0, hBinop0, add_zero, htag, hc1, hc2,
            henv, hcont, Lang.encodeControl, Lang.encodeEnv, Lang.encodeVal, and_self]
      | app fn arg =>
        rcases hsel with ⟨hLam0, hLr0, hApp1, hLet0, hIf0, hUnop0, hBinop0⟩
        simp only [compPairForExpr] at hc1 hc2
        refine Or.inr ⟨⟨.expr fn, sEnv, .arg arg sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh2, hh2A, hh2B, hh1, hh1A,
            hh1B, hh1B0, hLr0, hApp1, hLet0, hIf0, hUnop0, hBinop0, add_zero, mul_zero, sub_zero,
            hc1, hc2, henv, hcont, Lang.encodeControl, Lang.encodeCont, Lang.mkPair, and_self]
      | let_ rhs body =>
        rcases hsel with ⟨hLam0, hLr0, hApp0, hLet1, hIf0, hUnop0, hBinop0⟩
        simp only [compPairForExpr] at hc1 hc2
        refine Or.inr ⟨⟨.expr rhs, sEnv, .let_ body sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh2, hh2A, hh2B, hh1, hh1A,
            hh1B, hh1B0, hLr0, hApp0, hLet1, hIf0, hUnop0, hBinop0, zero_add, add_zero, mul_zero,
            sub_zero, hc1, hc2, henv, hcont, Lang.encodeControl, Lang.encodeCont, Lang.mkPair, and_self]
      | if_ c t el =>
        rcases hsel with ⟨hLam0, hLr0, hApp0, hLet0, hIf1, hUnop0, hBinop0⟩
        simp only [compPairForExpr] at hc1 hc2
        refine Or.inr ⟨⟨.expr c, sEnv, .if_ t el sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh2, hh2A, hh2B, hh1, hh1A,
            hh1B, hh1B0, hLr0, hApp0, hLet0, hIf1, hUnop0, hBinop0, zero_add, add_zero, mul_zero,
            sub_zero, hc1, hc2, henv, hcont, Lang.encodeControl, Lang.encodeCont, Lang.mkPair, and_self]
      | unop op arg =>
        rcases hsel with ⟨hLam0, hLr0, hApp0, hLet0, hIf0, hUnop1, hBinop0⟩
        simp only [compPairForExpr] at hc1 hc2
        refine Or.inr ⟨⟨.expr arg, sEnv, .unop op sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh1, hh1A, hh1B, hh1B0,
            hApp0, hLet0, hIf0, hUnop1, hBinop0, add_zero, hc1, hc2, henv, hcont,
            Lang.encodeControl, Lang.encodeCont, and_self]
      | binop op a1 a2 =>
        rcases hsel with ⟨hLam0, hLr0, hApp0, hLet0, hIf0, hUnop0, hBinop1⟩
        simp only [compPairForExpr] at hc1 hc2
        rcases huBinop op a1 a2 rfl hc2 with ⟨ha1, ha2⟩ | hbad
        · refine Or.inr ⟨⟨.expr a1, sEnv, .binop1 op a2 sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
          · cases sCont with
            | terminal => exact absurd rfl hcont_ne.1
            | error => exact absurd rfl hcont_ne.2
            | _ => rfl
          · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh3, hh2, hh2A, hh2B,
              hh1, hh1A, hh1B, hLr0, hApp0, hLet0, hIf0, hBinop1, add_zero, hc1, ha1, ha2,
              henv, hcont, Lang.encodeControl, Lang.encodeCont, Lang.mkPair, and_self]
        · exact Or.inl hbad
    · exact Or.inl hbad

/-- Unified `.sound` postcondition of `stepCompoundExpr`. -/
def StepCompoundSoundPost (env : Env VestaFp) (qs : List (Vector VestaFp 5))
    (activeLam activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp)
    (ctrl envPtr cont : Ptr (Lin VestaFp)) (out : CompoundOuts (Lin VestaFp)) : Prop :=
  (out.lam.isErr.eval env = 0 ∧ out.letrec.isErr.eval env = 0 ∧ out.app.isErr.eval env = 0 ∧
   out.let_.isErr.eval env = 0 ∧ out.ifExpr.isErr.eval env = 0 ∧ out.unopExpr.isErr.eval env = 0 ∧
   out.binopExpr.isErr.eval env = 0) ∧
  ∀ co st e,
    StepCompoundActivePre env activeLam activeLetrec activeApp activeLet activeIf
      activeUnop activeBinop ctrl envPtr cont st e →
    QuerySub (stateQueries st) qs →
    HasLane1Collision qs ∨
      ∃ st', Lang.CEK.step? co st = some st' ∧
        (let o := compoundOutForExpr (evalShape (In := CompoundOuts) env out) e
         o.isErr = 0 ∧ stepOutMatchesState o st')

/-- Unified `.complete` postcondition of `stepCompoundExpr`. -/
def StepCompoundCompletePost (proj : H → Store) (h : H) (env : Env VestaFp)
    (activeLam activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp)
    (ctrl envPtr cont : Ptr (Lin VestaFp)) (out : CompoundOuts (Lin VestaFp)) : Prop :=
  (out.lam.isErr.eval env = 0 ∧ out.letrec.isErr.eval env = 0 ∧ out.app.isErr.eval env = 0 ∧
   out.let_.isErr.eval env = 0 ∧ out.ifExpr.isErr.eval env = 0 ∧ out.unopExpr.isErr.eval env = 0 ∧
   out.binopExpr.isErr.eval env = 0) ∧
  ∀ co st e,
    StepCompoundActivePre env activeLam activeLetrec activeApp activeLet activeIf
      activeUnop activeBinop ctrl envPtr cont st e →
    CompoundStoreReady (proj h) e →
    ∃ st', Lang.CEK.step? co st = some st' ∧
      (let o := compoundOutForExpr (evalShape (In := CompoundOuts) env out) e
       o.isErr = 0 ∧ stepOutMatchesState o st')

private theorem stepCompound_sound_open {env : Env VestaFp} {qs : List (Vector VestaFp 5)}
    {activeLam activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp}
    {ctrl envPtr cont : Ptr (Lin VestaFp)}
    {c1 c2 bArg1 bArg2 : Ptr VestaFp}
    {st : Lang.State} {e : Lang.Expr}
    (hact : StepCompoundActivePre env activeLam activeLetrec activeApp activeLet activeIf
      activeUnop activeBinop ctrl envPtr cont st e)
    (hqs : QuerySub (stateQueries st) qs)
    (hu1 : (activeLam + activeLetrec + activeApp + activeLet + activeIf + activeUnop + activeBinop).eval env = 1 →
      Lang.hashPair c1 c2 = ctrl.hash.eval env)
    (hu1Mem : pairPermInput c1 c2 ∈ qs)
    (hu2 : activeBinop.eval env = 1 →
      c2.tag = Tag.pair ∧ Lang.hashPair bArg1 bArg2 = c2.hash)
    (hu2Mem : pairPermInput bArg1 bArg2 ∈ qs) :
    ((c1 = (compPairForExpr e).1 ∧ c2 = (compPairForExpr e).2) ∨ HasLane1Collision qs) ∧
    (∀ op a1 a2, e = .binop op a1 a2 →
      c2 = Lang.mkPair (Lang.encodeExpr a1) (Lang.encodeExpr a2) →
      (bArg1 = Lang.encodeExpr a1 ∧ bArg2 = Lang.encodeExpr a2) ∨ HasLane1Collision qs) := by
  have ⟨hSum1, _⟩ := compoundSelActive_bools hact.2.2.2.2.2
  have hctrlHash : ctrl.hash.eval env = (Lang.encodeExpr e).hash := by
    have := congrArg Ptr.hash hact.2.2.1; simpa [evalShape_ptr, hact.1, Lang.encodeControl] using this
  have hpair1 := hu1 (by simpa [Lin.eval_add] using hSum1)
  rw [hctrlHash] at hpair1
  constructor
  · cases e with
    | val _ | var _ => simp [StepCompoundActivePre, CompoundSelActive] at hact
    | lam body | letrec fnBody body | app fn arg | let_ rhs body | if_ c t el
    | unop op arg | binop op a1 a2 =>
      rcases hashPair_eq_imp_eq_or_collision hpair1 with heq | hcol
      · exact Or.inl heq
      · exact Or.inr (HasLane1Collision.of_two hu1Mem
          (hqs _ (by simp [stateQueries, hact.1, controlQueries, exprQueries])) hcol)
  · intro op a1 a2 he hc2
    subst he
    have hbin1 : activeBinop.eval env = 1 := hact.2.2.2.2.2.2.2.2.2.2.2
    have hpair2 := (hu2 hbin1).2
    have hc2h : c2.hash = Lang.hashPair (Lang.encodeExpr a1) (Lang.encodeExpr a2) := by
      simpa [Lang.mkPair] using congrArg Ptr.hash hc2
    rw [hc2h] at hpair2
    rcases hashPair_eq_imp_eq_or_collision hpair2 with heq | hcol
    · exact Or.inl heq
    · exact Or.inr (HasLane1Collision.of_two hu2Mem
        (hqs _ (by simp [stateQueries, hact.1, controlQueries, exprQueries])) hcol)

private theorem stepCompound_honest_open {proj : H → Store} {h : H} {env : Env VestaFp}
    {activeLam activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp}
    {ctrl envPtr cont : Ptr (Lin VestaFp)}
    {c1 c2 bArg1 bArg2 : Ptr VestaFp}
    {st : Lang.State} {e : Lang.Expr}
    (hact : StepCompoundActivePre env activeLam activeLetrec activeApp activeLet activeIf
      activeUnop activeBinop ctrl envPtr cont st e)
    (hstore : CompoundStoreReady (proj h) e)
    (hu1 : ∀ a b,
      (activeLam + activeLetrec + activeApp + activeLet + activeIf + activeUnop + activeBinop).eval env = 1 →
      (proj h).pairs[ctrl.hash.eval env]? = some (a, b) → c1 = a ∧ c2 = b)
    (hu2 : ∀ a b, activeBinop.eval env = 1 →
      (proj h).pairs[c2.hash]? = some (a, b) → bArg1 = a ∧ bArg2 = b) :
    ((c1 = (compPairForExpr e).1 ∧ c2 = (compPairForExpr e).2) ∨ False) ∧
    (∀ op a1 a2, e = .binop op a1 a2 →
      c2 = Lang.mkPair (Lang.encodeExpr a1) (Lang.encodeExpr a2) →
      (bArg1 = Lang.encodeExpr a1 ∧ bArg2 = Lang.encodeExpr a2) ∨ False) := by
  have ⟨hSum1, _⟩ := compoundSelActive_bools hact.2.2.2.2.2
  have hSum1' : (activeLam + activeLetrec + activeApp + activeLet + activeIf + activeUnop + activeBinop).eval env = 1 := by
    simpa [Lin.eval_add] using hSum1
  have hctrlHash : ctrl.hash.eval env = (Lang.encodeExpr e).hash := by
    have := congrArg Ptr.hash hact.2.2.1; simpa [evalShape_ptr, hact.1, Lang.encodeControl] using this
  constructor
  · cases e with
    | val _ | var _ => simp [StepCompoundActivePre, CompoundSelActive] at hact
    | lam body | letrec fnBody body | app fn arg | let_ rhs body | if_ c t el | unop op arg =>
      exact Or.inl (hu1 _ _ hSum1' (by rw [hctrlHash]; exact hstore))
    | binop op a1 a2 =>
      exact Or.inl (hu1 _ _ hSum1' (by rw [hctrlHash]; exact hstore.1))
  · intro op a1 a2 he hc2
    subst he
    have hbin1 : activeBinop.eval env = 1 := hact.2.2.2.2.2.2.2.2.2.2.2
    have hc2h : c2.hash = Lang.hashPair (Lang.encodeExpr a1) (Lang.encodeExpr a2) := by
      simpa [Lang.mkPair] using congrArg Ptr.hash hc2
    exact Or.inl (hu2 _ _ hbin1 (by rw [hc2h]; exact hstore.2))

namespace VMWP

/-- Single-pass 4-mode `Std.WP.Triple` for `stepCompoundExpr`, registered as `@[scoped spec]` in
`VMWP` for compositional use inside `lurkStepBody`. -/
@[scoped spec] theorem stepCompoundExpr_vmTriple {H : Type} (proj : H → Store)
    (activeLam activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp)
    (ctrl envPtr cont : Ptr (Lin VestaFp))
    (post : CompoundOuts (Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple
      (stepCompoundExpr proj activeLam activeLetrec activeApp activeLet activeIf activeUnop
        activeBinop ctrl envPtr cont)
      (fun mode n =>
        (match mode with
          | .sound env _ =>
              StepCompoundSoundPre env activeLetrec activeApp activeLet activeIf activeUnop activeBinop
          | .complete h env =>
              StepCompoundCompletePre proj h env activeLam activeLetrec activeApp activeLet
                activeIf activeUnop activeBinop ctrl envPtr cont
          | .causal b =>
              activeLam.wfBelow b n ∧ activeLetrec.wfBelow b n ∧ activeApp.wfBelow b n ∧
              activeLet.wfBelow b n ∧ activeIf.wfBelow b n ∧ activeUnop.wfBelow b n ∧
              activeBinop.wfBelow b n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) ctrl ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) cont) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs =>
                StepCompoundSoundPost env qs activeLam activeLetrec activeApp activeLet activeIf
                  activeUnop activeBinop ctrl envPtr cont out
            | .complete h env =>
                StepCompoundCompletePost proj h env activeLam activeLetrec activeApp activeLet
                  activeIf activeUnop activeBinop ctrl envPtr cont out
            | .causal b =>
                AllWires.all (T := CompoundOuts) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold stepCompoundExpr
  sym =>
    vcgen
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (try (apply hcont_in _ _ (by omega))
           try dsimp only [activeComp]
           try dsimp only [h2A0Tag]
           destruct_wf; solve_wfBelow_atom)
        | (simp only [StepCompoundSoundPost, StepCompoundCompletePost] at *
           first
           | (have hP := (by assumption : StepCompoundCompletePre proj _ _ activeLam activeLetrec
                activeApp activeLet activeIf activeUnop activeBinop ctrl envPtr cont)
              have hB := stepCompoundCompletePre_bools hP
              first
              | exact stepCompound_u1_adv hP
              | (have hU1 := (by assumption : (_ → Lang.hashPair _ _ = ctrl.hash.eval _) ∧ _)
                 exact stepCompound_u2_adv hP (by simpa [activeComp, evalShape_ptr] using hU1.2))
              | exact ⟨hB.1, trivial⟩
              | exact ⟨hB.2.1, trivial⟩
              | exact ⟨hB.2.2.1, trivial⟩
              | exact ⟨hB.2.2.2, trivial⟩
              | (apply hcont_in _ _ (by omega)
                 refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
                 intro co st e hact hstore
                 have hU1 := (by assumption : (_ → Lang.hashPair _ _ = ctrl.hash.eval _) ∧ _)
                 have hU2 := (by assumption : (activeBinop.eval _ = 1 → _) ∧ _)
                 dsimp only [activeComp] at hU1
                 obtain ⟨huCtrl, huBinop⟩ := stepCompound_honest_open hact hstore hU1.2 hU2.2
                 have hres := stepCompoundExpr_resolve (Bad := False) co st e hact.1 hact.2.1
                   hact.2.2.2.1 hact.2.2.2.2.1 hact.2.2.2.2.2
                   (by simpa [Lin.eval_add, evalShape_ptr] using (by assumption : { tag := h1A.tag.eval _, hash := h1A.hash.eval _ } = _))
                   (by simpa [evalShape_ptr] using (by assumption : { tag := h1B0.tag.eval _, hash := h1B0.hash.eval _ } = _))
                   (by simpa [evalShape_ptr] using (by assumption : { tag := h1B.tag.eval _, hash := h1B.hash.eval _ } = _))
                   (by simpa [evalShape_ptr] using (by assumption : h1.eval _ = _))
                   (by simpa [h2A0Tag, Lin.eval_add, Lin.eval_sub, Lin.eval_const, Lin.eval_scale, evalShape_ptr] using (by assumption : { tag := h2A.tag.eval _, hash := h2A.hash.eval _ } = _))
                   (by simpa [evalShape_ptr] using (by assumption : { tag := h2B.tag.eval _, hash := h2B.hash.eval _ } = _))
                   (by simpa [evalShape_ptr] using (by assumption : h2.eval _ = _))
                   (by simpa [Lin.eval_const, evalShape_ptr] using (by assumption : h3.eval _ = _))
                   huCtrl huBinop
                 simpa [evalShape_compoundOuts, evalShape_stepOut, evalShape_ptr, Lin.eval_const,
                   Lin.eval_zero] using hres.resolve_left id))
           | (have hS := (by assumption : StepCompoundSoundPre _ activeLetrec activeApp activeLet
                activeIf activeUnop activeBinop)
              first
              | exact hS.1
              | exact hS.2.1
              | exact hS.2.2.1
              | exact hS.2.2.2
              | (apply hcont_in _ _ (by omega)
                 refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
                 intro co st e hact hqs
                 have hU1 := (by assumption : (_ → Lang.hashPair _ _ = ctrl.hash.eval _) ∧ _)
                 have hU2 := (by assumption : (activeBinop.eval _ = 1 → _) ∧ _)
                 have hH1 := (by assumption : h1.eval _ = _ ∧ _)
                 have hH2 := (by assumption : h2.eval _ = _ ∧ _)
                 have hH3 := (by assumption : h3.eval _ = _ ∧ _)
                 dsimp only [activeComp] at hU1
                 obtain ⟨huCtrl, huBinop⟩ := stepCompound_sound_open hact hqs
                   hU1.1 hU1.2 hU2.1 hU2.2
                 have hres := stepCompoundExpr_resolve co st e hact.1 hact.2.1
                   hact.2.2.2.1 hact.2.2.2.2.1 hact.2.2.2.2.2
                   (by simpa [Lin.eval_add, evalShape_ptr] using (by assumption : { tag := h1A.tag.eval _, hash := h1A.hash.eval _ } = _))
                   (by simpa [evalShape_ptr] using (by assumption : { tag := h1B0.tag.eval _, hash := h1B0.hash.eval _ } = _))
                   (by simpa [evalShape_ptr] using (by assumption : { tag := h1B.tag.eval _, hash := h1B.hash.eval _ } = _))
                   (by simpa [evalShape_ptr] using hH1.1)
                   (by simpa [h2A0Tag, Lin.eval_add, Lin.eval_sub, Lin.eval_const, Lin.eval_scale, evalShape_ptr] using (by assumption : { tag := h2A.tag.eval _, hash := h2A.hash.eval _ } = _))
                   (by simpa [evalShape_ptr] using (by assumption : { tag := h2B.tag.eval _, hash := h2B.hash.eval _ } = _))
                   (by simpa [evalShape_ptr] using hH2.1)
                   (by simpa [Lin.eval_const, evalShape_ptr] using hH3.1)
                   huCtrl huBinop
                 simpa [evalShape_compoundOuts, evalShape_stepOut, evalShape_ptr, Lin.eval_const,
                   Lin.eval_zero] using hres)))

end VMWP

/-- Soundness of `stepCompoundExpr` for CEK rule 5 (`AUD-27`). -/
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
    HasLane1Collision
        (stateQueries st ++
          circuitPoseidonQueries env
            ((stepCompoundExpr proj activeLam activeLetrec activeApp activeLet activeIf activeUnop
              activeBinop ctrl envPtr cont).ops n)) ∨
      ∃ st', Lang.CEK.step? co st = some st' ∧
        (let out := compoundOutForExpr (evalShape (In := CompoundOuts) env
          ((stepCompoundExpr proj activeLam activeLetrec activeApp activeLet activeIf activeUnop
            activeBinop ctrl envPtr cont).output n)) e
         out.isErr = 0 ∧ stepOutMatchesState out st') := by
  let qs := stateQueries st ++
    circuitPoseidonQueries env
      ((stepCompoundExpr proj activeLam activeLetrec activeApp activeLet activeIf activeUnop
        activeBinop ctrl envPtr cont).ops n)
  have ⟨_, h1, h2, h3, h4⟩ := compoundSelActive_bools hsel
  have ht := (VMWP.stepCompoundExpr_vmTriple (H := H) proj activeLam activeLetrec activeApp activeLet
    activeIf activeUnop activeBinop ctrl envPtr cont
    (fun out mode _ => match mode with
      | .sound env' qs' => StepCompoundSoundPost env' qs' activeLam activeLetrec activeApp activeLet
          activeIf activeUnop activeBinop ctrl envPtr cont out
      | _ => True) Std.WP.EStackEnd.mk).1 (.sound env qs) n
  rw [VMWP.wp_vm_eq] at ht
  have hpost := ht ⟨⟨by simpa [Lin.eval_add] using h1, h2, h3, h4⟩, fun _ _ _ hp => hp⟩
    hc (fun _ hq => List.mem_append_right _ hq)
  exact hpost.2 co st e ⟨hctrl_e, hcont_ne, hctrl, henv, hcont, hsel⟩
    (fun _ hq => List.mem_append_left _ hq)

/-- Inactive-branch completeness of `stepCompoundExpr`. -/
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
  have ht := (VMWP.stepCompoundExpr_vmTriple (H := H) proj activeLam activeLetrec activeApp activeLet
    activeIf activeUnop activeBinop ctrl envPtr cont (fun _ _ _ => True) Std.WP.EStackEnd.mk).1
    (.complete h env) n
  rw [VMWP.wp_vm_eq] at ht
  exact (ht ⟨Or.inl h0, fun _ _ _ _ => trivial⟩ hh).1

/-- Active-branch completeness of `stepCompoundExpr`. -/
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
  have ht := (VMWP.stepCompoundExpr_vmTriple (H := H) proj activeLam activeLetrec activeApp activeLet
    activeIf activeUnop activeBinop ctrl envPtr cont
    (fun out mode _ => match mode with
      | .complete h' env' => StepCompoundCompletePost proj h' env' activeLam activeLetrec activeApp
          activeLet activeIf activeUnop activeBinop ctrl envPtr cont out
      | _ => True) Std.WP.EStackEnd.mk).1 (.complete h env) n
  rw [VMWP.wp_vm_eq] at ht
  have ⟨hc, hpost⟩ := ht ⟨Or.inr ⟨st, e, ⟨hctrl_e, hcont_ne, hctrl, henv, hcont, hsel⟩, hstore⟩,
    fun _ _ _ hp => hp⟩ hh
  exact ⟨hc, hpost.2 co st e ⟨hctrl_e, hcont_ne, hctrl, henv, hcont, hsel⟩ hstore⟩

/-- Unified completeness of `stepCompoundExpr`. -/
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
  obtain ⟨hsels, ⟨hctrl, henv, hcont⟩⟩ := hinp
  have ht := (VMWP.stepCompoundExpr_vmTriple (H := H) proj
    sels[0] sels[1] sels[2] sels[3] sels[4] sels[5] sels[6] ctrl envPtr cont
    (fun out _ m => AllWires.all (T := CompoundOuts) (Lin.auxBelow m) out)
    Std.WP.EStackEnd.mk).1 (.causal false) n
  rw [VMWP.wp_vm_eq] at ht
  exact ht ⟨⟨⟨trivial, hsels 0 (by omega)⟩, ⟨trivial, hsels 1 (by omega)⟩,
    ⟨trivial, hsels 2 (by omega)⟩, ⟨trivial, hsels 3 (by omega)⟩,
    ⟨trivial, hsels 4 (by omega)⟩, ⟨trivial, hsels 5 (by omega)⟩,
    ⟨trivial, hsels 6 (by omega)⟩,
    ⟨⟨trivial, hctrl.1⟩, ⟨trivial, hctrl.2⟩⟩,
    ⟨⟨trivial, henv.1⟩, ⟨trivial, henv.2⟩⟩,
    ⟨⟨trivial, hcont.1⟩, ⟨trivial, hcont.2⟩⟩⟩,
    fun _ _ _ hp => by simpa [allWires_compoundOuts, allWires_stepOut, allWires_ptr, allWires_single, Lin.wfBelow] using hp⟩

end StepCompoundExprVM

end LurkProofs.VM
