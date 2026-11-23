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

private theorem bind_condUnconsHash_honest {H : Type} (proj : H → Store)
    {β : Type} {f : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) → Circuit VestaFp H β} {P : β → Prop}
    {n : Nat} {h : H} {env : Env VestaFp} {active pHash : Lin VestaFp}
    (hh : Honest h env n
      ((Bind.bind (condUnconsHash proj Lang.poseidonT5Params active pHash) f).ops n))
    (hadv : active.eval env = 0 ∨
      (active.eval env = 1 ∧
        ∃ a b, (proj h).pairs[pHash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = pHash.eval env))
    (hcont : ∀ (out : Ptr (Lin VestaFp) × Ptr (Lin VestaFp)) (m : Nat),
      (∀ a b, active.eval env = 1 → (proj h).pairs[pHash.eval env]? = some (a, b) →
        evalShape (In := Ptr) env out.1 = a ∧ evalShape (In := Ptr) env out.2 = b) →
      Honest h env m ((f out).ops m) →
      ConstraintsHold env ((f out).ops m) ∧ P ((f out).output m)) :
    ConstraintsHold env
      ((Bind.bind (condUnconsHash proj Lang.poseidonT5Params active pHash) f).ops n) ∧
      P ((Bind.bind (condUnconsHash proj Lang.poseidonT5Params active pHash) f).output n) := by
  rw [Circuit.honest_bind_eq] at hh
  have hadv' : (condUnconsHashSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params).advice h
      (evalShape (In := Pair) env (active, pHash)) := by
    simpa [condUnconsHashSpec, evalShape_both, evalShape_single,
      HasConsPreimage.consPreimage, Lang.hashPair] using hadv
  have hc1 := condUnconsHash_complete (F := VestaFp) (H := H) proj Lang.poseidonT5Params
    n h env (active, pHash) trivial hadv' hh.1
  have hout : ∀ a b, active.eval env = 1 → (proj h).pairs[pHash.eval env]? = some (a, b) →
      evalShape (In := Ptr) env
        ((condUnconsHash proj Lang.poseidonT5Params active pHash).output n).1 = a ∧
      evalShape (In := Ptr) env
        ((condUnconsHash proj Lang.poseidonT5Params active pHash).output n).2 = b := by
    intro a b h1 hpre
    have heq := condUnconsHash_honest_output (F := VestaFp) (H := H) proj Lang.poseidonT5Params
      n h env active pHash a b h1 hpre hh.1
    simpa [evalShape_both, Prod.ext_iff] using heq
  have ⟨hc2, hp⟩ := hcont _ _ hout hh.2
  rw [Circuit.constraintsHold_bind_eq, Circuit.output_bind_eq]
  exact ⟨⟨hc1, hc2⟩, hp⟩

private theorem bind_condUnconsOrHash_honest {H : Type} (proj : H → Store)
    {β : Type} {f : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) × Lin VestaFp → Circuit VestaFp H β}
    {P : β → Prop} {n : Nat} {h : H} {env : Env VestaFp}
    {activeUncons pHash : Lin VestaFp} {a b : Ptr (Lin VestaFp)}
    (hh : Honest h env n
      ((Bind.bind (condUnconsOrHash proj Lang.poseidonT5Params activeUncons pHash a b) f).ops n))
    (hpre : IsBool (activeUncons.eval env))
    (hadv : activeUncons.eval env = 0 ∨
      (activeUncons.eval env = 1 ∧
        ∃ x y, (proj h).pairs[pHash.eval env]? = some (x, y) ∧
          Lang.hashPair x y = pHash.eval env))
    (hcont : ∀ (out : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) × Lin VestaFp) (m : Nat),
      (∀ x y, activeUncons.eval env = 1 → (proj h).pairs[pHash.eval env]? = some (x, y) →
        evalShape (In := Ptr) env out.1 = x ∧ evalShape (In := Ptr) env out.2.1 = y) →
      (activeUncons.eval env = 0 →
        out.2.2.eval env = Lang.hashPair (evalShape (In := Ptr) env a) (evalShape (In := Ptr) env b)) →
      Honest h env m ((f out).ops m) →
      ConstraintsHold env ((f out).ops m) ∧ P ((f out).output m)) :
    ConstraintsHold env
      ((Bind.bind (condUnconsOrHash proj Lang.poseidonT5Params activeUncons pHash a b) f).ops n) ∧
      P ((Bind.bind (condUnconsOrHash proj Lang.poseidonT5Params activeUncons pHash a b) f).output n) := by
  rw [Circuit.honest_bind_eq] at hh
  have hadv' : (condUnconsOrHashSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params).advice h
      (evalShape (In := Both Single (Both Single (Both Ptr Ptr))) env (activeUncons, pHash, a, b)) := by
    simpa [condUnconsOrHashSpec, evalShape_both, evalShape_single, evalShape_ptr,
      HasConsPreimage.consPreimage, Lang.hashPair] using hadv
  have hc1 := condUnconsOrHash_complete (F := VestaFp) (H := H) proj Lang.poseidonT5Params
    n h env (activeUncons, pHash, a, b) hpre hadv' hh.1
  have hpost := condUnconsOrHash_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params
    n env (activeUncons, pHash, a, b) hpre hc1
  simp only [condUnconsOrHashSpec, evalShape_both, evalShape_single, evalShape_ptr,
    poseidonHashPtrs_eq_lang] at hpost
  have hout : ∀ x y, activeUncons.eval env = 1 → (proj h).pairs[pHash.eval env]? = some (x, y) →
      evalShape (In := Ptr) env
        ((condUnconsOrHash proj Lang.poseidonT5Params activeUncons pHash a b).output n).1 = x ∧
      evalShape (In := Ptr) env
        ((condUnconsOrHash proj Lang.poseidonT5Params activeUncons pHash a b).output n).2.1 = y := by
    intro x y h1 hpre'
    have heq := condUnconsOrHash_honest_output (F := VestaFp) (H := H) proj Lang.poseidonT5Params
      n h env activeUncons pHash a b x y h1 hpre' hh.1
    simpa [evalShape_ptr] using heq
  have ⟨hc2, hp⟩ := hcont _ _ hout hpost.2 hh.2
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
  refine bind_sound_step (P := P) (x := (activeVarEnv + activeLookupEnv, envPtr.hash))
    (condUnconsHash_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hc trivial
    fun headRest _ hheadRest hc => ?_
  refine bind_sound_step (P := P) (x := (activeLookupEnv, idxIsZero))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨hactiveLookupEnvBool, hidxIsZeroBool⟩
    fun activeLkCont _ hactiveLkCont hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveLkCont
  have hactiveLkContBool : IsBool (activeLkCont.eval env) := by
    rw [hactiveLkCont]; exact IsBool.ite _
  refine bind_sound_step (P := P) (x := (activeLkCont, cont.hash, envPtr, cont))
    (condUnconsOrHash_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hc
    hactiveLkContBool fun lkPool _ hlkPool hc => ?_
  refine bind_sound_step (P := P)
    (x := (idxIsZero, headRest.1, ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩))
    (selectPtr_sound (H := H)) hc hidxIsZeroBool fun varCtrl _ hvarCtrl hc => ?_
  refine bind_sound_step (P := P) (x := (idxIsZero, envPtr, headRest.2))
    (selectPtr_sound (H := H)) hc hidxIsZeroBool fun varEnv _ hvarEnv hc => ?_
  refine bind_sound_step (P := P) (x := (idxIsZero, cont, ⟨.const Tag.lookupCont, lkPool.2.2⟩))
    (selectPtr_sound (H := H)) hc hidxIsZeroBool fun varCont _ hvarCont hc => ?_
  refine bind_sound_step (P := P)
    (x := (idxIsZero, headRest.1, ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩))
    (selectPtr_sound (H := H)) hc hidxIsZeroBool fun lkCtrl _ hlkCtrl hc => ?_
  refine bind_sound_step (P := P) (x := (idxIsZero, lkPool.1, headRest.2))
    (selectPtr_sound (H := H)) hc hidxIsZeroBool fun lkEnv _ hlkEnv hc => ?_
  have hlkCont := selectPtr_sound (H := H) _ env (idxIsZero, lkPool.2.1, cont) hidxIsZeroBool
    (by simpa [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, constraintsHold_nil] using hc)
  simp only [condUnconsHashSpec, condUnconsOrHashSpec, selectPtrSpec,
    evalShape_both, evalShape_single, evalShape_ptr, Lin.eval_add, Lin.eval_const, Lin.eval_sub,
    Lin.eval_one]
    at hheadRest hlkPool hvarCtrl hvarEnv hvarCont hlkCtrl hlkEnv hlkCont
  obtain ⟨hsavedOrig, hlkContH⟩ := hlkPool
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
        have hpair := hheadRest hactUnpack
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
            have halc0 : activeLkCont.eval env = 0 := by
              simp [hactiveLkCont, hactiveLookupEnv, hlk0]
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
              simp only [zero_ne_one, ↓reduceIte, hlkContH halc0, Lang.encodeCont, Lang.hashPair]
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
          have hpair := hheadRest hactUnpack
          rw [henvHash] at hpair
          simp only [Lang.encodeEnv] at hpair
          rcases hashPair_eq_imp_eq_or_collision hpair with ⟨hhead_eq, hrest_eq⟩ | hcol
          · cases idx with
            | zero =>
              have hz1 : idxIsZero.eval env = 1 := by
                rw [hidxIsZero, hctrlHash]; simp [Lang.encodeControl, vestaFp_ofNat_zero]
              have hactLkCont1 : activeLkCont.eval env = 1 := by
                simp [hactiveLkCont, hactLkEnv1, hz1]
              have hcontPair := hsavedOrig hactLkCont1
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
  refine bind_complete_step (x := (activeVarEnv + activeLookupEnv, envPtr.hash))
    (condUnconsHash_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hh
    trivial (Or.inl (by simp [hav0, hal0])) fun headRest _ _ hh => ?_
  refine bind_complete_step (x := (activeLookupEnv, idxIsZero))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨Or.inl hal0, hidxIsZeroBool⟩ trivial
    fun activeLkCont _ hactiveLkCont hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveLkCont
  have halc0 : activeLkCont.eval env = 0 := by simp [hactiveLkCont, hal0]
  refine bind_complete_step (x := (activeLkCont, cont.hash, envPtr, cont))
    (condUnconsOrHash_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hh
    (Or.inl halc0) (Or.inl halc0) fun lkPool _ _ hh => ?_
  refine bind_complete_step
    (x := (idxIsZero, headRest.1, ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := (idxIsZero, envPtr, headRest.2))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := (idxIsZero, cont, ⟨.const Tag.lookupCont, lkPool.2.2⟩))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun _ _ _ hh => ?_
  refine bind_complete_step
    (x := (idxIsZero, headRest.1, ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := (idxIsZero, lkPool.1, headRest.2))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun _ _ _ hh => ?_
  rw [Circuit.honest_bind_eq] at hh
  simp only [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, constraintsHold_nil, and_true]
  exact selectPtr_complete (H := H) _ h env (idxIsZero, lkPool.2.1, cont)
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
      ((activeVarEnv + activeLookupEnv).eval env = 1 ∧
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
          Lang.encodeVal v, Lang.encodeEnv vs, ?_, ?_⟩
        · rw [henvHash, hEnvEq]; exact hstore.1 v vs hEnvEq
        · rw [henvHash, hEnvEq]; rfl
      · by_cases hlkOk1 : lookupOk.eval env = 1
        · right
          refine ⟨by simp [Lin.eval_add, hactiveVarEnv, hactiveLookupEnv, hvar0, hlk1, hlkOk1],
            Lang.encodeVal v, Lang.encodeEnv vs, ?_, ?_⟩
          · rw [henvHash, hEnvEq]; exact hstore.1 v vs hEnvEq
          · rw [henvHash, hEnvEq]; rfl
        · left
          simp [Lin.eval_add, hactiveVarEnv, hactiveLookupEnv, hvar0, hlkOk1]
  refine bind_condUnconsHash_honest (P := P) proj hh hUnpackAdv
    fun headRest _ hheadRestOut hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (activeLookupEnv, idxIsZero))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hactiveLookupEnvBool, hidxIsZeroBool⟩ trivial
    fun activeLkCont _ hactiveLkCont hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveLkCont
  have hactiveLkContBool : IsBool (activeLkCont.eval env) := by
    rw [hactiveLkCont]; exact IsBool.ite _
  have hContAdv : activeLkCont.eval env = 0 ∨
      (activeLkCont.eval env = 1 ∧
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
      refine ⟨h1, Lang.encodeEnv savedEnv, Lang.encodeCont origCont, ?_, ?_⟩
      · rw [hcontHash, hkLk]; exact hstore.2 savedEnv origCont hkLk
      · rw [hcontHash, hkLk]; rfl
    · left
      exact hactiveLkContBool.resolve_right h1
  refine bind_condUnconsOrHash_honest (P := P) proj hh hactiveLkContBool hContAdv
    fun lkPool _ hsavedOrigOut hlkContH hh => ?_
  refine bind_honest_constraints_step (P := P)
    (x := (idxIsZero, headRest.1, ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun varCtrl _ hvarCtrl hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (idxIsZero, envPtr, headRest.2))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun varEnv _ hvarEnv hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (idxIsZero, cont, ⟨.const Tag.lookupCont, lkPool.2.2⟩))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun varCont _ hvarCont hh => ?_
  refine bind_honest_constraints_step (P := P)
    (x := (idxIsZero, headRest.1, ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun lkCtrl _ hlkCtrl hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (idxIsZero, lkPool.1, headRest.2))
    (selectPtr_implements (H := H)) hh hidxIsZeroBool trivial fun lkEnv _ hlkEnv hh => ?_
  rw [Circuit.honest_bind_eq] at hh
  have ⟨hcLast, hlkCont⟩ := selectPtr_implements (H := H) |>.ofHonest
    (x := (idxIsZero, lkPool.2.1, cont)) hidxIsZeroBool trivial hh.1
  simp only [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, constraintsHold_nil, and_true,
    Circuit.output_bind_eq, Circuit.output_pure]
  refine ⟨hcLast, ?_⟩
  simp only [selectPtrSpec, evalShape_both, evalShape_single,
    evalShape_ptr, Lin.eval_const, Lin.eval_sub, Lin.eval_one]
    at hvarCtrl hvarEnv hvarCont hlkCtrl hlkEnv hlkCont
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
            have halc0 : activeLkCont.eval env = 0 := by
              simp [hactiveLkCont, hactiveLookupEnv, hlk0]
            simp only [zero_ne_one, ↓reduceIte, hlkContH halc0, Lang.encodeCont, henv, hcont]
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
    (condUnconsHash_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params m6
      (activeVarEnv + activeLookupEnv, envPtr.hash)
      ⟨⟨hactiveVarEnv.mono h56, hactiveLookupEnv⟩, henv.2.mono h06⟩)
    fun m7 headRest h67 hheadRest => ?_
  have h07 : n ≤ m7 := Nat.le_trans h06 h67
  have h37 : m3 ≤ m7 := Nat.le_trans h34 (Nat.le_trans h45 (Nat.le_trans h56 h67))
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m7 (activeLookupEnv, idxIsZero)
      ⟨hactiveLookupEnv.mono h67, hidxIsZero.mono h37⟩)
    fun m8 activeLkCont h78 hactiveLkCont => ?_
  have h08 : n ≤ m8 := Nat.le_trans h07 h78
  refine causal_bind (P := fun m (p : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) × Lin VestaFp) =>
      AllWires.all (T := Both Ptr (Both Ptr Single)) (Lin.auxBelow m) p) (Q := Qout)
    (condUnconsOrHash_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params m8
      (activeLkCont, cont.hash, envPtr, cont)
      ⟨hactiveLkCont, hcont.2.mono h08, ptr_auxBelow_mono henv h08, ptr_auxBelow_mono hcont h08⟩)
    fun m8' lkPool h88' hlkPool => ?_
  have h08' : n ≤ m8' := Nat.le_trans h08 h88'
  have h38' : m3 ≤ m8' := Nat.le_trans h37 (Nat.le_trans h78 h88')
  have h78' : m7 ≤ m8' := Nat.le_trans h78 h88'
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m8'
      (idxIsZero, headRest.1, ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩)
      ⟨hidxIsZero.mono h38', ptr_auxBelow_mono hheadRest.1 h78', ⟨trivial, ⟨hctrl.2.mono h08', trivial⟩⟩⟩)
    fun m9 varCtrl h89 hvarCtrl => ?_
  have h09 : n ≤ m9 := Nat.le_trans h08' h89
  have h39 : m3 ≤ m9 := Nat.le_trans h38' h89
  have h79 : m7 ≤ m9 := Nat.le_trans h78' h89
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m9 (idxIsZero, envPtr, headRest.2)
      ⟨hidxIsZero.mono h39, ptr_auxBelow_mono henv h09, ptr_auxBelow_mono hheadRest.2 h79⟩)
    fun m10 varEnv h910 hvarEnv => ?_
  have h010 : n ≤ m10 := Nat.le_trans h09 h910
  have h310 : m3 ≤ m10 := Nat.le_trans h39 h910
  have h810 : m8' ≤ m10 := Nat.le_trans h89 h910
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m10 (idxIsZero, cont, ⟨.const Tag.lookupCont, lkPool.2.2⟩)
      ⟨hidxIsZero.mono h310, ptr_auxBelow_mono hcont h010, ⟨trivial, hlkPool.2.2.mono h810⟩⟩)
    fun m11 varCont h1011 hvarCont => ?_
  have h013 : n ≤ m11 := Nat.le_trans h010 h1011
  have h313 : m3 ≤ m11 := Nat.le_trans h310 h1011
  have h713 : m7 ≤ m11 := Nat.le_trans h79 (Nat.le_trans h910 h1011)
  have h813 : m8' ≤ m11 := Nat.le_trans h810 h1011
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m11
      (idxIsZero, headRest.1, ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩)
      ⟨hidxIsZero.mono h313, ptr_auxBelow_mono hheadRest.1 h713, ⟨trivial, ⟨hctrl.2.mono h013, trivial⟩⟩⟩)
    fun m14 lkCtrl h1314 hlkCtrl => ?_
  have h314 : m3 ≤ m14 := Nat.le_trans h313 h1314
  have h714 : m7 ≤ m14 := Nat.le_trans h713 h1314
  have h814 : m8' ≤ m14 := Nat.le_trans h813 h1314
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m14 (idxIsZero, lkPool.1, headRest.2)
      ⟨hidxIsZero.mono h314, ptr_auxBelow_mono hlkPool.1 h814, ptr_auxBelow_mono hheadRest.2 h714⟩)
    fun m15 lkEnv h1415 hlkEnv => ?_
  have h015 : n ≤ m15 := Nat.le_trans h013 (Nat.le_trans h1314 h1415)
  have h315 : m3 ≤ m15 := Nat.le_trans h314 h1415
  have h815 : m8' ≤ m15 := Nat.le_trans h814 h1415
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m15 (idxIsZero, lkPool.2.1, cont)
      ⟨hidxIsZero.mono h315, ptr_auxBelow_mono hlkPool.2.1 h815, ptr_auxBelow_mono hcont h015⟩)
    fun m16 lkCont h1516 hlkCont => ?_
  have h916 : m9 ≤ m16 := Nat.le_trans h910 (Nat.le_trans h1011 (Nat.le_trans h1314 (Nat.le_trans h1415 h1516)))
  have h1016 : m10 ≤ m16 := Nat.le_trans h1011 (Nat.le_trans h1314 (Nat.le_trans h1415 h1516))
  have h1116 : m11 ≤ m16 := Nat.le_trans h1314 (Nat.le_trans h1415 h1516)
  have h116 : m1 ≤ m16 := Nat.le_trans h14 (Nat.le_trans h45 (Nat.le_trans h56
    (Nat.le_trans h67 (Nat.le_trans h78' (Nat.le_trans h89 h916)))))
  have h416 : m4 ≤ m16 := Nat.le_trans h45 (Nat.le_trans h56 (Nat.le_trans h67 (Nat.le_trans h78' (Nat.le_trans h89 h916))))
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
  have ⟨hSum1, hB_ali, hB_unop, hB_binop, hB_letrec⟩ := compoundSelActive_bools hsel
  dsimp only [stepCompoundExpr] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let P : CompoundOuts (Lin VestaFp) → Prop := fun res =>
    PoseidonCollision ∨
      ∃ st', Lang.CEK.step? co st = some st' ∧
        (let out := compoundOutForExpr (evalShape (In := CompoundOuts) env res) e
         out.isErr = 0 ∧ stepOutMatchesState out st')
  -- Shared opening #1: ctrl
  refine bind_sound_step (P := P)
    (x := (activeLam + activeLetrec + activeApp + activeLet + activeIf + activeUnop + activeBinop, ctrl.hash))
    (condUnconsHash_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hc trivial
    fun cPair _ hcPair hc => ?_
  -- Shared opening #2: binopExpr bArgs
  refine bind_sound_step (P := P) (x := (activeBinop, cPair.2))
    (condUnconsPair_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.pair) hc trivial
    fun bArgsPair _ hbArgsPair hc => ?_
  -- Shared hash #1
  refine bind_sound_step (P := P) (x := (activeApp + activeLet + activeIf, cPair.2, cPair.1))
    (selectPtr_sound (H := H)) hc
    (by simpa [selectPtrSpec, evalShape_both, evalShape_single, Lin.eval_add] using hB_ali)
    fun h1A _ hh1A hc => ?_
  refine bind_sound_step (P := P) (x := (activeUnop, cont, envPtr))
    (selectPtr_sound (H := H)) hc
    (by simpa [selectPtrSpec, evalShape_both, evalShape_single] using hB_unop)
    fun h1B0 _ hh1B0 hc => ?_
  refine bind_sound_step (P := P) (x := (activeBinop, bArgsPair.2, h1B0))
    (selectPtr_sound (H := H)) hc
    (by simpa [selectPtrSpec, evalShape_both, evalShape_single] using hB_binop)
    fun h1B _ hh1B hc => ?_
  refine bind_sound_step (P := P) (x := (h1A, h1B))
    (poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params) hc trivial
    fun h1 _ hh1 hc => ?_
  -- Shared hash #2
  refine bind_sound_step (P := P)
    (x := (activeBinop, envPtr, ⟨Lin.const Tag.pair + Lin.scale Tag.recClosure activeLetrec - Lin.scale Tag.pair activeLetrec, h1⟩))
    (selectPtr_sound (H := H)) hc
    (by simpa [selectPtrSpec, evalShape_both, evalShape_single] using hB_binop)
    fun h2A _ hh2A hc => ?_
  refine bind_sound_step (P := P) (x := (activeLetrec, envPtr, cont))
    (selectPtr_sound (H := H)) hc
    (by simpa [selectPtrSpec, evalShape_both, evalShape_single] using hB_letrec)
    fun h2B _ hh2B hc => ?_
  refine bind_sound_step (P := P) (x := (h2A, h2B))
    (poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params) hc trivial
    fun h2 _ hh2 hc => ?_
  -- Shared hash #3
  have hh3 := poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params _ env
    (⟨.const Tag.pair, h1⟩, ⟨.const Tag.pair, h2⟩) trivial
    (by simpa [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, constraintsHold_nil] using hc)
  simp only [condUnconsHashSpec, condUnconsPairSpec, selectPtrSpec, poseidonHashPtrsCompactSpec,
    evalShape_both, evalShape_single, evalShape_ptr, Lin.eval_add, Lin.eval_sub, Lin.eval_const,
    Lin.eval_scale]
    at hcPair hbArgsPair hh1A hh1B0 hh1B hh1 hh2A hh2B hh2 hh3
  have hctrlHash : ctrl.hash.eval env = (Lang.encodeExpr e).hash := by
    have hh : ctrl.hash.eval env = (Lang.encodeControl st.control).hash := congrArg Ptr.hash hctrl
    rw [hh, hctrl_e]; rfl
  have henv' : (⟨envPtr.tag.eval env, envPtr.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeEnv st.env :=
    henv
  have hcont' : (⟨cont.tag.eval env, cont.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeCont st.cont :=
    hcont
  have hcPair' : poseidonHashPtrs Lang.poseidonT5Params
      ⟨cPair.1.tag.eval env, cPair.1.hash.eval env⟩ ⟨cPair.2.tag.eval env, cPair.2.hash.eval env⟩ =
      (Lang.encodeExpr e).hash := by
    rw [← hctrlHash]; exact hcPair hSum1
  simp only [P, Circuit.output_bind_eq, Circuit.output_pure, evalShape_compoundOuts,
    evalShape_stepOut, evalShape_ptr, Lin.eval_zero, Lin.eval_const]
  cases st with
  | mk sCtrl sEnv sCont =>
    simp only at hctrl_e hcont_ne henv' hcont'
    subst hctrl_e
    cases e with
    | val _ | var _ => simp [CompoundSelActive] at hsel
    | lam body =>
      rcases hsel with ⟨hLam1, hLr0, hApp0, hLet0, hIf0, hUnop0, hBinop0⟩
      simp only [Lang.encodeExpr] at hcPair'
      rcases hashPair_eq_imp_eq_or_collision hcPair' with ⟨hbody, _⟩ | hcol
      · refine Or.inr ⟨⟨.expr (.val (.closure body sEnv)), sEnv, sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh1, hh1A, hh1B, hh1B0,
            hApp0, hLet0, hIf0, hUnop0, hBinop0, add_zero, hbody, henv', hcont',
            Lang.encodeControl, Lang.encodeExpr, Lang.encodeVal, Lang.hashPair, and_self]
      · exact Or.inl hcol
    | letrec fnBody body =>
      rcases hsel with ⟨hLam0, hLr1, hApp0, hLet0, hIf0, hUnop0, hBinop0⟩
      simp only [Lang.encodeExpr] at hcPair'
      rcases hashPair_eq_imp_eq_or_collision hcPair' with ⟨hfn, hbody⟩ | hcol
      · refine Or.inr ⟨⟨.expr body, .recClosure fnBody sEnv :: sEnv, sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · have htag : Tag.pair + Tag.recClosure * 1 - Tag.pair * 1 = Tag.recClosure := by ring
          simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh2, hh2A, hh2B, hh1, hh1A,
            hh1B, hh1B0, hLr1, hApp0, hLet0, hIf0, hUnop0, hBinop0, add_zero, htag, hfn, hbody,
            henv', hcont', Lang.encodeControl, Lang.encodeEnv, Lang.encodeVal, Lang.hashPair,
            and_self]
      · exact Or.inl hcol
    | app fn arg =>
      rcases hsel with ⟨hLam0, hLr0, hApp1, hLet0, hIf0, hUnop0, hBinop0⟩
      simp only [Lang.encodeExpr] at hcPair'
      rcases hashPair_eq_imp_eq_or_collision hcPair' with ⟨hfn, harg⟩ | hcol
      · refine Or.inr ⟨⟨.expr fn, sEnv, .arg arg sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh2, hh2A, hh2B, hh1, hh1A,
            hh1B, hh1B0, hLr0, hApp1, hLet0, hIf0, hUnop0, hBinop0, add_zero, mul_zero, sub_zero,
            hfn, harg, henv', hcont', Lang.encodeControl, Lang.encodeCont, Lang.mkPair,
            Lang.hashPair, and_self]
      · exact Or.inl hcol
    | let_ rhs body =>
      rcases hsel with ⟨hLam0, hLr0, hApp0, hLet1, hIf0, hUnop0, hBinop0⟩
      simp only [Lang.encodeExpr] at hcPair'
      rcases hashPair_eq_imp_eq_or_collision hcPair' with ⟨hrhs, hbody⟩ | hcol
      · refine Or.inr ⟨⟨.expr rhs, sEnv, .let_ body sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh2, hh2A, hh2B, hh1, hh1A,
            hh1B, hh1B0, hLr0, hApp0, hLet1, hIf0, hUnop0, hBinop0, zero_add, add_zero, mul_zero,
            sub_zero, hrhs, hbody, henv', hcont', Lang.encodeControl, Lang.encodeCont, Lang.mkPair,
            Lang.hashPair, and_self]
      · exact Or.inl hcol
    | if_ c t el =>
      rcases hsel with ⟨hLam0, hLr0, hApp0, hLet0, hIf1, hUnop0, hBinop0⟩
      simp only [Lang.encodeExpr] at hcPair'
      rcases hashPair_eq_imp_eq_or_collision hcPair' with ⟨hcE, hbr⟩ | hcol
      · refine Or.inr ⟨⟨.expr c, sEnv, .if_ t el sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh2, hh2A, hh2B, hh1, hh1A,
            hh1B, hh1B0, hLr0, hApp0, hLet0, hIf1, hUnop0, hBinop0, zero_add, add_zero, mul_zero,
            sub_zero, hcE, hbr, henv', hcont', Lang.encodeControl, Lang.encodeCont, Lang.mkPair,
            Lang.hashPair, and_self]
      · exact Or.inl hcol
    | unop op arg =>
      rcases hsel with ⟨hLam0, hLr0, hApp0, hLet0, hIf0, hUnop1, hBinop0⟩
      simp only [Lang.encodeExpr] at hcPair'
      rcases hashPair_eq_imp_eq_or_collision hcPair' with ⟨hop, harg⟩ | hcol
      · refine Or.inr ⟨⟨.expr arg, sEnv, .unop op sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
        · cases sCont with
          | terminal => exact absurd rfl hcont_ne.1
          | error => exact absurd rfl hcont_ne.2
          | _ => rfl
        · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh1, hh1A, hh1B, hh1B0,
            hApp0, hLet0, hIf0, hUnop1, hBinop0, add_zero, hop, harg, henv', hcont',
            Lang.encodeControl, Lang.encodeCont, Lang.hashPair, and_self]
      · exact Or.inl hcol
    | binop op a1 a2 =>
      rcases hsel with ⟨hLam0, hLr0, hApp0, hLet0, hIf0, hUnop0, hBinop1⟩
      simp only [Lang.encodeExpr] at hcPair'
      rcases hashPair_eq_imp_eq_or_collision hcPair' with ⟨hop, hbArgs⟩ | hcol
      · have ⟨_, hpair2⟩ := hbArgsPair hBinop1
        have hbArgsHash : cPair.2.hash.eval env =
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
          · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh3, hh2, hh2A, hh2B,
              hh1, hh1A, hh1B, hLr0, hApp0, hLet0, hIf0, hBinop1, add_zero,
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
  refine bind_complete_step
    (x := (activeLam + activeLetrec + activeApp + activeLet + activeIf + activeUnop + activeBinop, ctrl.hash))
    (condUnconsHash_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hh
    trivial (Or.inl (by simp [Lin.eval_add, hLam, hLr, hApp, hLet, hIf, hUnop, hBinop]))
    fun cPair _ _ hh => ?_
  refine bind_complete_step (x := (activeBinop, cPair.2))
    (condUnconsPair_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.pair) hh
    trivial (Or.inl hBinop) fun bArgsPair _ _ hh => ?_
  refine bind_complete_step (x := (activeApp + activeLet + activeIf, cPair.2, cPair.1))
    (selectPtr_implements (H := H)) hh
    (Or.inl (by simp [evalShape_both, evalShape_single, Lin.eval_add, hApp, hLet, hIf])) trivial
    fun h1A _ _ hh => ?_
  refine bind_complete_step (x := (activeUnop, cont, envPtr))
    (selectPtr_implements (H := H)) hh (Or.inl hUnop) trivial fun h1B0 _ _ hh => ?_
  refine bind_complete_step (x := (activeBinop, bArgsPair.2, h1B0))
    (selectPtr_implements (H := H)) hh (Or.inl hBinop) trivial fun h1B _ _ hh => ?_
  refine bind_complete_step (x := (h1A, h1B))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun h1 _ _ hh => ?_
  refine bind_complete_step
    (x := (activeBinop, envPtr, ⟨Lin.const Tag.pair + Lin.scale Tag.recClosure activeLetrec - Lin.scale Tag.pair activeLetrec, h1⟩))
    (selectPtr_implements (H := H)) hh (Or.inl hBinop) trivial fun h2A _ _ hh => ?_
  refine bind_complete_step (x := (activeLetrec, envPtr, cont))
    (selectPtr_implements (H := H)) hh (Or.inl hLr) trivial fun h2B _ _ hh => ?_
  refine bind_complete_step (x := (h2A, h2B))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun h2 _ _ hh => ?_
  rw [Circuit.honest_bind_eq] at hh
  simp only [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, constraintsHold_nil, and_true]
  exact poseidonHashPtrsCompact_complete (F := VestaFp) (H := H) Lang.poseidonT5Params _ h env
    (⟨.const Tag.pair, h1⟩, ⟨.const Tag.pair, h2⟩) trivial trivial hh.1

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
  have ⟨hSum1, hB_ali, hB_unop, hB_binop, hB_letrec⟩ := compoundSelActive_bools hsel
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
  have hCompAdv :
      (activeLam + activeLetrec + activeApp + activeLet + activeIf + activeUnop + activeBinop).eval env = 0 ∨
      ((activeLam + activeLetrec + activeApp + activeLet + activeIf + activeUnop + activeBinop).eval env = 1 ∧
        ∃ a b, (proj h).pairs[ctrl.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = ctrl.hash.eval env) := by
    right
    refine ⟨by simpa [Lin.eval_add] using hSum1, ?_⟩
    cases e with
    | val _ | var _ => simp [CompoundSelActive] at hsel
    | lam body =>
      exact ⟨Lang.encodeExpr body, nilPtr, by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | letrec fnBody body =>
      exact ⟨Lang.encodeExpr fnBody, Lang.encodeExpr body,
        by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | app fn arg =>
      exact ⟨Lang.encodeExpr fn, Lang.encodeExpr arg,
        by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | let_ rhs body =>
      exact ⟨Lang.encodeExpr rhs, Lang.encodeExpr body,
        by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | if_ c t el =>
      exact ⟨Lang.encodeExpr c, Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr el),
        by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | unop op arg =>
      exact ⟨op1Ptr op, Lang.encodeExpr arg,
        by rw [hctrlHash]; exact hstore, by rw [hctrlHash]; rfl⟩
    | binop op a1 a2 =>
      exact ⟨op2Ptr op, Lang.mkPair (Lang.encodeExpr a1) (Lang.encodeExpr a2),
        by rw [hctrlHash]; exact hstore.1, by rw [hctrlHash]; rfl⟩
  refine bind_condUnconsHash_honest (P := P) proj hh hCompAdv fun cPair _ hcOut hh => ?_
  have hBinopArgsAdv : activeBinop.eval env = 0 ∨
      (activeBinop.eval env = 1 ∧ cPair.2.tag.eval env = Tag.pair ∧
        ∃ a b, (proj h).pairs[cPair.2.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = cPair.2.hash.eval env) := by
    cases e with
    | binop op a1 a2 =>
      right
      have h1 : activeBinop.eval env = 1 := hsel.2.2.2.2.2.2
      have hpre1 : (proj h).pairs[ctrl.hash.eval env]? =
          some (op2Ptr op, Lang.mkPair (Lang.encodeExpr a1) (Lang.encodeExpr a2)) := by
        rw [hctrlHash]; exact hstore.1
      have ⟨_, hbArgsEq⟩ := hcOut _ _ (by simpa [Lin.eval_add] using hSum1) hpre1
      have hbTag : cPair.2.tag.eval env = Tag.pair := by
        simpa [evalShape_ptr, Lang.mkPair] using congrArg Ptr.tag hbArgsEq
      have hbHash : cPair.2.hash.eval env =
          Lang.hashPair (Lang.encodeExpr a1) (Lang.encodeExpr a2) := by
        simpa [evalShape_ptr, Lang.mkPair] using congrArg Ptr.hash hbArgsEq
      exact ⟨h1, hbTag, Lang.encodeExpr a1, Lang.encodeExpr a2,
        by rw [hbHash]; exact hstore.2, hbHash.symm⟩
    | val _ | var _ => simp [CompoundSelActive] at hsel
    | _ => exact Or.inl hsel.2.2.2.2.2.2
  refine bind_condUnconsPair_honest (P := P) proj Tag.pair hh hBinopArgsAdv
    fun bArgsPair _ hbArgsOut hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (activeApp + activeLet + activeIf, cPair.2, cPair.1))
    (selectPtr_implements (H := H)) hh
    (by simpa [selectPtrSpec, evalShape_both, evalShape_single, Lin.eval_add] using hB_ali) trivial
    fun h1A _ hh1A hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (activeUnop, cont, envPtr))
    (selectPtr_implements (H := H)) hh
    (by simpa [selectPtrSpec, evalShape_both, evalShape_single] using hB_unop) trivial
    fun h1B0 _ hh1B0 hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (activeBinop, bArgsPair.2, h1B0))
    (selectPtr_implements (H := H)) hh
    (by simpa [selectPtrSpec, evalShape_both, evalShape_single] using hB_binop) trivial
    fun h1B _ hh1B hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (h1A, h1B))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun h1 _ hh1 hh => ?_
  refine bind_honest_constraints_step (P := P)
    (x := (activeBinop, envPtr, ⟨Lin.const Tag.pair + Lin.scale Tag.recClosure activeLetrec - Lin.scale Tag.pair activeLetrec, h1⟩))
    (selectPtr_implements (H := H)) hh
    (by simpa [selectPtrSpec, evalShape_both, evalShape_single] using hB_binop) trivial
    fun h2A _ hh2A hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (activeLetrec, envPtr, cont))
    (selectPtr_implements (H := H)) hh
    (by simpa [selectPtrSpec, evalShape_both, evalShape_single] using hB_letrec) trivial
    fun h2B _ hh2B hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (h2A, h2B))
    (poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh
    trivial trivial fun h2 _ hh2 hh => ?_
  rw [Circuit.honest_bind_eq] at hh
  have ⟨hcLast, hh3⟩ := poseidonHashPtrsCompact_implements (F := VestaFp) (H := H)
    Lang.poseidonT5Params |>.ofHonest
    (x := (⟨.const Tag.pair, h1⟩, ⟨.const Tag.pair, h2⟩)) trivial trivial hh.1
  simp only [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, constraintsHold_nil, and_true,
    Circuit.output_bind_eq, Circuit.output_pure]
  refine ⟨hcLast, ?_⟩
  simp only [selectPtrSpec, poseidonHashPtrsCompactSpec, evalShape_both, evalShape_single,
    evalShape_ptr, Lin.eval_add, Lin.eval_sub, Lin.eval_const, Lin.eval_scale]
    at hh1A hh1B0 hh1B hh1 hh2A hh2B hh2 hh3
  simp only [P, evalShape_compoundOuts, evalShape_stepOut, evalShape_ptr, Lin.eval_zero,
    Lin.eval_const]
  have hSum1' : (activeLam + activeLetrec + activeApp + activeLet + activeIf + activeUnop + activeBinop).eval env = 1 := by
    simpa [Lin.eval_add] using hSum1
  cases st with
  | mk sCtrl sEnv sCont =>
    simp only at hctrl_e hcont_ne henv' hcont'
    subst hctrl_e
    cases e with
    | val _ | var _ => simp [CompoundSelActive] at hsel
    | lam body =>
      rcases hsel with ⟨hLam1, hLr0, hApp0, hLet0, hIf0, hUnop0, hBinop0⟩
      have ⟨hbody, _⟩ := hcOut (Lang.encodeExpr body) nilPtr hSum1'
        (by rw [hctrlHash]; exact hstore)
      refine ⟨⟨.expr (.val (.closure body sEnv)), sEnv, sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
      · cases sCont with
        | terminal => exact absurd rfl hcont_ne.1
        | error => exact absurd rfl hcont_ne.2
        | _ => rfl
      · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh1, hh1A, hh1B, hh1B0,
          hApp0, hLet0, hIf0, hUnop0, hBinop0, add_zero, henv', hcont',
          Lang.encodeControl, Lang.encodeExpr, Lang.encodeVal, Lang.hashPair, and_true]
        rw [show (⟨cPair.1.tag.eval env, cPair.1.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr body from hbody]
    | letrec fnBody body =>
      rcases hsel with ⟨hLam0, hLr1, hApp0, hLet0, hIf0, hUnop0, hBinop0⟩
      have ⟨hfn, hbody⟩ := hcOut (Lang.encodeExpr fnBody) (Lang.encodeExpr body) hSum1'
        (by rw [hctrlHash]; exact hstore)
      refine ⟨⟨.expr body, .recClosure fnBody sEnv :: sEnv, sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
      · cases sCont with
        | terminal => exact absurd rfl hcont_ne.1
        | error => exact absurd rfl hcont_ne.2
        | _ => rfl
      · have htag : Tag.pair + Tag.recClosure * 1 - Tag.pair * 1 = Tag.recClosure := by ring
        simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh2, hh2A, hh2B, hh1, hh1A,
          hh1B, hh1B0, hLr1, hApp0, hLet0, hIf0, hUnop0, hBinop0, add_zero, htag, henv', hcont',
          Lang.encodeControl, Lang.encodeEnv, Lang.encodeVal, Lang.hashPair, and_true]
        rw [show (⟨cPair.1.tag.eval env, cPair.1.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr fnBody from hfn]
        rw [show (⟨cPair.2.tag.eval env, cPair.2.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr body from hbody]
        exact ⟨rfl, rfl⟩
    | app fn arg =>
      rcases hsel with ⟨hLam0, hLr0, hApp1, hLet0, hIf0, hUnop0, hBinop0⟩
      have ⟨hfn, harg⟩ := hcOut (Lang.encodeExpr fn) (Lang.encodeExpr arg) hSum1'
        (by rw [hctrlHash]; exact hstore)
      refine ⟨⟨.expr fn, sEnv, .arg arg sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
      · cases sCont with
        | terminal => exact absurd rfl hcont_ne.1
        | error => exact absurd rfl hcont_ne.2
        | _ => rfl
      · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh2, hh2A, hh2B, hh1, hh1A,
          hh1B, hh1B0, hLr0, hApp1, hLet0, hIf0, hUnop0, hBinop0, add_zero, mul_zero, sub_zero,
          henv', hcont', Lang.encodeControl, Lang.encodeCont, Lang.mkPair, Lang.hashPair, true_and]
        rw [show (⟨cPair.1.tag.eval env, cPair.1.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr fn from hfn]
        rw [show (⟨cPair.2.tag.eval env, cPair.2.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr arg from harg]
        exact ⟨rfl, rfl⟩
    | let_ rhs body =>
      rcases hsel with ⟨hLam0, hLr0, hApp0, hLet1, hIf0, hUnop0, hBinop0⟩
      have ⟨hrhs, hbody⟩ := hcOut (Lang.encodeExpr rhs) (Lang.encodeExpr body) hSum1'
        (by rw [hctrlHash]; exact hstore)
      refine ⟨⟨.expr rhs, sEnv, .let_ body sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
      · cases sCont with
        | terminal => exact absurd rfl hcont_ne.1
        | error => exact absurd rfl hcont_ne.2
        | _ => rfl
      · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh2, hh2A, hh2B, hh1, hh1A,
          hh1B, hh1B0, hLr0, hApp0, hLet1, hIf0, hUnop0, hBinop0, zero_add, add_zero, mul_zero,
          sub_zero, henv', hcont', Lang.encodeControl, Lang.encodeCont, Lang.mkPair, Lang.hashPair,
          true_and]
        rw [show (⟨cPair.1.tag.eval env, cPair.1.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr rhs from hrhs]
        rw [show (⟨cPair.2.tag.eval env, cPair.2.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr body from hbody]
        exact ⟨rfl, rfl⟩
    | if_ c t el =>
      rcases hsel with ⟨hLam0, hLr0, hApp0, hLet0, hIf1, hUnop0, hBinop0⟩
      have ⟨hcE, hbr⟩ := hcOut (Lang.encodeExpr c)
        (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr el)) hSum1'
        (by rw [hctrlHash]; exact hstore)
      refine ⟨⟨.expr c, sEnv, .if_ t el sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
      · cases sCont with
        | terminal => exact absurd rfl hcont_ne.1
        | error => exact absurd rfl hcont_ne.2
        | _ => rfl
      · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh2, hh2A, hh2B, hh1, hh1A,
          hh1B, hh1B0, hLr0, hApp0, hLet0, hIf1, hUnop0, hBinop0, zero_add, add_zero, mul_zero,
          sub_zero, henv', hcont', Lang.encodeControl, Lang.encodeCont, Lang.mkPair, Lang.hashPair,
          true_and]
        rw [show (⟨cPair.1.tag.eval env, cPair.1.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr c from hcE]
        rw [show (⟨cPair.2.tag.eval env, cPair.2.hash.eval env⟩ : Ptr VestaFp) =
          Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr el) from hbr]
        exact ⟨rfl, rfl⟩
    | unop op arg =>
      rcases hsel with ⟨hLam0, hLr0, hApp0, hLet0, hIf0, hUnop1, hBinop0⟩
      have ⟨hop, harg⟩ := hcOut (op1Ptr op) (Lang.encodeExpr arg) hSum1'
        (by rw [hctrlHash]; exact hstore)
      refine ⟨⟨.expr arg, sEnv, .unop op sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
      · cases sCont with
        | terminal => exact absurd rfl hcont_ne.1
        | error => exact absurd rfl hcont_ne.2
        | _ => rfl
      · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh1, hh1A, hh1B, hh1B0,
          hApp0, hLet0, hIf0, hUnop1, hBinop0, add_zero, henv', hcont',
          Lang.encodeControl, Lang.encodeCont, Lang.hashPair, true_and]
        rw [show (⟨cPair.1.tag.eval env, cPair.1.hash.eval env⟩ : Ptr VestaFp) =
          op1Ptr op from hop]
        rw [show (⟨cPair.2.tag.eval env, cPair.2.hash.eval env⟩ : Ptr VestaFp) =
          Lang.encodeExpr arg from harg]
        exact ⟨rfl, rfl⟩
    | binop op a1 a2 =>
      rcases hsel with ⟨hLam0, hLr0, hApp0, hLet0, hIf0, hUnop0, hBinop1⟩
      have ⟨hop, hbArgs⟩ := hcOut (op2Ptr op)
        (Lang.mkPair (Lang.encodeExpr a1) (Lang.encodeExpr a2)) hSum1'
        (by rw [hctrlHash]; exact hstore.1)
      have hbHash : cPair.2.hash.eval env =
          Lang.hashPair (Lang.encodeExpr a1) (Lang.encodeExpr a2) := by
        simpa [evalShape_ptr, Lang.mkPair] using congrArg Ptr.hash hbArgs
      have ⟨ha1, ha2⟩ := hbArgsOut (Lang.encodeExpr a1) (Lang.encodeExpr a2) hBinop1
        (by rw [hbHash]; exact hstore.2)
      refine ⟨⟨.expr a1, sEnv, .binop1 op a2 sEnv sCont⟩, ?_, rfl, Or.inl rfl, ?_⟩
      · cases sCont with
        | terminal => exact absurd rfl hcont_ne.1
        | error => exact absurd rfl hcont_ne.2
        | _ => rfl
      · simp only [compoundOutForExpr, zero_ne_one, ↓reduceIte, hh3, hh2, hh2A, hh2B,
          hh1, hh1A, hh1B, hLr0, hApp0, hLet0, hIf0, hBinop1, add_zero, henv', hcont',
          Lang.encodeControl, Lang.encodeCont, Lang.mkPair, Lang.hashPair, true_and]
        rw [show (⟨cPair.1.tag.eval env, cPair.1.hash.eval env⟩ : Ptr VestaFp) =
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
  refine causal_bind_ptr_pair (Q := Qout)
    (condUnconsHash_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params n
      (sels[0] + sels[1] + sels[2] + sels[3] + sels[4] + sels[5] + sels[6], ctrl.hash)
      ⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hctrl.2⟩)
    fun m1 cPair h01 hcPair => ?_
  refine causal_bind_ptr_pair (Q := Qout)
    (condUnconsPair_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.pair m1
      (sels[6], cPair.2) ⟨hs6.mono h01, hcPair.2⟩)
    fun m2 bArgsPair h12 hbArgsPair => ?_
  have h02 : n ≤ m2 := Nat.le_trans h01 h12
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m2 (sels[2] + sels[3] + sels[4], cPair.2, cPair.1)
      ⟨⟨⟨hs2.mono h02, hs3.mono h02⟩, hs4.mono h02⟩,
       ptr_auxBelow_mono hcPair.2 h12, ptr_auxBelow_mono hcPair.1 h12⟩)
    fun m3 h1A h23 hh1A => ?_
  have h03 : n ≤ m3 := Nat.le_trans h02 h23
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m3 (sels[5], cont, envPtr)
      ⟨hs5.mono h03, ptr_auxBelow_mono hcont h03, ptr_auxBelow_mono henv h03⟩)
    fun m4 h1B0 h34 hh1B0 => ?_
  have h04 : n ≤ m4 := Nat.le_trans h03 h34
  have h24 : m2 ≤ m4 := Nat.le_trans h23 h34
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m4 (sels[6], bArgsPair.2, h1B0)
      ⟨hs6.mono h04, ptr_auxBelow_mono hbArgsPair.2 h24, hh1B0⟩)
    fun m5 h1B h45 hh1B => ?_
  have h35 : m3 ≤ m5 := Nat.le_trans h34 h45
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m5 (h1A, h1B)
      ⟨ptr_auxBelow_mono hh1A h35, hh1B⟩)
    fun m6 h1 h56 hh1 => ?_
  have h06 : n ≤ m6 := Nat.le_trans h04 (Nat.le_trans h45 h56)
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m6
      (sels[6], envPtr, ⟨Lin.const Tag.pair + Lin.scale Tag.recClosure sels[1] - Lin.scale Tag.pair sels[1], h1⟩)
      ⟨hs6.mono h06, ptr_auxBelow_mono henv h06, ⟨⟨⟨trivial, hs1.mono h06⟩, hs1.mono h06⟩, hh1⟩⟩)
    fun m7 h2A h67 hh2A => ?_
  have h07 : n ≤ m7 := Nat.le_trans h06 h67
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m7 (sels[1], envPtr, cont)
      ⟨hs1.mono h07, ptr_auxBelow_mono henv h07, ptr_auxBelow_mono hcont h07⟩)
    fun m8 h2B h78 hh2B => ?_
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m8 (h2A, h2B)
      ⟨ptr_auxBelow_mono hh2A h78, hh2B⟩)
    fun m9 h2 h89 hh2 => ?_
  have h69 : m6 ≤ m9 := Nat.le_trans h67 (Nat.le_trans h78 h89)
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m9
      (⟨.const Tag.pair, h1⟩, ⟨.const Tag.pair, h2⟩)
      ⟨⟨trivial, hh1.mono h69⟩, ⟨trivial, hh2⟩⟩)
    fun m10 h3 h910 hh3 => ?_
  have h010 : n ≤ m10 := by omega
  have h110 : m1 ≤ m10 := by omega
  have h210 : m2 ≤ m10 := by omega
  have h610 : m6 ≤ m10 := by omega
  have h910' : m9 ≤ m10 := h910
  have henv10 := ptr_auxBelow_mono henv h010
  have hcont10 := ptr_auxBelow_mono hcont h010
  have hc1 := ptr_auxBelow_mono hcPair.1 h110
  have hc2 := ptr_auxBelow_mono hcPair.2 h110
  refine ⟨by simp, ?_⟩
  simp only [Qout, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, allWires_compoundOuts,
    allWires_stepOut, Lin.auxBelow_const, Lin.auxBelow_zero, true_and, and_true]
  exact ⟨⟨hh1.mono h610, henv10, hcont10⟩,
    ⟨hc2, hh2.mono h910', hcont10⟩,
    ⟨hc1, henv10, hh2.mono h910'⟩,
    ⟨hc1, henv10, hh2.mono h910'⟩,
    ⟨hc1, henv10, hh2.mono h910'⟩,
    ⟨hc2, henv10, hh1.mono h610⟩,
    ⟨ptr_auxBelow_mono hbArgsPair.1 h210, henv10, hh3⟩⟩

end StepCompoundExprProofs

end LurkProofs.VM
