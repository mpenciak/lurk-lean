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

/-- Store pair-preimage readiness for a single 4-hop `stepVarLookup` transition on `st`:
up to the first 4 `envCons` cells of `st.env` are recorded in `store`, and if `st.cont` is a
`lookup` continuation its `(savedEnv, origCont)` pair is recorded in `store`. -/
def VarLookupStoreReady (store : Store) (st : Lang.State) : Prop :=
  (∀ k v vs, k < 4 → st.env.drop k = v :: vs →
    storeHasPair store (Lang.encodeVal v) (Lang.encodeEnv vs)) ∧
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

end PrivateHelpers

/-! ## `stepVarLookup` Verification (Rules 3 & 4) -/

section StepVarLookupProofs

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

/-- Core 4-hop resolution lemma shared by `stepVarLookup_sound` (`Bad := PoseidonCollision`) and
`stepVarLookup_complete_active` (`Bad := False`). -/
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

/-- Soundness of `stepVarLookup` for CEK rules 3 & 4: if `stepVarLookup` is satisfied on an
encoded well-formed non-stutter state `st` with either
`(activeVar = 1, activeLookup = 0)` on `Tag.var` or `(activeVar = 0, activeLookup = 1)` on
`Tag.lookupCtrl`, then either a lane-1 Poseidon collision holds among the explicit finite query list
`stateQueries st ++ circuitPoseidonQueries env ((stepVarLookup ...).ops n)` (`AUD-27`), or the
active output `StepOut` matches `CEK.step? co st` (for any commitment oracle `co`). -/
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
  have hqs0 : ∀ q ∈ circuitPoseidonQueries env
      ((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).ops n), q ∈ qs :=
    fun _ hq => List.mem_append_right _ hq
  have hactBool : IsBool (activeVar.eval env) ∧ IsBool (activeLookup.eval env) := by
    rcases hact with ⟨h1, h0, _⟩ | ⟨h0, h1, _⟩
    · exact ⟨Or.inr h1, Or.inl h0⟩
    · exact ⟨Or.inl h0, Or.inr h1⟩
  dsimp only [stepVarLookup] at hc hqs0 ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let P : StepOut (Lin VestaFp) × StepOut (Lin VestaFp) → Prop := fun res =>
    HasLane1Collision qs ∨
      ∃ st', Lang.CEK.step? co st = some st' ∧
        (let out := evalShape (In := Both StepOut StepOut) env res
         stepOutMatchesState (if activeVar.eval env = 1 then out.1 else out.2) st')
  refine bind_sound_step_q (P := P) (x := (cont.tag, .const Tag.lookupCont))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc
    (fun q hq => hqs0 q (mem_circuitPoseidonQueries_scope hq)) trivial
    fun contIsLookup _ hcontIsLookup hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := ctrl.hash)
    (isZero_sound (F := VestaFp) (H := H)) hc hqs trivial fun is0 _ his0 hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (ctrl.hash, .const (VestaFp.ofNat 1)))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc hqs trivial fun is1 _ his1 hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (ctrl.hash, .const (VestaFp.ofNat 2)))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc hqs trivial fun is2 _ his2 hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (ctrl.hash, .const (VestaFp.ofNat 3)))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc hqs trivial fun is3 _ his3 hc hqs => ?_
  simp only [isEqualSpec, isZeroSpec, evalShape_both, evalShape_single, Lin.eval_const]
    at hcontIsLookup his0 his1 his2 his3
  have hcontIsLookupB : IsBool (contIsLookup.eval env) := by rw [hcontIsLookup]; split_ifs <;> simp [IsBool]
  have his0B : IsBool (is0.eval env) := by rw [his0]; split_ifs <;> simp [IsBool]
  have his1B : IsBool (is1.eval env) := by rw [his1]; split_ifs <;> simp [IsBool]
  have his2B : IsBool (is2.eval env) := by rw [his2]; split_ifs <;> simp [IsBool]
  have hisLt4B : IsBool ((is0 + is1 + is2 + is3).eval env) := by
    simp only [Lin.eval_add, his0, his1, his2, his3]; exact isLt4_isBool _
  refine bind_sound_step_q (P := P) (x := (activeLookup, contIsLookup))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨hactBool.2, hcontIsLookupB⟩
    fun activeLookupContOk _ hactLkContOk hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactLkContOk
  have hactAnyB : IsBool ((activeVar + activeLookupContOk).eval env) := by
    simp only [Lin.eval_add, hactLkContOk]
    rcases hact with ⟨h1, h0, _⟩ | ⟨h0, h1, _⟩
    · simp [h1, h0, IsBool]
    · simp only [h0, h1, zero_add]; split_ifs <;> simp [IsBool]
  -- Hop 0
  refine bind_sound_step_q (P := P) (x := (envPtr.tag, .const Tag.envCons))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc hqs trivial fun c0 _ hc0 hc hqs => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hc0
  have hc0B : IsBool (c0.eval env) := by rw [hc0]; split_ifs <;> simp [IsBool]
  refine bind_sound_step_q (P := P) (x := (activeVar + activeLookupContOk, c0))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨hactAnyB, hc0B⟩ fun act0 m0 hact0 hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hact0
  refine bind_sound_step_q_self (P := P) (x := (act0, envPtr.hash))
    (condUnconsHash_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hc hqs trivial
    fun ⟨v0, r0⟩ _ hp0Out _ hp0Qs hp0 hc hqs => ?_
  have hp0Mem : pairPermInput (evalShape (In := Ptr) env v0) (evalShape (In := Ptr) env r0) ∈ qs := by
    have hm := condUnconsHash_query_mem proj m0 env act0 envPtr.hash
    rw [← hp0Out] at hm
    exact hp0Qs _ (by simpa [evalShape_both] using hm)
  -- Hop 1
  refine bind_sound_step_q (P := P) (x := (r0.tag, .const Tag.envCons))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc hqs trivial fun c1 _ hc1 hc hqs => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hc1
  have hc1B : IsBool (c1.eval env) := by rw [hc1]; split_ifs <;> simp [IsBool]
  refine bind_sound_step_q (P := P) (x := (c0, 1 - is0))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨hc0B, by simpa [Lin.eval_sub, Lin.eval_one] using isBool_one_sub_var his0B⟩
    fun need1 _ hneed1 hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] at hneed1
  have hneed1B : IsBool (need1.eval env) := by rw [hneed1]; split_ifs <;> simp [IsBool]
  refine bind_sound_step_q (P := P) (x := (need1, c1))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨hneed1B, hc1B⟩ fun ok1 _ hok1 hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hok1
  have hok1B : IsBool (ok1.eval env) := by rw [hok1]; split_ifs <;> simp [IsBool]
  refine bind_sound_step_q (P := P) (x := (activeVar + activeLookupContOk, ok1))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨hactAnyB, hok1B⟩ fun act1 m1 hact1 hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hact1
  refine bind_sound_step_q_self (P := P) (x := (act1, r0.hash))
    (condUnconsHash_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hc hqs trivial
    fun ⟨v1, r1⟩ _ hp1Out _ hp1Qs hp1 hc hqs => ?_
  have hp1Mem : pairPermInput (evalShape (In := Ptr) env v1) (evalShape (In := Ptr) env r1) ∈ qs := by
    have hm := condUnconsHash_query_mem proj m1 env act1 r0.hash
    rw [← hp1Out] at hm
    exact hp1Qs _ (by simpa [evalShape_both] using hm)
  -- Hop 2
  refine bind_sound_step_q (P := P) (x := (r1.tag, .const Tag.envCons))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc hqs trivial fun c2 _ hc2 hc hqs => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hc2
  have hc2B : IsBool (c2.eval env) := by rw [hc2]; split_ifs <;> simp [IsBool]
  refine bind_sound_step_q (P := P) (x := (ok1, 1 - is1))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨hok1B, by simpa [Lin.eval_sub, Lin.eval_one] using isBool_one_sub_var his1B⟩
    fun need2 _ hneed2 hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] at hneed2
  have hneed2B : IsBool (need2.eval env) := by rw [hneed2]; split_ifs <;> simp [IsBool]
  refine bind_sound_step_q (P := P) (x := (need2, c2))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨hneed2B, hc2B⟩ fun ok2 _ hok2 hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hok2
  have hok2B : IsBool (ok2.eval env) := by rw [hok2]; split_ifs <;> simp [IsBool]
  refine bind_sound_step_q (P := P) (x := (activeVar + activeLookupContOk, ok2))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨hactAnyB, hok2B⟩ fun act2 m2 hact2 hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hact2
  refine bind_sound_step_q_self (P := P) (x := (act2, r1.hash))
    (condUnconsHash_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hc hqs trivial
    fun ⟨v2, r2⟩ _ hp2Out _ hp2Qs hp2 hc hqs => ?_
  have hp2Mem : pairPermInput (evalShape (In := Ptr) env v2) (evalShape (In := Ptr) env r2) ∈ qs := by
    have hm := condUnconsHash_query_mem proj m2 env act2 r1.hash
    rw [← hp2Out] at hm
    exact hp2Qs _ (by simpa [evalShape_both] using hm)
  -- Hop 3
  refine bind_sound_step_q (P := P) (x := (r2.tag, .const Tag.envCons))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc hqs trivial fun c3 _ hc3 hc hqs => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hc3
  have hc3B : IsBool (c3.eval env) := by rw [hc3]; split_ifs <;> simp [IsBool]
  refine bind_sound_step_q (P := P) (x := (ok2, 1 - is2))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨hok2B, by simpa [Lin.eval_sub, Lin.eval_one] using isBool_one_sub_var his2B⟩
    fun need3 _ hneed3 hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] at hneed3
  have hneed3B : IsBool (need3.eval env) := by rw [hneed3]; split_ifs <;> simp [IsBool]
  refine bind_sound_step_q (P := P) (x := (need3, c3))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨hneed3B, hc3B⟩ fun ok3 _ hok3 hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hok3
  have hok3B : IsBool (ok3.eval env) := by rw [hok3]; split_ifs <;> simp [IsBool]
  refine bind_sound_step_q (P := P) (x := (activeVar + activeLookupContOk, ok3))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨hactAnyB, hok3B⟩ fun act3 m3 hact3 hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hact3
  refine bind_sound_step_q_self (P := P) (x := (act3, r2.hash))
    (condUnconsHash_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hc hqs trivial
    fun ⟨v3, r3⟩ _ hp3Out _ hp3Qs hp3 hc hqs => ?_
  have hp3Mem : pairPermInput (evalShape (In := Ptr) env v3) (evalShape (In := Ptr) env r3) ∈ qs := by
    have hm := condUnconsHash_query_mem proj m3 env act3 r2.hash
    rw [← hp3Out] at hm
    exact hp3Qs _ (by simpa [evalShape_both] using hm)
  -- Validity
  refine bind_sound_step_q (P := P) (x := (is0, c0))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨his0B, hc0B⟩ fun ok0 _ hok0 hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (is1, ok1))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨his1B, hok1B⟩ fun ok1Hit _ hok1Hit hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (is2, ok2))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨his2B, hok2B⟩ fun ok2Hit _ hok2Hit hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hok0 hok1Hit hok2Hit
  have hvarOkB : IsBool ((ok0 + ok1Hit + ok2Hit + ok3).eval env) := by
    simp only [Lin.eval_add, hok0, hok1Hit, hok2Hit, hok3, hneed3, hok2, hneed2, hok1, hneed1,
      his0, his1, his2]
    exact varOk_isBool _ _ _ _ _ hc0B hc1B hc2B hc3B
  refine bind_sound_step_q (P := P) (x := (contIsLookup, ok0 + ok1Hit + ok2Hit + ok3))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨hcontIsLookupB, hvarOkB⟩
    fun lookupOk _ hlookupOk hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hlookupOk
  have hlookupOkB : IsBool (lookupOk.eval env) := by rw [hlookupOk]; split_ifs <;> simp [IsBool]
  refine bind_sound_step_q (P := P) (x := (activeLookup, lookupOk))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨hactBool.2, hlookupOkB⟩
    fun activeLookupOk _ hactiveLookupOk hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveLookupOk
  have hactiveLookupOkB : IsBool (activeLookupOk.eval env) := by
    rw [hactiveLookupOk]; split_ifs <;> simp [IsBool]
  -- Shared 5th Poseidon perm
  refine bind_sound_step_q (P := P) (x := (activeLookupOk, is0 + is1 + is2 + is3))
    (boolAnd_sound (F := VestaFp) (H := H)) hc hqs ⟨hactiveLookupOkB, hisLt4B⟩
    fun activeLkCont mLk hactiveLkCont hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveLkCont
  have hactiveLkContB : IsBool (activeLkCont.eval env) := by
    rw [hactiveLkCont]; split_ifs <;> simp [IsBool]
  refine bind_sound_step_q_self (P := P) (x := (activeLkCont, cont.hash, envPtr, cont))
    (condUnconsOrHash_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hc hqs
    hactiveLkContB fun ⟨savedEnv, origCont, lkContH⟩ _ hlkOut hlkHc hlkQs hlkPool hc _ => ?_
  have hlkPoolMem : activeLkCont.eval env = 1 →
      pairPermInput (evalShape (In := Ptr) env savedEnv) (evalShape (In := Ptr) env origCont) ∈ qs := by
    intro halc1
    have hm := condUnconsOrHash_query_mem proj mLk env activeLkCont cont.hash envPtr cont halc1 hlkHc
    rw [← hlkOut] at hm
    exact hlkQs _ (by simpa [evalShape_both] using hm)
  -- Result muxes
  refine bind_sound_step (P := P)
    (x := [(is0, v0), (is1, v1), (is2, v2), (is3, v3)])
    (caseSelectPtr_sound (H := H)) hc trivial fun foundVal _ hfoundVal hc => ?_
  -- AUD-26 value-tag check on foundVal
  refine bind_sound_step (P := P) (x := (activeVar, ok0 + ok1Hit + ok2Hit + ok3))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨hactBool.1, hvarOkB⟩
    fun activeVarOk _ hactiveVarOk hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveVarOk
  have hactVarOkB : IsBool (activeVarOk.eval env) := by rw [hactiveVarOk]; split_ifs <;> simp [IsBool]
  have hactDisjVL : ¬ (activeVarOk.eval env = 1 ∧ activeLookupOk.eval env = 1) := by
    intro ⟨hv1, hl1⟩
    have hv1' : activeVar.eval env = 1 := by
      rw [hactiveVarOk] at hv1; split_ifs at hv1 with hc'; exact hc'.1; exact absurd hv1 zero_ne_one
    have hl1' : activeLookup.eval env = 1 := by
      rw [hactiveLookupOk] at hl1; split_ifs at hl1 with hc'; exact hc'.1; exact absurd hl1 zero_ne_one
    rcases hact with ⟨_, hlk0, _⟩ | ⟨hvar0, _, _⟩
    · exact absurd (hlk0.symm.trans hl1') zero_ne_one
    · exact absurd (hvar0.symm.trans hv1') zero_ne_one
  have hactOkSumB : IsBool ((activeVarOk + activeLookupOk).eval env) := by
    rw [Lin.eval_add]; exact isBool_add_of_disjoint hactVarOkB hactiveLookupOkB hactDisjVL
  refine bind_sound_step (P := P) (x := (activeVarOk + activeLookupOk, is0 + is1 + is2 + is3))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨hactOkSumB, hisLt4B⟩
    fun activeVarFound _ hactiveVarFound hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveVarFound
  have hactFoundB : IsBool (activeVarFound.eval env) := by rw [hactiveVarFound]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (activeVarFound, foundVal.tag))
    (condAssertValTag_sound (F := VestaFp) (H := H) vestaFp_mod_ge_3) hc hactFoundB
    fun _ _ _ hc => ?_
  refine bind_sound_step (P := P)
    (x := (is0 + is1 + is2 + is3, foundVal, _))
    (selectPtr_sound (H := H)) hc hisLt4B fun varCtrl _ hvarCtrl hc => ?_
  refine bind_sound_step (P := P) (x := (is0 + is1 + is2 + is3, envPtr, r3))
    (selectPtr_sound (H := H)) hc hisLt4B fun varEnv _ hvarEnv hc => ?_
  refine bind_sound_step (P := P)
    (x := (is0 + is1 + is2 + is3, cont, ⟨.const Tag.lookupCont, lkContH⟩))
    (selectPtr_sound (H := H)) hc hisLt4B fun varCont _ hvarCont hc => ?_
  refine bind_sound_step (P := P) (x := (is0 + is1 + is2 + is3, savedEnv, r3))
    (selectPtr_sound (H := H)) hc hisLt4B fun lkEnv _ hlkEnv hc => ?_
  refine bind_sound_step (P := P) (x := (is0 + is1 + is2 + is3, origCont, cont))
    (selectPtr_sound (H := H)) hc hisLt4B fun lkCont _ hlkCont _ => ?_
  simp only [condUnconsHashSpec, condUnconsOrHashSpec, caseSelectPtrSpec, selectPtrSpec,
    evalShape, Shape.map, List.map_cons, List.map_nil, Lin.eval_add, Lin.eval_const, Lin.eval_sub]
    at hp0 hp1 hp2 hp3 hlkPool hfoundVal hvarCtrl hvarEnv hvarCont hlkEnv hlkCont
  obtain ⟨hsavedOrig, hlkContH⟩ := hlkPool
  have hctrlHash : ctrl.hash.eval env = (Lang.encodeControl st.control).hash := congrArg Ptr.hash hctrl
  have henvTag : envPtr.tag.eval env = (Lang.encodeEnv st.env).tag := congrArg Ptr.tag henv
  have henvHash : envPtr.hash.eval env = (Lang.encodeEnv st.env).hash := congrArg Ptr.hash henv
  have hcontTag : cont.tag.eval env = (Lang.encodeCont st.cont).tag := congrArg Ptr.tag hcont
  have hcontHash : cont.hash.eval env = (Lang.encodeCont st.cont).hash := congrArg Ptr.hash hcont
  simp only [P, Circuit.output_pure, evalShape_both, evalShape_stepOut,
    evalShape_ptr, Lin.eval_add, Lin.eval_sub, Lin.eval_one]
  -- Helper to extract 4-hop resolution whenever `activeAny = 1`
  have h4hop : ∀ (idx : Nat), idx < Pasta.q → ctrl.hash.eval env = VestaFp.ofNat idx →
      (activeVar + activeLookupContOk).eval env = 1 →
      HasLane1Collision qs ∨
        FourHopResult idx st.env
          (is0.eval env + is1.eval env + is2.eval env + is3.eval env)
          (ok0.eval env + ok1Hit.eval env + ok2Hit.eval env + ok3.eval env)
          (evalShape (In := Ptr) env foundVal) (evalShape (In := Ptr) env r3) := by
    intro idx hlt hx hactAny1
    have hEnvMem : ∀ {k : Nat} {v : Lang.Val} {vs : Lang.Env},
        st.env.drop k = v :: vs →
        pairPermInput (Lang.encodeVal v) (Lang.encodeEnv vs) ∈ qs := fun hd =>
      List.mem_append_left _ (by
        simp only [stateQueries, List.mem_append]
        exact Or.inl (Or.inr (pairPermInput_mem_envQueries_of_drop hd)))
    exact fourHop_resolve (Bad := HasLane1Collision qs) hlt st.env
      (v0 := evalShape (In := Ptr) env v0) (r0 := evalShape (In := Ptr) env r0)
      (v1 := evalShape (In := Ptr) env v1) (r1 := evalShape (In := Ptr) env r1)
      (v2 := evalShape (In := Ptr) env v2) (r2 := evalShape (In := Ptr) env r2)
      (v3 := evalShape (In := Ptr) env v3) (r3 := evalShape (In := Ptr) env r3)
      (foundVal := evalShape (In := Ptr) env foundVal)
      (by simpa [evalShape_ptr] using hfoundVal)
      (by simpa [hx] using his0) (by simpa [hx] using his1)
      (by simpa [hx] using his2) (by simpa [hx] using his3)
      (by simpa [henvTag] using hc0) hc1 hc2 hc3
      (by convert hneed1) (by convert hok1) (by convert hneed2) (by convert hok2)
      (by convert hneed3) (by convert hok3) (by convert hok0) (by convert hok1Hit)
      (by convert hok2Hit)
      (fun h0 v vs hs => by
        have ha : act0.eval env = 1 := by simp [hact0, hactAny1, h0]
        have hp := hp0 ha
        rw [henvHash, hs] at hp
        simp only [Lang.encodeEnv] at hp
        rcases hashPair_eq_imp_eq_or_collision hp with heq | hcol
        · exact Or.inl (by simpa [evalShape_ptr] using heq)
        · exact Or.inr (HasLane1Collision.of_two hp0Mem (hEnvMem (k := 0) hs) hcol))
      (fun h1 v vs hd hr => by
        have ha : act1.eval env = 1 := by simp [hact1, hactAny1, h1]
        have hp := hp1 ha
        have hhash : r0.hash.eval env = (Lang.encodeEnv (v :: vs)).hash := congrArg Ptr.hash hr
        rw [hhash] at hp
        simp only [Lang.encodeEnv] at hp
        rcases hashPair_eq_imp_eq_or_collision hp with heq | hcol
        · exact Or.inl (by simpa [evalShape_ptr] using heq)
        · exact Or.inr (HasLane1Collision.of_two hp1Mem (hEnvMem (k := 1) hd) hcol))
      (fun h2 v vs hd hr => by
        have ha : act2.eval env = 1 := by simp [hact2, hactAny1, h2]
        have hp := hp2 ha
        have hhash : r1.hash.eval env = (Lang.encodeEnv (v :: vs)).hash := congrArg Ptr.hash hr
        rw [hhash] at hp
        simp only [Lang.encodeEnv] at hp
        rcases hashPair_eq_imp_eq_or_collision hp with heq | hcol
        · exact Or.inl (by simpa [evalShape_ptr] using heq)
        · exact Or.inr (HasLane1Collision.of_two hp2Mem (hEnvMem (k := 2) hd) hcol))
      (fun h3 v vs hd hr => by
        have ha : act3.eval env = 1 := by simp [hact3, hactAny1, h3]
        have hp := hp3 ha
        have hhash : r2.hash.eval env = (Lang.encodeEnv (v :: vs)).hash := congrArg Ptr.hash hr
        rw [hhash] at hp
        simp only [Lang.encodeEnv] at hp
        rcases hashPair_eq_imp_eq_or_collision hp with heq | hcol
        · exact Or.inl (by simpa [evalShape_ptr] using heq)
        · exact Or.inr (HasLane1Collision.of_two hp3Mem (hEnvMem (k := 3) hd) hcol))
  cases st with
  | mk sCtrl sEnv sCont =>
    simp only at hwf hcont_ne hctrl henv hcont hact hctrlHash henvTag henvHash hcontTag hcontHash h4hop
    rcases hact with ⟨hvar1, hlk0, htagVar⟩ | ⟨hvar0, hlk1, htagLk⟩
    · -- Rule 3: `Tag.var`
      have hne_lk : (Lang.encodeControl sCtrl).tag ≠ Tag.lookupCtrl := by
        rw [htagVar]; intro h'; have := congrArg VestaFp.toNat h'; simp at this
      obtain ⟨e, rfl⟩ := encodeControl_eq_expr_of_ne_lookup hne_lk
      have he_eq : Lang.encodeExpr e = ⟨Tag.var, (Lang.encodeExpr e).hash⟩ := by
        cases h' : Lang.encodeExpr e with
        | mk t hh' =>
          simp only [Lang.encodeControl, h'] at htagVar
          subst htagVar; rfl
      obtain ⟨idx, rfl, _⟩ := encodeExpr_eq_var he_eq
      have hidx_lt : idx < Pasta.q := hwf.1
      have hactAny1 : (activeVar + activeLookupContOk).eval env = 1 := by
        simp [Lin.eval_add, hactLkContOk, hvar1, hlk0]
      have hx : ctrl.hash.eval env = VestaFp.ofNat idx := by
        simpa [Lang.encodeControl, Lang.encodeExpr] using hctrlHash
      simp only [hvar1, ↓reduceIte]
      rcases h4hop idx hidx_lt hx hactAny1 with hcol | hres
      · exact Or.inl hcol
      · have hvarHit : ∀ v,
            (is0.eval env + is1.eval env + is2.eval env + is3.eval env) = 1 →
            (ok0.eval env + ok1Hit.eval env + ok2Hit.eval env + ok3.eval env) = 1 →
            evalShape (In := Ptr) env foundVal = Lang.encodeVal v →
            stepOutMatchesState
              ⟨evalShape (In := Ptr) env varCtrl, evalShape (In := Ptr) env varEnv,
                evalShape (In := Ptr) env varCont,
                1 - (ok0.eval env + ok1Hit.eval env + ok2Hit.eval env + ok3.eval env)⟩
              ⟨.expr (.val v), sEnv, sCont⟩ := by
          intro v hlt1 hok1' hf
          refine ⟨by simp [hok1', IsBool], ?_⟩
          simp only [hok1', sub_self, zero_ne_one, ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · simpa [hvarCtrl, hlt1, evalShape_ptr, Lang.encodeControl, Lang.encodeExpr] using hf
          · simpa [hvarEnv, hlt1, evalShape_ptr] using henv
          · simpa [hvarCont, hlt1, evalShape_ptr] using hcont
        have hvarErr :
            (ok0.eval env + ok1Hit.eval env + ok2Hit.eval env + ok3.eval env) = 0 →
            stepOutMatchesState
              ⟨evalShape (In := Ptr) env varCtrl, evalShape (In := Ptr) env varEnv,
                evalShape (In := Ptr) env varCont,
                1 - (ok0.eval env + ok1Hit.eval env + ok2Hit.eval env + ok3.eval env)⟩
              Lang.State.errorState := by
          intro hok0'; simp [stepOutMatchesState, hok0', IsBool]
        rw [cek_step_var co idx sEnv sCont hcont_ne]
        simp only [FourHopResult] at hres
        match idx, sEnv with
        | 0, a0 :: _ => exact Or.inr ⟨_, rfl, hvarHit a0 hres.1 hres.2.1 hres.2.2⟩
        | 1, _ :: a1 :: _ => exact Or.inr ⟨_, rfl, hvarHit a1 hres.1 hres.2.1 hres.2.2⟩
        | 2, _ :: _ :: a2 :: _ => exact Or.inr ⟨_, rfl, hvarHit a2 hres.1 hres.2.1 hres.2.2⟩
        | 3, _ :: _ :: _ :: a3 :: _ => exact Or.inr ⟨_, rfl, hvarHit a3 hres.1 hres.2.1 hres.2.2⟩
        | idx' + 4, a0 :: a1 :: a2 :: a3 :: rest4 =>
          have ⟨hlt0, hok1', hr3⟩ := hres
          have halc0 : activeLkCont.eval env = 0 := by
            simp [hactiveLkCont, hactiveLookupOk, hlk0]
          refine Or.inr ⟨_, rfl, by simp [hok1', IsBool], ?_⟩
          simp only [hok1', sub_self, zero_ne_one, ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · rw [hvarCtrl, hlt0]
            simp only [zero_ne_one, ↓reduceIte, hx, Lang.encodeControl, vestaFp_ofNat_add4_sub_four]
          · simpa [hvarEnv, hlt0, evalShape_ptr] using hr3
          · rw [hvarCont, hlt0]
            simp only [zero_ne_one, ↓reduceIte, hlkContH halc0, Lang.encodeCont, Lang.hashPair]
            have he' : (⟨envPtr.tag.eval env, envPtr.hash.eval env⟩ : Ptr VestaFp) =
                Lang.encodeEnv (a0 :: a1 :: a2 :: a3 :: rest4) := henv
            have hk' : (⟨cont.tag.eval env, cont.hash.eval env⟩ : Ptr VestaFp) =
                Lang.encodeCont sCont := hcont
            rw [he', hk']
        | 0, [] | 1, [] | 1, [_] | 2, [] | 2, [_] | 2, [_, _]
        | 3, [] | 3, [_] | 3, [_, _] | 3, [_, _, _]
        | _ + 4, [] | _ + 4, [_] | _ + 4, [_, _] | _ + 4, [_, _, _] =>
          exact Or.inr ⟨_, rfl, hvarErr hres⟩
    · -- Rule 4: `Tag.lookupCtrl`
      have hctrl_eq : Lang.encodeControl sCtrl = ⟨Tag.lookupCtrl, (Lang.encodeControl sCtrl).hash⟩ := by
        cases h' : Lang.encodeControl sCtrl with
        | mk t hh' =>
          rw [h'] at htagLk; simp only at htagLk; subst htagLk; rfl
      obtain ⟨idx, rfl, _⟩ := encodeControl_eq_lookup hctrl_eq
      have hidx_lt : idx < Pasta.q := hwf.1
      have hx : ctrl.hash.eval env = VestaFp.ofNat idx := by
        simpa [Lang.encodeControl] using hctrlHash
      simp only [hvar0, zero_ne_one, ↓reduceIte]
      by_cases hkLk : ∃ savedEnv origCont, sCont = .lookup savedEnv origCont
      · obtain ⟨savedEnv, origCont, rfl⟩ := hkLk
        have hcont1 : contIsLookup.eval env = 1 := by
          rw [hcontIsLookup, hcontTag]; simp [Lang.encodeCont]
        have hactAny1 : (activeVar + activeLookupContOk).eval env = 1 := by
          simp [Lin.eval_add, hactLkContOk, hvar0, hlk1, hcont1]
        rcases h4hop idx hidx_lt hx hactAny1 with hcol | hres
        · exact Or.inl hcol
        · have hlkHit : ∀ v,
              (is0.eval env + is1.eval env + is2.eval env + is3.eval env) = 1 →
              (ok0.eval env + ok1Hit.eval env + ok2Hit.eval env + ok3.eval env) = 1 →
              evalShape (In := Ptr) env foundVal = Lang.encodeVal v →
              HasLane1Collision qs ∨
                stepOutMatchesState
                  ⟨evalShape (In := Ptr) env varCtrl, evalShape (In := Ptr) env lkEnv,
                    evalShape (In := Ptr) env lkCont, 1 - lookupOk.eval env⟩
                  ⟨.expr (.val v), savedEnv, origCont⟩ := by
            intro v hlt1 hok1' hf
            have hlkOk1 : lookupOk.eval env = 1 := by simp [hlookupOk, hcont1, Lin.eval_add, hok1']
            have halc1 : activeLkCont.eval env = 1 := by
              simp [hactiveLkCont, hactiveLookupOk, hlk1, hlkOk1, Lin.eval_add, hlt1]
            have hcontPair := hsavedOrig halc1
            rw [hcontHash] at hcontPair
            simp only [Lang.encodeCont] at hcontPair
            rcases hashPair_eq_imp_eq_or_collision hcontPair with ⟨hsaved_eq, horig_eq⟩ | hcol
            · refine Or.inr ⟨by simp [hlkOk1, IsBool], ?_⟩
              simp only [hlkOk1, sub_self, zero_ne_one, ↓reduceIte]
              refine ⟨?_, ?_, ?_⟩
              · simpa [hvarCtrl, hlt1, evalShape_ptr, Lang.encodeControl, Lang.encodeExpr] using hf
              · simpa [hlkEnv, hlt1, evalShape_ptr] using hsaved_eq
              · simpa [hlkCont, hlt1, evalShape_ptr] using horig_eq
            · refine Or.inl (HasLane1Collision.of_two (hlkPoolMem halc1) ?_ hcol)
              exact List.mem_append_left _ (by simp [stateQueries, contQueries])
          have hlkErr :
              (ok0.eval env + ok1Hit.eval env + ok2Hit.eval env + ok3.eval env) = 0 →
              stepOutMatchesState
                ⟨evalShape (In := Ptr) env varCtrl, evalShape (In := Ptr) env lkEnv,
                  evalShape (In := Ptr) env lkCont, 1 - lookupOk.eval env⟩
                Lang.State.errorState := by
            intro hok0'
            have hlkOk0 : lookupOk.eval env = 0 := by simp [hlookupOk, Lin.eval_add, hok0']
            simp [stepOutMatchesState, hlkOk0, IsBool]
          rw [cek_step_lookup co idx sEnv (.lookup savedEnv origCont) hcont_ne]
          simp only [FourHopResult] at hres
          match idx, sEnv with
          | 0, a0 :: _ =>
            rcases hlkHit a0 hres.1 hres.2.1 hres.2.2 with hcol | hm
            · exact Or.inl hcol
            · exact Or.inr ⟨_, rfl, hm⟩
          | 1, _ :: a1 :: _ =>
            rcases hlkHit a1 hres.1 hres.2.1 hres.2.2 with hcol | hm
            · exact Or.inl hcol
            · exact Or.inr ⟨_, rfl, hm⟩
          | 2, _ :: _ :: a2 :: _ =>
            rcases hlkHit a2 hres.1 hres.2.1 hres.2.2 with hcol | hm
            · exact Or.inl hcol
            · exact Or.inr ⟨_, rfl, hm⟩
          | 3, _ :: _ :: _ :: a3 :: _ =>
            rcases hlkHit a3 hres.1 hres.2.1 hres.2.2 with hcol | hm
            · exact Or.inl hcol
            · exact Or.inr ⟨_, rfl, hm⟩
          | idx' + 4, _ :: _ :: _ :: _ :: rest4 =>
            have ⟨hlt0, hok1', hr3⟩ := hres
            have hlkOk1 : lookupOk.eval env = 1 := by simp [hlookupOk, hcont1, Lin.eval_add, hok1']
            refine Or.inr ⟨_, rfl, by simp [hlkOk1, IsBool], ?_⟩
            simp only [hlkOk1, sub_self, zero_ne_one, ↓reduceIte]
            refine ⟨?_, ?_, ?_⟩
            · rw [hvarCtrl, hlt0]
              simp only [zero_ne_one, ↓reduceIte, hx, Lang.encodeControl, vestaFp_ofNat_add4_sub_four]
            · simpa [hlkEnv, hlt0, evalShape_ptr] using hr3
            · simpa [hlkCont, hlt0, evalShape_ptr] using hcont
          | 0, [] | 1, [] | 1, [_] | 2, [] | 2, [_] | 2, [_, _]
          | 3, [] | 3, [_] | 3, [_, _] | 3, [_, _, _]
          | _ + 4, [] | _ + 4, [_] | _ + 4, [_, _] | _ + 4, [_, _, _] =>
            exact Or.inr ⟨_, rfl, hlkErr hres⟩
      · have hnotLk : ∀ s o, sCont ≠ .lookup s o := fun s o h' => hkLk ⟨s, o, h'⟩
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
  refine bind_complete_step (x := (cont.tag, .const Tag.lookupCont))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial
    fun contIsLookup _ hcontIsLookup hh => ?_
  refine bind_complete_step (x := ctrl.hash)
    (isZero_implements (F := VestaFp) (H := H)) hh trivial trivial fun is0 _ his0 hh => ?_
  refine bind_complete_step (x := (ctrl.hash, .const (VestaFp.ofNat 1)))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial fun is1 _ his1 hh => ?_
  refine bind_complete_step (x := (ctrl.hash, .const (VestaFp.ofNat 2)))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial fun is2 _ his2 hh => ?_
  refine bind_complete_step (x := (ctrl.hash, .const (VestaFp.ofNat 3)))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial fun is3 _ his3 hh => ?_
  simp only [isEqualSpec, isZeroSpec, evalShape_both, evalShape_single, Lin.eval_const]
    at hcontIsLookup his0 his1 his2 his3
  have hcontIsLookupB : IsBool (contIsLookup.eval env) := by rw [hcontIsLookup]; split_ifs <;> simp [IsBool]
  have his0B : IsBool (is0.eval env) := by rw [his0]; split_ifs <;> simp [IsBool]
  have his1B : IsBool (is1.eval env) := by rw [his1]; split_ifs <;> simp [IsBool]
  have his2B : IsBool (is2.eval env) := by rw [his2]; split_ifs <;> simp [IsBool]
  have hisLt4B : IsBool ((is0 + is1 + is2 + is3).eval env) := by
    simp only [Lin.eval_add, his0, his1, his2, his3]; exact isLt4_isBool _
  refine bind_complete_step (x := (activeLookup, contIsLookup))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨Or.inl hlk0, hcontIsLookupB⟩ trivial
    fun activeLookupContOk _ hactLkContOk hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactLkContOk
  have hactAny0 : (activeVar + activeLookupContOk).eval env = 0 := by
    simp [Lin.eval_add, hvar0, hactLkContOk, hlk0]
  -- Hop 0
  refine bind_complete_step (x := (envPtr.tag, .const Tag.envCons))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial fun c0 _ hc0 hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hc0
  have hc0B : IsBool (c0.eval env) := by rw [hc0]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (activeVar + activeLookupContOk, c0))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨Or.inl hactAny0, hc0B⟩ trivial
    fun act0 _ hact0 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hact0
  have hact00 : act0.eval env = 0 := by simp [hact0, hactAny0]
  refine bind_complete_step (x := (act0, envPtr.hash))
    (condUnconsHash_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hh
    trivial (Or.inl hact00) fun ⟨v0, r0⟩ _ _ hh => ?_
  -- Hop 1
  refine bind_complete_step (x := (r0.tag, .const Tag.envCons))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial fun c1 _ hc1 hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hc1
  have hc1B : IsBool (c1.eval env) := by rw [hc1]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (c0, 1 - is0))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hc0B, by simpa [Lin.eval_sub, Lin.eval_one] using isBool_one_sub_var his0B⟩
    trivial fun need1 _ hneed1 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] at hneed1
  have hneed1B : IsBool (need1.eval env) := by rw [hneed1]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (need1, c1))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hneed1B, hc1B⟩ trivial fun ok1 _ hok1 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hok1
  have hok1B : IsBool (ok1.eval env) := by rw [hok1]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (activeVar + activeLookupContOk, ok1))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨Or.inl hactAny0, hok1B⟩ trivial
    fun act1 _ hact1 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hact1
  have hact10 : act1.eval env = 0 := by simp [hact1, hactAny0]
  refine bind_complete_step (x := (act1, r0.hash))
    (condUnconsHash_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hh
    trivial (Or.inl hact10) fun ⟨v1, r1⟩ _ _ hh => ?_
  -- Hop 2
  refine bind_complete_step (x := (r1.tag, .const Tag.envCons))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial fun c2 _ hc2 hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hc2
  have hc2B : IsBool (c2.eval env) := by rw [hc2]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (ok1, 1 - is1))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hok1B, by simpa [Lin.eval_sub, Lin.eval_one] using isBool_one_sub_var his1B⟩
    trivial fun need2 _ hneed2 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] at hneed2
  have hneed2B : IsBool (need2.eval env) := by rw [hneed2]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (need2, c2))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hneed2B, hc2B⟩ trivial fun ok2 _ hok2 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hok2
  have hok2B : IsBool (ok2.eval env) := by rw [hok2]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (activeVar + activeLookupContOk, ok2))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨Or.inl hactAny0, hok2B⟩ trivial
    fun act2 _ hact2 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hact2
  have hact20 : act2.eval env = 0 := by simp [hact2, hactAny0]
  refine bind_complete_step (x := (act2, r1.hash))
    (condUnconsHash_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hh
    trivial (Or.inl hact20) fun ⟨v2, r2⟩ _ _ hh => ?_
  -- Hop 3
  refine bind_complete_step (x := (r2.tag, .const Tag.envCons))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial fun c3 _ hc3 hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hc3
  have hc3B : IsBool (c3.eval env) := by rw [hc3]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (ok2, 1 - is2))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hok2B, by simpa [Lin.eval_sub, Lin.eval_one] using isBool_one_sub_var his2B⟩
    trivial fun need3 _ hneed3 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] at hneed3
  have hneed3B : IsBool (need3.eval env) := by rw [hneed3]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (need3, c3))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hneed3B, hc3B⟩ trivial fun ok3 _ hok3 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hok3
  have hok3B : IsBool (ok3.eval env) := by rw [hok3]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (activeVar + activeLookupContOk, ok3))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨Or.inl hactAny0, hok3B⟩ trivial
    fun act3 _ hact3 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hact3
  have hact30 : act3.eval env = 0 := by simp [hact3, hactAny0]
  refine bind_complete_step (x := (act3, r2.hash))
    (condUnconsHash_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hh
    trivial (Or.inl hact30) fun ⟨v3, r3⟩ _ _ hh => ?_
  -- Validity
  refine bind_complete_step (x := (is0, c0))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨his0B, hc0B⟩ trivial fun ok0 _ hok0 hh => ?_
  refine bind_complete_step (x := (is1, ok1))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨his1B, hok1B⟩ trivial fun ok1Hit _ hok1Hit hh => ?_
  refine bind_complete_step (x := (is2, ok2))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨his2B, hok2B⟩ trivial fun ok2Hit _ hok2Hit hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hok0 hok1Hit hok2Hit
  have hvarOkB : IsBool ((ok0 + ok1Hit + ok2Hit + ok3).eval env) := by
    simp only [Lin.eval_add, hok0, hok1Hit, hok2Hit, hok3, hneed3, hok2, hneed2, hok1, hneed1,
      his0, his1, his2]
    exact varOk_isBool _ _ _ _ _ hc0B hc1B hc2B hc3B
  refine bind_complete_step (x := (contIsLookup, ok0 + ok1Hit + ok2Hit + ok3))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hcontIsLookupB, hvarOkB⟩ trivial
    fun lookupOk _ hlookupOk hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hlookupOk
  have hlookupOkB : IsBool (lookupOk.eval env) := by rw [hlookupOk]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (activeLookup, lookupOk))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨Or.inl hlk0, hlookupOkB⟩ trivial
    fun activeLookupOk _ hactiveLookupOk hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveLookupOk
  have halOk0 : activeLookupOk.eval env = 0 := by simp [hactiveLookupOk, hlk0]
  refine bind_complete_step (x := (activeLookupOk, is0 + is1 + is2 + is3))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨Or.inl halOk0, hisLt4B⟩ trivial
    fun activeLkCont _ hactiveLkCont hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveLkCont
  have halc0 : activeLkCont.eval env = 0 := by simp [hactiveLkCont, halOk0]
  refine bind_complete_step (x := (activeLkCont, cont.hash, envPtr, cont))
    (condUnconsOrHash_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hh
    (Or.inl halc0) (Or.inl halc0) fun ⟨savedEnv, origCont, lkContH⟩ _ _ hh => ?_
  refine bind_complete_step (x := [(is0, v0), (is1, v1), (is2, v2), (is3, v3)])
    (caseSelectPtr_implements (H := H)) hh trivial trivial fun foundVal _ _ hh => ?_
  refine bind_complete_step (x := (activeVar, ok0 + ok1Hit + ok2Hit + ok3))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨Or.inl hvar0, hvarOkB⟩ trivial
    fun activeVarOk _ hactiveVarOk hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveVarOk
  have havOk0 : activeVarOk.eval env = 0 := by simp [hactiveVarOk, hvar0]
  have hsum0 : (activeVarOk + activeLookupOk).eval env = 0 := by simp [Lin.eval_add, havOk0, halOk0]
  refine bind_complete_step (x := (activeVarOk + activeLookupOk, is0 + is1 + is2 + is3))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨Or.inl hsum0, hisLt4B⟩ trivial
    fun activeVarFound _ hactiveVarFound hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveVarFound
  have havf0 : activeVarFound.eval env = 0 := by simp [hactiveVarFound, hsum0]
  refine bind_complete_step (x := (activeVarFound, foundVal.tag))
    (condAssertValTag_implements (F := VestaFp) (H := H) vestaFp_mod_ge_3) hh (Or.inl havf0)
    (fun h1 => absurd (havf0.symm.trans h1) zero_ne_one) fun _ _ _ hh => ?_
  refine bind_complete_step
    (x := (is0 + is1 + is2 + is3, foundVal, _))
    (selectPtr_implements (H := H)) hh hisLt4B trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := (is0 + is1 + is2 + is3, envPtr, r3))
    (selectPtr_implements (H := H)) hh hisLt4B trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := (is0 + is1 + is2 + is3, cont, ⟨.const Tag.lookupCont, lkContH⟩))
    (selectPtr_implements (H := H)) hh hisLt4B trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := (is0 + is1 + is2 + is3, savedEnv, r3))
    (selectPtr_implements (H := H)) hh hisLt4B trivial fun _ _ _ hh => ?_
  rw [Circuit.honest_bind_eq] at hh
  simp only [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, constraintsHold_nil, and_true]
  exact selectPtr_complete (H := H) _ h env (is0 + is1 + is2 + is3, origCont, cont)
    hisLt4B trivial hh.1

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
  refine bind_honest_constraints_step (P := P) (x := (cont.tag, .const Tag.lookupCont))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial
    fun contIsLookup _ hcontIsLookup hh => ?_
  refine bind_honest_constraints_step (P := P) (x := ctrl.hash)
    (isZero_implements (F := VestaFp) (H := H)) hh trivial trivial fun is0 _ his0 hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (ctrl.hash, .const (VestaFp.ofNat 1)))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial fun is1 _ his1 hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (ctrl.hash, .const (VestaFp.ofNat 2)))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial fun is2 _ his2 hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (ctrl.hash, .const (VestaFp.ofNat 3)))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial fun is3 _ his3 hh => ?_
  simp only [isEqualSpec, isZeroSpec, evalShape_both, evalShape_single, Lin.eval_const]
    at hcontIsLookup his0 his1 his2 his3
  have hcontIsLookupB : IsBool (contIsLookup.eval env) := by rw [hcontIsLookup]; split_ifs <;> simp [IsBool]
  have his0B : IsBool (is0.eval env) := by rw [his0]; split_ifs <;> simp [IsBool]
  have his1B : IsBool (is1.eval env) := by rw [his1]; split_ifs <;> simp [IsBool]
  have his2B : IsBool (is2.eval env) := by rw [his2]; split_ifs <;> simp [IsBool]
  have hisLt4B : IsBool ((is0 + is1 + is2 + is3).eval env) := by
    simp only [Lin.eval_add, his0, his1, his2, his3]; exact isLt4_isBool _
  refine bind_honest_constraints_step (P := P) (x := (activeLookup, contIsLookup))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hactBool.2, hcontIsLookupB⟩ trivial
    fun activeLookupContOk _ hactLkContOk hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactLkContOk
  have hactAnyB : IsBool ((activeVar + activeLookupContOk).eval env) := by
    simp only [Lin.eval_add, hactLkContOk]
    rcases hact with ⟨h1, h0, _⟩ | ⟨h0, h1, _⟩
    · simp [h1, h0, IsBool]
    · simp only [h0, h1, zero_add]; split_ifs <;> simp [IsBool]
  have hctrlHash : ctrl.hash.eval env = (Lang.encodeControl st.control).hash := congrArg Ptr.hash hctrl
  have henvTag : envPtr.tag.eval env = (Lang.encodeEnv st.env).tag := congrArg Ptr.tag henv
  have henvHash : envPtr.hash.eval env = (Lang.encodeEnv st.env).hash := congrArg Ptr.hash henv
  have hcontTag : cont.tag.eval env = (Lang.encodeCont st.cont).tag := congrArg Ptr.tag hcont
  have hcontHash : cont.hash.eval env = (Lang.encodeCont st.cont).hash := congrArg Ptr.hash hcont
  -- Hop 0
  refine bind_honest_constraints_step (P := P) (x := (envPtr.tag, .const Tag.envCons))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial fun c0 _ hc0 hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hc0
  have hc0B : IsBool (c0.eval env) := by rw [hc0]; split_ifs <;> simp [IsBool]
  refine bind_honest_constraints_step (P := P) (x := (activeVar + activeLookupContOk, c0))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hactAnyB, hc0B⟩ trivial
    fun act0 _ hact0 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hact0
  have hact0B : IsBool (act0.eval env) := by rw [hact0]; split_ifs <;> simp [IsBool]
  have hAdv0 : act0.eval env = 0 ∨
      (act0.eval env = 1 ∧ ∃ a b, (proj h).pairs[envPtr.hash.eval env]? = some (a, b) ∧
        Lang.hashPair a b = envPtr.hash.eval env) := by
    by_cases h1 : act0.eval env = 1
    · right
      have hc01 : c0.eval env = 1 := by
        by_contra hne; simp [hne] at hact0; exact one_ne_zero (h1.symm.trans hact0)
      cases hE0 : st.env with
      | nil =>
        rw [henvTag, hE0] at hc0
        simp [Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons] at hc0
        exact absurd (hc01.symm.trans hc0) one_ne_zero
      | cons a0 rest0 =>
        refine ⟨h1, Lang.encodeVal a0, Lang.encodeEnv rest0, ?_, ?_⟩
        · rw [henvHash, hE0]; exact hstore.1 0 a0 rest0 (by omega) (by simp [hE0])
        · rw [henvHash, hE0]; rfl
    · exact Or.inl (hact0B.resolve_right h1)
  refine bind_condUnconsHash_honest (P := P) proj hh hAdv0 fun ⟨v0, r0⟩ _ hp0Out hh => ?_
  -- Hop 1
  refine bind_honest_constraints_step (P := P) (x := (r0.tag, .const Tag.envCons))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial fun c1 _ hc1 hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hc1
  have hc1B : IsBool (c1.eval env) := by rw [hc1]; split_ifs <;> simp [IsBool]
  refine bind_honest_constraints_step (P := P) (x := (c0, 1 - is0))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hc0B, by simpa [Lin.eval_sub, Lin.eval_one] using isBool_one_sub_var his0B⟩
    trivial fun need1 _ hneed1 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] at hneed1
  have hneed1B : IsBool (need1.eval env) := by rw [hneed1]; split_ifs <;> simp [IsBool]
  refine bind_honest_constraints_step (P := P) (x := (need1, c1))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hneed1B, hc1B⟩ trivial fun ok1 _ hok1 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hok1
  have hok1B : IsBool (ok1.eval env) := by rw [hok1]; split_ifs <;> simp [IsBool]
  refine bind_honest_constraints_step (P := P) (x := (activeVar + activeLookupContOk, ok1))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hactAnyB, hok1B⟩ trivial
    fun act1 _ hact1 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hact1
  have hact1B : IsBool (act1.eval env) := by rw [hact1]; split_ifs <;> simp [IsBool]
  have hAdv1 : act1.eval env = 0 ∨
      (act1.eval env = 1 ∧ ∃ a b, (proj h).pairs[r0.hash.eval env]? = some (a, b) ∧
        Lang.hashPair a b = r0.hash.eval env) := by
    by_cases h1 : act1.eval env = 1
    · right
      have hactAny1 : (activeVar + activeLookupContOk).eval env = 1 := by
        by_contra hne; simp only [hne, false_and, ↓reduceIte] at hact1; exact one_ne_zero (h1.symm.trans hact1)
      have hok11 : ok1.eval env = 1 := by
        by_contra hne; simp only [hne, and_false, ↓reduceIte] at hact1; exact one_ne_zero (h1.symm.trans hact1)
      have hneed11 : need1.eval env = 1 := by
        by_contra hne; simp [hne] at hok1; exact one_ne_zero (hok11.symm.trans hok1)
      have hc11 : c1.eval env = 1 := by
        by_contra hne; simp [hne] at hok1; exact one_ne_zero (hok11.symm.trans hok1)
      have hc01 : c0.eval env = 1 := by
        by_contra hne; simp [hne] at hneed1; exact one_ne_zero (hneed11.symm.trans hneed1)
      have hact01 : act0.eval env = 1 := by simp [hact0, hactAny1, hc01]
      cases hE0 : st.env with
      | nil =>
        rw [henvTag, hE0] at hc0
        simp [Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons] at hc0
        exact absurd (hc01.symm.trans hc0) one_ne_zero
      | cons a0 rest0 =>
        have hpre0 : (proj h).pairs[envPtr.hash.eval env]? =
            some (Lang.encodeVal a0, Lang.encodeEnv rest0) := by
          rw [henvHash, hE0]; exact hstore.1 0 a0 rest0 (by omega) (by simp [hE0])
        have hr0 := (hp0Out _ _ hact01 hpre0).2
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
    · exact Or.inl (hact1B.resolve_right h1)
  refine bind_condUnconsHash_honest (P := P) proj hh hAdv1 fun ⟨v1, r1⟩ _ hp1Out hh => ?_
  -- Hop 2
  refine bind_honest_constraints_step (P := P) (x := (r1.tag, .const Tag.envCons))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial fun c2 _ hc2 hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hc2
  have hc2B : IsBool (c2.eval env) := by rw [hc2]; split_ifs <;> simp [IsBool]
  refine bind_honest_constraints_step (P := P) (x := (ok1, 1 - is1))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hok1B, by simpa [Lin.eval_sub, Lin.eval_one] using isBool_one_sub_var his1B⟩
    trivial fun need2 _ hneed2 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] at hneed2
  have hneed2B : IsBool (need2.eval env) := by rw [hneed2]; split_ifs <;> simp [IsBool]
  refine bind_honest_constraints_step (P := P) (x := (need2, c2))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hneed2B, hc2B⟩ trivial fun ok2 _ hok2 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hok2
  have hok2B : IsBool (ok2.eval env) := by rw [hok2]; split_ifs <;> simp [IsBool]
  refine bind_honest_constraints_step (P := P) (x := (activeVar + activeLookupContOk, ok2))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hactAnyB, hok2B⟩ trivial
    fun act2 _ hact2 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hact2
  have hact2B : IsBool (act2.eval env) := by rw [hact2]; split_ifs <;> simp [IsBool]
  have hAdv2 : act2.eval env = 0 ∨
      (act2.eval env = 1 ∧ ∃ a b, (proj h).pairs[r1.hash.eval env]? = some (a, b) ∧
        Lang.hashPair a b = r1.hash.eval env) := by
    by_cases h1 : act2.eval env = 1
    · right
      have hactAny1 : (activeVar + activeLookupContOk).eval env = 1 := by
        by_contra hne; simp only [hne, false_and, ↓reduceIte] at hact2; exact one_ne_zero (h1.symm.trans hact2)
      have hok21 : ok2.eval env = 1 := by
        by_contra hne; simp only [hne, and_false, ↓reduceIte] at hact2; exact one_ne_zero (h1.symm.trans hact2)
      have hneed21 : need2.eval env = 1 := by
        by_contra hne; simp [hne] at hok2; exact one_ne_zero (hok21.symm.trans hok2)
      have hc21 : c2.eval env = 1 := by
        by_contra hne; simp [hne] at hok2; exact one_ne_zero (hok21.symm.trans hok2)
      have hok11 : ok1.eval env = 1 := by
        by_contra hne; simp [hne] at hneed2; exact one_ne_zero (hneed21.symm.trans hneed2)
      have hneed11 : need1.eval env = 1 := by
        by_contra hne; simp [hne] at hok1; exact one_ne_zero (hok11.symm.trans hok1)
      have hc11 : c1.eval env = 1 := by
        by_contra hne; simp [hne] at hok1; exact one_ne_zero (hok11.symm.trans hok1)
      have hc01 : c0.eval env = 1 := by
        by_contra hne; simp [hne] at hneed1; exact one_ne_zero (hneed11.symm.trans hneed1)
      have hact01 : act0.eval env = 1 := by simp [hact0, hactAny1, hc01]
      have hact11 : act1.eval env = 1 := by simp [hact1, hactAny1, hok11]
      cases hE0 : st.env with
      | nil =>
        rw [henvTag, hE0] at hc0
        simp [Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons] at hc0
        exact absurd (hc01.symm.trans hc0) one_ne_zero
      | cons a0 rest0 =>
        have hr0 := (hp0Out _ _ hact01 (by rw [henvHash, hE0]; exact hstore.1 0 a0 rest0 (by omega) (by simp [hE0]))).2
        cases hE1 : rest0 with
        | nil =>
          have htag : r0.tag.eval env = Tag.envEmpty := by
            simpa [hE1, Lang.encodeEnv, envEmptyPtr] using congrArg Ptr.tag hr0
          rw [htag] at hc1; simp [tag_envEmpty_ne_envCons] at hc1
          exact absurd (hc11.symm.trans hc1) one_ne_zero
        | cons a1 rest1 =>
          have hhash0 : r0.hash.eval env = (Lang.encodeEnv (a1 :: rest1)).hash := by
            simpa [hE1] using congrArg Ptr.hash hr0
          have hr1 := (hp1Out _ _ hact11 (by rw [hhash0]; exact hstore.1 1 a1 rest1 (by omega) (by simp [hE0, hE1]))).2
          cases hE2 : rest1 with
          | nil =>
            have htag : r1.tag.eval env = Tag.envEmpty := by
              simpa [hE2, Lang.encodeEnv, envEmptyPtr] using congrArg Ptr.tag hr1
            rw [htag] at hc2; simp [tag_envEmpty_ne_envCons] at hc2
            exact absurd (hc21.symm.trans hc2) one_ne_zero
          | cons a2 rest2 =>
            have hhash1 : r1.hash.eval env = (Lang.encodeEnv (a2 :: rest2)).hash := by
              simpa [hE2] using congrArg Ptr.hash hr1
            refine ⟨h1, Lang.encodeVal a2, Lang.encodeEnv rest2, ?_, ?_⟩
            · rw [hhash1]; exact hstore.1 2 a2 rest2 (by omega) (by simp [hE0, hE1, hE2])
            · rw [hhash1]; rfl
    · exact Or.inl (hact2B.resolve_right h1)
  refine bind_condUnconsHash_honest (P := P) proj hh hAdv2 fun ⟨v2, r2⟩ _ hp2Out hh => ?_
  -- Hop 3
  refine bind_honest_constraints_step (P := P) (x := (r2.tag, .const Tag.envCons))
    (isEqual_verified.implements (F := VestaFp) (H := H)) hh trivial trivial fun c3 _ hc3 hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hc3
  have hc3B : IsBool (c3.eval env) := by rw [hc3]; split_ifs <;> simp [IsBool]
  refine bind_honest_constraints_step (P := P) (x := (ok2, 1 - is2))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hok2B, by simpa [Lin.eval_sub, Lin.eval_one] using isBool_one_sub_var his2B⟩
    trivial fun need3 _ hneed3 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] at hneed3
  have hneed3B : IsBool (need3.eval env) := by rw [hneed3]; split_ifs <;> simp [IsBool]
  refine bind_honest_constraints_step (P := P) (x := (need3, c3))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hneed3B, hc3B⟩ trivial fun ok3 _ hok3 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hok3
  have hok3B : IsBool (ok3.eval env) := by rw [hok3]; split_ifs <;> simp [IsBool]
  refine bind_honest_constraints_step (P := P) (x := (activeVar + activeLookupContOk, ok3))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hactAnyB, hok3B⟩ trivial
    fun act3 _ hact3 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hact3
  have hact3B : IsBool (act3.eval env) := by rw [hact3]; split_ifs <;> simp [IsBool]
  have hAdv3 : act3.eval env = 0 ∨
      (act3.eval env = 1 ∧ ∃ a b, (proj h).pairs[r2.hash.eval env]? = some (a, b) ∧
        Lang.hashPair a b = r2.hash.eval env) := by
    by_cases h1 : act3.eval env = 1
    · right
      have hactAny1 : (activeVar + activeLookupContOk).eval env = 1 := by
        by_contra hne; simp only [hne, false_and, ↓reduceIte] at hact3; exact one_ne_zero (h1.symm.trans hact3)
      have hok31 : ok3.eval env = 1 := by
        by_contra hne; simp only [hne, and_false, ↓reduceIte] at hact3; exact one_ne_zero (h1.symm.trans hact3)
      have hneed31 : need3.eval env = 1 := by
        by_contra hne; simp [hne] at hok3; exact one_ne_zero (hok31.symm.trans hok3)
      have hc31 : c3.eval env = 1 := by
        by_contra hne; simp [hne] at hok3; exact one_ne_zero (hok31.symm.trans hok3)
      have hok21 : ok2.eval env = 1 := by
        by_contra hne; simp [hne] at hneed3; exact one_ne_zero (hneed31.symm.trans hneed3)
      have hneed21 : need2.eval env = 1 := by
        by_contra hne; simp [hne] at hok2; exact one_ne_zero (hok21.symm.trans hok2)
      have hc21 : c2.eval env = 1 := by
        by_contra hne; simp [hne] at hok2; exact one_ne_zero (hok21.symm.trans hok2)
      have hok11 : ok1.eval env = 1 := by
        by_contra hne; simp [hne] at hneed2; exact one_ne_zero (hneed21.symm.trans hneed2)
      have hneed11 : need1.eval env = 1 := by
        by_contra hne; simp [hne] at hok1; exact one_ne_zero (hok11.symm.trans hok1)
      have hc11 : c1.eval env = 1 := by
        by_contra hne; simp [hne] at hok1; exact one_ne_zero (hok11.symm.trans hok1)
      have hc01 : c0.eval env = 1 := by
        by_contra hne; simp [hne] at hneed1; exact one_ne_zero (hneed11.symm.trans hneed1)
      have hact01 : act0.eval env = 1 := by simp [hact0, hactAny1, hc01]
      have hact11 : act1.eval env = 1 := by simp [hact1, hactAny1, hok11]
      have hact21 : act2.eval env = 1 := by simp [hact2, hactAny1, hok21]
      cases hE0 : st.env with
      | nil =>
        rw [henvTag, hE0] at hc0
        simp [Lang.encodeEnv, envEmptyPtr, tag_envEmpty_ne_envCons] at hc0
        exact absurd (hc01.symm.trans hc0) one_ne_zero
      | cons a0 rest0 =>
        have hr0 := (hp0Out _ _ hact01 (by rw [henvHash, hE0]; exact hstore.1 0 a0 rest0 (by omega) (by simp [hE0]))).2
        cases hE1 : rest0 with
        | nil =>
          have htag : r0.tag.eval env = Tag.envEmpty := by
            simpa [hE1, Lang.encodeEnv, envEmptyPtr] using congrArg Ptr.tag hr0
          rw [htag] at hc1; simp [tag_envEmpty_ne_envCons] at hc1
          exact absurd (hc11.symm.trans hc1) one_ne_zero
        | cons a1 rest1 =>
          have hhash0 : r0.hash.eval env = (Lang.encodeEnv (a1 :: rest1)).hash := by
            simpa [hE1] using congrArg Ptr.hash hr0
          have hr1 := (hp1Out _ _ hact11 (by rw [hhash0]; exact hstore.1 1 a1 rest1 (by omega) (by simp [hE0, hE1]))).2
          cases hE2 : rest1 with
          | nil =>
            have htag : r1.tag.eval env = Tag.envEmpty := by
              simpa [hE2, Lang.encodeEnv, envEmptyPtr] using congrArg Ptr.tag hr1
            rw [htag] at hc2; simp [tag_envEmpty_ne_envCons] at hc2
            exact absurd (hc21.symm.trans hc2) one_ne_zero
          | cons a2 rest2 =>
            have hhash1 : r1.hash.eval env = (Lang.encodeEnv (a2 :: rest2)).hash := by
              simpa [hE2] using congrArg Ptr.hash hr1
            have hr2 := (hp2Out _ _ hact21 (by rw [hhash1]; exact hstore.1 2 a2 rest2 (by omega) (by simp [hE0, hE1, hE2]))).2
            cases hE3 : rest2 with
            | nil =>
              have htag : r2.tag.eval env = Tag.envEmpty := by
                simpa [hE3, Lang.encodeEnv, envEmptyPtr] using congrArg Ptr.tag hr2
              rw [htag] at hc3; simp [tag_envEmpty_ne_envCons] at hc3
              exact absurd (hc31.symm.trans hc3) one_ne_zero
            | cons a3 rest3 =>
              have hhash2 : r2.hash.eval env = (Lang.encodeEnv (a3 :: rest3)).hash := by
                simpa [hE3] using congrArg Ptr.hash hr2
              refine ⟨h1, Lang.encodeVal a3, Lang.encodeEnv rest3, ?_, ?_⟩
              · rw [hhash2]; exact hstore.1 3 a3 rest3 (by omega) (by simp [hE0, hE1, hE2, hE3])
              · rw [hhash2]; rfl
    · exact Or.inl (hact3B.resolve_right h1)
  refine bind_condUnconsHash_honest (P := P) proj hh hAdv3 fun ⟨v3, r3⟩ _ hp3Out hh => ?_
  -- Validity
  refine bind_honest_constraints_step (P := P) (x := (is0, c0))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨his0B, hc0B⟩ trivial fun ok0 _ hok0 hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (is1, ok1))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨his1B, hok1B⟩ trivial fun ok1Hit _ hok1Hit hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (is2, ok2))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨his2B, hok2B⟩ trivial fun ok2Hit _ hok2Hit hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hok0 hok1Hit hok2Hit
  have hvarOkB : IsBool ((ok0 + ok1Hit + ok2Hit + ok3).eval env) := by
    simp only [Lin.eval_add, hok0, hok1Hit, hok2Hit, hok3, hneed3, hok2, hneed2, hok1, hneed1,
      his0, his1, his2]
    exact varOk_isBool _ _ _ _ _ hc0B hc1B hc2B hc3B
  refine bind_honest_constraints_step (P := P) (x := (contIsLookup, ok0 + ok1Hit + ok2Hit + ok3))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hcontIsLookupB, hvarOkB⟩ trivial
    fun lookupOk _ hlookupOk hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hlookupOk
  have hlookupOkB : IsBool (lookupOk.eval env) := by rw [hlookupOk]; split_ifs <;> simp [IsBool]
  refine bind_honest_constraints_step (P := P) (x := (activeLookup, lookupOk))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hactBool.2, hlookupOkB⟩ trivial
    fun activeLookupOk _ hactiveLookupOk hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveLookupOk
  have hactiveLookupOkB : IsBool (activeLookupOk.eval env) := by
    rw [hactiveLookupOk]; split_ifs <;> simp [IsBool]
  refine bind_honest_constraints_step (P := P) (x := (activeLookupOk, is0 + is1 + is2 + is3))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hactiveLookupOkB, hisLt4B⟩ trivial
    fun activeLkCont _ hactiveLkCont hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveLkCont
  have hactiveLkContB : IsBool (activeLkCont.eval env) := by
    rw [hactiveLkCont]; split_ifs <;> simp [IsBool]
  have hContAdv : activeLkCont.eval env = 0 ∨
      (activeLkCont.eval env = 1 ∧
        ∃ a b, (proj h).pairs[cont.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = cont.hash.eval env) := by
    by_cases h1 : activeLkCont.eval env = 1
    · right
      have hactLkOk1 : activeLookupOk.eval env = 1 := by
        by_contra hne; simp [hne] at hactiveLkCont; exact one_ne_zero (h1.symm.trans hactiveLkCont)
      have hlkOk1 : lookupOk.eval env = 1 := by
        by_contra hne; simp [hne] at hactiveLookupOk; exact one_ne_zero (hactLkOk1.symm.trans hactiveLookupOk)
      have hcont1 : contIsLookup.eval env = 1 := by
        by_contra hne; simp [hne] at hlookupOk; exact one_ne_zero (hlkOk1.symm.trans hlookupOk)
      have hcontTagEq : cont.tag.eval env = Tag.lookupCont := by
        by_contra hne; simp [hne] at hcontIsLookup; exact one_ne_zero (hcont1.symm.trans hcontIsLookup)
      have hkEq : Lang.encodeCont st.cont = ⟨Tag.lookupCont, (Lang.encodeCont st.cont).hash⟩ := by
        cases h' : Lang.encodeCont st.cont with
        | mk t hh' =>
          rw [h'] at hcontTag; simp only at hcontTag; rw [← hcontTag, hcontTagEq]
      obtain ⟨savedEnv, origCont, hkLk, _⟩ := encodeCont_eq_lookup hkEq
      refine ⟨h1, Lang.encodeEnv savedEnv, Lang.encodeCont origCont, ?_, ?_⟩
      · rw [hcontHash, hkLk]; exact hstore.2 savedEnv origCont hkLk
      · rw [hcontHash, hkLk]; rfl
    · exact Or.inl (hactiveLkContB.resolve_right h1)
  refine bind_condUnconsOrHash_honest (P := P) proj hh hactiveLkContB hContAdv
    fun ⟨savedEnv, origCont, lkContH⟩ _ hsavedOrigOut hlkContH hh => ?_
  refine bind_honest_constraints_step (P := P)
    (x := [(is0, v0), (is1, v1), (is2, v2), (is3, v3)])
    (caseSelectPtr_implements (H := H)) hh trivial trivial fun foundVal _ hfoundVal hh => ?_
  -- Extract exact (collision-free) 4-hop resolution whenever `activeAny = 1`
  have h4hop : ∀ (idx : Nat), idx < Pasta.q → ctrl.hash.eval env = VestaFp.ofNat idx →
      (activeVar + activeLookupContOk).eval env = 1 →
      FourHopResult idx st.env
        (is0.eval env + is1.eval env + is2.eval env + is3.eval env)
        (ok0.eval env + ok1Hit.eval env + ok2Hit.eval env + ok3.eval env)
        (evalShape (In := Ptr) env foundVal) (evalShape (In := Ptr) env r3) := by
    intro idx hlt hx hactAny1
    have hfoundVal' : evalShape (In := Ptr) env foundVal =
        weightedSumPtr [(is0.eval env, evalShape (In := Ptr) env v0),
          (is1.eval env, evalShape (In := Ptr) env v1),
          (is2.eval env, evalShape (In := Ptr) env v2),
          (is3.eval env, evalShape (In := Ptr) env v3)] := by
      simpa [caseSelectPtrSpec, evalShape, Shape.map, List.map_cons, List.map_nil] using hfoundVal
    have hres := fourHop_resolve (Bad := False) hlt st.env
      (v0 := evalShape (In := Ptr) env v0) (r0 := evalShape (In := Ptr) env r0)
      (v1 := evalShape (In := Ptr) env v1) (r1 := evalShape (In := Ptr) env r1)
      (v2 := evalShape (In := Ptr) env v2) (r2 := evalShape (In := Ptr) env r2)
      (v3 := evalShape (In := Ptr) env v3) (r3 := evalShape (In := Ptr) env r3)
      (foundVal := evalShape (In := Ptr) env foundVal)
      hfoundVal'
      (by simpa [hx] using his0) (by simpa [hx] using his1)
      (by simpa [hx] using his2) (by simpa [hx] using his3)
      (by simpa [henvTag] using hc0) hc1 hc2 hc3
      (by convert hneed1) (by convert hok1) (by convert hneed2) (by convert hok2)
      (by convert hneed3) (by convert hok3) (by convert hok0) (by convert hok1Hit)
      (by convert hok2Hit)
      (fun h0 v vs hs => Or.inl (hp0Out _ _ (by simp [hact0, hactAny1, h0])
        (by rw [henvHash, hs]; exact hstore.1 0 v vs (by omega) (by simp [hs]))))
      (fun h1 v vs hdrop hr => by
        have hhash : r0.hash.eval env = (Lang.encodeEnv (v :: vs)).hash := congrArg Ptr.hash hr
        exact Or.inl (hp1Out _ _ (by simp [hact1, hactAny1, h1])
          (by rw [hhash]; exact hstore.1 1 v vs (by omega) hdrop)))
      (fun h2 v vs hdrop hr => by
        have hhash : r1.hash.eval env = (Lang.encodeEnv (v :: vs)).hash := congrArg Ptr.hash hr
        exact Or.inl (hp2Out _ _ (by simp [hact2, hactAny1, h2])
          (by rw [hhash]; exact hstore.1 2 v vs (by omega) hdrop)))
      (fun h3 v vs hdrop hr => by
        have hhash : r2.hash.eval env = (Lang.encodeEnv (v :: vs)).hash := congrArg Ptr.hash hr
        exact Or.inl (hp3Out _ _ (by simp [hact3, hactAny1, h3])
          (by rw [hhash]; exact hstore.1 3 v vs (by omega) hdrop)))
    exact hres.resolve_left not_false
  -- AUD-26 value-tag check on foundVal
  refine bind_honest_constraints_step (P := P) (x := (activeVar, ok0 + ok1Hit + ok2Hit + ok3))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hactBool.1, hvarOkB⟩ trivial
    fun activeVarOk _ hactiveVarOk hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveVarOk
  have hactVarOkB : IsBool (activeVarOk.eval env) := by rw [hactiveVarOk]; split_ifs <;> simp [IsBool]
  have hactDisjVL : ¬ (activeVarOk.eval env = 1 ∧ activeLookupOk.eval env = 1) := by
    intro ⟨hv1, hl1⟩
    have hv1' : activeVar.eval env = 1 := by
      rw [hactiveVarOk] at hv1; split_ifs at hv1 with hc'; exact hc'.1; exact absurd hv1 zero_ne_one
    have hl1' : activeLookup.eval env = 1 := by
      rw [hactiveLookupOk] at hl1; split_ifs at hl1 with hc'; exact hc'.1; exact absurd hl1 zero_ne_one
    rcases hact with ⟨_, hlk0, _⟩ | ⟨hvar0, _, _⟩
    · exact absurd (hlk0.symm.trans hl1') zero_ne_one
    · exact absurd (hvar0.symm.trans hv1') zero_ne_one
  have hactOkSumB : IsBool ((activeVarOk + activeLookupOk).eval env) := by
    rw [Lin.eval_add]; exact isBool_add_of_disjoint hactVarOkB hactiveLookupOkB hactDisjVL
  refine bind_honest_constraints_step (P := P) (x := (activeVarOk + activeLookupOk, is0 + is1 + is2 + is3))
    (boolAnd_implements (F := VestaFp) (H := H)) hh ⟨hactOkSumB, hisLt4B⟩ trivial
    fun activeVarFound _ hactiveVarFound hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveVarFound
  have hactFoundB : IsBool (activeVarFound.eval env) := by rw [hactiveVarFound]; split_ifs <;> simp [IsBool]
  have hFoundValTag : activeVarFound.eval env = 1 → (foundVal.tag.eval env).toNat < 8 := by
    intro hf1
    have ⟨hsum1, hlt4_1⟩ : (activeVarOk + activeLookupOk).eval env = 1 ∧
        (is0 + is1 + is2 + is3).eval env = 1 := by
      rw [hactiveVarFound] at hf1; split_ifs at hf1 with hc'; exact hc'; exact absurd hf1 zero_ne_one
    simp only [Lin.eval_add] at hsum1 hlt4_1
    have hfound_val : ∀ (idx : Nat), idx < Pasta.q → ctrl.hash.eval env = VestaFp.ofNat idx →
        (activeVar + activeLookupContOk).eval env = 1 →
        ok0.eval env + ok1Hit.eval env + ok2Hit.eval env + ok3.eval env = 1 →
        (foundVal.tag.eval env).toNat < 8 := by
      intro idx hlt hx hactAny1 hok1'
      have hres := h4hop idx hlt hx hactAny1
      simp only [FourHopResult] at hres
      revert hres
      match idx, st.env with
      | 0, a0 :: _ =>
        intro hres
        have hfv : evalShape (In := Ptr) env foundVal = Lang.encodeVal a0 := hres.2.2
        rw [show foundVal.tag.eval env = (evalShape (In := Ptr) env foundVal).tag from rfl, hfv]
        exact (encodeVal_wellFormedVal a0).1
      | 1, _ :: a1 :: _ =>
        intro hres
        have hfv : evalShape (In := Ptr) env foundVal = Lang.encodeVal a1 := hres.2.2
        rw [show foundVal.tag.eval env = (evalShape (In := Ptr) env foundVal).tag from rfl, hfv]
        exact (encodeVal_wellFormedVal a1).1
      | 2, _ :: _ :: a2 :: _ =>
        intro hres
        have hfv : evalShape (In := Ptr) env foundVal = Lang.encodeVal a2 := hres.2.2
        rw [show foundVal.tag.eval env = (evalShape (In := Ptr) env foundVal).tag from rfl, hfv]
        exact (encodeVal_wellFormedVal a2).1
      | 3, _ :: _ :: _ :: a3 :: _ =>
        intro hres
        have hfv : evalShape (In := Ptr) env foundVal = Lang.encodeVal a3 := hres.2.2
        rw [show foundVal.tag.eval env = (evalShape (In := Ptr) env foundVal).tag from rfl, hfv]
        exact (encodeVal_wellFormedVal a3).1
      | _ + 4, _ :: _ :: _ :: _ :: _ =>
        intro hres; exact absurd (hres.1.symm.trans hlt4_1) zero_ne_one
      | 0, [] | 1, [] | 1, [_] | 2, [] | 2, [_] | 2, [_, _]
      | 3, [] | 3, [_] | 3, [_, _] | 3, [_, _, _]
      | _ + 4, [] | _ + 4, [_] | _ + 4, [_, _] | _ + 4, [_, _, _] =>
        intro hres; exact absurd (hres.symm.trans hok1') zero_ne_one
    rcases (isBool_eq_one_add_of_disjoint hactVarOkB hactiveLookupOkB hactDisjVL).mp hsum1 with hv1 | hl1
    · have ⟨hvar1, hok1'⟩ : activeVar.eval env = 1 ∧ (ok0 + ok1Hit + ok2Hit + ok3).eval env = 1 := by
        rw [hactiveVarOk] at hv1; split_ifs at hv1 with hc'; exact hc'; exact absurd hv1 zero_ne_one
      rcases hact with ⟨_, hlk0, htagVar⟩ | ⟨hvar0, _, _⟩
      · have hne_lk : (Lang.encodeControl st.control).tag ≠ Tag.lookupCtrl := by
          rw [htagVar]; intro h'; have := congrArg VestaFp.toNat h'; simp at this
        obtain ⟨e, he⟩ := encodeControl_eq_expr_of_ne_lookup hne_lk
        have he_eq : Lang.encodeExpr e = ⟨Tag.var, (Lang.encodeExpr e).hash⟩ := by
          cases h' : Lang.encodeExpr e; rw [he] at htagVar; simp [Lang.encodeControl, h'] at htagVar; subst htagVar; rfl
        obtain ⟨idx, rfl, _⟩ := encodeExpr_eq_var he_eq
        have hidx_lt : idx < Pasta.q := by simpa [State.WellFormed, Control.WellFormed, Lang.Expr.WellFormed, he] using hwf.1
        have hx : ctrl.hash.eval env = VestaFp.ofNat idx := by simpa [he, Lang.encodeControl, Lang.encodeExpr] using hctrlHash
        have hactAny1 : (activeVar + activeLookupContOk).eval env = 1 := by
          simp [Lin.eval_add, hvar1, hactLkContOk, hlk0]
        exact hfound_val idx hidx_lt hx hactAny1 (by simpa [Lin.eval_add] using hok1')
      · exact absurd (hvar0.symm.trans hvar1) zero_ne_one
    · have ⟨hlk1, hlkOk1⟩ : activeLookup.eval env = 1 ∧ lookupOk.eval env = 1 := by
        rw [hactiveLookupOk] at hl1; split_ifs at hl1 with hc'; exact hc'; exact absurd hl1 zero_ne_one
      have ⟨hcont1, hok1'⟩ : contIsLookup.eval env = 1 ∧ (ok0 + ok1Hit + ok2Hit + ok3).eval env = 1 := by
        rw [hlookupOk] at hlkOk1; split_ifs at hlkOk1 with hc'; exact hc'; exact absurd hlkOk1 zero_ne_one
      rcases hact with ⟨_, hlk0, _⟩ | ⟨hvar0, _, htagLk⟩
      · exact absurd (hlk0.symm.trans hlk1) zero_ne_one
      · have hctrl_eq : Lang.encodeControl st.control = ⟨Tag.lookupCtrl, (Lang.encodeControl st.control).hash⟩ := by
          cases h' : Lang.encodeControl st.control; rw [h'] at htagLk; simp at htagLk; subst htagLk; rfl
        obtain ⟨idx, hctrlLk, _⟩ := encodeControl_eq_lookup hctrl_eq
        have hidx_lt : idx < Pasta.q := by simpa [State.WellFormed, Control.WellFormed, hctrlLk] using hwf.1
        have hx : ctrl.hash.eval env = VestaFp.ofNat idx := by simpa [hctrlLk, Lang.encodeControl] using hctrlHash
        have hactAny1 : (activeVar + activeLookupContOk).eval env = 1 := by
          simp [Lin.eval_add, hvar0, hactLkContOk, hlk1, hcont1]
        exact hfound_val idx hidx_lt hx hactAny1 (by simpa [Lin.eval_add] using hok1')
  refine bind_honest_constraints_step (P := P) (x := (activeVarFound, foundVal.tag))
    (condAssertValTag_implements (F := VestaFp) (H := H) vestaFp_mod_ge_3) hh hactFoundB
    hFoundValTag fun _ _ _ hh => ?_
  refine bind_honest_constraints_step (P := P)
    (x := (is0 + is1 + is2 + is3, foundVal, _))
    (selectPtr_implements (H := H)) hh hisLt4B trivial fun varCtrl _ hvarCtrl hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (is0 + is1 + is2 + is3, envPtr, r3))
    (selectPtr_implements (H := H)) hh hisLt4B trivial fun varEnv _ hvarEnv hh => ?_
  refine bind_honest_constraints_step (P := P)
    (x := (is0 + is1 + is2 + is3, cont, ⟨.const Tag.lookupCont, lkContH⟩))
    (selectPtr_implements (H := H)) hh hisLt4B trivial fun varCont _ hvarCont hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (is0 + is1 + is2 + is3, savedEnv, r3))
    (selectPtr_implements (H := H)) hh hisLt4B trivial fun lkEnv _ hlkEnv hh => ?_
  refine bind_honest_constraints_step (P := P) (x := (is0 + is1 + is2 + is3, origCont, cont))
    (selectPtr_implements (H := H)) hh hisLt4B trivial fun lkCont _ hlkCont _ => ?_
  refine ⟨by simp [Circuit.ops_pure, constraintsHold_nil], ?_⟩
  simp only [caseSelectPtrSpec, selectPtrSpec, evalShape, Shape.map, List.map_cons, List.map_nil,
    Lin.eval_add, Lin.eval_const, Lin.eval_sub]
    at hfoundVal hvarCtrl hvarEnv hvarCont hlkEnv hlkCont
  simp only [P, Circuit.output_pure, evalShape_both, evalShape_stepOut, evalShape_ptr, Lin.eval_add,
    Lin.eval_sub, Lin.eval_one]
  cases st with
  | mk sCtrl sEnv sCont =>
    simp only at hwf hcont_ne hctrl henv hcont hact hstore hctrlHash henvTag henvHash hcontTag hcontHash h4hop
    rcases hact with ⟨hvar1, hlk0, htagVar⟩ | ⟨hvar0, hlk1, htagLk⟩
    · -- Rule 3: `Tag.var`
      have hne_lk : (Lang.encodeControl sCtrl).tag ≠ Tag.lookupCtrl := by
        rw [htagVar]; intro h'; have := congrArg VestaFp.toNat h'; simp at this
      obtain ⟨e, rfl⟩ := encodeControl_eq_expr_of_ne_lookup hne_lk
      have he_eq : Lang.encodeExpr e = ⟨Tag.var, (Lang.encodeExpr e).hash⟩ := by
        cases h' : Lang.encodeExpr e with
        | mk t hh' =>
          simp only [Lang.encodeControl, h'] at htagVar
          subst htagVar; rfl
      obtain ⟨idx, rfl, _⟩ := encodeExpr_eq_var he_eq
      have hidx_lt : idx < Pasta.q := hwf.1
      have hactAny1 : (activeVar + activeLookupContOk).eval env = 1 := by
        simp [Lin.eval_add, hactLkContOk, hvar1, hlk0]
      have hx : ctrl.hash.eval env = VestaFp.ofNat idx := by
        simpa [Lang.encodeControl, Lang.encodeExpr] using hctrlHash
      simp only [hvar1, ↓reduceIte]
      have hres := h4hop idx hidx_lt hx hactAny1
      have hvarHit : ∀ v,
          (is0.eval env + is1.eval env + is2.eval env + is3.eval env) = 1 →
          (ok0.eval env + ok1Hit.eval env + ok2Hit.eval env + ok3.eval env) = 1 →
          evalShape (In := Ptr) env foundVal = Lang.encodeVal v →
          stepOutMatchesState
            ⟨evalShape (In := Ptr) env varCtrl, evalShape (In := Ptr) env varEnv,
              evalShape (In := Ptr) env varCont,
              1 - (ok0.eval env + ok1Hit.eval env + ok2Hit.eval env + ok3.eval env)⟩
            ⟨.expr (.val v), sEnv, sCont⟩ := by
        intro v hlt1 hok1' hf
        refine ⟨by simp [hok1', IsBool], ?_⟩
        simp only [hok1', sub_self, zero_ne_one, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · simpa [hvarCtrl, hlt1, evalShape_ptr, Lang.encodeControl, Lang.encodeExpr] using hf
        · simpa [hvarEnv, hlt1, evalShape_ptr] using henv
        · simpa [hvarCont, hlt1, evalShape_ptr] using hcont
      have hvarErr :
          (ok0.eval env + ok1Hit.eval env + ok2Hit.eval env + ok3.eval env) = 0 →
          stepOutMatchesState
            ⟨evalShape (In := Ptr) env varCtrl, evalShape (In := Ptr) env varEnv,
              evalShape (In := Ptr) env varCont,
              1 - (ok0.eval env + ok1Hit.eval env + ok2Hit.eval env + ok3.eval env)⟩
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
        have halc0 : activeLkCont.eval env = 0 := by
          simp [hactiveLkCont, hactiveLookupOk, hlk0]
        refine ⟨_, rfl, by simp [hok1', IsBool], ?_⟩
        simp only [hok1', sub_self, zero_ne_one, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · rw [hvarCtrl, hlt0]
          simp only [zero_ne_one, ↓reduceIte, hx, Lang.encodeControl, vestaFp_ofNat_add4_sub_four]
        · simpa [hvarEnv, hlt0, evalShape_ptr] using hr3
        · rw [hvarCont, hlt0]
          simp only [zero_ne_one, ↓reduceIte, hlkContH halc0, Lang.encodeCont, henv, hcont]
      | 0, [] | 1, [] | 1, [_] | 2, [] | 2, [_] | 2, [_, _]
      | 3, [] | 3, [_] | 3, [_, _] | 3, [_, _, _]
      | _ + 4, [] | _ + 4, [_] | _ + 4, [_, _] | _ + 4, [_, _, _] =>
        exact ⟨_, rfl, hvarErr hres⟩
    · -- Rule 4: `Tag.lookupCtrl`
      have hctrl_eq : Lang.encodeControl sCtrl = ⟨Tag.lookupCtrl, (Lang.encodeControl sCtrl).hash⟩ := by
        cases h' : Lang.encodeControl sCtrl with
        | mk t hh' =>
          rw [h'] at htagLk; simp only at htagLk; subst htagLk; rfl
      obtain ⟨idx, rfl, _⟩ := encodeControl_eq_lookup hctrl_eq
      have hidx_lt : idx < Pasta.q := hwf.1
      have hx : ctrl.hash.eval env = VestaFp.ofNat idx := by
        simpa [Lang.encodeControl] using hctrlHash
      simp only [hvar0, zero_ne_one, ↓reduceIte]
      by_cases hkLk : ∃ savedEnv origCont, sCont = .lookup savedEnv origCont
      · obtain ⟨savedEnv, origCont, rfl⟩ := hkLk
        have hcont1 : contIsLookup.eval env = 1 := by
          rw [hcontIsLookup, hcontTag]; simp [Lang.encodeCont]
        have hactAny1 : (activeVar + activeLookupContOk).eval env = 1 := by
          simp [Lin.eval_add, hactLkContOk, hvar0, hlk1, hcont1]
        have hres := h4hop idx hidx_lt hx hactAny1
        have hlkHit : ∀ v,
            (is0.eval env + is1.eval env + is2.eval env + is3.eval env) = 1 →
            (ok0.eval env + ok1Hit.eval env + ok2Hit.eval env + ok3.eval env) = 1 →
            evalShape (In := Ptr) env foundVal = Lang.encodeVal v →
            stepOutMatchesState
              ⟨evalShape (In := Ptr) env varCtrl, evalShape (In := Ptr) env lkEnv,
                evalShape (In := Ptr) env lkCont, 1 - lookupOk.eval env⟩
              ⟨.expr (.val v), savedEnv, origCont⟩ := by
          intro v hlt1 hok1' hf
          have hlkOk1 : lookupOk.eval env = 1 := by simp [hlookupOk, hcont1, Lin.eval_add, hok1']
          have halc1 : activeLkCont.eval env = 1 := by
            simp [hactiveLkCont, hactiveLookupOk, hlk1, hlkOk1, Lin.eval_add, hlt1]
          have hpreCont : (proj h).pairs[cont.hash.eval env]? =
              some (Lang.encodeEnv savedEnv, Lang.encodeCont origCont) := by
            rw [hcontHash]; exact hstore.2 savedEnv origCont rfl
          have ⟨hsaved_eq, horig_eq⟩ := hsavedOrigOut _ _ halc1 hpreCont
          refine ⟨by simp [hlkOk1, IsBool], ?_⟩
          simp only [hlkOk1, sub_self, zero_ne_one, ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · simpa [hvarCtrl, hlt1, evalShape_ptr, Lang.encodeControl, Lang.encodeExpr] using hf
          · simpa [hlkEnv, hlt1, evalShape_ptr] using hsaved_eq
          · simpa [hlkCont, hlt1, evalShape_ptr] using horig_eq
        have hlkErr :
            (ok0.eval env + ok1Hit.eval env + ok2Hit.eval env + ok3.eval env) = 0 →
            stepOutMatchesState
              ⟨evalShape (In := Ptr) env varCtrl, evalShape (In := Ptr) env lkEnv,
                evalShape (In := Ptr) env lkCont, 1 - lookupOk.eval env⟩
              Lang.State.errorState := by
          intro hok0'
          have hlkOk0 : lookupOk.eval env = 0 := by simp [hlookupOk, Lin.eval_add, hok0']
          simp [stepOutMatchesState, hlkOk0, IsBool]
        rw [cek_step_lookup co idx sEnv (.lookup savedEnv origCont) hcont_ne]
        simp only [FourHopResult] at hres
        match idx, sEnv with
        | 0, a0 :: _ => exact ⟨_, rfl, hlkHit a0 hres.1 hres.2.1 hres.2.2⟩
        | 1, _ :: a1 :: _ => exact ⟨_, rfl, hlkHit a1 hres.1 hres.2.1 hres.2.2⟩
        | 2, _ :: _ :: a2 :: _ => exact ⟨_, rfl, hlkHit a2 hres.1 hres.2.1 hres.2.2⟩
        | 3, _ :: _ :: _ :: a3 :: _ => exact ⟨_, rfl, hlkHit a3 hres.1 hres.2.1 hres.2.2⟩
        | idx' + 4, _ :: _ :: _ :: _ :: rest4 =>
          have ⟨hlt0, hok1', hr3⟩ := hres
          have hlkOk1 : lookupOk.eval env = 1 := by simp [hlookupOk, hcont1, Lin.eval_add, hok1']
          refine ⟨_, rfl, by simp [hlkOk1, IsBool], ?_⟩
          simp only [hlkOk1, sub_self, zero_ne_one, ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · rw [hvarCtrl, hlt0]
            simp only [zero_ne_one, ↓reduceIte, hx, Lang.encodeControl, vestaFp_ofNat_add4_sub_four]
          · simpa [hlkEnv, hlt0, evalShape_ptr] using hr3
          · simpa [hlkCont, hlt0, evalShape_ptr] using hcont
        | 0, [] | 1, [] | 1, [_] | 2, [] | 2, [_] | 2, [_, _]
        | 3, [] | 3, [_] | 3, [_, _] | 3, [_, _, _]
        | _ + 4, [] | _ + 4, [_] | _ + 4, [_, _] | _ + 4, [_, _, _] =>
          exact ⟨_, rfl, hlkErr hres⟩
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
    (isEqual_causal (F := VestaFp) (H := H) n (cont.tag, .const Tag.lookupCont) ⟨hcont.1, trivial⟩)
    fun m1 contIsLookup h01 hcontIsLookup => ?_
  refine causal_bind_lin (Q := Qout)
    (isZero_causal (F := VestaFp) (H := H) m1 ctrl.hash (hctrl.2.mono (by omega)))
    fun m2 is0 h12 his0 => ?_
  refine causal_bind_lin (Q := Qout)
    (isEqual_causal (F := VestaFp) (H := H) m2 (ctrl.hash, .const (VestaFp.ofNat 1))
      ⟨hctrl.2.mono (by omega), trivial⟩)
    fun m3 is1 h23 his1 => ?_
  refine causal_bind_lin (Q := Qout)
    (isEqual_causal (F := VestaFp) (H := H) m3 (ctrl.hash, .const (VestaFp.ofNat 2))
      ⟨hctrl.2.mono (by omega), trivial⟩)
    fun m4 is2 h34 his2 => ?_
  refine causal_bind_lin (Q := Qout)
    (isEqual_causal (F := VestaFp) (H := H) m4 (ctrl.hash, .const (VestaFp.ofNat 3))
      ⟨hctrl.2.mono (by omega), trivial⟩)
    fun m5 is3 h45 his3 => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m5 (activeLookup, contIsLookup)
      ⟨hal.mono (by omega), hcontIsLookup.mono (by omega)⟩)
    fun m6 activeLookupContOk h56 hactLkContOk => ?_
  -- Hop 0
  refine causal_bind_lin (Q := Qout)
    (isEqual_causal (F := VestaFp) (H := H) m6 (envPtr.tag, .const Tag.envCons)
      ⟨henv.1.mono (by omega), trivial⟩)
    fun m7 c0 h67 hc0 => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m7 (activeVar + activeLookupContOk, c0)
      ⟨⟨hav.mono (by omega), hactLkContOk.mono (by omega)⟩, hc0⟩)
    fun m8 act0 h78 hact0 => ?_
  refine causal_bind_ptr_pair (Q := Qout)
    (condUnconsHash_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params m8
      (act0, envPtr.hash) ⟨hact0, henv.2.mono (by omega)⟩)
    fun m9 ⟨v0, r0⟩ h89 hp0 => ?_
  -- Hop 1
  refine causal_bind_lin (Q := Qout)
    (isEqual_causal (F := VestaFp) (H := H) m9 (r0.tag, .const Tag.envCons) ⟨hp0.2.1, trivial⟩)
    fun m10 c1 h910 hc1 => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m10 (c0, 1 - is0)
      ⟨hc0.mono (by omega), ⟨trivial, his0.mono (by omega)⟩⟩)
    fun m11 need1 h1011 hneed1 => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m11 (need1, c1) ⟨hneed1, hc1.mono (by omega)⟩)
    fun m12 ok1 h1112 hok1 => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m12 (activeVar + activeLookupContOk, ok1)
      ⟨⟨hav.mono (by omega), hactLkContOk.mono (by omega)⟩, hok1⟩)
    fun m13 act1 h1213 hact1 => ?_
  refine causal_bind_ptr_pair (Q := Qout)
    (condUnconsHash_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params m13
      (act1, r0.hash) ⟨hact1, hp0.2.2.mono (by omega)⟩)
    fun m14 ⟨v1, r1⟩ h1314 hp1 => ?_
  -- Hop 2
  refine causal_bind_lin (Q := Qout)
    (isEqual_causal (F := VestaFp) (H := H) m14 (r1.tag, .const Tag.envCons) ⟨hp1.2.1, trivial⟩)
    fun m15 c2 h1415 hc2 => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m15 (ok1, 1 - is1)
      ⟨hok1.mono (by omega), ⟨trivial, his1.mono (by omega)⟩⟩)
    fun m16 need2 h1516 hneed2 => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m16 (need2, c2) ⟨hneed2, hc2.mono (by omega)⟩)
    fun m17 ok2 h1617 hok2 => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m17 (activeVar + activeLookupContOk, ok2)
      ⟨⟨hav.mono (by omega), hactLkContOk.mono (by omega)⟩, hok2⟩)
    fun m18 act2 h1718 hact2 => ?_
  refine causal_bind_ptr_pair (Q := Qout)
    (condUnconsHash_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params m18
      (act2, r1.hash) ⟨hact2, hp1.2.2.mono (by omega)⟩)
    fun m19 ⟨v2, r2⟩ h1819 hp2 => ?_
  -- Hop 3
  refine causal_bind_lin (Q := Qout)
    (isEqual_causal (F := VestaFp) (H := H) m19 (r2.tag, .const Tag.envCons) ⟨hp2.2.1, trivial⟩)
    fun m20 c3 h1920 hc3 => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m20 (ok2, 1 - is2)
      ⟨hok2.mono (by omega), ⟨trivial, his2.mono (by omega)⟩⟩)
    fun m21 need3 h2021 hneed3 => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m21 (need3, c3) ⟨hneed3, hc3.mono (by omega)⟩)
    fun m22 ok3 h2122 hok3 => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m22 (activeVar + activeLookupContOk, ok3)
      ⟨⟨hav.mono (by omega), hactLkContOk.mono (by omega)⟩, hok3⟩)
    fun m23 act3 h2223 hact3 => ?_
  refine causal_bind_ptr_pair (Q := Qout)
    (condUnconsHash_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params m23
      (act3, r2.hash) ⟨hact3, hp2.2.2.mono (by omega)⟩)
    fun m24 ⟨v3, r3⟩ h2324 hp3 => ?_
  -- Validity
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m24 (is0, c0)
      ⟨his0.mono (by omega), hc0.mono (by omega)⟩)
    fun m25 ok0 h2425 hok0 => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m25 (is1, ok1)
      ⟨his1.mono (by omega), hok1.mono (by omega)⟩)
    fun m26 ok1Hit h2526 hok1Hit => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m26 (is2, ok2)
      ⟨his2.mono (by omega), hok2.mono (by omega)⟩)
    fun m27 ok2Hit h2627 hok2Hit => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m27 (contIsLookup, ok0 + ok1Hit + ok2Hit + ok3)
      ⟨hcontIsLookup.mono (by omega),
        ⟨⟨⟨hok0.mono (by omega), hok1Hit.mono (by omega)⟩, hok2Hit⟩, hok3.mono (by omega)⟩⟩)
    fun m28 lookupOk h2728 hlookupOk => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m28 (activeLookup, lookupOk)
      ⟨hal.mono (by omega), hlookupOk⟩)
    fun m29 activeLookupOk h2829 hactiveLookupOk => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m29 (activeLookupOk, is0 + is1 + is2 + is3)
      ⟨hactiveLookupOk,
        ⟨⟨⟨his0.mono (by omega), his1.mono (by omega)⟩, his2.mono (by omega)⟩, his3.mono (by omega)⟩⟩)
    fun m30 activeLkCont h2930 hactiveLkCont => ?_
  refine causal_bind (P := fun m (p : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) × Lin VestaFp) =>
      AllWires.all (T := Both Ptr (Both Ptr Single)) (Lin.auxBelow m) p) (Q := Qout)
    (condUnconsOrHash_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params m30
      (activeLkCont, cont.hash, envPtr, cont)
      ⟨hactiveLkCont, hcont.2.mono (by omega), ptr_auxBelow_mono henv (by omega),
        ptr_auxBelow_mono hcont (by omega)⟩)
    fun m31 ⟨savedEnv, origCont, lkContH⟩ h3031 hlkPool => ?_
  refine causal_bind_ptr (Q := Qout)
    (caseSelectPtr_causal (H := H) m31 [(is0, v0), (is1, v1), (is2, v2), (is3, v3)] (by
      simp only [allWires_listOf, allWires_both, allWires_single, allWires_ptr, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl | rfl)
      · exact ⟨his0.mono (by omega), hp0.1.1.mono (by omega), hp0.1.2.mono (by omega)⟩
      · exact ⟨his1.mono (by omega), hp1.1.1.mono (by omega), hp1.1.2.mono (by omega)⟩
      · exact ⟨his2.mono (by omega), hp2.1.1.mono (by omega), hp2.1.2.mono (by omega)⟩
      · exact ⟨his3.mono (by omega), hp3.1.1.mono (by omega), hp3.1.2.mono (by omega)⟩))
    fun m32 foundVal h3132 hfoundVal => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m32 (activeVar, ok0 + ok1Hit + ok2Hit + ok3)
      ⟨hav.mono (by omega),
        ⟨⟨⟨hok0.mono (by omega), hok1Hit.mono (by omega)⟩, hok2Hit.mono (by omega)⟩, hok3.mono (by omega)⟩⟩)
    fun m32a activeVarOk h32a hactiveVarOk => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := VestaFp) (H := H) m32a (activeVarOk + activeLookupOk, is0 + is1 + is2 + is3)
      ⟨⟨hactiveVarOk, hactiveLookupOk.mono (by omega)⟩,
        ⟨⟨⟨his0.mono (by omega), his1.mono (by omega)⟩, his2.mono (by omega)⟩, his3.mono (by omega)⟩⟩)
    fun m32b activeVarFound h32b hactiveVarFound => ?_
  refine causal_bind (P := fun _ _ => True) (Q := Qout)
    (condAssertValTag_causal (F := VestaFp) (H := H) m32b (activeVarFound, foundVal.tag)
      ⟨hactiveVarFound, hfoundVal.1.mono (by omega)⟩)
    fun m32c _ h32c _ => ?_
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m32c (is0 + is1 + is2 + is3, foundVal, _)
      ⟨⟨⟨⟨his0.mono (by omega), his1.mono (by omega)⟩, his2.mono (by omega)⟩, his3.mono (by omega)⟩,
        ptr_auxBelow_mono hfoundVal (by omega), ⟨trivial, ⟨hctrl.2.mono (by omega), trivial⟩⟩⟩)
    fun m33 varCtrl h3233 hvarCtrl => ?_
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m33 (is0 + is1 + is2 + is3, envPtr, r3)
      ⟨⟨⟨⟨his0.mono (by omega), his1.mono (by omega)⟩, his2.mono (by omega)⟩, his3.mono (by omega)⟩,
        ptr_auxBelow_mono henv (by omega), ptr_auxBelow_mono hp3.2 (by omega)⟩)
    fun m34 varEnv h3334 hvarEnv => ?_
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m34 (is0 + is1 + is2 + is3, cont, ⟨.const Tag.lookupCont, lkContH⟩)
      ⟨⟨⟨⟨his0.mono (by omega), his1.mono (by omega)⟩, his2.mono (by omega)⟩, his3.mono (by omega)⟩,
        ptr_auxBelow_mono hcont (by omega), ⟨trivial, hlkPool.2.2.mono (by omega)⟩⟩)
    fun m35 varCont h3435 hvarCont => ?_
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m35 (is0 + is1 + is2 + is3, savedEnv, r3)
      ⟨⟨⟨⟨his0.mono (by omega), his1.mono (by omega)⟩, his2.mono (by omega)⟩, his3.mono (by omega)⟩,
        ptr_auxBelow_mono hlkPool.1 (by omega), ptr_auxBelow_mono hp3.2 (by omega)⟩)
    fun m36 lkEnv h3536 hlkEnv => ?_
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m36 (is0 + is1 + is2 + is3, origCont, cont)
      ⟨⟨⟨⟨his0.mono (by omega), his1.mono (by omega)⟩, his2.mono (by omega)⟩, his3.mono (by omega)⟩,
        ptr_auxBelow_mono hlkPool.2.1 (by omega), ptr_auxBelow_mono hcont (by omega)⟩)
    fun m37 lkCont h3637 hlkCont => ?_
  refine ⟨by simp, ?_⟩
  simp only [Qout, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, allWires_both,
    allWires_stepOut, Lin.auxBelow_sub, Lin.auxBelow_one, Lin.auxBelow_add, true_and]
  exact ⟨⟨ptr_auxBelow_mono hvarCtrl (by omega), ptr_auxBelow_mono hvarEnv (by omega),
      ptr_auxBelow_mono hvarCont (by omega),
      ⟨⟨⟨hok0.mono (by omega), hok1Hit.mono (by omega)⟩, hok2Hit.mono (by omega)⟩,
        hok3.mono (by omega)⟩⟩,
    ⟨ptr_auxBelow_mono hvarCtrl (by omega), ptr_auxBelow_mono hlkEnv (by omega),
      hlkCont, hlookupOk.mono (by omega)⟩⟩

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
and `CompoundSelActive` matching `e`, then either a lane-1 Poseidon collision holds among the
explicit finite query list `stateQueries st ++ circuitPoseidonQueries env ((stepCompoundExpr ...).ops n)`
(`AUD-27`), or the matching `StepOut` has `isErr = 0` and matches `CEK.step? co st` (for any
commitment oracle `co`). -/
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
  have hqs0 : ∀ q ∈ circuitPoseidonQueries env
      ((stepCompoundExpr proj activeLam activeLetrec activeApp activeLet activeIf activeUnop
        activeBinop ctrl envPtr cont).ops n), q ∈ qs :=
    fun _ hq => List.mem_append_right _ hq
  have ⟨hSum1, hB_ali, hB_unop, hB_binop, hB_letrec⟩ := compoundSelActive_bools hsel
  dsimp only [stepCompoundExpr] at hc hqs0 ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let P : CompoundOuts (Lin VestaFp) → Prop := fun res =>
    HasLane1Collision qs ∨
      ∃ st', Lang.CEK.step? co st = some st' ∧
        (let out := compoundOutForExpr (evalShape (In := CompoundOuts) env res) e
         out.isErr = 0 ∧ stepOutMatchesState out st')
  -- Shared opening #1: ctrl
  refine bind_sound_step_q_self (P := P)
    (x := (activeLam + activeLetrec + activeApp + activeLet + activeIf + activeUnop + activeBinop, ctrl.hash))
    (condUnconsHash_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hc
    (fun q hq => hqs0 q (mem_circuitPoseidonQueries_scope hq)) trivial
    fun cPair m1 hcPairOut _ hcPairQs hcPair hc hqs => ?_
  have hcPairMem : pairPermInput (evalShape (In := Ptr) env cPair.1) (evalShape (In := Ptr) env cPair.2) ∈ qs := by
    have hm := condUnconsHash_query_mem proj n env
      (activeLam + activeLetrec + activeApp + activeLet + activeIf + activeUnop + activeBinop) ctrl.hash
    rw [← hcPairOut] at hm
    exact hcPairQs _ (by simpa [evalShape_both] using hm)
  -- Shared opening #2: binopExpr bArgs
  refine bind_sound_step_q_self (P := P) (x := (activeBinop, cPair.2))
    (condUnconsPair_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.pair) hc hqs trivial
    fun bArgsPair _ hbArgsOut _ hbArgsQs hbArgsPair hc _ => ?_
  have hbArgsMem : pairPermInput (evalShape (In := Ptr) env bArgsPair.1) (evalShape (In := Ptr) env bArgsPair.2) ∈ qs := by
    have hm := condUnconsPair_query_mem proj m1 env activeBinop Tag.pair cPair.2
    rw [← hbArgsOut] at hm
    exact hbArgsQs _ (by simpa [evalShape_both] using hm)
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
      · exact Or.inl (HasLane1Collision.of_two hcPairMem
          (List.mem_append_left _ (by simp [stateQueries, controlQueries, exprQueries])) hcol)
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
      · exact Or.inl (HasLane1Collision.of_two hcPairMem
          (List.mem_append_left _ (by simp [stateQueries, controlQueries, exprQueries])) hcol)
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
      · exact Or.inl (HasLane1Collision.of_two hcPairMem
          (List.mem_append_left _ (by simp [stateQueries, controlQueries, exprQueries])) hcol)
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
      · exact Or.inl (HasLane1Collision.of_two hcPairMem
          (List.mem_append_left _ (by simp [stateQueries, controlQueries, exprQueries])) hcol)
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
      · exact Or.inl (HasLane1Collision.of_two hcPairMem
          (List.mem_append_left _ (by simp [stateQueries, controlQueries, exprQueries])) hcol)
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
      · exact Or.inl (HasLane1Collision.of_two hcPairMem
          (List.mem_append_left _ (by simp [stateQueries, controlQueries, exprQueries])) hcol)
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
        · exact Or.inl (HasLane1Collision.of_two hbArgsMem
            (List.mem_append_left _ (by simp [stateQueries, controlQueries, exprQueries])) hcol)
      · exact Or.inl (HasLane1Collision.of_two hcPairMem
          (List.mem_append_left _ (by simp [stateQueries, controlQueries, exprQueries])) hcol)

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
