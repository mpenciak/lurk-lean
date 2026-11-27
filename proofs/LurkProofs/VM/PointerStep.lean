module

public import Lurk.VM.PointerStep
public import Lurk.VM.StepCircuit
public import LurkProofs.VM.Collision
public import LurkProofs.VM.StepSoundness
public import LurkProofs.Nova.StepContract

/-!
# Formal Verification of `Lurk.VM.PointerStep` (`G2d`)

Verifies the native 6-wire pointer machine (`ptrStep`, `evalPtrOp1`, `evalPtrOp2`,
`ptrRunCheckpoints`, `prepareTrace`) using `Std.WP` + `vcgen` over `Except String` / `Option`:

1. **`Std.WP` foundation for `Except String` and `Option`**: total-correctness `WP` / `WPMonad`
   instances with `@[scoped spec]` triples for `unpair`, `openComm`, `checkWellFormedValPtr`, and
   `checkCanonicalCtrl`.
2. **`Store.HashConsistent`, `Store.Extends`, and `Store.intern*` invariants**: every recorded
   pair/commitment preimage hashes back to its key, `Store.intern*` return canonical `Lang.encode*`
   pointers while preserving `Store.HashConsistent`, and `Store.Extends` preserves `StepStoreReady`.
3. **Single-step `ptrStep` verification (`vcgen`)**: `ptrStep` unconditionally preserves
   `Store.HashConsistent` and agrees with `Lang.CEK.step?` on ready stores up to finite-query
   `HasLane1Collision (eqStepQueries st)`.
4. **Trace & checkpoint `ExactHonestStep` bridge (`D78`)**: connects `lurkStepCircuit`,
   `lurkMultiStepCircuit rc`, `ptrRunCheckpoints`, and `prepareTrace` to `ExactHonestStep`.
-/

set_option experimental.vcgen true

@[expose] public section

namespace LurkProofs.VM

open Lurk Lurk.VM Lurk.Lang LurkProofs.Lang Lurk.Nova
open scoped Std.WP

/-! ## `Std.WP` Total-Correctness Semantics for `Except String` and `Option` -/

namespace PointerWP

/-- Total-correctness weakest precondition for `Except String`: succeeds (`.ok a`) and `post a`. -/
def exceptWP {α : Type} (e : Except String α) (post : α → Prop) : Prop :=
  match e with | .ok a => post a | .error _ => False

/-- Total-correctness weakest precondition for `Option`: succeeds (`some a`) and `post a`. -/
def optionWP {α : Type} (o : Option α) (post : α → Prop) : Prop :=
  match o with | some a => post a | none => False

scoped instance (priority := high) instWPExcept {α : Type} :
    Std.WP.WP (Except String α) α Prop Std.WP.EStackEnd where
  trans e := { apply := fun post _ => exceptWP e post }
  trans_monotone e _ _ _ _ _ hpost h := by cases e with | error _ => exact False.elim h | ok a => exact hpost a h

scoped instance (priority := high) instWPMonadExcept :
    Std.WP.WPMonad (Except String) Prop Std.WP.EStackEnd where
  toWP _ := instWPExcept
  pure_le_wp_pure _ _ _ hp := hp
  bind_le_wp_bind e _ _ _ h := by cases e with | error _ => exact False.elim h | ok _ => exact h

scoped instance (priority := high) instWPOption {α : Type} :
    Std.WP.WP (Option α) α Prop Std.WP.EStackEnd where
  trans o := { apply := fun post _ => optionWP o post }
  trans_monotone o _ _ _ _ _ hpost h := by cases o with | none => exact False.elim h | some a => exact hpost a h

scoped instance (priority := high) instWPMonadOption :
    Std.WP.WPMonad Option Prop Std.WP.EStackEnd where
  toWP _ := instWPOption
  pure_le_wp_pure _ _ _ hp := hp
  bind_le_wp_bind o _ _ _ h := by cases o with | none => exact False.elim h | some _ => exact h

theorem wp_except_eq {α : Type} (e : Except String α) (post : α → Prop)
    (eposts : Std.WP.EStackEnd) : Std.WP.wp e post eposts = exceptWP e post := rfl

theorem wp_option_eq {α : Type} (o : Option α) (post : α → Prop)
    (eposts : Std.WP.EStackEnd) : Std.WP.wp o post eposts = optionWP o post := rfl

theorem exceptWP_iff {α : Type} (e : Except String α) (post : α → Prop) :
    exceptWP e post ↔ ∃ a, e = .ok a ∧ post a := by cases e <;> simp [exceptWP]

theorem optionWP_iff {α : Type} (o : Option α) (post : α → Prop) :
    optionWP o post ↔ ∃ a, o = some a ∧ post a := by cases o <;> simp [optionWP]

/-! ### `@[scoped spec]` Triples for Pointer-Machine Primitives -/

@[scoped spec] theorem except_ok_spec {α : Type} (a : α)
    (post : α → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (Except.ok a : Except String α) (post a) post eposts := ⟨fun h => h⟩

@[scoped spec] theorem unpair_spec (store : Store) (what : String) (p : Ptr VestaFp)
    (post : Ptr VestaFp × Ptr VestaFp → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (unpair store what p)
      (store.pairs[p.hash]?.isSome = true ∧ ∀ ab, store.pairs[p.hash]? = some ab → post ab)
      post eposts :=
  ⟨fun ⟨hsome, hpost⟩ => by
    rw [wp_except_eq]; cases hget : store.pairs[p.hash]? with
    | none => simp [hget] at hsome | some ab => simpa [unpair, hget, exceptWP] using hpost ab hget⟩

@[scoped spec] theorem openComm_spec (store : Store) (h : VestaFp)
    (post : VestaFp × Ptr VestaFp → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (openComm store h)
      (store.comms[h]?.isSome = true ∧ ∀ sp, store.comms[h]? = some sp → post sp)
      post eposts :=
  ⟨fun ⟨hsome, hpost⟩ => by
    rw [wp_except_eq]; cases hget : store.comms[h]? with
    | none => simp [hget] at hsome | some sp => simpa [openComm, hget, exceptWP] using hpost sp hget⟩

@[scoped spec] theorem checkWellFormedValPtr_spec (what : String) (p : Ptr VestaFp)
    (post : Ptr VestaFp → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (checkWellFormedValPtr what p) (isWellFormedValPtr p = true ∧ post p) post eposts :=
  ⟨fun ⟨hwf, hp⟩ => by rw [wp_except_eq]; simpa [checkWellFormedValPtr, hwf, exceptWP] using hp⟩

@[scoped spec] theorem checkCanonicalCtrl_spec (what : String) (p : Ptr VestaFp)
    (post : Ptr VestaFp → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (checkCanonicalCtrl what p) (isCanonicalPtr p = true ∧ post p) post eposts :=
  ⟨fun ⟨hcan, hp⟩ => by rw [wp_except_eq]; simpa [checkCanonicalCtrl, hcan, exceptWP] using hp⟩

end PointerWP

open PointerWP
open scoped PointerWP

/-! ## `Store.HashConsistent`, `Store.Extends`, and Interning Invariants -/

section StoreInvariants

/-- A `Store` is hash-consistent when every recorded pair/commitment preimage hashes to its key. -/
def _root_.Lurk.VM.Store.HashConsistent (s : Store) : Prop :=
  (∀ (h : VestaFp) (a b : Ptr VestaFp), s.pairs[h]? = some (a, b) → Lang.hashPair a b = h) ∧
  (∀ (h : VestaFp) (sec : VestaFp) (payload : Ptr VestaFp),
    s.comms[h]? = some (sec, payload) → Lang.poseidonCommHash sec payload = h)

/-- Full semantic `Store.Consistent` (from `StepSoundness`) implies `Store.HashConsistent`. -/
theorem Store.Consistent.toHashConsistent {s : Store} (h : Store.Consistent s) : s.HashConsistent :=
  ⟨h.1, fun k sec payload hget => by obtain ⟨_, _, _, rfl, hcomm⟩ := h.2 k sec payload hget; simpa [Lang.commitHash] using hcomm⟩

/-- Monotonic store extension preserving every recorded pair and commitment preimage. -/
def Store.Extends (s1 s2 : Store) : Prop :=
  (∀ (h : VestaFp) (ab : Ptr VestaFp × Ptr VestaFp), s1.pairs[h]? = some ab → s2.pairs[h]? = some ab) ∧
  (∀ (h : VestaFp) (sp : VestaFp × Ptr VestaFp), s1.comms[h]? = some sp → s2.comms[h]? = some sp)

theorem Store.consistent_empty : Store.empty.HashConsistent :=
  ⟨fun _ _ _ h => by simp [Store.empty] at h, fun _ _ _ h => by simp [Store.empty] at h⟩

theorem Store.extends_refl (s : Store) : Store.Extends s s := ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem Store.extends_trans {s1 s2 s3 : Store}
    (h12 : Store.Extends s1 s2) (h23 : Store.Extends s2 s3) : Store.Extends s1 s3 :=
  ⟨fun h ab hget => h23.1 h ab (h12.1 h ab hget), fun h sp hget => h23.2 h sp (h12.2 h sp hget)⟩

theorem Store.internPair_fst (s : Store) (tag : VestaFp) (a b : Ptr VestaFp) :
    (s.internPair tag a b).1 = ⟨tag, Lang.hashPair a b⟩ := rfl
theorem Store.mkPair_fst (s : Store) (a b : Ptr VestaFp) : (s.mkPair a b).1 = Lang.mkPair a b := rfl
theorem Store.internComm_fst (s : Store) (sec : VestaFp) (payload : Ptr VestaFp) :
    (s.internComm sec payload).1 = ⟨Tag.comm, Lang.poseidonCommHash sec payload⟩ := rfl
theorem Store.internSym_fst (s : Store) (name : String) : (s.internSym name).1 = ⟨Tag.sym, Lang.hashSym name⟩ := rfl

theorem Store.internPair_consistent {s : Store} (hs : s.HashConsistent)
    (tag : VestaFp) (a b : Ptr VestaFp) : (s.internPair tag a b).2.HashConsistent := by
  refine ⟨fun h a' b' hget => ?_, hs.2⟩
  simp only [Store.internPair, Std.HashMap.getElem?_insert] at hget
  split at hget; · cases hget; grind
  · exact hs.1 h a' b' hget

theorem Store.mkPair_consistent {s : Store} (hs : s.HashConsistent) (a b : Ptr VestaFp) :
    (s.mkPair a b).2.HashConsistent := Store.internPair_consistent hs Tag.pair a b

theorem Store.internComm_consistent {s : Store} (hs : s.HashConsistent)
    (sec : VestaFp) (payload : Ptr VestaFp) : (s.internComm sec payload).2.HashConsistent := by
  refine ⟨hs.1, fun h sec' payload' hget => ?_⟩
  simp only [Store.internComm, Std.HashMap.getElem?_insert] at hget
  split at hget; · cases hget; grind
  · exact hs.2 h sec' payload' hget

theorem Store.internSym_consistent {s : Store} (hs : s.HashConsistent) (name : String) :
    (s.internSym name).2.HashConsistent := hs

theorem Store.internPair_get_self (s : Store) (tag : VestaFp) (a b : Ptr VestaFp) :
    (s.internPair tag a b).2.pairs[Lang.hashPair a b]? = some (a, b) := by simp [Store.internPair]

theorem Store.internComm_get_self (s : Store) (sec : VestaFp) (payload : Ptr VestaFp) :
    (s.internComm sec payload).2.comms[Lang.poseidonCommHash sec payload]? = some (sec, payload) := by simp [Store.internComm]

theorem Store.internPair_extends_of_no_overwrite {s : Store} (tag : VestaFp) (a b : Ptr VestaFp)
    (hno : ∀ a' b', s.pairs[Lang.hashPair a b]? = some (a', b') → a' = a ∧ b' = b) :
    Store.Extends s (s.internPair tag a b).2 := by
  refine ⟨fun h ab hget => ?_, fun _ _ hget => hget⟩
  simp only [Store.internPair, Std.HashMap.getElem?_insert]; split; · rcases ab with ⟨a', b'⟩; grind
  · exact hget

theorem Store.internComm_extends_of_no_overwrite {s : Store} (sec : VestaFp) (payload : Ptr VestaFp)
    (hno : ∀ sec' payload', s.comms[Lang.poseidonCommHash sec payload]? = some (sec', payload') →
      sec' = sec ∧ payload' = payload) :
    Store.Extends s (s.internComm sec payload).2 := by
  refine ⟨fun _ _ hget => hget, fun h sp hget => ?_⟩
  simp only [Store.internComm, Std.HashMap.getElem?_insert]; split; · rcases sp with ⟨sec', payload'⟩; grind
  · exact hget

private theorem internPair_step {s : Store} {p1 p2 : Ptr VestaFp × Store} {e1 e2 : Ptr VestaFp}
    (tag : VestaFp) (h1 : p1.1 = e1 ∧ (s.HashConsistent → p1.2.HashConsistent))
    (h2 : p2.1 = e2 ∧ (p1.2.HashConsistent → p2.2.HashConsistent)) :
    (p2.2.internPair tag p1.1 p2.1).1 = ⟨tag, Lang.hashPair e1 e2⟩ ∧
      (s.HashConsistent → (p2.2.internPair tag p1.1 p2.1).2.HashConsistent) :=
  ⟨by rw [Store.internPair_fst, h1.1, h2.1], fun hs => Store.internPair_consistent (h2.2 (h1.2 hs)) tag p1.1 p2.1⟩

mutual
  /-- `Store.internVal` returns `Lang.encodeVal v` and preserves `Store.HashConsistent`. -/
  theorem Store.internVal_spec : ∀ (v : Lang.Val) (s : Store),
      (s.internVal v).1 = Lang.encodeVal v ∧ (s.HashConsistent → (s.internVal v).2.HashConsistent)
    | .nil, _ | .sym _, _ | .num _, _ | .u64 _, _ | .comm _, _ => ⟨rfl, id⟩
    | .cons a b, s => internPair_step Tag.cons (Store.internVal_spec a s) (Store.internVal_spec b _)
    | .closure b e, s => internPair_step Tag.closure (Store.internExpr_spec b s) (Store.internEnv_spec e _)
    | .recClosure b e, s => internPair_step Tag.recClosure (Store.internExpr_spec b s) (Store.internEnv_spec e _)

  /-- `Store.internExpr` returns `Lang.encodeExpr e` and preserves `Store.HashConsistent`. -/
  theorem Store.internExpr_spec : ∀ (e : Lang.Expr) (s : Store),
      (s.internExpr e).1 = Lang.encodeExpr e ∧ (s.HashConsistent → (s.internExpr e).2.HashConsistent)
    | .val v, s => Store.internVal_spec v s
    | .var _, _ => ⟨rfl, id⟩
    | .lam b, s => internPair_step (p2 := (nilPtr, _)) Tag.lam (Store.internExpr_spec b s) ⟨rfl, id⟩
    | .app f a, s => internPair_step Tag.app (Store.internExpr_spec f s) (Store.internExpr_spec a _)
    | .let_ r b, s => internPair_step Tag.let_ (Store.internExpr_spec r s) (Store.internExpr_spec b _)
    | .letrec f b, s => internPair_step Tag.letrec (Store.internExpr_spec f s) (Store.internExpr_spec b _)
    | .if_ c t e, s => by
      dsimp only [Store.internExpr, Lang.encodeExpr, Store.mkPair, Lang.mkPair]
      exact internPair_step Tag.ifExpr (Store.internExpr_spec c s) (internPair_step Tag.pair (Store.internExpr_spec t _) (Store.internExpr_spec e _))
    | .unop op a, s => internPair_step (p1 := (op1Ptr op, s)) Tag.unopExpr ⟨rfl, id⟩ (Store.internExpr_spec a s)
    | .binop op a1 a2, s => by
      dsimp only [Store.internExpr, Lang.encodeExpr, Store.mkPair, Lang.mkPair]
      exact internPair_step (p1 := (op2Ptr op, s)) Tag.binopExpr ⟨rfl, id⟩ (internPair_step Tag.pair (Store.internExpr_spec a1 s) (Store.internExpr_spec a2 _))

  /-- `Store.internEnv` returns `Lang.encodeEnv vs` and preserves `Store.HashConsistent`. -/
  theorem Store.internEnv_spec : ∀ (vs : List Lang.Val) (s : Store),
      (s.internEnv vs).1 = Lang.encodeEnv vs ∧ (s.HashConsistent → (s.internEnv vs).2.HashConsistent)
    | [], _ => ⟨rfl, id⟩
    | v :: rest, s => internPair_step Tag.envCons (Store.internVal_spec v s) (Store.internEnv_spec rest _)
end

theorem Store.internControl_spec (ctrl : Lang.Control) (s : Store) :
    (s.internControl ctrl).1 = Lang.encodeControl ctrl ∧
      (s.HashConsistent → (s.internControl ctrl).2.HashConsistent) := by
  cases ctrl with | expr e => exact Store.internExpr_spec e s | lookup _ => exact ⟨rfl, id⟩

theorem Store.internCont_spec : ∀ (k : Lang.Cont) (s : Store),
    (s.internCont k).1 = Lang.encodeCont k ∧ (s.HashConsistent → (s.internCont k).2.HashConsistent)
  | .outermost, _ | .terminal, _ | .error, _ => ⟨rfl, id⟩
  | .lookup env k, s => internPair_step Tag.lookupCont (Store.internEnv_spec env s) (Store.internCont_spec k _)
  | .arg a env k, s => by
    dsimp only [Store.internCont, Lang.encodeCont, Store.mkPair, Lang.mkPair]
    exact internPair_step Tag.argCont (internPair_step Tag.pair (Store.internExpr_spec a s) (Store.internEnv_spec env _)) (Store.internCont_spec k _)
  | .func fn k, s => internPair_step Tag.funcCont (Store.internVal_spec fn s) (Store.internCont_spec k _)
  | .let_ b env k, s => by
    dsimp only [Store.internCont, Lang.encodeCont, Store.mkPair, Lang.mkPair]
    exact internPair_step Tag.letCont (internPair_step Tag.pair (Store.internExpr_spec b s) (Store.internEnv_spec env _)) (Store.internCont_spec k _)
  | .if_ t e env k, s => by
    dsimp only [Store.internCont, Lang.encodeCont, Store.mkPair, Lang.mkPair]
    exact internPair_step Tag.ifCont (internPair_step Tag.pair (internPair_step Tag.pair (Store.internExpr_spec t s) (Store.internExpr_spec e _)) (Store.internEnv_spec env _)) (Store.internCont_spec k _)
  | .unop op k, s => internPair_step (p1 := (op1Ptr op, s)) Tag.unopCont ⟨rfl, id⟩ (Store.internCont_spec k s)
  | .binop1 op a2 env k, s => by
    dsimp only [Store.internCont, Lang.encodeCont, Store.mkPair, Lang.mkPair]
    exact internPair_step Tag.binop1Cont (internPair_step (p1 := (op2Ptr op, s)) Tag.pair ⟨rfl, id⟩ (Store.internExpr_spec a2 s)) (internPair_step Tag.pair (Store.internEnv_spec env _) (Store.internCont_spec k _))
  | .binop2 op v1 k, s => by
    dsimp only [Store.internCont, Lang.encodeCont, Store.mkPair, Lang.mkPair]
    exact internPair_step Tag.binop2Cont (internPair_step (p1 := (op2Ptr op, s)) Tag.pair ⟨rfl, id⟩ (Store.internVal_spec v1 s)) (Store.internCont_spec k _)

theorem Store.internState_spec (st : Lang.State) (s : Store) :
    (s.internState st).1 = Lang.encodeState st ∧
      (s.HashConsistent → (s.internState st).2.HashConsistent) := by
  have ⟨h1, hc1⟩ := Store.internControl_spec st.control s
  have ⟨h2, hc2⟩ := Store.internEnv_spec st.env (s.internControl st.control).2
  have ⟨h3, hc3⟩ := Store.internCont_spec st.cont ((s.internControl st.control).2.internEnv st.env).2
  exact ⟨by simp only [Store.internState, Lang.encodeState, h1, h2, h3], fun hs => hc3 (hc2 (hc1 hs))⟩

theorem Store.internCommMap_consistent {s : Store} (hs : s.HashConsistent) (cm : Lang.CommMap) :
    (s.internCommMap cm).HashConsistent := by
  unfold Store.internCommMap; rw [Std.HashMap.fold_eq_foldl_toList]
  suffices ∀ (l : List (VestaFp × VestaFp × Lang.Val)) (acc : Store), acc.HashConsistent →
      (l.foldl (fun acc kv => let (pV, acc1) := acc.internVal kv.2.2; (acc1.internComm kv.2.1 pV).2) acc).HashConsistent from this cm.toList s hs
  intro l; induction l with
  | nil => exact fun _ hacc => hacc
  | cons kv _ ih => exact fun acc hacc => ih _ (Store.internComm_consistent ((Store.internVal_spec kv.2.2 acc).2 hacc) _ _)

/-! ### Monotonicity of `StepStoreReady` under `Store.Extends` -/

theorem storeHasPair_mono {s1 s2 : Store} (hext : Store.Extends s1 s2)
    {a b : Ptr VestaFp} (h : storeHasPair s1 a b) : storeHasPair s2 a b := hext.1 _ _ h

theorem ValContStoreReady_mono {s1 s2 : Store} (hext : Store.Extends s1 s2)
    {co : Lang.CommOracle} {v : Lang.Val} {k : Lang.Cont}
    (h : ValContStoreReady s1 co v k) : ValContStoreReady s2 co v k := by
  cases k with
  | outermost | terminal | error | lookup _ _ => exact h
  | arg _ _ _ | let_ _ _ _ | binop2 _ _ _ => exact ⟨hext.1 _ _ h.1, hext.1 _ _ h.2⟩
  | if_ _ _ _ _ | binop1 _ _ _ _ => exact ⟨hext.1 _ _ h.1, hext.1 _ _ h.2.1, hext.1 _ _ h.2.2⟩
  | func _ _ => exact ⟨hext.1 _ _ h.1, fun b c e => hext.1 _ _ (h.2.1 b c e), fun b c e => hext.1 _ _ (h.2.2 b c e)⟩
  | unop _ _ =>
    exact ⟨hext.1 _ _ h.1, fun hop a b e => hext.1 _ _ (h.2.1 hop a b e),
      fun hop h' hv => let ⟨s, v', hco, hcomm⟩ := h.2.2 hop h' hv; ⟨s, v', hco, hext.2 _ _ hcomm⟩⟩

theorem VarLookupStoreReady_mono {s1 s2 : Store} (hext : Store.Extends s1 s2)
    {st : Lang.State} (h : VarLookupStoreReady s1 st) : VarLookupStoreReady s2 st :=
  ⟨fun k v vs hk hdrop => hext.1 _ _ (h.1 k v vs hk hdrop),
   fun savedEnv origCont hcont => hext.1 _ _ (h.2 savedEnv origCont hcont)⟩

theorem CompoundStoreReady_mono {s1 s2 : Store} (hext : Store.Extends s1 s2)
    {e : Lang.Expr} (h : CompoundStoreReady s1 e) : CompoundStoreReady s2 e := by
  cases e with
  | val _ | var _ => trivial
  | binop _ _ _ => exact ⟨hext.1 _ _ h.1, hext.1 _ _ h.2⟩
  | _ => exact hext.1 _ _ h

theorem StepStoreReady_mono {s1 s2 : Store} (hext : Store.Extends s1 s2)
    {co : Lang.CommOracle} {st : Lang.State}
    (h : StepStoreReady s1 co st) : StepStoreReady s2 co st := by
  unfold StepStoreReady at h ⊢; split_ifs at h ⊢
  cases hc : st.control with
  | lookup _ => rw [hc] at h; exact VarLookupStoreReady_mono hext h
  | expr e =>
    rw [hc] at h; cases e with
    | val _ => exact ValContStoreReady_mono hext h
    | var _ => exact VarLookupStoreReady_mono hext h
    | _ => exact CompoundStoreReady_mono hext h

end StoreInvariants

/-! ## Single-Step `ptrStep` Consistency & CEK Agreement (`vcgen`) -/

section PtrStepVerification

/-- `PtrState.toVec` and `PtrState.ofVec` are mutual inverses. -/
theorem ptrState_toVec_ofVec (v : Vector VestaFp 6) : (PtrState.ofVec v).toVec = v := by ext i hi; interval_cases i <;> rfl
theorem ptrState_ofVec_toVec (st : PtrState) : PtrState.ofVec st.toVec = st := by rcases st with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl
theorem ptrState_ofVec_encodeState (st : Lang.State) :
    PtrState.ofVec (Lang.encodeState st) = ⟨Lang.encodeControl st.control, Lang.encodeEnv st.env, Lang.encodeCont st.cont⟩ := by
  simp [PtrState.ofVec, Lang.encodeState]

theorem isCanonicalPtr_of_wellFormedVal {p : Ptr VestaFp} (h : Ptr.WellFormedVal p) : isCanonicalPtr p = true := by
  unfold isCanonicalPtr; split_ifs with h1 h2
  · simp [h.2.1 (by simpa using h1)]
  · simpa using h.2.2 (by simpa using h2)
  · rfl

theorem isCanonicalPtr_encodeControl (ctrl : Lang.Control) : isCanonicalPtr (Lang.encodeControl ctrl) = true := by
  cases ctrl with
  | lookup _ => simp [Lang.encodeControl, isCanonicalPtr, tag_ne_of_toNat_ne]
  | expr e => cases e with
    | val v => exact isCanonicalPtr_of_wellFormedVal (encodeVal_wellFormedVal v)
    | _ => simp [Lang.encodeControl, Lang.encodeExpr, isCanonicalPtr, tag_ne_of_toNat_ne]

theorem isValTag_encodeVal (v : Lang.Val) : isValTag (Lang.encodeVal v).tag = true := by
  cases v <;> simp [Lang.encodeVal, nilPtr, isValTag]

theorem isValTag_encodeExpr_nonVal {e : Lang.Expr} (h : ∀ v, e ≠ .val v) :
    isValTag (Lang.encodeExpr e).tag = false := by
  cases e with | val v => exact absurd rfl (h v) | _ => simp [Lang.encodeExpr, isValTag, tag_ne_of_toNat_ne]

theorem isValTag_lookupCtrl : isValTag Tag.lookupCtrl = false := by simp [isValTag, tag_ne_of_toNat_ne]

/-! ### Unconditional `Store.HashConsistent` Preservation -/

private theorem except_bind_eq_ok {α β : Type} {e : Except String α} {f : α → Except String β} {b : β} :
    (e >>= f) = .ok b ↔ ∃ a, e = .ok a ∧ f a = .ok b := by cases e <;> simp [bind, Except.bind]

private def StoreHC {α : Type} (e : Except String (α × Store)) : Prop := ∀ a s', e = .ok (a, s') → s'.HashConsistent
private theorem storeHC_ok {α : Type} {a : α} {s : Store} (hs : s.HashConsistent) : StoreHC (.ok (a, s)) := fun _ _ h => by cases h; exact hs
private theorem storeHC_bind {α β : Type} {e : Except String α} {f : α → Except String (β × Store)}
    (hf : ∀ a, e = .ok a → StoreHC (f a)) : StoreHC (e >>= f) := by cases he : e with | error _ => intro _ _ h; cases h | ok a => exact hf a he
private theorem storeHC_ite {α : Type} {c : Prop} [Decidable c] {t e : Except String (α × Store)}
    (ht : StoreHC t) (he : StoreHC e) : StoreHC (if c then t else e) := by split_ifs <;> assumption

private def OptStoreHC {α : Type} (e : Except String (Option (α × Store))) : Prop := ∀ a s', e = .ok (some (a, s')) → s'.HashConsistent
private theorem optStoreHC_none {α : Type} : OptStoreHC (.ok (none : Option (α × Store))) := fun _ _ h => by cases h
private theorem optStoreHC_some {α : Type} {a : α} {s : Store} (hs : s.HashConsistent) : OptStoreHC (.ok (some (a, s))) := fun _ _ h => by cases h; exact hs
private theorem optStoreHC_bind {α β : Type} {e : Except String α} {f : α → Except String (Option (β × Store))}
    (hf : ∀ a, OptStoreHC (f a)) : OptStoreHC (e >>= f) := by cases e with | error _ => intro _ _ h; cases h | ok a => exact hf a
private theorem optStoreHC_ite {α : Type} {c : Prop} [Decidable c] {t e : Except String (Option (α × Store))}
    (ht : OptStoreHC t) (he : OptStoreHC e) : OptStoreHC (if c then t else e) := by split_ifs <;> assumption

private def PureOptHC {α : Type} (o : Option (α × Store)) : Prop := ∀ a s', o = some (a, s') → s'.HashConsistent
private theorem pureOptHC_none {α : Type} : PureOptHC (none : Option (α × Store)) := fun _ _ h => by cases h
private theorem pureOptHC_some {α : Type} {a : α} {s : Store} (hs : s.HashConsistent) : PureOptHC (some (a, s)) := fun _ _ h => by cases h; exact hs
private theorem pureOptHC_ite {α : Type} {c : Prop} [Decidable c] {t e : Option (α × Store)}
    (ht : PureOptHC t) (he : PureOptHC e) : PureOptHC (if c then t else e) := by split_ifs <;> assumption

theorem evalPtrOp1_consistent {store store' : Store} {opPtr v res : Ptr VestaFp}
    (hs : store.HashConsistent) (h : evalPtrOp1 store opPtr v = .ok (some (res, store'))) : store'.HashConsistent := by
  suffices OptStoreHC (evalPtrOp1 store opPtr v) from this res store' h
  unfold evalPtrOp1; apply optStoreHC_ite optStoreHC_none; split
  all_goals repeat' (first
    | apply optStoreHC_ite | (apply optStoreHC_bind; intro _) | exact optStoreHC_none
    | exact optStoreHC_some hs | exact optStoreHC_some (Store.internComm_consistent hs _ _))

theorem evalPtrOp2_consistent {store store' : Store} {opPtr v1 v2 res : Ptr VestaFp}
    (hs : store.HashConsistent) (h : evalPtrOp2 store opPtr v1 v2 = some (res, store')) : store'.HashConsistent := by
  suffices PureOptHC (evalPtrOp2 store opPtr v1 v2) from this res store' h
  unfold evalPtrOp2; apply pureOptHC_ite pureOptHC_none; split
  · exact pureOptHC_some (Store.internPair_consistent hs Tag.cons v1 v2)
  · exact pureOptHC_ite (pureOptHC_some (Store.internComm_consistent hs v1.hash v2)) pureOptHC_none
  all_goals repeat' (first | apply pureOptHC_ite | exact pureOptHC_none | exact pureOptHC_some hs)

theorem ptrStepCore_consistent {store store' : Store} {st next : PtrState}
    (hs : store.HashConsistent) (h : ptrStepCore store st = .ok (next, store')) : store'.HashConsistent := by
  suffices StoreHC (ptrStepCore store st) from this next store' h
  clear h next store'; unfold ptrStepCore
  repeat' (first
    | with_reducible apply storeHC_ite
    | (with_reducible apply storeHC_bind; intro _ _)
    | ((with_reducible apply storeHC_ok); (repeat' apply Store.internPair_consistent); exact hs))
  all_goals (
    repeat' split
    all_goals (apply storeHC_ok; first
      | exact hs | exact evalPtrOp1_consistent hs (by assumption) | exact evalPtrOp2_consistent hs (by assumption)))

/-- `ptrStep` unconditionally preserves `Store.HashConsistent`. -/
theorem ptrStep_consistent {store store' : Store} {st next : PtrState}
    (hs : store.HashConsistent) (h : ptrStep store st = .ok (next, store')) : store'.HashConsistent := by
  unfold ptrStep at h; split at h
  · cases h; exact hs
  · rw [except_bind_eq_ok] at h; rcases h with ⟨_, hcore, h2⟩
    rw [except_bind_eq_ok] at h2; rcases h2 with ⟨_, _, hok⟩; cases hok; exact ptrStepCore_consistent hs hcore

/-! ### Shared Encoding & `vcgen` Helpers for Agreement Proofs -/

private theorem vestaFp_ofNat_toNat_small {n : Nat} (hn : n < 100 := by omega) : (VestaFp.ofNat n).toNat = n :=
  vestaFp_ofNat_toNat_of_lt (lt_trans hn hundred_lt_pasta_q)
private theorem op1Ptr_hash_toNat (op : Lang.Op1) : (op1Ptr op).hash.toNat = op.code := by cases op <;> simp [op1Ptr, Op1.code, vestaFp_ofNat_toNat_small]
private theorem op2Ptr_hash_toNat (op : Lang.Op2) : (op2Ptr op).hash.toNat = op.code := by cases op <;> simp [op2Ptr, Op2.code, vestaFp_ofNat_toNat_small]
private theorem u64_ofNat_vestaFp_toNat (u : UInt64) : UInt64.ofNat (VestaFp.ofNat u.toNat).toNat = u := by rw [vestaFp_ofNat_toNat_u64, UInt64.ofNat_toNat]
private theorem vestaFp_ofNat_u64_inj {a b : UInt64} (h : VestaFp.ofNat a.toNat = VestaFp.ofNat b.toNat) : a = b := by
  have hnat := congrArg VestaFp.toNat h; rw [vestaFp_ofNat_toNat_u64, vestaFp_ofNat_toNat_u64] at hnat
  simpa [UInt64.ofNat_toNat] using congrArg UInt64.ofNat hnat
private theorem vestaFp_ofNat_u64_beq_zero (b : UInt64) : (VestaFp.ofNat b.toNat == 0) = (b == 0) := by
  by_cases h : b = 0; · subst h; decide
  · have hne : VestaFp.ofNat b.toNat ≠ 0 := fun heq => h (vestaFp_ofNat_u64_inj heq); simp [beq_false_of_ne h, beq_false_of_ne hne]
private theorem vestaFp_ofNat_add4_sub4 (k : Nat) : VestaFp.ofNat (k + 4) - VestaFp.ofNat 4 = VestaFp.ofNat k :=
  VestaFp.toZMod_injective (by simp [VestaFp.toZMod_sub, VestaFp.toZMod_ofNat])
private theorem vestaFp_ofNat_beq_small {idx j : Nat} (hidx : idx < Pasta.q) (hj : j < 4) : (VestaFp.ofNat idx == VestaFp.ofNat j) = (idx == j) := by
  by_cases h : idx = j; · subst h; simp
  · have hne : VestaFp.ofNat idx ≠ VestaFp.ofNat j := fun heq => by
      have := congrArg VestaFp.toNat heq; rw [vestaFp_ofNat_toNat_of_lt hidx, vestaFp_ofNat_toNat_small (by omega)] at this; exact h this
    simp [beq_false_of_ne hne, beq_false_of_ne h]

private theorem unpair_check_wp {store : Store} {what : String} {p a b : Ptr VestaFp}
    {sel : Ptr VestaFp × Ptr VestaFp → Ptr VestaFp} {post : Option (Ptr VestaFp × Store) → Prop}
    (hp : store.pairs[p.hash]? = some (a, b)) (hwf : isWellFormedValPtr (sel (a, b)) = true)
    (hpost : post (some (sel (a, b), store))) :
    exceptWP (do let ab ← unpair store what p; let x ← checkWellFormedValPtr what (sel ab); .ok (some (x, store))) post := by
  have ht : Std.WP.Triple (do let ab ← unpair store what p; let x ← checkWellFormedValPtr what (sel ab); .ok (some (x, store)))
      True post Std.WP.EStackEnd.mk := by
    sym =>
      vcgen
      · tactic => simp [hp]
      · tactic => grind
      · tactic => grind
  exact ht.1 trivial

private theorem openComm_check_wp {store : Store} {what : String} {d sec : VestaFp} {payload : Ptr VestaFp}
    {mkRes : VestaFp → Ptr VestaFp → Ptr VestaFp} {post : Option (Ptr VestaFp × Store) → Prop}
    (hc : store.comms[d]? = some (sec, payload)) (hwf : isWellFormedValPtr payload = true)
    (hpost : post (some (mkRes sec payload, store))) :
    exceptWP (do let sp ← openComm store d; let p ← checkWellFormedValPtr what sp.2; .ok (some (mkRes sp.1 p, store))) post := by
  have ht : Std.WP.Triple (do let sp ← openComm store d; let p ← checkWellFormedValPtr what sp.2; .ok (some (mkRes sp.1 p, store)))
      True post Std.WP.EStackEnd.mk := by
    sym =>
      vcgen
      · tactic => simp [hc]
      · tactic => grind
      · tactic => grind
  exact ht.1 trivial

/-! ### `evalPtrOp1` and `evalPtrOp2` Agreement -/

/-- `evalPtrOp1` verified via `vcgen` over `Except String`: succeeds on ready stores, preserves
`Store.HashConsistent`, and agrees exactly with `Lang.evalOp1`. -/
theorem evalPtrOp1_agrees_evalOp1 (store : Store) (co : Lang.CommOracle)
    (op : Lang.Op1) (v : Lang.Val)
    (hs : store.HashConsistent)
    (hcons : (op = .car ∨ op = .cdr) → ∀ a b, v = .cons a b →
      storeHasPair store (Lang.encodeVal a) (Lang.encodeVal b))
    (hcomm : (op = .open_ ∨ op = .secret) →
      (∃ d, (v = .comm d ∨ v = .num d) ∧
        ∃ sec v', co d = some (sec, v') ∧
          store.comms[d]? = some (sec, Lang.encodeVal v')) ∨
      (∀ d, v ≠ .comm d ∧ v ≠ .num d)) :
    exceptWP (evalPtrOp1 store (op1Ptr op) (Lang.encodeVal v)) fun opt =>
      match opt with
      | some (res, store') =>
          store'.HashConsistent ∧ ∃ v', Lang.evalOp1 co op v = .ok v' ∧ res = Lang.encodeVal v'
      | none => Lang.evalOp1 co op v = .typeError := by
  unfold evalPtrOp1
  rw [op1Ptr_hash_toNat]
  simp only [op1Ptr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  cases op with
  | car | cdr =>
    cases v with
    | cons a b =>
      have hne : (Tag.cons == Tag.nil) = false := beq_false_of_ne (tag_ne_of_toNat_ne (by simp))
      simp only [Op1.code, Lang.encodeVal, hne, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
      first
      | exact unpair_check_wp (sel := Prod.fst) (hcons (Or.inl rfl) a b rfl)
          (isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal a)) ⟨hs, a, rfl, rfl⟩
      | exact unpair_check_wp (sel := Prod.snd) (hcons (Or.inr rfl) a b rfl)
          (isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal b)) ⟨hs, b, rfl, rfl⟩
    | _ => simp [Op1.code, Lang.encodeVal, nilPtr, Lang.evalOp1, exceptWP, hs, tag_ne_of_toNat_ne]
  | atom =>
    cases v <;> simp [Op1.code, Lang.encodeVal, nilPtr, Lang.evalOp1, exceptWP, hs, tag_ne_of_toNat_ne, tPtr, tSymHash]
  | commit =>
    exact ⟨Store.internComm_consistent hs 0 (Lang.encodeVal v), .comm (Lang.commitHash 0 v), rfl, Store.internComm_fst _ _ _⟩
  | open_ | secret =>
    have hc' := hcomm (by first | exact Or.inl rfl | exact Or.inr rfl)
    rcases hc' with ⟨d, hd, sec, v', hco, hst⟩ | hnot
    · rcases hd with rfl | rfl <;>
        (simp only [Op1.code, Lang.encodeVal, beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte]
         first
         | exact openComm_check_wp (mkRes := fun _ p => p) hst
             (isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal v')) ⟨hs, v', by simp [Lang.evalOp1, hco], rfl⟩
         | exact openComm_check_wp (mkRes := fun s _ => ⟨Tag.num, s⟩) hst
             (isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal v')) ⟨hs, .num sec, by simp [Lang.evalOp1, hco], rfl⟩)
    · cases v with
      | comm d => exact absurd rfl (hnot d).1
      | num d => exact absurd rfl (hnot d).2
      | _ => simp [Op1.code, Lang.encodeVal, nilPtr, Lang.evalOp1, exceptWP, tag_ne_of_toNat_ne]
  | num | u64 | comm =>
    cases v <;> simp [Op1.code, Lang.encodeVal, nilPtr, Lang.evalOp1, exceptWP, hs, tag_ne_of_toNat_ne]

private theorem evalOp2_arith_agrees (store : Store) (hs : store.HashConsistent)
    (op : Lang.Op2) (fN : VestaFp → VestaFp → VestaFp) (fU : UInt64 → UInt64 → UInt64)
    (v1 v2 : Lang.Val)
    (hspec : Lang.evalOp2 op v1 v2 = match v1, v2 with
      | .num a, .num b => .ok (.num (fN a b))
      | .u64 a, .u64 b => .ok (.u64 (fU a b))
      | _, _ => .error) :
    match (if (Lang.encodeVal v1).tag == Tag.num && (Lang.encodeVal v2).tag == Tag.num then
        some (⟨Tag.num, fN (Lang.encodeVal v1).hash (Lang.encodeVal v2).hash⟩, store)
      else if (Lang.encodeVal v1).tag == Tag.u64 && (Lang.encodeVal v2).tag == Tag.u64 then
        some (⟨Tag.u64, VestaFp.ofNat (fU (UInt64.ofNat (Lang.encodeVal v1).hash.toNat)
          (UInt64.ofNat (Lang.encodeVal v2).hash.toNat)).toNat⟩, store)
      else none) with
    | some (res, store') => store'.HashConsistent ∧ ∃ v', Lang.evalOp2 op v1 v2 = .ok v' ∧ res = Lang.encodeVal v'
    | none => Lang.evalOp2 op v1 v2 = .error := by
  rw [hspec]
  cases v1 with
  | num a => cases v2 with | num b => simp [Lang.encodeVal, hs] | _ => simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne]
  | u64 a => cases v2 with | u64 b => simp [Lang.encodeVal, hs, u64_ofNat_vestaFp_toNat, tag_ne_of_toNat_ne] | _ => simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne]
  | _ => simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne]

private theorem evalOp2_u64_cmp_agrees (store : Store) (hs : store.HashConsistent)
    (op : Lang.Op2) (p : UInt64 → UInt64 → Bool) (v1 v2 : Lang.Val)
    (hspec : Lang.evalOp2 op v1 v2 = match v1, v2 with
      | .u64 a, .u64 b => .ok (Val.ofBool (p a b)) | _, _ => .error) :
    match (if (Lang.encodeVal v1).tag == Tag.u64 && (Lang.encodeVal v2).tag == Tag.u64 then
        some (boolPtr (p (UInt64.ofNat (Lang.encodeVal v1).hash.toNat)
          (UInt64.ofNat (Lang.encodeVal v2).hash.toNat)), store)
      else none) with
    | some (res, store') => store'.HashConsistent ∧ ∃ v', Lang.evalOp2 op v1 v2 = .ok v' ∧ res = Lang.encodeVal v'
    | none => Lang.evalOp2 op v1 v2 = .error := by
  rw [hspec]
  cases v1 with
  | u64 a =>
    cases v2 with
    | u64 b => cases h : p a b <;> simp [Lang.encodeVal, nilPtr, boolPtr, Val.ofBool, tPtr, tSymHash, hs, u64_ofNat_vestaFp_toNat, h]
    | _ => simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne]
  | _ => simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne]

local macro "unfold_op2" : tactic =>
  `(tactic| (right; unfold evalPtrOp2; rw [op2Ptr_hash_toNat]; simp only [op2Ptr, Op2.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]))

/-- `evalPtrOp2` agrees with `Lang.evalOp2` on well-formed short-symbol values up to finite-query
`HasLane1Collision (valQueries v1 ++ valQueries v2)` on `Op2.eq`. -/
theorem evalPtrOp2_agrees_evalOp2 (store : Store) (op : Lang.Op2) (v1 v2 : Lang.Val)
    (hs : store.HashConsistent)
    (hwf1 : Val.WellFormed v1) (hwf2 : Val.WellFormed v2)
    (hss1 : Val.ShortSyms v1) (hss2 : Val.ShortSyms v2) :
    (op = .eq ∧ v1 ≠ v2 ∧ HasLane1Collision (valQueries v1 ++ valQueries v2)) ∨
    match evalPtrOp2 store (op2Ptr op) (Lang.encodeVal v1) (Lang.encodeVal v2) with
    | some (res, store') =>
        store'.HashConsistent ∧ ∃ v', Lang.evalOp2 op v1 v2 = .ok v' ∧ res = Lang.encodeVal v'
    | none => Lang.evalOp2 op v1 v2 = .error := by
  cases op with
  | eq =>
    by_cases heq : v1 = v2
    · subst heq; unfold_op2; simp [Lang.evalOp2, boolPtr, Val.ofBool, Lang.encodeVal, tPtr, tSymHash, hs]
    · by_cases hp : Lang.encodeVal v1 = Lang.encodeVal v2
      · left; rcases encodeVal_eq_imp_eq_or_collision hwf1 hwf2 hss1 hss2 hp with rfl | hcol
        · exact absurd rfl heq
        · exact ⟨rfl, heq, hcol⟩
      · unfold_op2; simp [Lang.evalOp2, beq_false_of_ne hp, beq_false_of_ne heq, boolPtr, Val.ofBool, Lang.encodeVal, hs]
  | cons =>
    unfold_op2; exact ⟨Store.internPair_consistent hs Tag.cons _ _, .cons v1 v2, rfl, Store.internPair_fst _ _ _ _⟩
  | hide =>
    unfold_op2; cases v1 with
    | num sec => exact ⟨Store.internComm_consistent hs sec _, .comm (Lang.commitHash sec v2), rfl, Store.internComm_fst _ _ _⟩
    | _ => simp [Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne]
  | numEq =>
    unfold_op2; cases v1 with
    | num a => cases v2 with
      | num b => by_cases h : a = b <;> simp [Lang.encodeVal, nilPtr, Lang.evalOp2, boolPtr, Val.ofBool, tPtr, tSymHash, hs, h]
      | _ => simp [Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne]
    | u64 a => cases v2 with
      | u64 b =>
        by_cases h : a = b
        · subst h; simp [Lang.encodeVal, Lang.evalOp2, boolPtr, Val.ofBool, tPtr, tSymHash, hs]
        · have hne : VestaFp.ofNat a.toNat ≠ VestaFp.ofNat b.toNat := fun e => h (vestaFp_ofNat_u64_inj e)
          simp [Lang.encodeVal, nilPtr, Lang.evalOp2, boolPtr, Val.ofBool, hs, h, hne]
      | _ => simp [Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne]
    | _ => simp [Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne]
  | add => unfold_op2; exact evalOp2_arith_agrees store hs .add (· + ·) (· + ·) v1 v2 (by cases v1 with | num _ => cases v2 <;> rfl | u64 _ => cases v2 <;> rfl | _ => rfl)
  | sub => unfold_op2; exact evalOp2_arith_agrees store hs .sub (· - ·) (· - ·) v1 v2 (by cases v1 with | num _ => cases v2 <;> rfl | u64 _ => cases v2 <;> rfl | _ => rfl)
  | mul => unfold_op2; exact evalOp2_arith_agrees store hs .mul (· * ·) (· * ·) v1 v2 (by cases v1 with | num _ => cases v2 <;> rfl | u64 _ => cases v2 <;> rfl | _ => rfl)
  | div =>
    unfold_op2; cases v1 with
    | num a => cases v2 with
      | num b => by_cases h : b = 0 <;> simp [Lang.encodeVal, Lang.evalOp2, hs, h]
      | _ => simp [Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne]
    | u64 a => cases v2 with
      | u64 b => cases hb : (b == 0) <;> simp [Lang.encodeVal, Lang.evalOp2, hs, u64_ofNat_vestaFp_toNat, vestaFp_ofNat_u64_beq_zero, hb, tag_ne_of_toNat_ne]
      | _ => simp [Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne]
    | _ => simp [Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne]
  | mod =>
    unfold_op2; cases v1 with
    | u64 a => cases v2 with
      | u64 b => cases hb : (b == 0) <;> simp [Lang.encodeVal, Lang.evalOp2, hs, u64_ofNat_vestaFp_toNat, vestaFp_ofNat_u64_beq_zero, hb]
      | _ => simp [Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne]
    | _ => simp [Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne]
  | lt => unfold_op2; exact evalOp2_u64_cmp_agrees store hs .lt (fun a b => decide (a < b)) v1 v2 (by cases v1 with | u64 _ => cases v2 <;> rfl | _ => rfl)
  | le => unfold_op2; exact evalOp2_u64_cmp_agrees store hs .le (fun a b => decide (a ≤ b)) v1 v2 (by cases v1 with | u64 _ => cases v2 <;> rfl | _ => rfl)
  | gt => unfold_op2; exact evalOp2_u64_cmp_agrees store hs .gt (fun a b => decide (a > b)) v1 v2 (by cases v1 with | u64 _ => cases v2 <;> rfl | _ => rfl)
  | ge => unfold_op2; exact evalOp2_u64_cmp_agrees store hs .ge (fun a b => decide (a ≥ b)) v1 v2 (by cases v1 with | u64 _ => cases v2 <;> rfl | _ => rfl)

/-! ### `ptrStepCore` and `ptrStep` CEK Agreement -/

private theorem ptrState_errorState_eq : PtrState.errorState.toVec = Lang.encodeState Lang.State.errorState := by
  simp [PtrState.errorState, Lang.State.errorState, PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr, Lang.encodeVal, Lang.encodeEnv, Lang.encodeCont]
private theorem isCanonicalPtr_boolPtr (b : Bool) : isCanonicalPtr (boolPtr b) = true := by
  cases b <;> simp [boolPtr, tPtr, nilPtr, isCanonicalPtr, tag_ne_of_toNat_ne]
private theorem unpair_eq {store : Store} {what : String} {t : VestaFp} {a b : Ptr VestaFp}
    (h : storeHasPair store a b) : unpair store what ⟨t, hashPair a b⟩ = .ok (a, b) := by simp only [storeHasPair] at h; simp only [unpair, h]
private theorem unpair_mkPair {store : Store} {what : String} {a b : Ptr VestaFp}
    (h : storeHasPair store a b) : unpair store what (Lang.mkPair a b) = .ok (a, b) := unpair_eq h
private theorem unpair_encodeEnv_cons {store : Store} {what : String} {v : Lang.Val} {rest : Lang.Env}
    (h : storeHasPair store (Lang.encodeVal v) (Lang.encodeEnv rest)) :
    unpair store what (Lang.encodeEnv (v :: rest)) = .ok (Lang.encodeVal v, Lang.encodeEnv rest) := unpair_eq h
private theorem checkWellFormedValPtr_encodeVal (what : String) (v : Lang.Val) :
    checkWellFormedValPtr what (Lang.encodeVal v) = .ok (Lang.encodeVal v) := by
  simp [checkWellFormedValPtr, isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal v)]
private theorem env_cons_tag_beq (v : Lang.Val) (rest : Lang.Env) : ((Lang.encodeEnv (v :: rest)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
private theorem env_nil_tag_beq : ((Lang.encodeEnv []).tag == Tag.envCons) = false := by simp [Lang.encodeEnv, envEmptyPtr, tag_ne_of_toNat_ne]

private def PtrStepCoreAgrees (store : Store) (co : Lang.CommOracle) (st : Lang.State) : Prop :=
  exceptWP (ptrStepCore store ⟨Lang.encodeControl st.control, Lang.encodeEnv st.env, Lang.encodeCont st.cont⟩)
    fun ns =>
      ns.2.HashConsistent ∧
      isCanonicalPtr ns.1.ctrl = true ∧
      (HasLane1Collision (eqStepQueries st) ∨
        ∃ st' : Lang.State, Lang.CEK.step? co st = some st' ∧
          ns.1.toVec = Lang.encodeState st')

private theorem isCanonicalPtr_of_toVec_encodeState {ns : PtrState} {st' : Lang.State}
    (h : ns.toVec = Lang.encodeState st') : isCanonicalPtr ns.ctrl = true := by
  have h0 : ns.ctrl.tag = (Lang.encodeControl st'.control).tag := congrArg (·[0]) h
  have h1 : ns.ctrl.hash = (Lang.encodeControl st'.control).hash := congrArg (·[1]) h
  have hctrl : ns.ctrl = Lang.encodeControl st'.control := by
    cases hns : ns.ctrl with | mk t1 h1' =>
    cases hst : Lang.encodeControl st'.control with | mk t2 h2' =>
    rw [hns, hst] at h0 h1; dsimp only at h0 h1; subst h0; subst h1; rfl
  rw [hctrl]; exact isCanonicalPtr_encodeControl st'.control

private theorem finish_ok {store' : Store} {co : Lang.CommOracle} {st st' : Lang.State} {ns : PtrState}
    (hs' : store'.HashConsistent) (hstep : Lang.CEK.step? co st = some st')
    (hvec : ns.toVec = Lang.encodeState st') :
    exceptWP (.ok (ns, store')) fun r =>
      r.2.HashConsistent ∧ isCanonicalPtr r.1.ctrl = true ∧
      (HasLane1Collision (eqStepQueries st) ∨
        ∃ st' : Lang.State, Lang.CEK.step? co st = some st' ∧ r.1.toVec = Lang.encodeState st') :=
  ⟨hs', isCanonicalPtr_of_toVec_encodeState hvec, Or.inr ⟨st', hstep, hvec⟩⟩

private theorem exceptWP_ite_true {α : Type} {c : Prop} [Decidable c] {t e : Except String α} {P : α → Prop}
    (hc : c) (ht : exceptWP t P) : exceptWP (if c then t else e) P := by simpa [hc] using ht

private theorem exceptWP_ite_false {α : Type} {c : Prop} [Decidable c] {t e : Except String α} {P : α → Prop}
    (hc : ¬ c) (he : exceptWP e P) : exceptWP (if c then t else e) P := by simpa [hc] using he

local macro "reduce_ptrStepCore" : tactic =>
  `(tactic| (
    unfold ptrStepCore
    repeat' (first
      | (with_reducible apply exceptWP_ite_true; focus (simp [Lang.encodeControl, Lang.encodeExpr, Lang.encodeCont, outermostPtr, isValTag_encodeVal]; done))
      | (with_reducible apply exceptWP_ite_false; focus (simp [Lang.encodeControl, Lang.encodeExpr, Lang.encodeCont, outermostPtr, isValTag, tag_ne_of_toNat_ne]; done)))))

local macro "close_toVec" : tactic =>
  `(tactic| simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr,
      Lang.encodeVal, Lang.encodeEnv, Lang.encodeCont, Store.internPair_fst, Store.mkPair_fst, Lang.mkPair])

local macro "close_hc" : tactic =>
  `(tactic| (
    repeat' (first | apply Store.internPair_consistent | apply Store.mkPair_consistent)
    assumption))

private inductive EnvStep4 | hit (v : Lang.Val) | cont (idx4 : Nat) (rest : Lang.Env) | err

private def envStep4 (idx : Nat) (env : Lang.Env) : EnvStep4 :=
  match idx, env with
  | 0, v0 :: _ => .hit v0
  | 1, _ :: v1 :: _ => .hit v1
  | 2, _ :: _ :: v2 :: _ => .hit v2
  | 3, _ :: _ :: _ :: v3 :: _ => .hit v3
  | idx' + 4, _ :: _ :: _ :: _ :: rest4 => .cont idx' rest4
  | _, _ => .err

private theorem envLookup4_wp {store : Store} {w0 w1 w2 w3 : String}
    {sEnv : Lang.Env} {idx : Nat}
    (onHit onCont : Ptr VestaFp → Except String (PtrState × Store))
    {P : PtrState × Store → Prop} (hidx : idx < Pasta.q)
    (hp : ∀ k v vs, k < 4 → sEnv.drop k = v :: vs → storeHasPair store (Lang.encodeVal v) (Lang.encodeEnv vs))
    (hhit : ∀ v, envStep4 idx sEnv = .hit v → exceptWP (onHit (Lang.encodeVal v)) P)
    (hcont : ∀ idx4 rest4, idx = idx4 + 4 → envStep4 idx sEnv = .cont idx4 rest4 →
      exceptWP (onCont (Lang.encodeEnv rest4)) P)
    (herr : envStep4 idx sEnv = .err → P (PtrState.errorState, store)) :
    exceptWP (if (Lang.encodeEnv sEnv).tag == Tag.envCons then do
        let (v0, r0) ← unpair store w0 (Lang.encodeEnv sEnv)
        if VestaFp.ofNat idx == VestaFp.ofNat 0 then onHit v0
        else if r0.tag == Tag.envCons then do
          let (v1, r1) ← unpair store w1 r0
          if VestaFp.ofNat idx == VestaFp.ofNat 1 then onHit v1
          else if r1.tag == Tag.envCons then do
            let (v2, r2) ← unpair store w2 r1
            if VestaFp.ofNat idx == VestaFp.ofNat 2 then onHit v2
            else if r2.tag == Tag.envCons then do
              let (v3, r3) ← unpair store w3 r2
              if VestaFp.ofNat idx == VestaFp.ofNat 3 then onHit v3
              else onCont r3
            else .ok (PtrState.errorState, store)
          else .ok (PtrState.errorState, store)
        else .ok (PtrState.errorState, store)
      else .ok (PtrState.errorState, store)) P := by
  rcases sEnv with _ | ⟨v0, r0⟩
  · simpa [env_nil_tag_beq, exceptWP] using herr (by cases idx <;> simp [envStep4])
  simp only [env_cons_tag_beq, ↓reduceIte, bind, Except.bind, unpair_encodeEnv_cons (hp 0 v0 r0 (by omega) rfl), vestaFp_ofNat_beq_small hidx (j := 0) (by omega)]
  by_cases h0 : idx = 0
  · subst h0; simpa using hhit v0 rfl
  simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
  rcases r0 with _ | ⟨v1, r1⟩
  · simpa [env_nil_tag_beq, exceptWP] using herr (by cases idx with | zero => omega | succ _ => simp [envStep4])
  simp only [env_cons_tag_beq, ↓reduceIte, unpair_encodeEnv_cons (hp 1 v1 r1 (by omega) rfl), vestaFp_ofNat_beq_small hidx (j := 1) (by omega)]
  by_cases h1 : idx = 1
  · subst h1; simpa using hhit v1 rfl
  simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
  rcases r1 with _ | ⟨v2, r2⟩
  · simpa [env_nil_tag_beq, exceptWP] using herr (by rcases idx with _ | _ | _ <;> first | omega | simp [envStep4])
  simp only [env_cons_tag_beq, ↓reduceIte, unpair_encodeEnv_cons (hp 2 v2 r2 (by omega) rfl), vestaFp_ofNat_beq_small hidx (j := 2) (by omega)]
  by_cases h2 : idx = 2
  · subst h2; simpa using hhit v2 rfl
  simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
  rcases r2 with _ | ⟨v3, r3⟩
  · simpa [env_nil_tag_beq, exceptWP] using herr (by rcases idx with _ | _ | _ | _ <;> first | omega | simp [envStep4])
  simp only [env_cons_tag_beq, ↓reduceIte, unpair_encodeEnv_cons (hp 3 v3 r3 (by omega) rfl), vestaFp_ofNat_beq_small hidx (j := 3) (by omega)]
  by_cases h3 : idx = 3
  · subst h3; simpa using hhit v3 rfl
  simp only [beq_false_of_ne h3, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨idx4, rfl⟩ : ∃ idx4, idx = idx4 + 4 := ⟨idx - 4, by omega⟩
  exact hcont idx4 r3 rfl rfl

private theorem cek_step_lookup_eq (co : Lang.CommOracle) (idx : Nat) (sEnv savedEnv : Lang.Env) (origCont : Lang.Cont) :
    Lang.CEK.step? co ⟨.lookup idx, sEnv, .lookup savedEnv origCont⟩ =
      match envStep4 idx sEnv with
      | .hit v => some ⟨.expr (.val v), savedEnv, origCont⟩
      | .cont idx4 rest4 => some ⟨.lookup idx4, rest4, .lookup savedEnv origCont⟩
      | .err => some Lang.State.errorState := by
  rcases idx with _ | _ | _ | _ | idx4 <;>
    rcases sEnv with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl

private theorem cek_step_var_eq (co : Lang.CommOracle) (idx : Nat) (sEnv : Lang.Env) (k : Lang.Cont)
    (hkTerm : ¬ (k = .terminal ∨ k = .error)) :
    Lang.CEK.step? co ⟨.expr (.var idx), sEnv, k⟩ =
      match envStep4 idx sEnv with
      | .hit v => some ⟨.expr (.val v), sEnv, k⟩
      | .cont idx4 rest4 => some ⟨.lookup idx4, rest4, .lookup sEnv k⟩
      | .err => some Lang.State.errorState := by
  cases k with
  | terminal => exact False.elim (hkTerm (Or.inl rfl))
  | error => exact False.elim (hkTerm (Or.inr rfl))
  | _ =>
    rcases idx with _ | _ | _ | _ | idx4 <;>
      rcases sEnv with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl

private theorem ptrStepCore_agrees_lookup (store : Store) (co : Lang.CommOracle)
    (idx : Nat) (sEnv : Lang.Env) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hidxLt : idx < Pasta.q) (hready : VarLookupStoreReady store ⟨.lookup idx, sEnv, k⟩) :
    PtrStepCoreAgrees store co ⟨.lookup idx, sEnv, k⟩ := by
  unfold PtrStepCoreAgrees; dsimp only
  cases k with
  | terminal => exact False.elim (hkTerm (Or.inl rfl))
  | error => exact False.elim (hkTerm (Or.inr rfl))
  | lookup savedEnv origCont =>
    have hpk := hready.2 savedEnv origCont rfl
    reduce_ptrStepCore; simp only [Lang.encodeControl]
    refine envLookup4_wp
      (fun v0 => do let v0 ← checkWellFormedValPtr "lookup" v0; let (savedEnv, origCont) ← unpair store "lookupCont" (Lang.encodeCont (.lookup savedEnv origCont)); .ok (⟨v0, savedEnv, origCont⟩, store))
      (fun r3 => .ok (⟨⟨Tag.lookupCtrl, VestaFp.ofNat idx - VestaFp.ofNat 4⟩, r3, Lang.encodeCont (.lookup savedEnv origCont)⟩, store))
      hidxLt hready.1 (fun v hv => ?_) (fun idx4 rest4 hidxEq hcont => ?_) (fun herr => ?_)
    · simp only [bind, Except.bind, checkWellFormedValPtr_encodeVal, Lang.encodeCont, unpair_eq hpk]
      exact finish_ok hs (by rw [cek_step_lookup_eq, hv]) (by close_toVec)
    · subst hidxEq; simp only [vestaFp_ofNat_add4_sub4]
      exact finish_ok hs (by rw [cek_step_lookup_eq, hcont]) (by close_toVec)
    · exact finish_ok hs (by rw [cek_step_lookup_eq, herr]) ptrState_errorState_eq
  | _ =>
    reduce_ptrStepCore
    exact finish_ok hs (by simp [Lang.CEK.step?]) ptrState_errorState_eq

private theorem ptrStepCore_agrees_var (store : Store) (co : Lang.CommOracle)
    (idx : Nat) (sEnv : Lang.Env) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hidxLt : idx < Pasta.q) (hready : VarLookupStoreReady store ⟨.expr (.var idx), sEnv, k⟩) :
    PtrStepCoreAgrees store co ⟨.expr (.var idx), sEnv, k⟩ := by
  unfold PtrStepCoreAgrees; dsimp only
  reduce_ptrStepCore; simp only [Lang.encodeControl, Lang.encodeExpr]
  refine envLookup4_wp
    (fun v0 => do let v0 ← checkWellFormedValPtr "var" v0; .ok (⟨v0, Lang.encodeEnv sEnv, Lang.encodeCont k⟩, store))
    (fun r3 => let (lkCont, store1) := store.internPair Tag.lookupCont (Lang.encodeEnv sEnv) (Lang.encodeCont k); .ok (⟨⟨Tag.lookupCtrl, VestaFp.ofNat idx - VestaFp.ofNat 4⟩, r3, lkCont⟩, store1))
    hidxLt hready.1 (fun v hv => ?_) (fun idx4 rest4 hidxEq hcont => ?_) (fun herr => ?_)
  · simp only [bind, Except.bind, checkWellFormedValPtr_encodeVal]
    exact finish_ok hs (by rw [cek_step_var_eq _ _ _ _ hkTerm, hv]) (by close_toVec)
  · subst hidxEq; simp only [vestaFp_ofNat_add4_sub4]
    exact finish_ok (by close_hc) (by rw [cek_step_var_eq _ _ _ _ hkTerm, hcont]) (by close_toVec)
  · exact finish_ok hs (by rw [cek_step_var_eq _ _ _ _ hkTerm, herr]) ptrState_errorState_eq

private theorem except_bind_ok {α β : Type} (a : α) (f : α → Except String β) :
    ((Except.ok a : Except String α) >>= f) = f a := rfl

private theorem exceptWP_bind_cont {α β : Type} {x : Except String α} {f : α → Except String β}
    {P : β → Prop} (h : exceptWP x fun a => exceptWP (f a) P) : exceptWP (x >>= f) P := by
  cases x with | error _ => exact h | ok a => exact h

private theorem exceptWP_mono {α : Type} {x : Except String α} {P Q : α → Prop}
    (hx : exceptWP x P) (h : ∀ a, P a → Q a) : exceptWP x Q := by
  cases x with | error _ => exact hx | ok a => exact h a hx

private def binop2Finish (store : Store) (env k : Ptr VestaFp)
    (opt : Option (Ptr VestaFp × Store)) : Except String (PtrState × Store) :=
  match opt with
  | some (v', store1) => .ok (⟨v', env, k⟩, store1)
  | none => .ok (PtrState.errorState, store)

private theorem ptrStepCore_val_unop_eq {store : Store} {st : PtrState}
    (hv : isValTag st.ctrl.tag = true) (hk : st.cont.tag = Tag.unopCont) :
    ptrStepCore store st = (do
      let (opPtr, k) ← unpair store "unopCont" st.cont
      match ← evalPtrOp1 store opPtr st.ctrl with
      | some (v', store1) => .ok (⟨v', st.env, k⟩, store1)
      | none => .ok (PtrState.errorState, store)) := by
  unfold ptrStepCore
  simp only [hv, hk, ↓reduceIte, beq_self_eq_true, tag_ne_of_toNat_ne, beq_iff_eq,
    tag_unopCont_toNat, tag_outermost_toNat, tag_argCont_toNat, tag_funcCont_toNat,
    tag_letCont_toNat, tag_ifCont_toNat, Nat.reduceEqDiff, not_false_eq_true, ne_eq]
  congr 1

private theorem ptrStepCore_val_binop2_eq {store : Store} {st : PtrState}
    (hv : isValTag st.ctrl.tag = true) (hk : st.cont.tag = Tag.binop2Cont) :
    ptrStepCore store st = (do
      let (pOpV1, k) ← unpair store "binop2Cont" st.cont
      let (opPtr, v1) ← unpair store "binop2Cont.opV1" pOpV1
      binop2Finish store st.env k (evalPtrOp2 store opPtr v1 st.ctrl)) := by
  unfold ptrStepCore binop2Finish
  simp only [hv, hk, ↓reduceIte, beq_self_eq_true, tag_ne_of_toNat_ne, beq_iff_eq,
    tag_binop2Cont_toNat, tag_outermost_toNat, tag_argCont_toNat, tag_funcCont_toNat,
    tag_letCont_toNat, tag_ifCont_toNat, tag_unopCont_toNat, tag_binop1Cont_toNat,
    Nat.reduceEqDiff, not_false_eq_true, ne_eq]
  congr 1

private theorem ptrStepCore_agrees_val_unop (store : Store) (co : Lang.CommOracle)
    (v : Lang.Val) (op : Lang.Op1) (sEnv : Lang.Env) (k' : Lang.Cont)
    (hs : store.HashConsistent) (hready : ValContStoreReady store co v (.unop op k')) :
    PtrStepCoreAgrees store co ⟨.expr (.val v), sEnv, .unop op k'⟩ := by
  unfold PtrStepCoreAgrees; dsimp only [ValContStoreReady] at hready ⊢
  rw [ptrStepCore_val_unop_eq (by simp only [Lang.encodeControl, Lang.encodeExpr]; exact isValTag_encodeVal v) rfl]
  have hunp : unpair store "unopCont" (Lang.encodeCont (.unop op k')) = .ok (op1Ptr op, Lang.encodeCont k') := by
    simp only [Lang.encodeCont, unpair_eq hready.1]
  have hctrl : Lang.encodeControl (.expr (.val v)) = Lang.encodeVal v := rfl
  rw [hunp, hctrl, except_bind_ok]
  apply exceptWP_bind_cont
  have hop1 := evalPtrOp1_agrees_evalOp1 store co op v hs hready.2.1 (fun hop => by
    by_cases hcn : ∃ d, v = .comm d ∨ v = .num d
    · obtain ⟨d, hd⟩ := hcn; obtain ⟨sec, v', hco, hst⟩ := hready.2.2 hop d hd
      exact Or.inl ⟨d, hd, sec, v', hco, hst⟩
    · exact Or.inr (by push Not at hcn; exact hcn))
  refine exceptWP_mono hop1 fun opt hpost => ?_
  cases opt with
  | none =>
    exact finish_ok (st' := .errorState) hs (by unfold Lang.CEK.step?; dsimp only; rw [hpost]) ptrState_errorState_eq
  | some rs =>
    rcases rs with ⟨rPtr, rStore⟩; obtain ⟨hs', v', hopOk, hres⟩ := hpost
    exact finish_ok (st' := ⟨.expr (.val v'), sEnv, k'⟩) hs' (by unfold Lang.CEK.step?; dsimp only; rw [hopOk])
      (by simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr, hres])

private theorem ptrStepCore_agrees_val_binop2 (store : Store) (co : Lang.CommOracle)
    (v v1 : Lang.Val) (op : Lang.Op2) (sEnv : Lang.Env) (k' : Lang.Cont)
    (hs : store.HashConsistent)
    (hwf1 : Val.WellFormed v1) (hwfv : Val.WellFormed v)
    (hss1 : Val.ShortSyms v1) (hssv : Val.ShortSyms v)
    (hready : ValContStoreReady store co v (.binop2 op v1 k')) :
    PtrStepCoreAgrees store co ⟨.expr (.val v), sEnv, .binop2 op v1 k'⟩ := by
  unfold PtrStepCoreAgrees; dsimp only [ValContStoreReady] at hready ⊢
  rw [ptrStepCore_val_binop2_eq (by simp only [Lang.encodeControl, Lang.encodeExpr]; exact isValTag_encodeVal v) rfl]
  have hunp1 : unpair store "binop2Cont" (Lang.encodeCont (.binop2 op v1 k')) =
      .ok (Lang.mkPair (op2Ptr op) (Lang.encodeVal v1), Lang.encodeCont k') := by
    simp only [Lang.encodeCont, unpair_eq hready.1]
  have hctrl : Lang.encodeControl (.expr (.val v)) = Lang.encodeVal v := rfl
  rw [hunp1, hctrl, except_bind_ok]; dsimp only; rw [unpair_mkPair hready.2, except_bind_ok]
  rcases evalPtrOp2_agrees_evalOp2 store op v1 v hs hwf1 hwfv hss1 hssv with ⟨rfl, hne, hcol⟩ | hres
  · have heqRes : evalPtrOp2 store (op2Ptr .eq) (Lang.encodeVal v1) (Lang.encodeVal v) =
        some (boolPtr (Lang.encodeVal v1 == Lang.encodeVal v), store) := by
      unfold evalPtrOp2; rw [op2Ptr_hash_toNat]; simp [op2Ptr, Op2.code]
    rw [heqRes]; dsimp only [binop2Finish, exceptWP]
    exact ⟨hs, isCanonicalPtr_boolPtr _, Or.inl (by simp [eqStepQueries, hne, hcol])⟩
  · generalize ho : evalPtrOp2 store (op2Ptr op) (Lang.encodeVal v1) (Lang.encodeVal v) = opt at hres ⊢
    cases opt with
    | none =>
      dsimp only [binop2Finish]
      exact finish_ok (st' := .errorState) hs (by unfold Lang.CEK.step?; dsimp only; rw [hres]) ptrState_errorState_eq
    | some rs =>
      rcases rs with ⟨rPtr, rStore⟩; obtain ⟨hs', v', hopOk, hptr⟩ := hres; dsimp only [binop2Finish]
      exact finish_ok (st' := ⟨.expr (.val v'), sEnv, k'⟩) hs' (by unfold Lang.CEK.step?; dsimp only; rw [hopOk])
        (by simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr, hptr])

private theorem ptrStepCore_agrees_val (store : Store) (co : Lang.CommOracle)
    (v : Lang.Val) (sEnv : Lang.Env) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hwf : State.WellFormed ⟨.expr (.val v), sEnv, k⟩)
    (hss : State.ShortSyms ⟨.expr (.val v), sEnv, k⟩)
    (hready : ValContStoreReady store co v k) :
    PtrStepCoreAgrees store co ⟨.expr (.val v), sEnv, k⟩ := by
  unfold PtrStepCoreAgrees; dsimp only
  cases k with
  | terminal => exact False.elim (hkTerm (Or.inl rfl))
  | error => exact False.elim (hkTerm (Or.inr rfl))
  | outermost => reduce_ptrStepCore; exact finish_ok hs rfl (by close_toVec)
  | lookup _ _ => reduce_ptrStepCore; exact finish_ok hs rfl ptrState_errorState_eq
  | arg argE savedEnv k' =>
    dsimp only [ValContStoreReady] at hready; reduce_ptrStepCore
    simp only [Lang.encodeControl, Lang.encodeExpr, Lang.encodeCont, bind, Except.bind, unpair_eq hready.1, unpair_mkPair hready.2]
    exact finish_ok (by close_hc) rfl (by close_toVec)
  | func fnVal k' =>
    dsimp only [ValContStoreReady] at hready; reduce_ptrStepCore
    simp only [Lang.encodeControl, Lang.encodeExpr, Lang.encodeCont, bind, Except.bind, unpair_eq hready.1]
    cases fnVal with
    | closure body cEnv =>
      simp only [Lang.encodeVal, beq_self_eq_true, ↓reduceIte, unpair_eq (hready.2.1 body cEnv rfl)]
      exact finish_ok (by close_hc) rfl (by close_toVec)
    | recClosure fnBody cEnv =>
      have hne : (Tag.recClosure == Tag.closure) = false := beq_false_of_ne (tag_ne_of_toNat_ne (by simp))
      simp only [Lang.encodeVal, hne, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, unpair_eq (hready.2.2 fnBody cEnv rfl)]
      exact finish_ok (by close_hc) rfl (by close_toVec)
    | _ =>
      rw [ite_eq_right (by simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne]),
          ite_eq_right (by simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne])]
      exact finish_ok hs rfl ptrState_errorState_eq
  | let_ body savedEnv k' =>
    dsimp only [ValContStoreReady] at hready; reduce_ptrStepCore
    simp only [Lang.encodeControl, Lang.encodeExpr, Lang.encodeCont, bind, Except.bind, unpair_eq hready.1, unpair_mkPair hready.2]
    exact finish_ok (by close_hc) rfl (by close_toVec)
  | if_ thenE elseE savedEnv k' =>
    dsimp only [ValContStoreReady] at hready; reduce_ptrStepCore
    simp only [Lang.encodeControl, Lang.encodeExpr, Lang.encodeCont, bind, Except.bind,
      unpair_eq hready.1, unpair_mkPair hready.2.1, unpair_mkPair hready.2.2]
    by_cases hvnil : v = .nil
    · subst hvnil; simp only [Lang.encodeVal, nilPtr, beq_self_eq_true, ↓reduceIte]
      exact finish_ok (st' := ⟨.expr elseE, savedEnv, k'⟩) hs (by simp [Lang.CEK.step?]) (by close_toVec)
    · have hne : ((Lang.encodeVal v).tag == Tag.nil) = false := by
        cases v <;> simp [Lang.encodeVal, tag_ne_of_toNat_ne] at hvnil ⊢
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact finish_ok (st' := ⟨.expr thenE, savedEnv, k'⟩) hs (by simp [Lang.CEK.step?, beq_false_of_ne hvnil]) (by close_toVec)
  | unop op k' => exact ptrStepCore_agrees_val_unop store co v op sEnv k' hs hready
  | binop1 op a2 savedEnv k' =>
    dsimp only [ValContStoreReady] at hready; reduce_ptrStepCore
    simp only [Lang.encodeControl, Lang.encodeExpr, Lang.encodeCont, bind, Except.bind,
      unpair_eq hready.1, unpair_mkPair hready.2.1, unpair_mkPair hready.2.2]
    exact finish_ok (by close_hc) rfl (by close_toVec)
  | binop2 op v1 k' =>
    exact ptrStepCore_agrees_val_binop2 store co v v1 op sEnv k' hs hwf.2.2.1 hwf.1 hss.2.2.1 hss.1 hready

local macro "close_compound" hready:ident "," k:ident "," hkTerm:ident "," st':term : tactic =>
  `(tactic| (
    reduce_ptrStepCore; simp only [Lang.encodeControl, Lang.encodeExpr, bind, Except.bind, unpair_eq $hready]
    exact finish_ok (st' := $st') (by close_hc) (by cases h_ : ($k : Lang.Cont) <;> simp [Lang.CEK.step?, h_] at $hkTerm ⊢) (by close_toVec)))

private theorem ptrStepCore_agrees_compound (store : Store) (co : Lang.CommOracle)
    (e : Lang.Expr) (sEnv : Lang.Env) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hnotVal : ∀ v, e ≠ .val v) (hnotVar : ∀ idx, e ≠ .var idx)
    (hready : CompoundStoreReady store e) :
    PtrStepCoreAgrees store co ⟨.expr e, sEnv, k⟩ := by
  unfold PtrStepCoreAgrees; dsimp only
  cases e with
  | val v => exact absurd rfl (hnotVal v)
  | var idx => exact absurd rfl (hnotVar idx)
  | lam body => close_compound hready, k, hkTerm, ⟨.expr (.val (.closure body sEnv)), sEnv, k⟩
  | letrec fnBody body => close_compound hready, k, hkTerm, ⟨.expr body, .recClosure fnBody sEnv :: sEnv, k⟩
  | app fnE argE => close_compound hready, k, hkTerm, ⟨.expr fnE, sEnv, .arg argE sEnv k⟩
  | let_ rhs body => close_compound hready, k, hkTerm, ⟨.expr rhs, sEnv, .let_ body sEnv k⟩
  | if_ condE thenE elseE => close_compound hready, k, hkTerm, ⟨.expr condE, sEnv, .if_ thenE elseE sEnv k⟩
  | unop op argE => close_compound hready, k, hkTerm, ⟨.expr argE, sEnv, .unop op k⟩
  | binop op arg1 arg2 =>
    dsimp only [CompoundStoreReady] at hready; reduce_ptrStepCore
    simp only [Lang.encodeControl, Lang.encodeExpr, bind, Except.bind, unpair_eq hready.1, unpair_mkPair hready.2]
    exact finish_ok (st' := ⟨.expr arg1, sEnv, .binop1 op arg2 sEnv k⟩) (by close_hc) (by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢) (by close_toVec)

/-- Single-step agreement between `ptrStep` and `Lang.CEK.step?` (`vcgen` over `Except String`):
from any well-formed `Lang.State` whose `Store` is `HashConsistent` and satisfies `StepStoreReady`,
`ptrStep` succeeds, preserves `Store.HashConsistent`, and produces the exact encoded successor of
`Lang.CEK.step?` (up to finite-query `HasLane1Collision (eqStepQueries st)`). -/
theorem ptrStep_agrees_cek (store : Store) (co : Lang.CommOracle) (st : Lang.State)
    (hs : store.HashConsistent)
    (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hready : StepStoreReady store co st) :
    exceptWP (ptrStep store (PtrState.ofVec (Lang.encodeState st))) fun ns =>
      ns.2.HashConsistent ∧
      (HasLane1Collision (eqStepQueries st) ∨
        ∃ st' : Lang.State, Lang.CEK.step? co st = some st' ∧
          ns.1.toVec = Lang.encodeState st') := by
  rw [ptrState_ofVec_encodeState]; rcases st with ⟨ctrl, sEnv, k⟩
  by_cases hkTerm : k = .terminal ∨ k = .error
  · rcases hkTerm with rfl | rfl <;>
      simp [ptrStep, Lang.encodeCont, terminalPtr, errorContPtr, Lang.CEK.step?, PtrState.toVec, Lang.encodeState, exceptWP, hs]
  · have hnotTerm : (Lang.encodeCont k).tag ≠ Tag.terminal ∧ (Lang.encodeCont k).tag ≠ Tag.error := by
      cases k <;> simp [Lang.encodeCont, outermostPtr, tag_ne_of_toNat_ne] at hkTerm ⊢
    have hstepCore : PtrStepCoreAgrees store co ⟨ctrl, sEnv, k⟩ := by
      unfold StepStoreReady at hready; simp only [hkTerm, ↓reduceIte] at hready
      cases ctrl with
      | lookup idx => exact ptrStepCore_agrees_lookup store co idx sEnv k hs hkTerm hwf.1 hready
      | expr e => cases e with
        | val v => exact ptrStepCore_agrees_val store co v sEnv k hs hkTerm hwf hss hready
        | var idx => exact ptrStepCore_agrees_var store co idx sEnv k hs hkTerm hwf.1 hready
        | _ => exact ptrStepCore_agrees_compound store co _ sEnv k hs hkTerm (fun _ h => by cases h) (fun _ h => by cases h) hready
    rw [PtrStepCoreAgrees, exceptWP_iff] at hstepCore; obtain ⟨ns, hns, hcons', hcan', hres⟩ := hstepCore
    have hnotTermB : (((Lang.encodeCont k).tag == Tag.terminal) || ((Lang.encodeCont k).tag == Tag.error)) = false := by
      simp [hnotTerm.1, hnotTerm.2]
    simp only [ptrStep, hnotTermB, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hns, checkCanonicalCtrl, hcan', exceptWP]
    exact ⟨hcons', hres⟩

end PtrStepVerification

/-! ## `ptrRunCheckpoints`, `prepareTrace`, and `ExactHonestStep` (`D78`) -/

section TraceAndExactHonestStep

private theorem cek_steps_det {co : Lang.CommOracle} {k : Nat} {st st1 st2 : Lang.State}
    (h1 : Lang.CEK.Steps co k st st1) (h2 : Lang.CEK.Steps co k st st2) : st1 = st2 := by
  induction h1 generalizing st2 with
  | refl _ => cases h2; rfl
  | step hs1 _ ih => cases h2 with | step hs2 hrest2 => have := Option.some.inj (hs2.symm.trans hs1); subst this; exact ih hrest2

private theorem cekEqTraceQueries_sub_succ (co : Lang.CommOracle) (r : Nat) (st : Lang.State) :
    QuerySub (cekEqTraceQueries co r st) (cekEqTraceQueries co (r + 1) st) := by
  induction r generalizing st with
  | zero => exact querySub_nil _
  | succ r' ih =>
    intro q hq; unfold cekEqTraceQueries at hq ⊢
    rcases List.mem_append.mp hq with h1 | h2
    · exact List.mem_append_left _ h1
    · apply List.mem_append_right; cases hst : Lang.CEK.step? co st with
      | none => simp [hst] at h2 | some st1 => simp only [hst] at h2 ⊢; exact ih st1 q h2

/-- Every single verified CEK step with `StepStoreReady` satisfies `ExactHonestStep lurkStepCircuit`
(`D78`), connecting the pointer VM directly to Nova's IVC honest-step contract. -/
theorem lurkStep_exactHonestStep (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (store : Store) (st st' : Lang.State) (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hready : StepStoreReady store co st) (hNoCol : ¬ HasLane1Collision (eqStepQueries st))
    (hstep : Lang.CEK.step? co st = some st') :
    ExactHonestStep lurkStepCircuit store (Lang.encodeState st) (Lang.encodeState st') := by
  intro H proj n h env zIn hproj hzIn hh
  have ⟨hc, hres⟩ := lurkStepBody_complete_exact proj co hCoWF n h env zIn st hwf hss hzIn (hproj ▸ hready) hh
  rcases hres with hcol | ⟨st1, _, _, hstep1, hout⟩
  · exact False.elim (hNoCol hcol)
  · have := Option.some.inj (hstep1.symm.trans hstep); subst this; exact ⟨hc, hout⟩

/-- Every `rc`-step CEK cycle with `StepStoreReady` along all `rc` frames satisfies
`ExactHonestStep (lurkMultiStepCircuit rc)` (`D78`). -/
theorem lurkMultiStep_exactHonestStep (rc : Nat) (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (store : Store) (st st' : Lang.State) (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hNoCol : ¬ HasLane1Collision (cekEqTraceQueries co rc st))
    (hready : ∀ (k : Nat) (st_k : Lang.State), k < rc → Lang.CEK.Steps co k st st_k → StepStoreReady store co st_k)
    (hsteps : Lang.CEK.Steps co rc st st') :
    ExactHonestStep (lurkMultiStepCircuit rc) store (Lang.encodeState st) (Lang.encodeState st') := by
  intro H proj n h env zIn hproj hzIn hh
  have hNoPrev : ¬ HasLane1Collision (cekEqTraceQueries co (rc - 1) st) := fun hcol =>
    hNoCol (by cases rc with | zero => exact hcol | succ r => exact hcol.mono (cekEqTraceQueries_sub_succ co r st))
  have ⟨hc, hres⟩ := lurkMultiStepBody_complete_exact proj co hCoWF rc n h env zIn st hwf hss hzIn hNoPrev
    (fun k st_k hk hsk => hproj ▸ hready k st_k hk hsk) hh
  rcases hres with hcol | ⟨st1, _, _, hsteps1, hout⟩
  · exact False.elim (hNoCol hcol)
  · have := cek_steps_det hsteps1 hsteps; subst this; exact ⟨hc, hout⟩

/-- `ptrRunCheckpoints.go` unconditionally preserves `Store.HashConsistent`. -/
theorem ptrRunCheckpoints_go_consistent (rc : Nat) :
    ∀ (remFuel steps : Nat) (s sEnd : Store) (cur pEnd : PtrState)
      (ckpts ckptsOut : Array (Vector VestaFp 6)) (numSteps : Nat),
      s.HashConsistent →
      ptrRunCheckpoints.go rc remFuel steps s cur ckpts = .ok (pEnd, sEnd, numSteps, ckptsOut) →
      sEnd.HashConsistent
  | remFuel, steps, s, sEnd, cur, pEnd, ckpts, ckptsOut, numSteps, hs, h => by
    unfold ptrRunCheckpoints.go at h; split at h
    · cases h; exact hs
    · cases remFuel with
      | zero => cases h
      | succ remFuel' =>
        rw [except_bind_eq_ok] at h; obtain ⟨ns, hstep, hrest⟩ := h
        exact ptrRunCheckpoints_go_consistent rc remFuel' (steps + 1) ns.2 sEnd ns.1 pEnd _ ckptsOut numSteps (ptrStep_consistent hs hstep) hrest

/-- `ptrRunCheckpoints` unconditionally preserves `Store.HashConsistent`. -/
theorem ptrRunCheckpoints_consistent {rc fuel numSteps : Nat} {s sEnd : Store}
    {st pEnd : PtrState} {ckpts : Array (Vector VestaFp 6)} (hs : s.HashConsistent)
    (h : ptrRunCheckpoints rc fuel s st = .ok (pEnd, sEnd, numSteps, ckpts)) : sEnd.HashConsistent := by
  unfold ptrRunCheckpoints at h; split at h; · cases h
  · exact ptrRunCheckpoints_go_consistent rc fuel 0 s sEnd st pEnd #[] ckpts numSteps hs h

private theorem prepareTrace_ok_elim {rc fuel : Nat} {expr : Lang.Expr} {initComms : Lang.CommMap} {tr : LurkTrace}
    (h : prepareTrace rc expr fuel initComms = .ok tr) :
    expr.isWellFormed = true ∧ expr.hasShortSyms = true ∧ tr.rc = rc ∧
    let initRes := (Store.empty.internCommMap initComms).internState (Lang.State.init expr)
    tr.z0 = initRes.1 ∧ ∃ pEnd, ptrRunCheckpoints rc fuel initRes.2 (PtrState.ofVec initRes.1) =
      .ok (pEnd, tr.store, tr.numSteps, tr.ckpts) := by
  unfold prepareTrace at h
  by_cases hrc : (rc == 0) = true; · simp [hrc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  by_cases hfuel : (fuel == 0) = true; · simp [hrc, hfuel, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  by_cases hwf : expr.isWellFormed = true
  · by_cases hss : expr.hasShortSyms = true
    · simp only [hrc, hfuel, hwf, hss, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
      revert h; generalize (forIn (m := Except String) initComms.toList PUnit.unit _) = loopRes; intro h
      cases loopRes with
      | error _ => cases h
      | ok _ =>
        dsimp only at h
        cases hrun : ptrRunCheckpoints rc fuel ((Store.empty.internCommMap initComms).internState (Lang.State.init expr)).2
            (PtrState.ofVec ((Store.empty.internCommMap initComms).internState (Lang.State.init expr)).1) with
        | error _ => simp only [hrun] at h; cases h
        | ok res =>
          rcases res with ⟨pEnd, fullStore, numSteps, ckpts⟩; simp only [hrun] at h
          by_cases h0 : (numSteps == 0 || ckpts.isEmpty) = true; · simp [h0, throw, throwThe, MonadExceptOf.throw] at h
          by_cases hcomp : (pEnd.cont.tag == Tag.terminal || pEnd.cont.tag == Tag.error) = true
          · simp only [h0, hcomp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; cases h; exact ⟨hwf, hss, rfl, rfl, pEnd, hrun⟩
          · simp [h0, hcomp, throw, throwThe, MonadExceptOf.throw] at h
    · simp [hrc, hfuel, hwf, hss, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [hrc, hfuel, hwf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- `prepareTrace` unconditionally produces a `Store.HashConsistent` trace store. -/
theorem prepareTrace_consistent {rc fuel : Nat} {expr : Lang.Expr} {initComms : Lang.CommMap}
    {tr : LurkTrace} (h : prepareTrace rc expr fuel initComms = .ok tr) : tr.store.HashConsistent := by
  obtain ⟨_, _, _, _, _, hrun⟩ := prepareTrace_ok_elim h
  exact ptrRunCheckpoints_consistent ((Store.internState_spec (Lang.State.init expr) _).2 (Store.internCommMap_consistent Store.consistent_empty initComms)) hrun

/-- Verified checkpoint-to-`ExactHonestStep` theorem for `ptrRunCheckpoints` / `prepareTrace`
(`D78`): every `rc`-frame cycle `(z_c, z_{c+1})` satisfies
`ExactHonestStep (lurkMultiStepCircuit tr.rc) tr.store z_c z_{c+1}`. -/
theorem prepareTrace_exactHonestStep {rc fuel : Nat} {expr : Lang.Expr} {initComms : Lang.CommMap}
    {tr : LurkTrace} (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (hprep : prepareTrace rc expr fuel initComms = .ok tr) (states : Nat → Lang.State)
    (hinit : states 0 = Lang.State.init expr)
    (hstep : ∀ t, Lang.CEK.step? co (states t) = some (states (t + 1)))
    (hready : ∀ t, StepStoreReady tr.store co (states t))
    (hNoCol : ∀ c, c < tr.ckpts.size → ¬ HasLane1Collision (cekEqTraceQueries co tr.rc (states (c * tr.rc))))
    (hckpts : ∀ c (hc : c < tr.ckpts.size), tr.ckpts[c]'hc = Lang.encodeState (states ((c + 1) * tr.rc))) :
    tr.store.HashConsistent ∧ tr.z0 = Lang.encodeState (states 0) ∧
    ∀ c (hc : c < tr.ckpts.size),
      let zPrev := if _h0 : c = 0 then tr.z0 else tr.ckpts[c - 1]'(by omega)
      ExactHonestStep (lurkMultiStepCircuit tr.rc) tr.store zPrev (tr.ckpts[c]'hc) := by
  have hcons := prepareTrace_consistent hprep
  obtain ⟨hwfB, hssB, _, hz0_eq, _, _⟩ := prepareTrace_ok_elim hprep
  have h0 : State.WellFormed (states 0) ∧ State.ShortSyms (states 0) ∧ tr.z0 = Lang.encodeState (states 0) := by
    rw [hinit]; exact ⟨⟨(expr_isWellFormed_eq_true_iff expr).mp hwfB, trivial, trivial⟩,
      ⟨(expr_hasShortSyms_eq_true_iff expr).mp hssB, trivial, trivial⟩, hz0_eq.trans (Store.internState_spec (Lang.State.init expr) _).1⟩
  have hwf_all : ∀ t, State.WellFormed (states t) ∧ State.ShortSyms (states t) := fun t => by
    induction t with | zero => exact ⟨h0.1, h0.2.1⟩ | succ t ih => exact cek_step?_preserves_wf_shortSyms hCoWF ih.1 ih.2 (hstep t)
  have hsteps_of : ∀ base k, Lang.CEK.Steps co k (states base) (states (base + k)) := fun base k => by
    induction k generalizing base with
    | zero => exact .refl _ | succ k ih => exact .step (hstep base) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (base + 1))
  refine ⟨hcons, h0.2.2, fun c hc => ?_⟩; dsimp only
  have hzPrev : (if _h0 : c = 0 then tr.z0 else tr.ckpts[c - 1]'(by omega)) = Lang.encodeState (states (c * tr.rc)) := by
    split_ifs with hc0; · subst hc0; simpa using h0.2.2
    · simpa [show c - 1 + 1 = c by omega] using hckpts (c - 1) (by omega)
  rw [hzPrev, hckpts c hc]; intro H
  exact lurkMultiStep_exactHonestStep tr.rc co hCoWF tr.store (states (c * tr.rc)) (states ((c + 1) * tr.rc))
    (hwf_all (c * tr.rc)).1 (hwf_all (c * tr.rc)).2 (hNoCol c hc)
    (fun k st_k _ hsk => by rw [cek_steps_det hsk (hsteps_of (c * tr.rc) k)]; exact hready _)
    (by simpa [Nat.succ_mul] using hsteps_of (c * tr.rc) tr.rc)

end TraceAndExactHonestStep

end LurkProofs.VM
