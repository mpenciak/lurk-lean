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
2. **`Store.Consistent`, `Store.Extends`, and `Store.intern*` invariants**:
   - `Store.Consistent`: every recorded pair/commitment preimage hashes back to its key.
   - `Store.internPair` / `Store.mkPair` / `Store.internComm` / `Store.internVal` / `internExpr` /
     `internEnv` / `internControl` / `internCont` / `internState` / `internCommMap` preserve
     `Store.Consistent` and return the exact canonical `Lang.encode*` pointers.
   - `Store.Extends` is reflexive, transitive, and preserves `StepStoreReady`.
3. **Single-step `ptrStep` verification (`vcgen`)**:
   - `evalPtrOp1_consistent`, `evalPtrOp2_consistent`, `ptrStep_consistent`: `ptrStep`
     unconditionally preserves `Store.Consistent`.
   - `evalPtrOp1_agrees_evalOp1`, `evalPtrOp2_agrees_evalOp2`, and `ptrStep_agrees_cek`: from any
     well-formed `Lang.State` whose `Store` satisfies `StepStoreReady`, `ptrStep` succeeds via
     `vcgen`, preserves `Store.Consistent`, and agrees with `Lang.CEK.step?` up to finite-query
     `HasLane1Collision (eqStepQueries st)`.
4. **Trace & checkpoint `ExactHonestStep` bridge (`D78`)**:
   - `lurkStep_exactHonestStep` & `lurkMultiStep_exactHonestStep`: every `StepStoreReady` single
     or `rc`-step CEK transition satisfies `ExactHonestStep` for `lurkStepCircuit` /
     `lurkMultiStepCircuit rc`.
   - `ptrRunCheckpoints_consistent`, `ptrRunCheckpoints_exactHonestStep`, and
     `prepareTrace_exactHonestStep`: every `rc`-step checkpoint transition produced by
     `ptrRunCheckpoints` / `prepareTrace` satisfies
     `ExactHonestStep (lurkMultiStepCircuit rc) fullStore z_c z_{c+1}` (up to finite
     `HasLane1Collision` on the cycle's `cekEqTraceQueries`).
-/

set_option experimental.vcgen true

@[expose] public section

namespace LurkProofs.VM

open Lurk
open Lurk.VM
open Lurk.Lang
open LurkProofs.Lang
open Lurk.Nova
open scoped Std.WP

/-! ## `Std.WP` Total-Correctness Semantics for `Except String` and `Option` -/

namespace PointerWP

/-- Total-correctness weakest precondition for `Except String`: succeeds (`.ok a`) and `post a`. -/
def exceptWP {α : Type} (e : Except String α) (post : α → Prop) : Prop :=
  match e with
  | .ok a => post a
  | .error _ => False

/-- Total-correctness weakest precondition for `Option`: succeeds (`some a`) and `post a`. -/
def optionWP {α : Type} (o : Option α) (post : α → Prop) : Prop :=
  match o with
  | some a => post a
  | none => False

scoped instance (priority := high) instWPExcept {α : Type} :
    Std.WP.WP (Except String α) α Prop Std.WP.EStackEnd where
  trans e := { apply := fun post _ => exceptWP e post }
  trans_monotone e := fun _ _ _ _ _ hpost h => by
    cases e with
    | error _ => exact False.elim h
    | ok a => exact hpost a h

scoped instance (priority := high) instWPMonadExcept :
    Std.WP.WPMonad (Except String) Prop Std.WP.EStackEnd where
  toWP _ := instWPExcept
  pure_le_wp_pure _ _ _ hp := hp
  bind_le_wp_bind e f post _ h := by
    cases e with
    | error _ => exact False.elim h
    | ok a => exact h

scoped instance (priority := high) instWPOption {α : Type} :
    Std.WP.WP (Option α) α Prop Std.WP.EStackEnd where
  trans o := { apply := fun post _ => optionWP o post }
  trans_monotone o := fun _ _ _ _ _ hpost h => by
    cases o with
    | none => exact False.elim h
    | some a => exact hpost a h

scoped instance (priority := high) instWPMonadOption :
    Std.WP.WPMonad Option Prop Std.WP.EStackEnd where
  toWP _ := instWPOption
  pure_le_wp_pure _ _ _ hp := hp
  bind_le_wp_bind o f post _ h := by
    cases o with
    | none => exact False.elim h
    | some a => exact h

theorem wp_except_eq {α : Type} (e : Except String α) (post : α → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.wp e post eposts = exceptWP e post := rfl

theorem wp_option_eq {α : Type} (o : Option α) (post : α → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.wp o post eposts = optionWP o post := rfl

theorem exceptWP_iff {α : Type} (e : Except String α) (post : α → Prop) :
    exceptWP e post ↔ ∃ a, e = .ok a ∧ post a := by
  cases e with
  | error _ => simp [exceptWP]
  | ok a => simp [exceptWP]

theorem optionWP_iff {α : Type} (o : Option α) (post : α → Prop) :
    optionWP o post ↔ ∃ a, o = some a ∧ post a := by
  cases o with
  | none => simp [optionWP]
  | some a => simp [optionWP]

/-! ### `@[scoped spec]` Triples for Pointer-Machine Primitives -/

@[scoped spec] theorem except_ok_spec {α : Type} (a : α)
    (post : α → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (Except.ok a : Except String α) (post a) post eposts :=
  ⟨fun h => h⟩

@[scoped spec] theorem unpair_spec (store : Store) (what : String) (p : Ptr VestaFp)
    (post : Ptr VestaFp × Ptr VestaFp → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (unpair store what p)
      (store.pairs[p.hash]?.isSome = true ∧ ∀ ab, store.pairs[p.hash]? = some ab → post ab)
      post eposts := by
  constructor
  rintro ⟨hsome, hpost⟩
  rw [wp_except_eq]
  cases hget : store.pairs[p.hash]? with
  | none => simp [hget] at hsome
  | some ab => simpa [unpair, hget, exceptWP] using hpost ab hget

@[scoped spec] theorem openComm_spec (store : Store) (h : VestaFp)
    (post : VestaFp × Ptr VestaFp → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (openComm store h)
      (store.comms[h]?.isSome = true ∧ ∀ sp, store.comms[h]? = some sp → post sp)
      post eposts := by
  constructor
  rintro ⟨hsome, hpost⟩
  rw [wp_except_eq]
  cases hget : store.comms[h]? with
  | none => simp [hget] at hsome
  | some sp => simpa [openComm, hget, exceptWP] using hpost sp hget

@[scoped spec] theorem checkWellFormedValPtr_spec (what : String) (p : Ptr VestaFp)
    (post : Ptr VestaFp → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (checkWellFormedValPtr what p)
      (isWellFormedValPtr p = true ∧ post p)
      post eposts := by
  constructor
  rintro ⟨hwf, hp⟩
  rw [wp_except_eq]
  simpa [checkWellFormedValPtr, hwf, exceptWP] using hp

@[scoped spec] theorem checkCanonicalCtrl_spec (what : String) (p : Ptr VestaFp)
    (post : Ptr VestaFp → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (checkCanonicalCtrl what p)
      (isCanonicalPtr p = true ∧ post p)
      post eposts := by
  constructor
  rintro ⟨hcan, hp⟩
  rw [wp_except_eq]
  simpa [checkCanonicalCtrl, hcan, exceptWP] using hp

end PointerWP

open PointerWP
open scoped PointerWP

/-! ## `Store.Consistent`, `Store.Extends`, and Interning Invariants -/

section StoreInvariants

/-- A `Store` is hash-consistent when every recorded pair preimage `(a, b)` hashes to its key via
`Lang.hashPair` and every recorded commitment preimage `(sec, payload)` hashes to its key via
`Lang.poseidonCommHash`. -/
def _root_.Lurk.VM.Store.HashConsistent (s : Store) : Prop :=
  (∀ (h : VestaFp) (a b : Ptr VestaFp), s.pairs[h]? = some (a, b) → Lang.hashPair a b = h) ∧
  (∀ (h : VestaFp) (sec : VestaFp) (payload : Ptr VestaFp),
    s.comms[h]? = some (sec, payload) → Lang.poseidonCommHash sec payload = h)

/-- Full semantic `Store.Consistent` (from `StepSoundness`) implies `Store.HashConsistent`. -/
theorem Store.Consistent.toHashConsistent {s : Store} (h : Store.Consistent s) :
    s.HashConsistent :=
  ⟨h.1, fun k sec payload hget => by
    obtain ⟨v, _, _, rfl, hcomm⟩ := h.2 k sec payload hget
    simpa [Lang.commitHash] using hcomm⟩

/-- Monotonic store extension: every pair and commitment preimage present in `s1` remains bound
to the same preimage in `s2`. -/
def Store.Extends (s1 s2 : Store) : Prop :=
  (∀ (h : VestaFp) (ab : Ptr VestaFp × Ptr VestaFp), s1.pairs[h]? = some ab → s2.pairs[h]? = some ab) ∧
  (∀ (h : VestaFp) (sp : VestaFp × Ptr VestaFp), s1.comms[h]? = some sp → s2.comms[h]? = some sp)

theorem Store.consistent_empty : Store.empty.HashConsistent := by
  constructor <;> intro h _ _ hget <;> simp [Store.empty] at hget

theorem Store.extends_refl (s : Store) : Store.Extends s s :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem Store.extends_trans {s1 s2 s3 : Store}
    (h12 : Store.Extends s1 s2) (h23 : Store.Extends s2 s3) :
    Store.Extends s1 s3 :=
  ⟨fun h ab hget => h23.1 h ab (h12.1 h ab hget),
   fun h sp hget => h23.2 h sp (h12.2 h sp hget)⟩

theorem Store.internPair_fst (s : Store) (tag : VestaFp) (a b : Ptr VestaFp) :
    (s.internPair tag a b).1 = ⟨tag, Lang.hashPair a b⟩ := rfl

theorem Store.mkPair_fst (s : Store) (a b : Ptr VestaFp) :
    (s.mkPair a b).1 = Lang.mkPair a b := rfl

theorem Store.internComm_fst (s : Store) (sec : VestaFp) (payload : Ptr VestaFp) :
    (s.internComm sec payload).1 = ⟨Tag.comm, Lang.poseidonCommHash sec payload⟩ := rfl

theorem Store.internSym_fst (s : Store) (name : String) :
    (s.internSym name).1 = ⟨Tag.sym, Lang.hashSym name⟩ := rfl

theorem Store.internPair_consistent {s : Store} (hs : s.HashConsistent)
    (tag : VestaFp) (a b : Ptr VestaFp) :
    (s.internPair tag a b).2.HashConsistent := by
  refine ⟨fun h a' b' hget => ?_, hs.2⟩
  simp only [Store.internPair, Std.HashMap.getElem?_insert] at hget
  split at hget
  · rename_i heq
    simp only [beq_iff_eq] at heq
    cases hget
    exact heq
  · exact hs.1 h a' b' hget

theorem Store.mkPair_consistent {s : Store} (hs : s.HashConsistent) (a b : Ptr VestaFp) :
    (s.mkPair a b).2.HashConsistent :=
  Store.internPair_consistent hs Tag.pair a b

theorem Store.internComm_consistent {s : Store} (hs : s.HashConsistent)
    (sec : VestaFp) (payload : Ptr VestaFp) :
    (s.internComm sec payload).2.HashConsistent := by
  refine ⟨hs.1, fun h sec' payload' hget => ?_⟩
  simp only [Store.internComm, Std.HashMap.getElem?_insert] at hget
  split at hget
  · rename_i heq
    simp only [beq_iff_eq] at heq
    cases hget
    exact heq
  · exact hs.2 h sec' payload' hget

theorem Store.internSym_consistent {s : Store} (hs : s.HashConsistent) (name : String) :
    (s.internSym name).2.HashConsistent := hs

theorem Store.internPair_get_self (s : Store) (tag : VestaFp) (a b : Ptr VestaFp) :
    (s.internPair tag a b).2.pairs[Lang.hashPair a b]? = some (a, b) := by
  simp [Store.internPair]

theorem Store.internComm_get_self (s : Store) (sec : VestaFp) (payload : Ptr VestaFp) :
    (s.internComm sec payload).2.comms[Lang.poseidonCommHash sec payload]? = some (sec, payload) := by
  simp [Store.internComm]

theorem Store.internPair_extends_of_no_overwrite {s : Store} (tag : VestaFp) (a b : Ptr VestaFp)
    (hno : ∀ a' b', s.pairs[Lang.hashPair a b]? = some (a', b') → a' = a ∧ b' = b) :
    Store.Extends s (s.internPair tag a b).2 := by
  refine ⟨fun h ab hget => ?_, fun _ _ hget => hget⟩
  simp only [Store.internPair, Std.HashMap.getElem?_insert]
  split
  · rename_i heq
    simp only [beq_iff_eq] at heq
    subst heq
    rcases ab with ⟨a', b'⟩
    obtain ⟨rfl, rfl⟩ := hno a' b' hget
    rfl
  · exact hget

theorem Store.internComm_extends_of_no_overwrite {s : Store} (sec : VestaFp) (payload : Ptr VestaFp)
    (hno : ∀ sec' payload', s.comms[Lang.poseidonCommHash sec payload]? = some (sec', payload') →
      sec' = sec ∧ payload' = payload) :
    Store.Extends s (s.internComm sec payload).2 := by
  refine ⟨fun _ _ hget => hget, fun h sp hget => ?_⟩
  simp only [Store.internComm, Std.HashMap.getElem?_insert]
  split
  · rename_i heq
    simp only [beq_iff_eq] at heq
    subst heq
    rcases sp with ⟨sec', payload'⟩
    obtain ⟨rfl, rfl⟩ := hno sec' payload' hget
    rfl
  · exact hget

mutual
  /-- `Store.internVal` returns `Lang.encodeVal v` and preserves `Store.HashConsistent`. -/
  theorem Store.internVal_spec : ∀ (v : Lang.Val) (s : Store),
      (s.internVal v).1 = Lang.encodeVal v ∧ (s.HashConsistent → (s.internVal v).2.HashConsistent)
    | .nil, _ => ⟨rfl, id⟩
    | .cons car cdr, s => by
      have ⟨h1, hc1⟩ := Store.internVal_spec car s
      have ⟨h2, hc2⟩ := Store.internVal_spec cdr (s.internVal car).2
      refine ⟨?_, fun hs => Store.internPair_consistent (hc2 (hc1 hs)) _ _ _⟩
      simp only [Store.internVal, Store.internPair, Lang.encodeVal, h1, h2]
    | .sym _, _ => ⟨rfl, id⟩
    | .num _, _ => ⟨rfl, id⟩
    | .u64 _, _ => ⟨rfl, id⟩
    | .comm _, _ => ⟨rfl, id⟩
    | .closure body env, s => by
      have ⟨h1, hc1⟩ := Store.internExpr_spec body s
      have ⟨h2, hc2⟩ := Store.internEnv_spec env (s.internExpr body).2
      refine ⟨?_, fun hs => Store.internPair_consistent (hc2 (hc1 hs)) _ _ _⟩
      simp only [Store.internVal, Store.internPair, Lang.encodeVal, h1, h2]
    | .recClosure fnBody env, s => by
      have ⟨h1, hc1⟩ := Store.internExpr_spec fnBody s
      have ⟨h2, hc2⟩ := Store.internEnv_spec env (s.internExpr fnBody).2
      refine ⟨?_, fun hs => Store.internPair_consistent (hc2 (hc1 hs)) _ _ _⟩
      simp only [Store.internVal, Store.internPair, Lang.encodeVal, h1, h2]

  /-- `Store.internExpr` returns `Lang.encodeExpr e` and preserves `Store.HashConsistent`. -/
  theorem Store.internExpr_spec : ∀ (e : Lang.Expr) (s : Store),
      (s.internExpr e).1 = Lang.encodeExpr e ∧ (s.HashConsistent → (s.internExpr e).2.HashConsistent)
    | .val v, s => Store.internVal_spec v s
    | .var _, _ => ⟨rfl, id⟩
    | .lam body, s => by
      have ⟨h1, hc1⟩ := Store.internExpr_spec body s
      refine ⟨?_, fun hs => Store.internPair_consistent (hc1 hs) _ _ _⟩
      simp only [Store.internExpr, Store.internPair, Lang.encodeExpr, h1]
    | .app fn arg, s => by
      have ⟨h1, hc1⟩ := Store.internExpr_spec fn s
      have ⟨h2, hc2⟩ := Store.internExpr_spec arg (s.internExpr fn).2
      refine ⟨?_, fun hs => Store.internPair_consistent (hc2 (hc1 hs)) _ _ _⟩
      simp only [Store.internExpr, Store.internPair, Lang.encodeExpr, h1, h2]
    | .let_ rhs body, s => by
      have ⟨h1, hc1⟩ := Store.internExpr_spec rhs s
      have ⟨h2, hc2⟩ := Store.internExpr_spec body (s.internExpr rhs).2
      refine ⟨?_, fun hs => Store.internPair_consistent (hc2 (hc1 hs)) _ _ _⟩
      simp only [Store.internExpr, Store.internPair, Lang.encodeExpr, h1, h2]
    | .letrec fnBody body, s => by
      have ⟨h1, hc1⟩ := Store.internExpr_spec fnBody s
      have ⟨h2, hc2⟩ := Store.internExpr_spec body (s.internExpr fnBody).2
      refine ⟨?_, fun hs => Store.internPair_consistent (hc2 (hc1 hs)) _ _ _⟩
      simp only [Store.internExpr, Store.internPair, Lang.encodeExpr, h1, h2]
    | .if_ c t e, s => by
      have ⟨h1, hc1⟩ := Store.internExpr_spec c s
      have ⟨h2, hc2⟩ := Store.internExpr_spec t (s.internExpr c).2
      have ⟨h3, hc3⟩ := Store.internExpr_spec e ((s.internExpr c).2.internExpr t).2
      refine ⟨?_, fun hs => Store.internPair_consistent (Store.mkPair_consistent (hc3 (hc2 (hc1 hs))) _ _) _ _ _⟩
      simp only [Store.internExpr, Store.internPair, Store.mkPair, Lang.encodeExpr, Lang.mkPair, h1, h2, h3]
    | .unop op arg, s => by
      have ⟨h1, hc1⟩ := Store.internExpr_spec arg s
      refine ⟨?_, fun hs => Store.internPair_consistent (hc1 hs) _ _ _⟩
      simp only [Store.internExpr, Store.internPair, Lang.encodeExpr, h1]
    | .binop op a1 a2, s => by
      have ⟨h1, hc1⟩ := Store.internExpr_spec a1 s
      have ⟨h2, hc2⟩ := Store.internExpr_spec a2 (s.internExpr a1).2
      refine ⟨?_, fun hs => Store.internPair_consistent (Store.mkPair_consistent (hc2 (hc1 hs)) _ _) _ _ _⟩
      simp only [Store.internExpr, Store.internPair, Store.mkPair, Lang.encodeExpr, Lang.mkPair, h1, h2]

  /-- `Store.internEnv` returns `Lang.encodeEnv vs` and preserves `Store.HashConsistent`. -/
  theorem Store.internEnv_spec : ∀ (vs : List Lang.Val) (s : Store),
      (s.internEnv vs).1 = Lang.encodeEnv vs ∧ (s.HashConsistent → (s.internEnv vs).2.HashConsistent)
    | [], _ => ⟨rfl, id⟩
    | v :: rest, s => by
      have ⟨h1, hc1⟩ := Store.internVal_spec v s
      have ⟨h2, hc2⟩ := Store.internEnv_spec rest (s.internVal v).2
      refine ⟨?_, fun hs => Store.internPair_consistent (hc2 (hc1 hs)) _ _ _⟩
      simp only [Store.internEnv, Store.internPair, Lang.encodeEnv, h1, h2]
end

theorem Store.internControl_spec (ctrl : Lang.Control) (s : Store) :
    (s.internControl ctrl).1 = Lang.encodeControl ctrl ∧
      (s.HashConsistent → (s.internControl ctrl).2.HashConsistent) := by
  cases ctrl with
  | expr e => exact Store.internExpr_spec e s
  | lookup _ => exact ⟨rfl, id⟩

theorem Store.internCont_spec : ∀ (k : Lang.Cont) (s : Store),
    (s.internCont k).1 = Lang.encodeCont k ∧ (s.HashConsistent → (s.internCont k).2.HashConsistent)
  | .outermost, _ => ⟨rfl, id⟩
  | .terminal, _ => ⟨rfl, id⟩
  | .error, _ => ⟨rfl, id⟩
  | .lookup savedEnv k, s => by
    have ⟨h1, hc1⟩ := Store.internEnv_spec savedEnv s
    have ⟨h2, hc2⟩ := Store.internCont_spec k (s.internEnv savedEnv).2
    refine ⟨?_, fun hs => Store.internPair_consistent (hc2 (hc1 hs)) _ _ _⟩
    simp only [Store.internCont, Store.internPair, Lang.encodeCont, h1, h2]
  | .arg argE savedEnv k, s => by
    have ⟨h1, hc1⟩ := Store.internExpr_spec argE s
    have ⟨h2, hc2⟩ := Store.internEnv_spec savedEnv (s.internExpr argE).2
    have ⟨h3, hc3⟩ := Store.internCont_spec k
      (((s.internExpr argE).2.internEnv savedEnv).2.mkPair (s.internExpr argE).1
        ((s.internExpr argE).2.internEnv savedEnv).1).2
    refine ⟨?_, fun hs => Store.internPair_consistent
      (hc3 (Store.mkPair_consistent (hc2 (hc1 hs)) _ _)) _ _ _⟩
    unfold Store.internCont
    rw [Store.internPair_fst, Store.mkPair_fst, h3, h1, h2]
    rfl
  | .func fnVal k, s => by
    have ⟨h1, hc1⟩ := Store.internVal_spec fnVal s
    have ⟨h2, hc2⟩ := Store.internCont_spec k (s.internVal fnVal).2
    refine ⟨?_, fun hs => Store.internPair_consistent (hc2 (hc1 hs)) _ _ _⟩
    simp only [Store.internCont, Store.internPair, Lang.encodeCont, h1, h2]
  | .let_ body savedEnv k, s => by
    have ⟨h1, hc1⟩ := Store.internExpr_spec body s
    have ⟨h2, hc2⟩ := Store.internEnv_spec savedEnv (s.internExpr body).2
    have ⟨h3, hc3⟩ := Store.internCont_spec k
      (((s.internExpr body).2.internEnv savedEnv).2.mkPair (s.internExpr body).1
        ((s.internExpr body).2.internEnv savedEnv).1).2
    refine ⟨?_, fun hs => Store.internPair_consistent
      (hc3 (Store.mkPair_consistent (hc2 (hc1 hs)) _ _)) _ _ _⟩
    unfold Store.internCont
    rw [Store.internPair_fst, Store.mkPair_fst, h3, h1, h2]
    rfl
  | .if_ t e savedEnv k, s => by
    have ⟨h1, hc1⟩ := Store.internExpr_spec t s
    have ⟨h2, hc2⟩ := Store.internExpr_spec e (s.internExpr t).2
    let s3 := ((s.internExpr t).2.internExpr e).2.mkPair (s.internExpr t).1 ((s.internExpr t).2.internExpr e).1
    have ⟨h4, hc4⟩ := Store.internEnv_spec savedEnv s3.2
    let s5 := (s3.2.internEnv savedEnv).2.mkPair s3.1 (s3.2.internEnv savedEnv).1
    have ⟨h6, hc6⟩ := Store.internCont_spec k s5.2
    refine ⟨?_, fun hs => Store.internPair_consistent
      (hc6 (Store.mkPair_consistent (hc4 (Store.mkPair_consistent (hc2 (hc1 hs)) _ _)) _ _)) _ _ _⟩
    unfold Store.internCont
    change ((s5.2.internCont k).2.internPair Tag.ifCont s5.1 (s5.2.internCont k).1).1 = _
    rw [Store.internPair_fst, h6]
    simp only [s5, Store.mkPair_fst, h4]
    simp only [s3, Store.mkPair_fst, h1, h2, Lang.encodeCont]
  | .unop op k, s => by
    have ⟨h1, hc1⟩ := Store.internCont_spec k s
    refine ⟨?_, fun hs => Store.internPair_consistent (hc1 hs) _ _ _⟩
    simp only [Store.internCont, Store.internPair, Lang.encodeCont, h1]
  | .binop1 op a2 savedEnv k, s => by
    have ⟨h1, hc1⟩ := Store.internExpr_spec a2 s
    let s2 := (s.internExpr a2).2.mkPair (op2Ptr op) (s.internExpr a2).1
    have ⟨h3, hc3⟩ := Store.internEnv_spec savedEnv s2.2
    have ⟨h4, hc4⟩ := Store.internCont_spec k (s2.2.internEnv savedEnv).2
    refine ⟨?_, fun hs => Store.internPair_consistent
      (Store.mkPair_consistent (hc4 (hc3 (Store.mkPair_consistent (hc1 hs) _ _))) _ _) _ _ _⟩
    unfold Store.internCont
    change ((((s2.2.internEnv savedEnv).2.internCont k).2.mkPair (s2.2.internEnv savedEnv).1
      ((s2.2.internEnv savedEnv).2.internCont k).1).2.internPair Tag.binop1Cont s2.1
      (((s2.2.internEnv savedEnv).2.internCont k).2.mkPair (s2.2.internEnv savedEnv).1
        ((s2.2.internEnv savedEnv).2.internCont k).1).1).1 = _
    rw [Store.internPair_fst, Store.mkPair_fst, h3, h4]
    simp only [s2, Store.mkPair_fst, h1, Lang.encodeCont]
  | .binop2 op v1 k, s => by
    have ⟨h1, hc1⟩ := Store.internVal_spec v1 s
    let s2 := (s.internVal v1).2.mkPair (op2Ptr op) (s.internVal v1).1
    have ⟨h3, hc3⟩ := Store.internCont_spec k s2.2
    refine ⟨?_, fun hs => Store.internPair_consistent
      (hc3 (Store.mkPair_consistent (hc1 hs) _ _)) _ _ _⟩
    unfold Store.internCont
    change ((s2.2.internCont k).2.internPair Tag.binop2Cont s2.1 (s2.2.internCont k).1).1 = _
    rw [Store.internPair_fst, h3]
    simp only [s2, Store.mkPair_fst, h1, Lang.encodeCont]

theorem Store.internState_spec (st : Lang.State) (s : Store) :
    (s.internState st).1 = Lang.encodeState st ∧
      (s.HashConsistent → (s.internState st).2.HashConsistent) := by
  have ⟨h1, hc1⟩ := Store.internControl_spec st.control s
  have ⟨h2, hc2⟩ := Store.internEnv_spec st.env (s.internControl st.control).2
  have ⟨h3, hc3⟩ := Store.internCont_spec st.cont ((s.internControl st.control).2.internEnv st.env).2
  refine ⟨?_, fun hs => hc3 (hc2 (hc1 hs))⟩
  simp only [Store.internState, Lang.encodeState, h1, h2, h3]

theorem Store.internCommMap_consistent {s : Store} (hs : s.HashConsistent) (cm : Lang.CommMap) :
    (s.internCommMap cm).HashConsistent := by
  unfold Store.internCommMap
  rw [Std.HashMap.fold_eq_foldl_toList]
  suffices ∀ (l : List (VestaFp × VestaFp × Lang.Val)) (acc : Store),
      acc.HashConsistent →
      (l.foldl (fun acc kv => let (pV, acc1) := acc.internVal kv.2.2; (acc1.internComm kv.2.1 pV).2) acc).HashConsistent from
    this cm.toList s hs
  intro l
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons kv rest ih =>
    intro acc hacc
    exact ih _ (Store.internComm_consistent ((Store.internVal_spec kv.2.2 acc).2 hacc) _ _)

/-! ### Monotonicity of `StepStoreReady` under `Store.Extends` -/

theorem storeHasPair_mono {s1 s2 : Store} (hext : Store.Extends s1 s2)
    {a b : Ptr VestaFp} (h : storeHasPair s1 a b) : storeHasPair s2 a b :=
  hext.1 _ _ h

theorem ValContStoreReady_mono {s1 s2 : Store} (hext : Store.Extends s1 s2)
    {co : Lang.CommOracle} {v : Lang.Val} {k : Lang.Cont}
    (h : ValContStoreReady s1 co v k) : ValContStoreReady s2 co v k := by
  cases k with
  | outermost | terminal | error | lookup _ _ => exact h
  | arg _ _ _ => exact ⟨hext.1 _ _ h.1, hext.1 _ _ h.2⟩
  | func fnVal _ =>
    exact ⟨hext.1 _ _ h.1,
      fun b c heq => hext.1 _ _ (h.2.1 b c heq),
      fun b c heq => hext.1 _ _ (h.2.2 b c heq)⟩
  | let_ _ _ _ => exact ⟨hext.1 _ _ h.1, hext.1 _ _ h.2⟩
  | if_ _ _ _ _ => exact ⟨hext.1 _ _ h.1, hext.1 _ _ h.2.1, hext.1 _ _ h.2.2⟩
  | unop op _ =>
    refine ⟨hext.1 _ _ h.1, fun hop a b heq => hext.1 _ _ (h.2.1 hop a b heq), ?_⟩
    intro hop h' hv; obtain ⟨s, v', hco, hcomm⟩ := h.2.2 hop h' hv
    exact ⟨s, v', hco, hext.2 _ _ hcomm⟩
  | binop1 _ _ _ _ => exact ⟨hext.1 _ _ h.1, hext.1 _ _ h.2.1, hext.1 _ _ h.2.2⟩
  | binop2 _ _ _ => exact ⟨hext.1 _ _ h.1, hext.1 _ _ h.2⟩

theorem VarLookupStoreReady_mono {s1 s2 : Store} (hext : Store.Extends s1 s2)
    {st : Lang.State} (h : VarLookupStoreReady s1 st) : VarLookupStoreReady s2 st :=
  ⟨fun k v vs hk hdrop => hext.1 _ _ (h.1 k v vs hk hdrop),
   fun savedEnv origCont hcont => hext.1 _ _ (h.2 savedEnv origCont hcont)⟩

theorem CompoundStoreReady_mono {s1 s2 : Store} (hext : Store.Extends s1 s2)
    {e : Lang.Expr} (h : CompoundStoreReady s1 e) : CompoundStoreReady s2 e := by
  cases e with
  | val _ | var _ => trivial
  | lam _ | app _ _ | let_ _ _ | letrec _ _ | if_ _ _ _ | unop _ _ => exact hext.1 _ _ h
  | binop _ _ _ => exact ⟨hext.1 _ _ h.1, hext.1 _ _ h.2⟩

theorem StepStoreReady_mono {s1 s2 : Store} (hext : Store.Extends s1 s2)
    {co : Lang.CommOracle} {st : Lang.State}
    (h : StepStoreReady s1 co st) : StepStoreReady s2 co st := by
  unfold StepStoreReady at h ⊢
  split_ifs at h ⊢
  cases hc : st.control with
  | lookup idx =>
    rw [hc] at h
    exact VarLookupStoreReady_mono hext h
  | expr e =>
    rw [hc] at h
    cases e with
    | val v => exact ValContStoreReady_mono hext h
    | var idx => exact VarLookupStoreReady_mono hext h
    | lam _ | app _ _ | let_ _ _ | letrec _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
      exact CompoundStoreReady_mono hext h

end StoreInvariants

/-! ## Single-Step `ptrStep` Consistency & CEK Agreement (`vcgen`) -/

section PtrStepVerification

/-- `PtrState.toVec` and `PtrState.ofVec` are mutual inverses. -/
theorem ptrState_toVec_ofVec (v : Vector VestaFp 6) : (PtrState.ofVec v).toVec = v := by
  ext i hi
  interval_cases i <;> rfl

theorem ptrState_ofVec_toVec (st : PtrState) : PtrState.ofVec st.toVec = st := by
  rcases st with ⟨⟨ct, ch⟩, ⟨et, eh⟩, ⟨kt, kh⟩⟩
  rfl

theorem ptrState_ofVec_encodeState (st : Lang.State) :
    PtrState.ofVec (Lang.encodeState st) =
      ⟨Lang.encodeControl st.control, Lang.encodeEnv st.env, Lang.encodeCont st.cont⟩ := by
  simp [PtrState.ofVec, Lang.encodeState]

theorem isCanonicalPtr_of_wellFormedVal {p : Ptr VestaFp} (h : Ptr.WellFormedVal p) :
    isCanonicalPtr p = true := by
  unfold isCanonicalPtr
  split_ifs with h1 h2
  · simp [h.2.1 (by simpa using h1)]
  · simpa using h.2.2 (by simpa using h2)
  · rfl

theorem isCanonicalPtr_encodeControl (ctrl : Lang.Control) :
    isCanonicalPtr (Lang.encodeControl ctrl) = true := by
  cases ctrl with
  | lookup _ =>
    simp [Lang.encodeControl, isCanonicalPtr, tag_ne_of_toNat_ne]
  | expr e =>
    cases e with
    | val v =>
      exact isCanonicalPtr_of_wellFormedVal (encodeVal_wellFormedVal v)
    | var _ | lam _ | app _ _ | let_ _ _ | letrec _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
      simp [Lang.encodeControl, Lang.encodeExpr, isCanonicalPtr, tag_ne_of_toNat_ne]

theorem isValTag_encodeVal (v : Lang.Val) : isValTag (Lang.encodeVal v).tag = true := by
  cases v <;> simp [Lang.encodeVal, nilPtr, isValTag]

theorem isValTag_encodeExpr_nonVal {e : Lang.Expr} (h : ∀ v, e ≠ .val v) :
    isValTag (Lang.encodeExpr e).tag = false := by
  cases e with
  | val v => exact absurd rfl (h v)
  | var _ | lam _ | app _ _ | let_ _ _ | letrec _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
    simp [Lang.encodeExpr, isValTag, tag_ne_of_toNat_ne]

theorem isValTag_lookupCtrl : isValTag Tag.lookupCtrl = false := by
  simp [isValTag, tag_ne_of_toNat_ne]

theorem evalPtrOp1_consistent {store store' : Store} {opPtr v res : Ptr VestaFp}
    (hs : store.HashConsistent)
    (h : evalPtrOp1 store opPtr v = .ok (some (res, store'))) :
    store'.HashConsistent := by
  unfold evalPtrOp1 at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; exact hs
      · split at h
        · simp only [bind, Except.bind] at h
          cases hu : unpair store "car" v with
          | error _ => simp only [hu] at h; cases h
          | ok ab =>
            simp only [hu] at h
            cases hw : checkWellFormedValPtr "car" ab.1 with
            | error _ => simp only [hw] at h; cases h
            | ok a => simp only [hw] at h; cases h; exact hs
        · cases h
    · split at h
      · cases h; exact hs
      · split at h
        · simp only [bind, Except.bind] at h
          cases hu : unpair store "cdr" v with
          | error _ => simp only [hu] at h; cases h
          | ok ab =>
            simp only [hu] at h
            cases hw : checkWellFormedValPtr "cdr" ab.2 with
            | error _ => simp only [hw] at h; cases h
            | ok b => simp only [hw] at h; cases h; exact hs
        · cases h
    · split at h <;> (cases h; exact hs)
    · cases h; exact Store.internComm_consistent hs 0 v
    · split at h
      · simp only [bind, Except.bind] at h
        cases ho : openComm store v.hash with
        | error _ => simp only [ho] at h; cases h
        | ok sp =>
          simp only [ho] at h
          cases hw : checkWellFormedValPtr "open" sp.2 with
          | error _ => simp only [hw] at h; cases h
          | ok p => simp only [hw] at h; cases h; exact hs
      · cases h
    · split at h
      · simp only [bind, Except.bind] at h
        cases ho : openComm store v.hash with
        | error _ => simp only [ho] at h; cases h
        | ok sp =>
          simp only [ho] at h
          cases hw : checkWellFormedValPtr "secret" sp.2 with
          | error _ => simp only [hw] at h; cases h
          | ok _ => simp only [hw] at h; cases h; exact hs
      · cases h
    · split at h
      · cases h; exact hs
      · cases h
    · split at h
      · cases h; exact hs
      · split at h
        · cases h; exact hs
        · cases h
    · split at h
      · cases h; exact hs
      · cases h
    · cases h

theorem evalPtrOp2_consistent {store store' : Store} {opPtr v1 v2 res : Ptr VestaFp}
    (hs : store.HashConsistent)
    (h : evalPtrOp2 store opPtr v1 v2 = some (res, store')) :
    store'.HashConsistent := by
  unfold evalPtrOp2 at h
  split at h
  · cases h
  · split at h
    · cases h; exact Store.internPair_consistent hs Tag.cons v1 v2
    · split at h
      · cases h; exact Store.internComm_consistent hs v1.hash v2
      · cases h
    · cases h; exact hs
    · split at h <;> cases h; exact hs
    · split at h
      · cases h; exact hs
      · split at h <;> cases h; exact hs
    · split at h
      · cases h; exact hs
      · split at h <;> cases h; exact hs
    · split at h
      · cases h; exact hs
      · split at h <;> cases h; exact hs
    · split at h
      · split at h <;> cases h; exact hs
      · split at h
        · split at h <;> cases h; exact hs
        · cases h
    · split at h
      · split at h <;> cases h; exact hs
      · cases h
    · split at h <;> cases h; exact hs
    · split at h <;> cases h; exact hs
    · split at h <;> cases h; exact hs
    · split at h <;> cases h; exact hs
    · cases h

theorem ptrStepCore_consistent {store store' : Store} {st next : PtrState}
    (hs : store.HashConsistent)
    (h : ptrStepCore store st = .ok (next, store')) :
    store'.HashConsistent := by
  by_cases hval : isValTag st.ctrl.tag = true
  · simp only [ptrStepCore, hval, ↓reduceIte] at h
    split at h
    · cases h; exact hs
    · split at h
      · simp only [bind, Except.bind] at h
        cases h1 : unpair store "argCont" st.cont with
        | error _ => simp only [h1] at h; cases h
        | ok ab1 =>
          simp only [h1] at h
          cases h2 : unpair store "argCont.argEnv" ab1.1 with
          | error _ => simp only [h2] at h; cases h
          | ok ab2 => simp only [h2] at h; cases h; exact Store.internPair_consistent hs _ _ _
      · split at h
        · simp only [bind, Except.bind] at h
          cases h1 : unpair store "funcCont" st.cont with
          | error _ => simp only [h1] at h; cases h
          | ok ab1 =>
            simp only [h1] at h
            split at h
            · cases h2 : unpair store "closure" ab1.1 with
              | error _ => simp only [h2] at h; cases h
              | ok ab2 => simp only [h2] at h; cases h; exact Store.internPair_consistent hs _ _ _
            · split at h
              · cases h2 : unpair store "recClosure" ab1.1 with
                | error _ => simp only [h2] at h; cases h
                | ok ab2 =>
                  simp only [h2] at h; cases h
                  exact Store.internPair_consistent (Store.internPair_consistent hs _ _ _) _ _ _
              · cases h; exact hs
        · split at h
          · simp only [bind, Except.bind] at h
            cases h1 : unpair store "letCont" st.cont with
            | error _ => simp only [h1] at h; cases h
            | ok ab1 =>
              simp only [h1] at h
              cases h2 : unpair store "letCont.bodyEnv" ab1.1 with
              | error _ => simp only [h2] at h; cases h
              | ok ab2 => simp only [h2] at h; cases h; exact Store.internPair_consistent hs _ _ _
          · split at h
            · simp only [bind, Except.bind] at h
              cases h1 : unpair store "ifCont" st.cont with
              | error _ => simp only [h1] at h; cases h
              | ok ab1 =>
                simp only [h1] at h
                cases h2 : unpair store "ifCont.branchesEnv" ab1.1 with
                | error _ => simp only [h2] at h; cases h
                | ok ab2 =>
                  simp only [h2] at h
                  cases h3 : unpair store "ifCont.branches" ab2.1 with
                  | error _ => simp only [h3] at h; cases h
                  | ok ab3 => simp only [h3] at h; cases h; exact hs
            · split at h
              · simp only [bind, Except.bind] at h
                cases h1 : unpair store "unopCont" st.cont with
                | error _ => simp only [h1] at h; cases h
                | ok ab1 =>
                  simp only [h1] at h
                  cases h2 : evalPtrOp1 store ab1.1 st.ctrl with
                  | error _ => simp only [h2] at h; cases h
                  | ok opt =>
                    simp only [h2] at h
                    cases opt with
                    | none => cases h; exact hs
                    | some rs => cases h; exact evalPtrOp1_consistent hs h2
              · split at h
                · simp only [bind, Except.bind] at h
                  cases h1 : unpair store "binop1Cont" st.cont with
                  | error _ => simp only [h1] at h; cases h
                  | ok ab1 =>
                    simp only [h1] at h
                    cases h2 : unpair store "binop1Cont.opA2" ab1.1 with
                    | error _ => simp only [h2] at h; cases h
                    | ok ab2 =>
                      simp only [h2] at h
                      cases h3 : unpair store "binop1Cont.envK" ab1.2 with
                      | error _ => simp only [h3] at h; cases h
                      | ok ab3 =>
                        simp only [h3] at h; cases h
                        exact Store.internPair_consistent (Store.mkPair_consistent hs _ _) _ _ _
                · split at h
                  · simp only [bind, Except.bind] at h
                    cases h1 : unpair store "binop2Cont" st.cont with
                    | error _ => simp only [h1] at h; cases h
                    | ok ab1 =>
                      simp only [h1] at h
                      cases h2 : unpair store "binop2Cont.opV1" ab1.1 with
                      | error _ => simp only [h2] at h; cases h
                      | ok ab2 =>
                        simp only [h2] at h
                        cases h3 : evalPtrOp2 store ab2.1 ab2.2 st.ctrl with
                        | none => simp only [h3] at h; cases h; exact hs
                        | some rs => simp only [h3] at h; cases h; exact evalPtrOp2_consistent hs h3
                  · cases h; exact hs
  · unfold ptrStepCore at h
    rw [ite_eq_right hval] at h
    by_cases hvar : (st.ctrl.tag == Tag.var) = true
    · rw [ite_eq_left hvar] at h
      split at h
      · simp only [bind, Except.bind] at h
        cases h1 : unpair store "var.envCons0" st.env with
        | error _ => simp only [h1] at h; cases h
        | ok ab1 =>
          simp only [h1] at h
          split at h
          · cases hw : checkWellFormedValPtr "var" ab1.1 with
            | error _ => simp only [hw] at h; cases h
            | ok _ => simp only [hw] at h; cases h; exact hs
          · split at h
            · cases h2 : unpair store "var.envCons1" ab1.2 with
              | error _ => simp only [h2] at h; cases h
              | ok ab2 =>
                simp only [h2] at h
                split at h
                · cases hw : checkWellFormedValPtr "var" ab2.1 with
                  | error _ => simp only [hw] at h; cases h
                  | ok _ => simp only [hw] at h; cases h; exact hs
                · split at h
                  · cases h3 : unpair store "var.envCons2" ab2.2 with
                    | error _ => simp only [h3] at h; cases h
                    | ok ab3 =>
                      simp only [h3] at h
                      split at h
                      · cases hw : checkWellFormedValPtr "var" ab3.1 with
                        | error _ => simp only [hw] at h; cases h
                        | ok _ => simp only [hw] at h; cases h; exact hs
                      · split at h
                        · cases h4 : unpair store "var.envCons3" ab3.2 with
                          | error _ => simp only [h4] at h; cases h
                          | ok ab4 =>
                            simp only [h4] at h
                            split at h
                            · cases hw : checkWellFormedValPtr "var" ab4.1 with
                              | error _ => simp only [hw] at h; cases h
                              | ok _ => simp only [hw] at h; cases h; exact hs
                            · cases h; exact Store.internPair_consistent hs _ _ _
                        · cases h; exact hs
                  · cases h; exact hs
            · cases h; exact hs
      · cases h; exact hs
    · rw [ite_eq_right hvar] at h
      by_cases hlk : (st.ctrl.tag == Tag.lookupCtrl) = true
      · rw [ite_eq_left hlk] at h
        split at h
        · split at h
          · simp only [bind, Except.bind] at h
            cases h1 : unpair store "lookup.envCons0" st.env with
            | error _ => simp only [h1] at h; cases h
            | ok ab1 =>
              simp only [h1] at h
              split at h
              · cases hw : checkWellFormedValPtr "lookup" ab1.1 with
                | error _ => simp only [hw] at h; cases h
                | ok _ =>
                  simp only [hw] at h
                  cases hk : unpair store "lookupCont" st.cont with
                  | error _ => simp only [hk] at h; cases h
                  | ok _ => simp only [hk] at h; cases h; exact hs
              · split at h
                · cases h2 : unpair store "lookup.envCons1" ab1.2 with
                  | error _ => simp only [h2] at h; cases h
                  | ok ab2 =>
                    simp only [h2] at h
                    split at h
                    · cases hw : checkWellFormedValPtr "lookup" ab2.1 with
                      | error _ => simp only [hw] at h; cases h
                      | ok _ =>
                        simp only [hw] at h
                        cases hk : unpair store "lookupCont" st.cont with
                        | error _ => simp only [hk] at h; cases h
                        | ok _ => simp only [hk] at h; cases h; exact hs
                    · split at h
                      · cases h3 : unpair store "lookup.envCons2" ab2.2 with
                        | error _ => simp only [h3] at h; cases h
                        | ok ab3 =>
                          simp only [h3] at h
                          split at h
                          · cases hw : checkWellFormedValPtr "lookup" ab3.1 with
                            | error _ => simp only [hw] at h; cases h
                            | ok _ =>
                              simp only [hw] at h
                              cases hk : unpair store "lookupCont" st.cont with
                              | error _ => simp only [hk] at h; cases h
                              | ok _ => simp only [hk] at h; cases h; exact hs
                          · split at h
                            · cases h4 : unpair store "lookup.envCons3" ab3.2 with
                              | error _ => simp only [h4] at h; cases h
                              | ok ab4 =>
                                simp only [h4] at h
                                split at h
                                · cases hw : checkWellFormedValPtr "lookup" ab4.1 with
                                  | error _ => simp only [hw] at h; cases h
                                  | ok _ =>
                                    simp only [hw] at h
                                    cases hk : unpair store "lookupCont" st.cont with
                                    | error _ => simp only [hk] at h; cases h
                                    | ok _ => simp only [hk] at h; cases h; exact hs
                                · cases h; exact hs
                            · cases h; exact hs
                      · cases h; exact hs
                · cases h; exact hs
          · cases h; exact hs
        · cases h; exact hs
      · rw [ite_eq_right hlk] at h
        by_cases hlam : (st.ctrl.tag == Tag.lam) = true
        · rw [ite_eq_left hlam] at h
          simp only [bind, Except.bind] at h
          cases h1 : unpair store "lam" st.ctrl with
          | error _ => simp only [h1] at h; cases h
          | ok _ => simp only [h1] at h; cases h; exact Store.internPair_consistent hs _ _ _
        · rw [ite_eq_right hlam] at h
          by_cases hlr : (st.ctrl.tag == Tag.letrec) = true
          · rw [ite_eq_left hlr] at h
            simp only [bind, Except.bind] at h
            cases h1 : unpair store "letrec" st.ctrl with
            | error _ => simp only [h1] at h; cases h
            | ok _ =>
              simp only [h1] at h; cases h
              exact Store.internPair_consistent (Store.internPair_consistent hs _ _ _) _ _ _
          · rw [ite_eq_right hlr] at h
            by_cases happ : (st.ctrl.tag == Tag.app) = true
            · rw [ite_eq_left happ] at h
              simp only [bind, Except.bind] at h
              cases h1 : unpair store "app" st.ctrl with
              | error _ => simp only [h1] at h; cases h
              | ok _ =>
                simp only [h1] at h; cases h
                exact Store.internPair_consistent (Store.mkPair_consistent hs _ _) _ _ _
            · rw [ite_eq_right happ] at h
              by_cases hlet : (st.ctrl.tag == Tag.let_) = true
              · rw [ite_eq_left hlet] at h
                simp only [bind, Except.bind] at h
                cases h1 : unpair store "let_" st.ctrl with
                | error _ => simp only [h1] at h; cases h
                | ok _ =>
                  simp only [h1] at h; cases h
                  exact Store.internPair_consistent (Store.mkPair_consistent hs _ _) _ _ _
              · rw [ite_eq_right hlet] at h
                by_cases hif : (st.ctrl.tag == Tag.ifExpr) = true
                · rw [ite_eq_left hif] at h
                  simp only [bind, Except.bind] at h
                  cases h1 : unpair store "ifExpr" st.ctrl with
                  | error _ => simp only [h1] at h; cases h
                  | ok _ =>
                    simp only [h1] at h; cases h
                    exact Store.internPair_consistent (Store.mkPair_consistent hs _ _) _ _ _
                · rw [ite_eq_right hif] at h
                  by_cases hunop : (st.ctrl.tag == Tag.unopExpr) = true
                  · rw [ite_eq_left hunop] at h
                    simp only [bind, Except.bind] at h
                    cases h1 : unpair store "unopExpr" st.ctrl with
                    | error _ => simp only [h1] at h; cases h
                    | ok _ => simp only [h1] at h; cases h; exact Store.internPair_consistent hs _ _ _
                  · rw [ite_eq_right hunop] at h
                    by_cases hbin : (st.ctrl.tag == Tag.binopExpr) = true
                    · rw [ite_eq_left hbin] at h
                      simp only [bind, Except.bind] at h
                      cases h1 : unpair store "binopExpr" st.ctrl with
                      | error _ => simp only [h1] at h; cases h
                      | ok ab1 =>
                        simp only [h1] at h
                        cases h2 : unpair store "binopExpr.args" ab1.2 with
                        | error _ => simp only [h2] at h; cases h
                        | ok _ =>
                          simp only [h2] at h; cases h
                          exact Store.internPair_consistent
                            (Store.mkPair_consistent (Store.mkPair_consistent hs _ _) _ _) _ _ _
                    · rw [ite_eq_right hbin] at h
                      cases h; exact hs

/-- `ptrStep` unconditionally preserves `Store.HashConsistent`. -/
theorem ptrStep_consistent {store store' : Store} {st next : PtrState}
    (hs : store.HashConsistent)
    (h : ptrStep store st = .ok (next, store')) :
    store'.HashConsistent := by
  unfold ptrStep at h
  split at h
  · cases h; exact hs
  · simp only [bind, Except.bind] at h
    cases hc : ptrStepCore store st with
    | error _ => simp only [hc] at h; cases h
    | ok ns =>
      simp only [hc] at h
      cases hcan : checkCanonicalCtrl "ctrl" ns.1.ctrl with
      | error _ => simp only [hcan] at h; cases h
      | ok _ => simp only [hcan] at h; cases h; exact ptrStepCore_consistent hs hc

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
  cases op with
  | car =>
    cases v with
    | nil =>
      simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, nilPtr, Lang.evalOp1, exceptWP, hs,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 0 < 100) hundred_lt_pasta_q)]
    | cons a b =>
      have hpair : store.pairs[(Lang.encodeVal (.cons a b)).hash]? =
          some (Lang.encodeVal a, Lang.encodeVal b) := hcons (Or.inl rfl) a b rfl
      have hwfA : isWellFormedValPtr (Lang.encodeVal a) = true :=
        isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal a)
      have hne : (Tag.cons == Tag.nil) = false := beq_false_of_ne (tag_ne_of_toNat_ne (by simp))
      have ht : Std.WP.Triple (evalPtrOp1 store (op1Ptr .car) (Lang.encodeVal (.cons a b)))
          True
          (fun opt => match opt with
            | some (res, store') =>
                store'.HashConsistent ∧ ∃ v', Lang.evalOp1 co .car (.cons a b) = .ok v' ∧ res = Lang.encodeVal v'
            | none => Lang.evalOp1 co .car (.cons a b) = .typeError) Std.WP.EStackEnd.mk := by
        unfold evalPtrOp1
        simp only [op1Ptr, Op1.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 0 < 100) hundred_lt_pasta_q),
          Lang.encodeVal, hne, beq_self_eq_true]
        sym =>
          vcgen
          · tactic => simp [Lang.encodeVal] at hpair; simp [hpair]
          · tactic =>
            rename_i ab hab
            have hab' : ab = (Lang.encodeVal a, Lang.encodeVal b) := Option.some.inj (hab.symm.trans hpair)
            subst hab'; exact hwfA
          · tactic =>
            rename_i ab hab
            have hab' : ab = (Lang.encodeVal a, Lang.encodeVal b) := Option.some.inj (hab.symm.trans hpair)
            subst hab'
            exact ⟨hs, a, rfl, rfl⟩
      exact ht.1 trivial
    | sym _ | num _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, Lang.evalOp1, exceptWP,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 0 < 100) hundred_lt_pasta_q),
        tag_ne_of_toNat_ne]
  | cdr =>
    cases v with
    | nil =>
      simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, nilPtr, Lang.evalOp1, exceptWP, hs,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 1 < 100) hundred_lt_pasta_q)]
    | cons a b =>
      have hpair : store.pairs[(Lang.encodeVal (.cons a b)).hash]? =
          some (Lang.encodeVal a, Lang.encodeVal b) := hcons (Or.inr rfl) a b rfl
      have hwfB : isWellFormedValPtr (Lang.encodeVal b) = true :=
        isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal b)
      have hne : (Tag.cons == Tag.nil) = false := beq_false_of_ne (tag_ne_of_toNat_ne (by simp))
      have ht : Std.WP.Triple (evalPtrOp1 store (op1Ptr .cdr) (Lang.encodeVal (.cons a b)))
          True
          (fun opt => match opt with
            | some (res, store') =>
                store'.HashConsistent ∧ ∃ v', Lang.evalOp1 co .cdr (.cons a b) = .ok v' ∧ res = Lang.encodeVal v'
            | none => Lang.evalOp1 co .cdr (.cons a b) = .typeError) Std.WP.EStackEnd.mk := by
        unfold evalPtrOp1
        simp only [op1Ptr, Op1.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 1 < 100) hundred_lt_pasta_q),
          Lang.encodeVal, hne, beq_self_eq_true]
        sym =>
          vcgen
          · tactic => simp [Lang.encodeVal] at hpair; simp [hpair]
          · tactic =>
            rename_i ab hab
            have hab' : ab = (Lang.encodeVal a, Lang.encodeVal b) := Option.some.inj (hab.symm.trans hpair)
            subst hab'; exact hwfB
          · tactic =>
            rename_i ab hab
            have hab' : ab = (Lang.encodeVal a, Lang.encodeVal b) := Option.some.inj (hab.symm.trans hpair)
            subst hab'
            exact ⟨hs, b, rfl, rfl⟩
      exact ht.1 trivial
    | sym _ | num _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, Lang.evalOp1, exceptWP,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 1 < 100) hundred_lt_pasta_q),
        tag_ne_of_toNat_ne]
  | atom =>
    cases v with
    | cons _ _ =>
      simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, Lang.evalOp1, exceptWP, hs,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 2 < 100) hundred_lt_pasta_q)]
    | nil | sym _ | num _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, nilPtr, Lang.evalOp1, exceptWP, hs,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 2 < 100) hundred_lt_pasta_q),
        tag_ne_of_toNat_ne, tPtr, tSymHash]
  | commit =>
    simp only [evalPtrOp1, op1Ptr, Op1.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 3 < 100) hundred_lt_pasta_q),
      exceptWP]
    exact ⟨Store.internComm_consistent hs 0 (Lang.encodeVal v), .comm (Lang.commitHash 0 v), rfl,
      Store.internComm_fst _ _ _⟩
  | open_ =>
    rcases hcomm (Or.inl rfl) with ⟨d, hd, sec, v', hco, hst⟩ | hnot
    · have hwf' : isWellFormedValPtr (Lang.encodeVal v') = true :=
        isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal v')
      have hvTag : ((Lang.encodeVal v).tag == Tag.comm || (Lang.encodeVal v).tag == Tag.num) = true := by
        rcases hd with rfl | rfl <;> simp [Lang.encodeVal]
      have hvHash : (Lang.encodeVal v).hash = d := by
        rcases hd with rfl | rfl <;> rfl
      have heval : Lang.evalOp1 co .open_ v = .ok v' := by
        rcases hd with rfl | rfl <;> simp [Lang.evalOp1, hco]
      have ht : Std.WP.Triple (evalPtrOp1 store (op1Ptr .open_) (Lang.encodeVal v))
          True
          (fun opt => match opt with
            | some (res, store') =>
                store'.HashConsistent ∧ ∃ w, Lang.evalOp1 co .open_ v = .ok w ∧ res = Lang.encodeVal w
            | none => Lang.evalOp1 co .open_ v = .typeError) Std.WP.EStackEnd.mk := by
        unfold evalPtrOp1
        simp only [op1Ptr, Op1.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 4 < 100) hundred_lt_pasta_q),
          hvTag, hvHash]
        sym =>
          vcgen
          · tactic => simp [hst]
          · tactic =>
            rename_i sp hsp
            have hsp' : sp = (sec, Lang.encodeVal v') := Option.some.inj (hsp.symm.trans hst)
            subst hsp'; exact hwf'
          · tactic =>
            rename_i sp hsp
            have hsp' : sp = (sec, Lang.encodeVal v') := Option.some.inj (hsp.symm.trans hst)
            subst hsp'
            exact ⟨hs, v', heval, rfl⟩
      exact ht.1 trivial
    · cases v with
      | comm d => exact absurd rfl (hnot d).1
      | num d => exact absurd rfl (hnot d).2
      | nil | cons _ _ | sym _ | u64 _ | closure _ _ | recClosure _ _ =>
        simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, nilPtr, Lang.evalOp1, exceptWP,
          vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 4 < 100) hundred_lt_pasta_q),
          tag_ne_of_toNat_ne]
  | secret =>
    rcases hcomm (Or.inr rfl) with ⟨d, hd, sec, v', hco, hst⟩ | hnot
    · have hwf' : isWellFormedValPtr (Lang.encodeVal v') = true :=
        isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal v')
      have hvTag : ((Lang.encodeVal v).tag == Tag.comm || (Lang.encodeVal v).tag == Tag.num) = true := by
        rcases hd with rfl | rfl <;> simp [Lang.encodeVal]
      have hvHash : (Lang.encodeVal v).hash = d := by
        rcases hd with rfl | rfl <;> rfl
      have heval : Lang.evalOp1 co .secret v = .ok (.num sec) := by
        rcases hd with rfl | rfl <;> simp [Lang.evalOp1, hco]
      have ht : Std.WP.Triple (evalPtrOp1 store (op1Ptr .secret) (Lang.encodeVal v))
          True
          (fun opt => match opt with
            | some (res, store') =>
                store'.HashConsistent ∧ ∃ w, Lang.evalOp1 co .secret v = .ok w ∧ res = Lang.encodeVal w
            | none => Lang.evalOp1 co .secret v = .typeError) Std.WP.EStackEnd.mk := by
        unfold evalPtrOp1
        simp only [op1Ptr, Op1.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 5 < 100) hundred_lt_pasta_q),
          hvTag, hvHash]
        sym =>
          vcgen
          · tactic => simp [hst]
          · tactic =>
            rename_i sp hsp
            have hsp' : sp = (sec, Lang.encodeVal v') := Option.some.inj (hsp.symm.trans hst)
            subst hsp'; exact hwf'
          · tactic =>
            rename_i sp hsp
            have hsp' : sp = (sec, Lang.encodeVal v') := Option.some.inj (hsp.symm.trans hst)
            subst hsp'
            exact ⟨hs, .num sec, heval, rfl⟩
      exact ht.1 trivial
    · cases v with
      | comm d => exact absurd rfl (hnot d).1
      | num d => exact absurd rfl (hnot d).2
      | nil | cons _ _ | sym _ | u64 _ | closure _ _ | recClosure _ _ =>
        simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, nilPtr, Lang.evalOp1, exceptWP,
          vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 5 < 100) hundred_lt_pasta_q),
          tag_ne_of_toNat_ne]
  | num =>
    cases v with
    | num x =>
      simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, Lang.evalOp1, exceptWP, hs,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 6 < 100) hundred_lt_pasta_q)]
    | u64 u =>
      simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, Lang.evalOp1, exceptWP, hs,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 6 < 100) hundred_lt_pasta_q)]
    | comm h =>
      simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, Lang.evalOp1, exceptWP, hs,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 6 < 100) hundred_lt_pasta_q)]
    | nil | cons _ _ | sym _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, nilPtr, Lang.evalOp1, exceptWP,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 6 < 100) hundred_lt_pasta_q),
        tag_ne_of_toNat_ne]
  | u64 =>
    cases v with
    | u64 u =>
      simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, Lang.evalOp1, exceptWP, hs,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 7 < 100) hundred_lt_pasta_q)]
    | num x =>
      simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, Lang.evalOp1, exceptWP, hs,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 7 < 100) hundred_lt_pasta_q),
        tag_ne_of_toNat_ne]
    | nil | cons _ _ | sym _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, nilPtr, Lang.evalOp1, exceptWP,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 7 < 100) hundred_lt_pasta_q),
        tag_ne_of_toNat_ne]
  | comm =>
    cases v with
    | comm h =>
      simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, Lang.evalOp1, exceptWP, hs,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 8 < 100) hundred_lt_pasta_q)]
    | num x =>
      simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, Lang.evalOp1, exceptWP, hs,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 8 < 100) hundred_lt_pasta_q)]
    | nil | cons _ _ | sym _ | u64 _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp1, op1Ptr, Op1.code, Lang.encodeVal, nilPtr, Lang.evalOp1, exceptWP,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 8 < 100) hundred_lt_pasta_q),
        tag_ne_of_toNat_ne]

private theorem u64_ofNat_vestaFp_toNat (u : UInt64) :
    UInt64.ofNat (VestaFp.ofNat u.toNat).toNat = u := by
  rw [vestaFp_ofNat_toNat_u64]
  exact UInt64.ofNat_toNat

private theorem vestaFp_ofNat_u64_beq_zero (b : UInt64) :
    (VestaFp.ofNat b.toNat == 0) = (b == 0) := by
  by_cases h : b = 0
  · subst h
    have h0 : (0 : UInt64).toNat = 0 := UInt64.toNat_zero
    rw [h0]
    have hvf0 : VestaFp.ofNat 0 = (0 : VestaFp) := rfl
    rw [hvf0, beq_self_eq_true, beq_self_eq_true]
  · have hne : VestaFp.ofNat b.toNat ≠ 0 := by
      intro heq
      have hnat := congrArg VestaFp.toNat heq
      rw [vestaFp_ofNat_toNat_u64, show VestaFp.toNat 0 = 0 from rfl] at hnat
      exact h (by simpa [UInt64.ofNat_toNat] using congrArg UInt64.ofNat hnat)
    simp [h, hne]

private def EvalOp2Agrees (store : Store) (op : Lang.Op2) (v1 v2 : Lang.Val) : Prop :=
  match evalPtrOp2 store (op2Ptr op) (Lang.encodeVal v1) (Lang.encodeVal v2) with
  | some (res, store') =>
      store'.HashConsistent ∧ ∃ v', Lang.evalOp2 op v1 v2 = .ok v' ∧ res = Lang.encodeVal v'
  | none => Lang.evalOp2 op v1 v2 = .error

private theorem evalPtrOp2_agrees_numEq (store : Store) (v1 v2 : Lang.Val)
    (hs : store.HashConsistent) : EvalOp2Agrees store .numEq v1 v2 := by
  unfold EvalOp2Agrees
  have hnumEq_ne : ∀ (a b : UInt64), a ≠ b → VestaFp.ofNat a.toNat ≠ VestaFp.ofNat b.toNat := by
    intro a b h heq
    have hnat := congrArg VestaFp.toNat heq
    rw [vestaFp_ofNat_toNat_u64, vestaFp_ofNat_toNat_u64] at hnat
    exact h (by simpa [UInt64.ofNat_toNat] using congrArg UInt64.ofNat hnat)
  cases v1 with
  | num a =>
    cases v2 with
    | num b =>
      by_cases h : a = b <;>
        simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2,
          boolPtr, Val.ofBool, tPtr, tSymHash, hs, h,
          vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 3 < 100) hundred_lt_pasta_q)]
    | nil | cons _ _ | sym _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2,
        tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 3 < 100) hundred_lt_pasta_q)]
  | u64 a =>
    cases v2 with
    | u64 b =>
      by_cases h : a = b
      · simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, Lang.evalOp2,
          boolPtr, Val.ofBool, tPtr, tSymHash, hs, h,
          vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 3 < 100) hundred_lt_pasta_q)]
      · have hne := hnumEq_ne a b h
        simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2,
          boolPtr, Val.ofBool, hs, h, hne,
          vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 3 < 100) hundred_lt_pasta_q)]
    | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2,
        tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 3 < 100) hundred_lt_pasta_q)]
  | nil | cons _ _ | sym _ | comm _ | closure _ _ | recClosure _ _ =>
    simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2,
      tag_ne_of_toNat_ne,
      vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 3 < 100) hundred_lt_pasta_q)]

private theorem evalPtrOp2_agrees_add (store : Store) (v1 v2 : Lang.Val)
    (hs : store.HashConsistent) : EvalOp2Agrees store .add v1 v2 := by
  unfold EvalOp2Agrees
  cases v1 with
  | num a =>
    cases v2 with
    | num b =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, Lang.evalOp2, hs,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 4 < 100) hundred_lt_pasta_q)]
    | nil | cons _ _ | sym _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 4 < 100) hundred_lt_pasta_q)]
  | u64 a =>
    cases v2 with
    | u64 b =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, Lang.evalOp2, hs, u64_ofNat_vestaFp_toNat,
        tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 4 < 100) hundred_lt_pasta_q)]
    | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 4 < 100) hundred_lt_pasta_q)]
  | nil | cons _ _ | sym _ | comm _ | closure _ _ | recClosure _ _ =>
    simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
      vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 4 < 100) hundred_lt_pasta_q)]

private theorem evalPtrOp2_agrees_sub (store : Store) (v1 v2 : Lang.Val)
    (hs : store.HashConsistent) : EvalOp2Agrees store .sub v1 v2 := by
  unfold EvalOp2Agrees
  cases v1 with
  | num a =>
    cases v2 with
    | num b =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, Lang.evalOp2, hs,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 5 < 100) hundred_lt_pasta_q)]
    | nil | cons _ _ | sym _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 5 < 100) hundred_lt_pasta_q)]
  | u64 a =>
    cases v2 with
    | u64 b =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, Lang.evalOp2, hs, u64_ofNat_vestaFp_toNat,
        tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 5 < 100) hundred_lt_pasta_q)]
    | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 5 < 100) hundred_lt_pasta_q)]
  | nil | cons _ _ | sym _ | comm _ | closure _ _ | recClosure _ _ =>
    simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
      vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 5 < 100) hundred_lt_pasta_q)]

private theorem evalPtrOp2_agrees_mul (store : Store) (v1 v2 : Lang.Val)
    (hs : store.HashConsistent) : EvalOp2Agrees store .mul v1 v2 := by
  unfold EvalOp2Agrees
  cases v1 with
  | num a =>
    cases v2 with
    | num b =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, Lang.evalOp2, hs,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 6 < 100) hundred_lt_pasta_q)]
    | nil | cons _ _ | sym _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 6 < 100) hundred_lt_pasta_q)]
  | u64 a =>
    cases v2 with
    | u64 b =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, Lang.evalOp2, hs, u64_ofNat_vestaFp_toNat,
        tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 6 < 100) hundred_lt_pasta_q)]
    | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 6 < 100) hundred_lt_pasta_q)]
  | nil | cons _ _ | sym _ | comm _ | closure _ _ | recClosure _ _ =>
    simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
      vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 6 < 100) hundred_lt_pasta_q)]

private theorem evalPtrOp2_div_u64 (store : Store) (a b : UInt64) :
    evalPtrOp2 store (op2Ptr .div) (Lang.encodeVal (.u64 a)) (Lang.encodeVal (.u64 b)) =
      if b == 0 then none else some (Lang.encodeVal (.u64 (a / b)), store) := by
  have hne : (Tag.u64 == Tag.num) = false := beq_false_of_ne (tag_ne_of_toNat_ne (by simp))
  unfold evalPtrOp2
  simp only [op2Ptr, Op2.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 7 < 100) hundred_lt_pasta_q),
    Lang.encodeVal, hne, beq_self_eq_true, Bool.and_self,
    vestaFp_ofNat_u64_beq_zero, u64_ofNat_vestaFp_toNat]

private theorem evalPtrOp2_mod_u64 (store : Store) (a b : UInt64) :
    evalPtrOp2 store (op2Ptr .mod) (Lang.encodeVal (.u64 a)) (Lang.encodeVal (.u64 b)) =
      if b == 0 then none else some (Lang.encodeVal (.u64 (a % b)), store) := by
  unfold evalPtrOp2
  simp only [op2Ptr, Op2.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 8 < 100) hundred_lt_pasta_q),
    Lang.encodeVal, beq_self_eq_true, Bool.and_self,
    vestaFp_ofNat_u64_beq_zero, u64_ofNat_vestaFp_toNat]

private theorem evalPtrOp2_agrees_div (store : Store) (v1 v2 : Lang.Val)
    (hs : store.HashConsistent) : EvalOp2Agrees store .div v1 v2 := by
  unfold EvalOp2Agrees
  cases v1 with
  | num a =>
    cases v2 with
    | num b =>
      by_cases h : b = 0 <;>
        simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, Lang.evalOp2, h, hs,
          vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 7 < 100) hundred_lt_pasta_q)]
    | nil | cons _ _ | sym _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 7 < 100) hundred_lt_pasta_q)]
  | u64 a =>
    cases v2 with
    | u64 b =>
      rw [evalPtrOp2_div_u64]
      cases hb : (b == 0) with
      | true => simp only [↓reduceIte, Lang.evalOp2, hb]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hs, .u64 (a / b), by simp only [Lang.evalOp2, hb, Bool.false_eq_true, ↓reduceIte], rfl⟩
    | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 7 < 100) hundred_lt_pasta_q)]
  | nil | cons _ _ | sym _ | comm _ | closure _ _ | recClosure _ _ =>
    simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
      vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 7 < 100) hundred_lt_pasta_q)]

private theorem evalPtrOp2_agrees_mod (store : Store) (v1 v2 : Lang.Val)
    (hs : store.HashConsistent) : EvalOp2Agrees store .mod v1 v2 := by
  unfold EvalOp2Agrees
  cases v1 with
  | u64 a =>
    cases v2 with
    | u64 b =>
      rw [evalPtrOp2_mod_u64]
      cases hb : (b == 0) with
      | true => simp only [↓reduceIte, Lang.evalOp2, hb]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hs, .u64 (a % b), by simp only [Lang.evalOp2, hb, Bool.false_eq_true, ↓reduceIte], rfl⟩
    | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 8 < 100) hundred_lt_pasta_q)]
  | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
    simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
      vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 8 < 100) hundred_lt_pasta_q)]

private theorem evalPtrOp2_agrees_lt (store : Store) (v1 v2 : Lang.Val)
    (hs : store.HashConsistent) : EvalOp2Agrees store .lt v1 v2 := by
  unfold EvalOp2Agrees
  cases v1 with
  | u64 a =>
    cases v2 with
    | u64 b =>
      by_cases h : a < b <;>
        simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2,
          boolPtr, Val.ofBool, tPtr, tSymHash, hs, u64_ofNat_vestaFp_toNat, h,
          vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 9 < 100) hundred_lt_pasta_q)]
    | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 9 < 100) hundred_lt_pasta_q)]
  | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
    simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
      vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 9 < 100) hundred_lt_pasta_q)]

private theorem evalPtrOp2_agrees_le (store : Store) (v1 v2 : Lang.Val)
    (hs : store.HashConsistent) : EvalOp2Agrees store .le v1 v2 := by
  unfold EvalOp2Agrees
  cases v1 with
  | u64 a =>
    cases v2 with
    | u64 b =>
      by_cases h : a ≤ b <;>
        simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2,
          boolPtr, Val.ofBool, tPtr, tSymHash, hs, u64_ofNat_vestaFp_toNat, h,
          vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 10 < 100) hundred_lt_pasta_q)]
    | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 10 < 100) hundred_lt_pasta_q)]
  | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
    simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
      vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 10 < 100) hundred_lt_pasta_q)]

private theorem evalPtrOp2_agrees_gt (store : Store) (v1 v2 : Lang.Val)
    (hs : store.HashConsistent) : EvalOp2Agrees store .gt v1 v2 := by
  unfold EvalOp2Agrees
  cases v1 with
  | u64 a =>
    cases v2 with
    | u64 b =>
      by_cases h : a > b <;>
        simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2,
          boolPtr, Val.ofBool, tPtr, tSymHash, hs, u64_ofNat_vestaFp_toNat, h,
          vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 11 < 100) hundred_lt_pasta_q)]
    | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 11 < 100) hundred_lt_pasta_q)]
  | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
    simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
      vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 11 < 100) hundred_lt_pasta_q)]

private theorem evalPtrOp2_agrees_ge (store : Store) (v1 v2 : Lang.Val)
    (hs : store.HashConsistent) : EvalOp2Agrees store .ge v1 v2 := by
  unfold EvalOp2Agrees
  cases v1 with
  | u64 a =>
    cases v2 with
    | u64 b =>
      by_cases h : a ≥ b <;>
        simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2,
          boolPtr, Val.ofBool, tPtr, tSymHash, hs, u64_ofNat_vestaFp_toNat, h,
          vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 12 < 100) hundred_lt_pasta_q)]
    | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 12 < 100) hundred_lt_pasta_q)]
  | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
    simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2, tag_ne_of_toNat_ne,
      vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 12 < 100) hundred_lt_pasta_q)]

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
  | cons =>
    right
    simp only [evalPtrOp2, op2Ptr, Op2.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 0 < 100) hundred_lt_pasta_q)]
    exact ⟨Store.internPair_consistent hs Tag.cons _ _, .cons v1 v2, rfl,
      Store.internPair_fst _ _ _ _⟩
  | hide =>
    right
    cases v1 with
    | num sec =>
      simp only [evalPtrOp2, op2Ptr, Op2.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 1 < 100) hundred_lt_pasta_q),
        Lang.encodeVal, beq_self_eq_true]
      exact ⟨Store.internComm_consistent hs sec _, .comm (Lang.commitHash sec v2), rfl,
        Store.internComm_fst _ _ _⟩
    | nil | cons _ _ | sym _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.encodeVal, nilPtr, Lang.evalOp2,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 1 < 100) hundred_lt_pasta_q),
        tag_ne_of_toNat_ne]
  | eq =>
    by_cases heq : v1 = v2
    · subst heq; right
      simp [evalPtrOp2, op2Ptr, Op2.code, Lang.evalOp2, boolPtr, Val.ofBool, Lang.encodeVal,
        tPtr, tSymHash, hs,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 2 < 100) hundred_lt_pasta_q)]
    · by_cases hp : Lang.encodeVal v1 = Lang.encodeVal v2
      · left
        refine ⟨rfl, heq, ?_⟩
        rcases encodeVal_eq_imp_eq_or_collision hwf1 hwf2 hss1 hss2 hp with rfl | hcol
        · exact absurd rfl heq
        · exact hcol
      · right
        have hbeq1 : (Lang.encodeVal v1 == Lang.encodeVal v2) = false := beq_false_of_ne hp
        have hbeq2 : (v1 == v2) = false := beq_false_of_ne heq
        simp [evalPtrOp2, op2Ptr, Op2.code, Lang.evalOp2, hbeq1, hbeq2, boolPtr, Val.ofBool,
          Lang.encodeVal, hs,
          vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 2 < 100) hundred_lt_pasta_q)]
  | numEq => exact Or.inr (evalPtrOp2_agrees_numEq store v1 v2 hs)
  | add   => exact Or.inr (evalPtrOp2_agrees_add store v1 v2 hs)
  | sub   => exact Or.inr (evalPtrOp2_agrees_sub store v1 v2 hs)
  | mul   => exact Or.inr (evalPtrOp2_agrees_mul store v1 v2 hs)
  | div   => exact Or.inr (evalPtrOp2_agrees_div store v1 v2 hs)
  | mod   => exact Or.inr (evalPtrOp2_agrees_mod store v1 v2 hs)
  | lt    => exact Or.inr (evalPtrOp2_agrees_lt store v1 v2 hs)
  | le    => exact Or.inr (evalPtrOp2_agrees_le store v1 v2 hs)
  | gt    => exact Or.inr (evalPtrOp2_agrees_gt store v1 v2 hs)
  | ge    => exact Or.inr (evalPtrOp2_agrees_ge store v1 v2 hs)

/-- Helper: `VestaFp.ofNat (k + 4) - VestaFp.ofNat 4 = VestaFp.ofNat k` for `k + 4 < Pasta.q`. -/
private theorem vestaFp_ofNat_add4_sub4 (k : Nat) :
    VestaFp.ofNat (k + 4) - VestaFp.ofNat 4 = VestaFp.ofNat k :=
  VestaFp.toZMod_injective (by simp [VestaFp.toZMod_sub, VestaFp.toZMod_ofNat])

private theorem vestaFp_ofNat_ne_small {idx j : Nat} (hidx : idx < Pasta.q)
    (hj : j < 4) (hne : idx ≠ j) :
    VestaFp.ofNat idx ≠ VestaFp.ofNat j := by
  intro heq
  have := congrArg VestaFp.toNat heq
  rw [vestaFp_ofNat_toNat_of_lt hidx,
      vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : j < 100) hundred_lt_pasta_q)] at this
  exact hne this

private theorem ptrStepCore_val_outermost {store : Store} {st : PtrState}
    (hv : isValTag st.ctrl.tag = true) (hk : st.cont.tag = Tag.outermost) :
    ptrStepCore store st = .ok (⟨st.ctrl, envEmptyPtr, terminalPtr⟩, store) := by
  unfold ptrStepCore; simp [hv, hk]

private theorem ptrStepCore_val_lookup {store : Store} {st : PtrState}
    (hv : isValTag st.ctrl.tag = true) (hk : st.cont.tag = Tag.lookupCont) :
    ptrStepCore store st = .ok (PtrState.errorState, store) := by
  unfold ptrStepCore; simp [hv, hk, tag_ne_of_toNat_ne]

private theorem ptrStepCore_val_arg {store : Store} {st : PtrState}
    (hv : isValTag st.ctrl.tag = true) (hk : st.cont.tag = Tag.argCont) :
    ptrStepCore store st = (do
      let (pArgEnv, k) ← unpair store "argCont" st.cont
      let (argE, savedEnv) ← unpair store "argCont.argEnv" pArgEnv
      let (funcK, store1) := store.internPair Tag.funcCont st.ctrl k
      .ok (⟨argE, savedEnv, funcK⟩, store1)) := by
  unfold ptrStepCore; simp [hv, hk, tag_ne_of_toNat_ne]

private theorem ptrStepCore_val_func {store : Store} {st : PtrState}
    (hv : isValTag st.ctrl.tag = true) (hk : st.cont.tag = Tag.funcCont) :
    ptrStepCore store st = (do
      let (fnVal, k) ← unpair store "funcCont" st.cont
      if fnVal.tag == Tag.closure then do
        let (body, closedEnv) ← unpair store "closure" fnVal
        let (newEnv, store1) := store.internPair Tag.envCons st.ctrl closedEnv
        .ok (⟨body, newEnv, k⟩, store1)
      else if fnVal.tag == Tag.recClosure then do
        let (fnBody, closedEnv) ← unpair store "recClosure" fnVal
        let (env1, store1) := store.internPair Tag.envCons fnVal closedEnv
        let (env2, store2) := store1.internPair Tag.envCons st.ctrl env1
        .ok (⟨fnBody, env2, k⟩, store2)
      else
        .ok (PtrState.errorState, store)) := by
  unfold ptrStepCore; simp [hv, hk, tag_ne_of_toNat_ne]

private theorem ptrStepCore_val_let {store : Store} {st : PtrState}
    (hv : isValTag st.ctrl.tag = true) (hk : st.cont.tag = Tag.letCont) :
    ptrStepCore store st = (do
      let (pBodyEnv, k) ← unpair store "letCont" st.cont
      let (body, savedEnv) ← unpair store "letCont.bodyEnv" pBodyEnv
      let (newEnv, store1) := store.internPair Tag.envCons st.ctrl savedEnv
      .ok (⟨body, newEnv, k⟩, store1)) := by
  unfold ptrStepCore; simp [hv, hk, tag_ne_of_toNat_ne]

private theorem ptrStepCore_val_if {store : Store} {st : PtrState}
    (hv : isValTag st.ctrl.tag = true) (hk : st.cont.tag = Tag.ifCont) :
    ptrStepCore store st = (do
      let (pBEnv, k) ← unpair store "ifCont" st.cont
      let (pBranches, savedEnv) ← unpair store "ifCont.branchesEnv" pBEnv
      let (thenE, elseE) ← unpair store "ifCont.branches" pBranches
      let branch := if st.ctrl.tag == Tag.nil then elseE else thenE
      .ok (⟨branch, savedEnv, k⟩, store)) := by
  unfold ptrStepCore; simp [hv, hk, tag_ne_of_toNat_ne]

private theorem ptrStepCore_val_unop {store : Store} {st : PtrState}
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

private theorem ptrStepCore_val_binop1 {store : Store} {st : PtrState}
    (hv : isValTag st.ctrl.tag = true) (hk : st.cont.tag = Tag.binop1Cont) :
    ptrStepCore store st = (do
      let (pOpA2, pEnvK) ← unpair store "binop1Cont" st.cont
      let (opPtr, arg2) ← unpair store "binop1Cont.opA2" pOpA2
      let (savedEnv, k) ← unpair store "binop1Cont.envK" pEnvK
      let (pOpV1, store1) := store.mkPair opPtr st.ctrl
      let (b2K, store2) := store1.internPair Tag.binop2Cont pOpV1 k
      .ok (⟨arg2, savedEnv, b2K⟩, store2)) := by
  unfold ptrStepCore; simp [hv, hk, tag_ne_of_toNat_ne]

private def binop2Finish (store : Store) (env k : Ptr VestaFp)
    (opt : Option (Ptr VestaFp × Store)) : Except String (PtrState × Store) :=
  match opt with
  | some (v', store1) => .ok (⟨v', env, k⟩, store1)
  | none => .ok (PtrState.errorState, store)

private theorem ptrStepCore_val_binop2 {store : Store} {st : PtrState}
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

private theorem ptrStepCore_var {store : Store} {st : PtrState}
    (h : st.ctrl.tag = Tag.var) :
    ptrStepCore store st =
      if st.env.tag == Tag.envCons then do
        let (v0, r0) ← unpair store "var.envCons0" st.env
        if st.ctrl.hash == VestaFp.ofNat 0 then do
          let v0 ← checkWellFormedValPtr "var" v0
          .ok (⟨v0, st.env, st.cont⟩, store)
        else if r0.tag == Tag.envCons then do
          let (v1, r1) ← unpair store "var.envCons1" r0
          if st.ctrl.hash == VestaFp.ofNat 1 then do
            let v1 ← checkWellFormedValPtr "var" v1
            .ok (⟨v1, st.env, st.cont⟩, store)
          else if r1.tag == Tag.envCons then do
            let (v2, r2) ← unpair store "var.envCons2" r1
            if st.ctrl.hash == VestaFp.ofNat 2 then do
              let v2 ← checkWellFormedValPtr "var" v2
              .ok (⟨v2, st.env, st.cont⟩, store)
            else if r2.tag == Tag.envCons then do
              let (v3, r3) ← unpair store "var.envCons3" r2
              if st.ctrl.hash == VestaFp.ofNat 3 then do
                let v3 ← checkWellFormedValPtr "var" v3
                .ok (⟨v3, st.env, st.cont⟩, store)
              else
                let (lkCont, store1) := store.internPair Tag.lookupCont st.env st.cont
                .ok (⟨⟨Tag.lookupCtrl, st.ctrl.hash - VestaFp.ofNat 4⟩, r3, lkCont⟩, store1)
            else .ok (PtrState.errorState, store)
          else .ok (PtrState.errorState, store)
        else .ok (PtrState.errorState, store)
      else .ok (PtrState.errorState, store) := by
  unfold ptrStepCore; simp [h, isValTag, tag_ne_of_toNat_ne]

private theorem ptrStepCore_lookup {store : Store} {st : PtrState}
    (h : st.ctrl.tag = Tag.lookupCtrl) :
    ptrStepCore store st =
      if st.cont.tag == Tag.lookupCont then
        if st.env.tag == Tag.envCons then do
          let (v0, r0) ← unpair store "lookup.envCons0" st.env
          if st.ctrl.hash == VestaFp.ofNat 0 then do
            let v0 ← checkWellFormedValPtr "lookup" v0
            let (savedEnv, origCont) ← unpair store "lookupCont" st.cont
            .ok (⟨v0, savedEnv, origCont⟩, store)
          else if r0.tag == Tag.envCons then do
            let (v1, r1) ← unpair store "lookup.envCons1" r0
            if st.ctrl.hash == VestaFp.ofNat 1 then do
              let v1 ← checkWellFormedValPtr "lookup" v1
              let (savedEnv, origCont) ← unpair store "lookupCont" st.cont
              .ok (⟨v1, savedEnv, origCont⟩, store)
            else if r1.tag == Tag.envCons then do
              let (v2, r2) ← unpair store "lookup.envCons2" r1
              if st.ctrl.hash == VestaFp.ofNat 2 then do
                let v2 ← checkWellFormedValPtr "lookup" v2
                let (savedEnv, origCont) ← unpair store "lookupCont" st.cont
                .ok (⟨v2, savedEnv, origCont⟩, store)
              else if r2.tag == Tag.envCons then do
                let (v3, r3) ← unpair store "lookup.envCons3" r2
                if st.ctrl.hash == VestaFp.ofNat 3 then do
                  let v3 ← checkWellFormedValPtr "lookup" v3
                  let (savedEnv, origCont) ← unpair store "lookupCont" st.cont
                  .ok (⟨v3, savedEnv, origCont⟩, store)
                else
                  .ok (⟨⟨Tag.lookupCtrl, st.ctrl.hash - VestaFp.ofNat 4⟩, r3, st.cont⟩, store)
              else .ok (PtrState.errorState, store)
            else .ok (PtrState.errorState, store)
          else .ok (PtrState.errorState, store)
        else .ok (PtrState.errorState, store)
      else .ok (PtrState.errorState, store) := by
  unfold ptrStepCore; simp [h, isValTag, tag_ne_of_toNat_ne]

private theorem ptrStepCore_lam {store : Store} {st : PtrState}
    (h : st.ctrl.tag = Tag.lam) :
    ptrStepCore store st = (do
      let (body, _) ← unpair store "lam" st.ctrl
      let (clos, store1) := store.internPair Tag.closure body st.env
      .ok (⟨clos, st.env, st.cont⟩, store1)) := by
  unfold ptrStepCore; simp [h, isValTag, tag_ne_of_toNat_ne]

private theorem ptrStepCore_letrec {store : Store} {st : PtrState}
    (h : st.ctrl.tag = Tag.letrec) :
    ptrStepCore store st = (do
      let (fnBody, body) ← unpair store "letrec" st.ctrl
      let (rv, store1) := store.internPair Tag.recClosure fnBody st.env
      let (newEnv, store2) := store1.internPair Tag.envCons rv st.env
      .ok (⟨body, newEnv, st.cont⟩, store2)) := by
  unfold ptrStepCore; simp [h, isValTag, tag_ne_of_toNat_ne]

private theorem ptrStepCore_app {store : Store} {st : PtrState}
    (h : st.ctrl.tag = Tag.app) :
    ptrStepCore store st = (do
      let (fnE, argE) ← unpair store "app" st.ctrl
      let (pArgEnv, store1) := store.mkPair argE st.env
      let (argK, store2) := store1.internPair Tag.argCont pArgEnv st.cont
      .ok (⟨fnE, st.env, argK⟩, store2)) := by
  unfold ptrStepCore; simp [h, isValTag, tag_ne_of_toNat_ne]

private theorem ptrStepCore_let {store : Store} {st : PtrState}
    (h : st.ctrl.tag = Tag.let_) :
    ptrStepCore store st = (do
      let (rhs, body) ← unpair store "let_" st.ctrl
      let (pBodyEnv, store1) := store.mkPair body st.env
      let (letK, store2) := store1.internPair Tag.letCont pBodyEnv st.cont
      .ok (⟨rhs, st.env, letK⟩, store2)) := by
  unfold ptrStepCore; simp [h, isValTag, tag_ne_of_toNat_ne]

private theorem ptrStepCore_if {store : Store} {st : PtrState}
    (h : st.ctrl.tag = Tag.ifExpr) :
    ptrStepCore store st = (do
      let (condE, branches) ← unpair store "ifExpr" st.ctrl
      let (pBEnv, store1) := store.mkPair branches st.env
      let (ifK, store2) := store1.internPair Tag.ifCont pBEnv st.cont
      .ok (⟨condE, st.env, ifK⟩, store2)) := by
  unfold ptrStepCore; simp [h, isValTag, tag_ne_of_toNat_ne]

private theorem ptrStepCore_unop {store : Store} {st : PtrState}
    (h : st.ctrl.tag = Tag.unopExpr) :
    ptrStepCore store st = (do
      let (opPtr, argE) ← unpair store "unopExpr" st.ctrl
      let (unopK, store1) := store.internPair Tag.unopCont opPtr st.cont
      .ok (⟨argE, st.env, unopK⟩, store1)) := by
  unfold ptrStepCore; simp [h, isValTag, tag_ne_of_toNat_ne]

private theorem ptrStepCore_binop {store : Store} {st : PtrState}
    (h : st.ctrl.tag = Tag.binopExpr) :
    ptrStepCore store st = (do
      let (opPtr, pArgs) ← unpair store "binopExpr" st.ctrl
      let (arg1, arg2) ← unpair store "binopExpr.args" pArgs
      let (pOpA2, store1) := store.mkPair opPtr arg2
      let (pEnvK, store2) := store1.mkPair st.env st.cont
      let (b1K, store3) := store2.internPair Tag.binop1Cont pOpA2 pEnvK
      .ok (⟨arg1, st.env, b1K⟩, store3)) := by
  unfold ptrStepCore; simp [h, isValTag, tag_ne_of_toNat_ne]

private theorem ptrState_errorState_eq :
    PtrState.errorState.toVec = Lang.encodeState Lang.State.errorState := by
  simp [PtrState.errorState, Lang.State.errorState, PtrState.toVec, Lang.encodeState,
    Lang.encodeControl, Lang.encodeExpr, Lang.encodeVal, Lang.encodeEnv, Lang.encodeCont]

private theorem isCanonicalPtr_errorState : isCanonicalPtr PtrState.errorState.ctrl = true := by
  simp [PtrState.errorState, isCanonicalPtr, nilPtr]

private theorem unpair_eq {store : Store} {what : String} {t : VestaFp} {a b : Ptr VestaFp}
    (h : storeHasPair store a b) :
    unpair store what ⟨t, hashPair a b⟩ = .ok (a, b) := by
  simp only [storeHasPair] at h
  simp only [unpair, h]

private theorem unpair_mkPair {store : Store} {what : String} {a b : Ptr VestaFp}
    (h : storeHasPair store a b) :
    unpair store what (Lang.mkPair a b) = .ok (a, b) :=
  unpair_eq h

private theorem unpair_encodeEnv_cons {store : Store} {what : String} {v : Lang.Val} {rest : Lang.Env}
    (h : storeHasPair store (Lang.encodeVal v) (Lang.encodeEnv rest)) :
    unpair store what (Lang.encodeEnv (v :: rest)) = .ok (Lang.encodeVal v, Lang.encodeEnv rest) :=
  unpair_eq h

private def PtrStepCoreAgrees (store : Store) (co : Lang.CommOracle) (st : Lang.State) : Prop :=
  exceptWP (ptrStepCore store ⟨Lang.encodeControl st.control, Lang.encodeEnv st.env, Lang.encodeCont st.cont⟩)
    fun ns =>
      ns.2.HashConsistent ∧
      isCanonicalPtr ns.1.ctrl = true ∧
      (HasLane1Collision (eqStepQueries st) ∨
        ∃ st' : Lang.State, Lang.CEK.step? co st = some st' ∧
          ns.1.toVec = Lang.encodeState st')

private theorem ptrStepCore_agrees_lookup_nil (store : Store) (co : Lang.CommOracle)
    (idx : Nat) (savedEnv : Lang.Env) (origCont : Lang.Cont)
    (hs : store.HashConsistent) :
    PtrStepCoreAgrees store co ⟨.lookup idx, [], .lookup savedEnv origCont⟩ := by
  unfold PtrStepCoreAgrees
  dsimp only
  rw [ptrStepCore_lookup rfl]
  simp only [Lang.encodeControl, Lang.encodeCont, beq_self_eq_true, ↓reduceIte]
  simp only [Lang.encodeEnv, envEmptyPtr,
    beq_false_of_ne (tag_ne_of_toNat_ne (by simp) : Tag.envEmpty ≠ Tag.envCons),
    Bool.false_eq_true, ↓reduceIte, exceptWP]
  exact ⟨hs, isCanonicalPtr_errorState,
    Or.inr ⟨Lang.State.errorState, by simp [Lang.CEK.step?], ptrState_errorState_eq⟩⟩

private theorem ptrStepCore_agrees_lookup_other (store : Store) (co : Lang.CommOracle)
    (idx : Nat) (sEnv : Lang.Env) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hkNotLk : ∀ se oc, k ≠ .lookup se oc) :
    PtrStepCoreAgrees store co ⟨.lookup idx, sEnv, k⟩ := by
  unfold PtrStepCoreAgrees
  dsimp only
  rw [ptrStepCore_lookup rfl]
  cases k with
  | terminal => exact False.elim (hkTerm (Or.inl rfl))
  | error => exact False.elim (hkTerm (Or.inr rfl))
  | lookup se oc => exact False.elim (hkNotLk se oc rfl)
  | outermost | arg _ _ _ | func _ _ | let_ _ _ _ | if_ _ _ _ _ | unop _ _ | binop1 _ _ _ _ | binop2 _ _ _ =>
    rw [ite_eq_right (by simp [Lang.encodeCont, outermostPtr, tag_ne_of_toNat_ne])]
    exact ⟨hs, isCanonicalPtr_errorState,
      Or.inr ⟨Lang.State.errorState, by simp [Lang.CEK.step?], ptrState_errorState_eq⟩⟩

private theorem ptrStepCore_agrees_lookup_zero (store : Store) (co : Lang.CommOracle)
    (v0 : Lang.Val) (rest0 savedEnv : Lang.Env) (origCont : Lang.Cont)
    (hs : store.HashConsistent)
    (hp0 : storeHasPair store (Lang.encodeVal v0) (Lang.encodeEnv rest0))
    (hpk : storeHasPair store (Lang.encodeEnv savedEnv) (Lang.encodeCont origCont)) :
    PtrStepCoreAgrees store co ⟨.lookup 0, v0 :: rest0, .lookup savedEnv origCont⟩ := by
  unfold PtrStepCoreAgrees
  dsimp only
  rw [ptrStepCore_lookup rfl]
  simp only [Lang.encodeControl, Lang.encodeCont, beq_self_eq_true, ↓reduceIte]
  have he0Tag : ((Lang.encodeEnv (v0 :: rest0)).tag == Tag.envCons) = true := by
    simp [Lang.encodeEnv]
  simp only [he0Tag, ↓reduceIte, bind, Except.bind, unpair_encodeEnv_cons hp0,
    checkWellFormedValPtr,
    isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal v0),
    unpair_eq hpk, exceptWP]
  exact ⟨hs, isCanonicalPtr_of_wellFormedVal (encodeVal_wellFormedVal v0),
    Or.inr ⟨⟨.expr (.val v0), savedEnv, origCont⟩, rfl,
      by simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr]⟩⟩

private theorem ptrStepCore_agrees_lookup_err1 (store : Store) (co : Lang.CommOracle)
    (idx1 : Nat) (v0 : Lang.Val) (savedEnv : Lang.Env) (origCont : Lang.Cont)
    (hs : store.HashConsistent) (hidxLt : idx1 + 1 < Pasta.q)
    (hp0 : storeHasPair store (Lang.encodeVal v0) (Lang.encodeEnv [])) :
    PtrStepCoreAgrees store co ⟨.lookup (idx1 + 1), [v0], .lookup savedEnv origCont⟩ := by
  unfold PtrStepCoreAgrees; dsimp only; rw [ptrStepCore_lookup rfl]
  have he0Tag : ((Lang.encodeEnv [v0]).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have hnilTag : ((Lang.encodeEnv []).tag == Tag.envCons) = false := by
    simp [Lang.encodeEnv, envEmptyPtr, tag_ne_of_toNat_ne]
  have hne0 : (VestaFp.ofNat (idx1 + 1) == VestaFp.ofNat 0) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  simp only [Lang.encodeControl, Lang.encodeCont, beq_self_eq_true, ↓reduceIte, he0Tag,
    bind, Except.bind, unpair_encodeEnv_cons hp0, hne0, hnilTag, Bool.false_eq_true, exceptWP]
  exact ⟨hs, isCanonicalPtr_errorState,
    Or.inr ⟨Lang.State.errorState, by simp [Lang.CEK.step?], ptrState_errorState_eq⟩⟩

private theorem ptrStepCore_agrees_lookup_one (store : Store) (co : Lang.CommOracle)
    (v0 v1 : Lang.Val) (rest1 savedEnv : Lang.Env) (origCont : Lang.Cont)
    (hs : store.HashConsistent)
    (hp0 : storeHasPair store (Lang.encodeVal v0) (Lang.encodeEnv (v1 :: rest1)))
    (hp1 : storeHasPair store (Lang.encodeVal v1) (Lang.encodeEnv rest1))
    (hpk : storeHasPair store (Lang.encodeEnv savedEnv) (Lang.encodeCont origCont)) :
    PtrStepCoreAgrees store co ⟨.lookup 1, v0 :: v1 :: rest1, .lookup savedEnv origCont⟩ := by
  unfold PtrStepCoreAgrees; dsimp only; rw [ptrStepCore_lookup rfl]
  have he0Tag : ((Lang.encodeEnv (v0 :: v1 :: rest1)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he1Tag : ((Lang.encodeEnv (v1 :: rest1)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have hne0 : (VestaFp.ofNat 1 == VestaFp.ofNat 0) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small (lt_trans (by omega : 1 < 100) hundred_lt_pasta_q) (by omega) (by omega))
  simp only [Lang.encodeControl, Lang.encodeCont, beq_self_eq_true, ↓reduceIte, he0Tag, he1Tag,
    bind, Except.bind, unpair_encodeEnv_cons hp0, unpair_encodeEnv_cons hp1, hne0, Bool.false_eq_true,
    checkWellFormedValPtr, isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal v1),
    unpair_eq hpk, exceptWP]
  exact ⟨hs, isCanonicalPtr_of_wellFormedVal (encodeVal_wellFormedVal v1),
    Or.inr ⟨⟨.expr (.val v1), savedEnv, origCont⟩, rfl,
      by simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr]⟩⟩

private theorem ptrStepCore_agrees_lookup_err2 (store : Store) (co : Lang.CommOracle)
    (idx2 : Nat) (v0 v1 : Lang.Val) (savedEnv : Lang.Env) (origCont : Lang.Cont)
    (hs : store.HashConsistent) (hidxLt : idx2 + 2 < Pasta.q)
    (hp0 : storeHasPair store (Lang.encodeVal v0) (Lang.encodeEnv [v1]))
    (hp1 : storeHasPair store (Lang.encodeVal v1) (Lang.encodeEnv [])) :
    PtrStepCoreAgrees store co ⟨.lookup (idx2 + 2), [v0, v1], .lookup savedEnv origCont⟩ := by
  unfold PtrStepCoreAgrees; dsimp only; rw [ptrStepCore_lookup rfl]
  have he0Tag : ((Lang.encodeEnv [v0, v1]).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he1Tag : ((Lang.encodeEnv [v1]).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have hnilTag : ((Lang.encodeEnv []).tag == Tag.envCons) = false := by
    simp [Lang.encodeEnv, envEmptyPtr, tag_ne_of_toNat_ne]
  have hne0 : (VestaFp.ofNat (idx2 + 2) == VestaFp.ofNat 0) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  have hne1 : (VestaFp.ofNat (idx2 + 2) == VestaFp.ofNat 1) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  simp only [Lang.encodeControl, Lang.encodeCont, beq_self_eq_true, ↓reduceIte, he0Tag, he1Tag,
    bind, Except.bind, unpair_encodeEnv_cons hp0, unpair_encodeEnv_cons hp1, hne0, hne1,
    hnilTag, Bool.false_eq_true, exceptWP]
  exact ⟨hs, isCanonicalPtr_errorState,
    Or.inr ⟨Lang.State.errorState, by simp [Lang.CEK.step?], ptrState_errorState_eq⟩⟩

private theorem ptrStepCore_agrees_lookup_two (store : Store) (co : Lang.CommOracle)
    (v0 v1 v2 : Lang.Val) (rest2 savedEnv : Lang.Env) (origCont : Lang.Cont)
    (hs : store.HashConsistent)
    (hp0 : storeHasPair store (Lang.encodeVal v0) (Lang.encodeEnv (v1 :: v2 :: rest2)))
    (hp1 : storeHasPair store (Lang.encodeVal v1) (Lang.encodeEnv (v2 :: rest2)))
    (hp2 : storeHasPair store (Lang.encodeVal v2) (Lang.encodeEnv rest2))
    (hpk : storeHasPair store (Lang.encodeEnv savedEnv) (Lang.encodeCont origCont)) :
    PtrStepCoreAgrees store co ⟨.lookup 2, v0 :: v1 :: v2 :: rest2, .lookup savedEnv origCont⟩ := by
  unfold PtrStepCoreAgrees; dsimp only; rw [ptrStepCore_lookup rfl]
  have he0Tag : ((Lang.encodeEnv (v0 :: v1 :: v2 :: rest2)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he1Tag : ((Lang.encodeEnv (v1 :: v2 :: rest2)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he2Tag : ((Lang.encodeEnv (v2 :: rest2)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have hne0 : (VestaFp.ofNat 2 == VestaFp.ofNat 0) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small (lt_trans (by omega : 2 < 100) hundred_lt_pasta_q) (by omega) (by omega))
  have hne1 : (VestaFp.ofNat 2 == VestaFp.ofNat 1) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small (lt_trans (by omega : 2 < 100) hundred_lt_pasta_q) (by omega) (by omega))
  simp only [Lang.encodeControl, Lang.encodeCont, beq_self_eq_true, ↓reduceIte, he0Tag, he1Tag, he2Tag,
    bind, Except.bind, unpair_encodeEnv_cons hp0, unpair_encodeEnv_cons hp1, unpair_encodeEnv_cons hp2,
    hne0, hne1, Bool.false_eq_true, checkWellFormedValPtr,
    isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal v2), unpair_eq hpk, exceptWP]
  exact ⟨hs, isCanonicalPtr_of_wellFormedVal (encodeVal_wellFormedVal v2),
    Or.inr ⟨⟨.expr (.val v2), savedEnv, origCont⟩, rfl,
      by simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr]⟩⟩

private theorem ptrStepCore_agrees_lookup_err3 (store : Store) (co : Lang.CommOracle)
    (idx3 : Nat) (v0 v1 v2 : Lang.Val) (savedEnv : Lang.Env) (origCont : Lang.Cont)
    (hs : store.HashConsistent) (hidxLt : idx3 + 3 < Pasta.q)
    (hp0 : storeHasPair store (Lang.encodeVal v0) (Lang.encodeEnv [v1, v2]))
    (hp1 : storeHasPair store (Lang.encodeVal v1) (Lang.encodeEnv [v2]))
    (hp2 : storeHasPair store (Lang.encodeVal v2) (Lang.encodeEnv [])) :
    PtrStepCoreAgrees store co ⟨.lookup (idx3 + 3), [v0, v1, v2], .lookup savedEnv origCont⟩ := by
  unfold PtrStepCoreAgrees; dsimp only; rw [ptrStepCore_lookup rfl]
  have he0Tag : ((Lang.encodeEnv [v0, v1, v2]).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he1Tag : ((Lang.encodeEnv [v1, v2]).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he2Tag : ((Lang.encodeEnv [v2]).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have hnilTag : ((Lang.encodeEnv []).tag == Tag.envCons) = false := by
    simp [Lang.encodeEnv, envEmptyPtr, tag_ne_of_toNat_ne]
  have hne0 : (VestaFp.ofNat (idx3 + 3) == VestaFp.ofNat 0) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  have hne1 : (VestaFp.ofNat (idx3 + 3) == VestaFp.ofNat 1) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  have hne2 : (VestaFp.ofNat (idx3 + 3) == VestaFp.ofNat 2) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  simp only [Lang.encodeControl, Lang.encodeCont, beq_self_eq_true, ↓reduceIte, he0Tag, he1Tag, he2Tag,
    bind, Except.bind, unpair_encodeEnv_cons hp0, unpair_encodeEnv_cons hp1, unpair_encodeEnv_cons hp2,
    hne0, hne1, hne2, hnilTag, Bool.false_eq_true, exceptWP]
  exact ⟨hs, isCanonicalPtr_errorState,
    Or.inr ⟨Lang.State.errorState, by simp [Lang.CEK.step?], ptrState_errorState_eq⟩⟩

private theorem ptrStepCore_agrees_lookup_three (store : Store) (co : Lang.CommOracle)
    (v0 v1 v2 v3 : Lang.Val) (rest3 savedEnv : Lang.Env) (origCont : Lang.Cont)
    (hs : store.HashConsistent)
    (hp0 : storeHasPair store (Lang.encodeVal v0) (Lang.encodeEnv (v1 :: v2 :: v3 :: rest3)))
    (hp1 : storeHasPair store (Lang.encodeVal v1) (Lang.encodeEnv (v2 :: v3 :: rest3)))
    (hp2 : storeHasPair store (Lang.encodeVal v2) (Lang.encodeEnv (v3 :: rest3)))
    (hp3 : storeHasPair store (Lang.encodeVal v3) (Lang.encodeEnv rest3))
    (hpk : storeHasPair store (Lang.encodeEnv savedEnv) (Lang.encodeCont origCont)) :
    PtrStepCoreAgrees store co ⟨.lookup 3, v0 :: v1 :: v2 :: v3 :: rest3, .lookup savedEnv origCont⟩ := by
  unfold PtrStepCoreAgrees; dsimp only; rw [ptrStepCore_lookup rfl]
  have he0Tag : ((Lang.encodeEnv (v0 :: v1 :: v2 :: v3 :: rest3)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he1Tag : ((Lang.encodeEnv (v1 :: v2 :: v3 :: rest3)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he2Tag : ((Lang.encodeEnv (v2 :: v3 :: rest3)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he3Tag : ((Lang.encodeEnv (v3 :: rest3)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have hne0 : (VestaFp.ofNat 3 == VestaFp.ofNat 0) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small (lt_trans (by omega : 3 < 100) hundred_lt_pasta_q) (by omega) (by omega))
  have hne1 : (VestaFp.ofNat 3 == VestaFp.ofNat 1) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small (lt_trans (by omega : 3 < 100) hundred_lt_pasta_q) (by omega) (by omega))
  have hne2 : (VestaFp.ofNat 3 == VestaFp.ofNat 2) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small (lt_trans (by omega : 3 < 100) hundred_lt_pasta_q) (by omega) (by omega))
  simp only [Lang.encodeControl, Lang.encodeCont, beq_self_eq_true, ↓reduceIte, he0Tag, he1Tag, he2Tag, he3Tag,
    bind, Except.bind, unpair_encodeEnv_cons hp0, unpair_encodeEnv_cons hp1, unpair_encodeEnv_cons hp2,
    unpair_encodeEnv_cons hp3, hne0, hne1, hne2, Bool.false_eq_true, checkWellFormedValPtr,
    isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal v3), unpair_eq hpk, exceptWP]
  exact ⟨hs, isCanonicalPtr_of_wellFormedVal (encodeVal_wellFormedVal v3),
    Or.inr ⟨⟨.expr (.val v3), savedEnv, origCont⟩, rfl,
      by simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr]⟩⟩

private theorem ptrStepCore_agrees_lookup_ge4 (store : Store) (co : Lang.CommOracle)
    (idx4 : Nat) (v0 v1 v2 v3 : Lang.Val) (rest3 savedEnv : Lang.Env) (origCont : Lang.Cont)
    (hs : store.HashConsistent) (hidxLt : idx4 + 4 < Pasta.q)
    (hp0 : storeHasPair store (Lang.encodeVal v0) (Lang.encodeEnv (v1 :: v2 :: v3 :: rest3)))
    (hp1 : storeHasPair store (Lang.encodeVal v1) (Lang.encodeEnv (v2 :: v3 :: rest3)))
    (hp2 : storeHasPair store (Lang.encodeVal v2) (Lang.encodeEnv (v3 :: rest3)))
    (hp3 : storeHasPair store (Lang.encodeVal v3) (Lang.encodeEnv rest3)) :
    PtrStepCoreAgrees store co ⟨.lookup (idx4 + 4), v0 :: v1 :: v2 :: v3 :: rest3, .lookup savedEnv origCont⟩ := by
  unfold PtrStepCoreAgrees; dsimp only; rw [ptrStepCore_lookup rfl]
  have he0Tag : ((Lang.encodeEnv (v0 :: v1 :: v2 :: v3 :: rest3)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he1Tag : ((Lang.encodeEnv (v1 :: v2 :: v3 :: rest3)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he2Tag : ((Lang.encodeEnv (v2 :: v3 :: rest3)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he3Tag : ((Lang.encodeEnv (v3 :: rest3)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have hne0 : (VestaFp.ofNat (idx4 + 4) == VestaFp.ofNat 0) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  have hne1 : (VestaFp.ofNat (idx4 + 4) == VestaFp.ofNat 1) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  have hne2 : (VestaFp.ofNat (idx4 + 4) == VestaFp.ofNat 2) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  have hne3 : (VestaFp.ofNat (idx4 + 4) == VestaFp.ofNat 3) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  simp only [Lang.encodeControl, Lang.encodeCont, beq_self_eq_true, ↓reduceIte, he0Tag, he1Tag, he2Tag, he3Tag,
    bind, Except.bind, unpair_encodeEnv_cons hp0, unpair_encodeEnv_cons hp1, unpair_encodeEnv_cons hp2,
    unpair_encodeEnv_cons hp3, hne0, hne1, hne2, hne3, Bool.false_eq_true, vestaFp_ofNat_add4_sub4, exceptWP]
  refine ⟨hs, isCanonicalPtr_encodeControl (.lookup idx4),
    Or.inr ⟨⟨.lookup idx4, rest3, .lookup savedEnv origCont⟩, rfl, ?_⟩⟩
  simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeCont]

private theorem ptrStepCore_agrees_lookup (store : Store) (co : Lang.CommOracle)
    (idx : Nat) (sEnv : Lang.Env) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hidxLt : idx < Pasta.q)
    (hready : VarLookupStoreReady store ⟨.lookup idx, sEnv, k⟩) :
    PtrStepCoreAgrees store co ⟨.lookup idx, sEnv, k⟩ := by
  cases k with
  | terminal => exact False.elim (hkTerm (Or.inl rfl))
  | error => exact False.elim (hkTerm (Or.inr rfl))
  | lookup savedEnv origCont =>
    cases sEnv with
    | nil => exact ptrStepCore_agrees_lookup_nil store co idx savedEnv origCont hs
    | cons v0 rest0 =>
      have hp0 := hready.1 0 v0 rest0 (by omega) rfl
      have hpk := hready.2 savedEnv origCont rfl
      cases idx with
      | zero => exact ptrStepCore_agrees_lookup_zero store co v0 rest0 savedEnv origCont hs hp0 hpk
      | succ idx1 =>
        cases rest0 with
        | nil => exact ptrStepCore_agrees_lookup_err1 store co idx1 v0 savedEnv origCont hs hidxLt hp0
        | cons v1 rest1 =>
          have hp1 := hready.1 1 v1 rest1 (by omega) rfl
          cases idx1 with
          | zero => exact ptrStepCore_agrees_lookup_one store co v0 v1 rest1 savedEnv origCont hs hp0 hp1 hpk
          | succ idx2 =>
            cases rest1 with
            | nil => exact ptrStepCore_agrees_lookup_err2 store co idx2 v0 v1 savedEnv origCont hs hidxLt hp0 hp1
            | cons v2 rest2 =>
              have hp2 := hready.1 2 v2 rest2 (by omega) rfl
              cases idx2 with
              | zero => exact ptrStepCore_agrees_lookup_two store co v0 v1 v2 rest2 savedEnv origCont hs hp0 hp1 hp2 hpk
              | succ idx3 =>
                cases rest2 with
                | nil => exact ptrStepCore_agrees_lookup_err3 store co idx3 v0 v1 v2 savedEnv origCont hs hidxLt hp0 hp1 hp2
                | cons v3 rest3 =>
                  have hp3 := hready.1 3 v3 rest3 (by omega) rfl
                  cases idx3 with
                  | zero => exact ptrStepCore_agrees_lookup_three store co v0 v1 v2 v3 rest3 savedEnv origCont hs hp0 hp1 hp2 hp3 hpk
                  | succ idx4 => exact ptrStepCore_agrees_lookup_ge4 store co idx4 v0 v1 v2 v3 rest3 savedEnv origCont hs hidxLt hp0 hp1 hp2 hp3
  | outermost | arg _ _ _ | func _ _ | let_ _ _ _ | if_ _ _ _ _ | unop _ _ | binop1 _ _ _ _ | binop2 _ _ _ =>
    exact ptrStepCore_agrees_lookup_other store co idx sEnv _ hs hkTerm (by intro _ _ h; cases h)

private theorem ptrStepCore_agrees_val_func (store : Store) (co : Lang.CommOracle)
    (v fnVal : Lang.Val) (sEnv : Lang.Env) (k' : Lang.Cont)
    (hs : store.HashConsistent)
    (hready : ValContStoreReady store co v (.func fnVal k')) :
    PtrStepCoreAgrees store co ⟨.expr (.val v), sEnv, .func fnVal k'⟩ := by
  unfold PtrStepCoreAgrees; dsimp only
  have hvalV : isValTag (Lang.encodeControl (.expr (.val v))).tag = true := by
    simp only [Lang.encodeControl, Lang.encodeExpr]; exact isValTag_encodeVal v
  rw [ptrStepCore_val_func hvalV rfl]
  dsimp only [ValContStoreReady] at hready
  simp only [Lang.encodeControl, Lang.encodeExpr, Lang.encodeCont, exceptWP, bind,
    Except.bind, unpair_eq hready.1]
  cases fnVal with
  | closure body cEnv =>
    have hcl := hready.2.1 body cEnv rfl
    simp only [Lang.encodeVal, beq_self_eq_true, ↓reduceIte, unpair_eq hcl, Store.internPair]
    refine ⟨Store.internPair_consistent hs Tag.envCons _ _,
      isCanonicalPtr_encodeControl (.expr body),
      Or.inr ⟨⟨.expr body, v :: cEnv, k'⟩, rfl, ?_⟩⟩
    simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeEnv]
  | recClosure fnBody cEnv =>
    have hrc := hready.2.2 fnBody cEnv rfl
    have hne : (Tag.recClosure == Tag.closure) = false :=
      beq_false_of_ne (tag_ne_of_toNat_ne (by simp))
    simp only [Lang.encodeVal, hne, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
      unpair_eq hrc, Store.internPair]
    refine ⟨Store.internPair_consistent (Store.internPair_consistent hs Tag.envCons _ _) Tag.envCons _ _,
      isCanonicalPtr_encodeControl (.expr fnBody),
      Or.inr ⟨⟨.expr fnBody, v :: .recClosure fnBody cEnv :: cEnv, k'⟩, rfl, ?_⟩⟩
    simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeEnv, Lang.encodeVal]
  | nil | cons _ _ | sym _ | num _ | u64 _ | comm _ =>
    rw [ite_eq_right (by simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne]),
        ite_eq_right (by simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne])]
    exact ⟨hs, isCanonicalPtr_errorState, Or.inr ⟨Lang.State.errorState, rfl, ptrState_errorState_eq⟩⟩

private theorem ptrStepCore_agrees_val_if (store : Store) (co : Lang.CommOracle)
    (v : Lang.Val) (thenE elseE : Lang.Expr) (sEnv savedEnv : Lang.Env) (k' : Lang.Cont)
    (hs : store.HashConsistent)
    (hready : ValContStoreReady store co v (.if_ thenE elseE savedEnv k')) :
    PtrStepCoreAgrees store co ⟨.expr (.val v), sEnv, .if_ thenE elseE savedEnv k'⟩ := by
  unfold PtrStepCoreAgrees; dsimp only
  have hvalV : isValTag (Lang.encodeControl (.expr (.val v))).tag = true := by
    simp only [Lang.encodeControl, Lang.encodeExpr]; exact isValTag_encodeVal v
  rw [ptrStepCore_val_if hvalV rfl]
  dsimp only [ValContStoreReady] at hready
  simp only [Lang.encodeControl, Lang.encodeExpr, Lang.encodeCont, exceptWP, bind,
    Except.bind, unpair_eq hready.1, unpair_mkPair hready.2.1, unpair_mkPair hready.2.2]
  by_cases hvnil : v = .nil
  · subst hvnil
    simp only [Lang.encodeVal, nilPtr, beq_self_eq_true, ↓reduceIte]
    exact ⟨hs, isCanonicalPtr_encodeControl (.expr elseE),
      Or.inr ⟨⟨.expr elseE, savedEnv, k'⟩, by simp [Lang.CEK.step?],
        by simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl]⟩⟩
  · have hne : ((Lang.encodeVal v).tag == Tag.nil) = false := by
      cases v <;> simp [Lang.encodeVal, tag_ne_of_toNat_ne] at hvnil ⊢
    have hbeq : (v == .nil) = false := beq_false_of_ne hvnil
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hs, isCanonicalPtr_encodeControl (.expr thenE),
      Or.inr ⟨⟨.expr thenE, savedEnv, k'⟩, by simp [Lang.CEK.step?, hbeq],
        by simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl]⟩⟩

private theorem exceptWP_mono {α : Type} {e : Except String α} {P Q : α → Prop}
    (h : exceptWP e P) (hpq : ∀ a, P a → Q a) : exceptWP e Q := by
  cases e with
  | error _ => exact h
  | ok a => exact hpq a h

private theorem exceptWP_bind_cont {α β : Type} {e : Except String α} {f : α → Except String β}
    {P : β → Prop} (h : exceptWP e (fun a => exceptWP (f a) P)) :
    exceptWP (e >>= f) P := by
  cases e <;> exact h

private theorem cek_step_unop_err (co : Lang.CommOracle) (v : Lang.Val) (op : Lang.Op1)
    (sEnv : Lang.Env) (k' : Lang.Cont) (h : Lang.evalOp1 co op v = .typeError) :
    Lang.CEK.step? co ⟨.expr (.val v), sEnv, .unop op k'⟩ = some Lang.State.errorState := by
  unfold Lang.CEK.step?; dsimp only; rw [h]

private theorem cek_step_unop_ok (co : Lang.CommOracle) (v v' : Lang.Val) (op : Lang.Op1)
    (sEnv : Lang.Env) (k' : Lang.Cont) (h : Lang.evalOp1 co op v = .ok v') :
    Lang.CEK.step? co ⟨.expr (.val v), sEnv, .unop op k'⟩ = some ⟨.expr (.val v'), sEnv, k'⟩ := by
  unfold Lang.CEK.step?; dsimp only; rw [h]

private theorem except_bind_ok {α β : Type} (a : α) (f : α → Except String β) :
    (Except.ok a >>= f) = f a := rfl

private theorem ptrStepCore_val_unop_bind (store : Store) (v : Lang.Val) (op : Lang.Op1)
    (sEnv : Lang.Env) (k' : Lang.Cont)
    (hp : storeHasPair store (op1Ptr op) (Lang.encodeCont k')) :
    ptrStepCore store
        ⟨Lang.encodeControl (.expr (.val v)), Lang.encodeEnv sEnv, Lang.encodeCont (.unop op k')⟩ =
      (evalPtrOp1 store (op1Ptr op) (Lang.encodeVal v) >>= fun opt =>
        match opt with
        | some (v', store1) => .ok (⟨v', Lang.encodeEnv sEnv, Lang.encodeCont k'⟩, store1)
        | none => .ok (PtrState.errorState, store)) := by
  have hvalV : isValTag (Lang.encodeControl (.expr (.val v))).tag = true := by
    simp only [Lang.encodeControl, Lang.encodeExpr]; exact isValTag_encodeVal v
  have hkTag : (Lang.encodeCont (.unop op k')).tag = Tag.unopCont := by simp [Lang.encodeCont]
  rw [ptrStepCore_val_unop hvalV hkTag]
  have hctrl : Lang.encodeControl (.expr (.val v)) = Lang.encodeVal v := by
    simp only [Lang.encodeControl, Lang.encodeExpr]
  have hunp : unpair store "unopCont" (Lang.encodeCont (.unop op k')) =
      .ok (op1Ptr op, Lang.encodeCont k') := by
    simp only [Lang.encodeCont, unpair_eq hp]
  rw [hunp, hctrl, except_bind_ok]

private theorem ptrStepCore_agrees_val_unop (store : Store) (co : Lang.CommOracle)
    (v : Lang.Val) (op : Lang.Op1) (sEnv : Lang.Env) (k' : Lang.Cont)
    (hs : store.HashConsistent)
    (hready : ValContStoreReady store co v (.unop op k')) :
    PtrStepCoreAgrees store co ⟨.expr (.val v), sEnv, .unop op k'⟩ := by
  unfold PtrStepCoreAgrees
  dsimp only [ValContStoreReady] at hready
  dsimp only
  rw [ptrStepCore_val_unop_bind store v op sEnv k' hready.1]
  apply exceptWP_bind_cont
  have hop1 := evalPtrOp1_agrees_evalOp1 store co op v hs hready.2.1 (by
    intro hop
    by_cases hcn : ∃ d, v = .comm d ∨ v = .num d
    · left
      obtain ⟨d, hd⟩ := hcn
      have ⟨sec, v', hco, hst⟩ := hready.2.2 hop d hd
      exact ⟨d, hd, sec, v', hco, hst⟩
    · right; intro d; push Not at hcn; exact hcn d)
  refine exceptWP_mono hop1 fun opt hpost => ?_
  cases opt with
  | none =>
    dsimp only [exceptWP] at hpost ⊢
    exact ⟨hs, isCanonicalPtr_errorState,
      Or.inr ⟨Lang.State.errorState, cek_step_unop_err co v op sEnv k' hpost, ptrState_errorState_eq⟩⟩
  | some rs =>
    obtain ⟨rPtr, rStore⟩ := rs
    obtain ⟨hs', v', hopOk, hres⟩ := hpost
    dsimp only [exceptWP] at hs' hres ⊢
    refine ⟨hs', by rw [hres]; exact isCanonicalPtr_of_wellFormedVal (encodeVal_wellFormedVal v'),
      Or.inr ⟨⟨.expr (.val v'), sEnv, k'⟩, cek_step_unop_ok co v v' op sEnv k' hopOk, ?_⟩⟩
    simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr, hres]

private theorem isCanonicalPtr_boolPtr (b : Bool) : isCanonicalPtr (boolPtr b) = true := by
  cases b <;> simp [boolPtr, tPtr, nilPtr, isCanonicalPtr, tag_ne_of_toNat_ne]

private theorem cek_step_binop2_err (co : Lang.CommOracle) (v v1 : Lang.Val) (op : Lang.Op2)
    (sEnv : Lang.Env) (k' : Lang.Cont) (h : Lang.evalOp2 op v1 v = .error) :
    Lang.CEK.step? co ⟨.expr (.val v), sEnv, .binop2 op v1 k'⟩ = some Lang.State.errorState := by
  unfold Lang.CEK.step?; dsimp only; rw [h]

private theorem cek_step_binop2_ok (co : Lang.CommOracle) (v v1 v' : Lang.Val) (op : Lang.Op2)
    (sEnv : Lang.Env) (k' : Lang.Cont) (h : Lang.evalOp2 op v1 v = .ok v') :
    Lang.CEK.step? co ⟨.expr (.val v), sEnv, .binop2 op v1 k'⟩ = some ⟨.expr (.val v'), sEnv, k'⟩ := by
  unfold Lang.CEK.step?; dsimp only; rw [h]

private theorem ptrStepCore_val_binop2_eval (store : Store) (v v1 : Lang.Val) (op : Lang.Op2)
    (sEnv : Lang.Env) (k' : Lang.Cont)
    (hp1 : storeHasPair store (Lang.mkPair (op2Ptr op) (Lang.encodeVal v1)) (Lang.encodeCont k'))
    (hp2 : storeHasPair store (op2Ptr op) (Lang.encodeVal v1)) :
    ptrStepCore store
        ⟨Lang.encodeControl (.expr (.val v)), Lang.encodeEnv sEnv, Lang.encodeCont (.binop2 op v1 k')⟩ =
      binop2Finish store (Lang.encodeEnv sEnv) (Lang.encodeCont k')
        (evalPtrOp2 store (op2Ptr op) (Lang.encodeVal v1) (Lang.encodeVal v)) := by
  have hvalV : isValTag (Lang.encodeControl (.expr (.val v))).tag = true := by
    simp only [Lang.encodeControl, Lang.encodeExpr]; exact isValTag_encodeVal v
  have hkTag : (Lang.encodeCont (.binop2 op v1 k')).tag = Tag.binop2Cont := by simp [Lang.encodeCont]
  have hctrl : Lang.encodeControl (.expr (.val v)) = Lang.encodeVal v := by
    simp only [Lang.encodeControl, Lang.encodeExpr]
  have hunp1 : unpair store "binop2Cont" (Lang.encodeCont (.binop2 op v1 k')) =
      .ok (Lang.mkPair (op2Ptr op) (Lang.encodeVal v1), Lang.encodeCont k') := by
    simp only [Lang.encodeCont, unpair_eq hp1]
  have hunp2 : unpair store "binop2Cont.opV1" (Lang.mkPair (op2Ptr op) (Lang.encodeVal v1)) =
      .ok (op2Ptr op, Lang.encodeVal v1) := unpair_mkPair hp2
  rw [ptrStepCore_val_binop2 hvalV hkTag, hunp1, hctrl, except_bind_ok]
  dsimp only
  rw [hunp2, except_bind_ok]

private theorem ptrStepCore_agrees_val_binop2 (store : Store) (co : Lang.CommOracle)
    (v v1 : Lang.Val) (op : Lang.Op2) (sEnv : Lang.Env) (k' : Lang.Cont)
    (hs : store.HashConsistent)
    (hwf1 : Val.WellFormed v1) (hwfv : Val.WellFormed v)
    (hss1 : Val.ShortSyms v1) (hssv : Val.ShortSyms v)
    (hready : ValContStoreReady store co v (.binop2 op v1 k')) :
    PtrStepCoreAgrees store co ⟨.expr (.val v), sEnv, .binop2 op v1 k'⟩ := by
  unfold PtrStepCoreAgrees
  dsimp only [ValContStoreReady] at hready
  dsimp only
  rw [ptrStepCore_val_binop2_eval store v v1 op sEnv k' hready.1 hready.2]
  have hop2 := evalPtrOp2_agrees_evalOp2 store op v1 v hs hwf1 hwfv hss1 hssv
  rcases hop2 with ⟨rfl, hne, hcol⟩ | hres
  · have heqRes : evalPtrOp2 store (op2Ptr .eq) (Lang.encodeVal v1) (Lang.encodeVal v) =
        some (boolPtr (Lang.encodeVal v1 == Lang.encodeVal v), store) := by
      simp [evalPtrOp2, op2Ptr, Op2.code,
        vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 2 < 100) hundred_lt_pasta_q)]
    rw [heqRes]
    dsimp only [binop2Finish, exceptWP]
    exact ⟨hs, isCanonicalPtr_boolPtr _, Or.inl (by simp [eqStepQueries, hne, hcol])⟩
  · generalize ho : evalPtrOp2 store (op2Ptr op) (Lang.encodeVal v1) (Lang.encodeVal v) = opt at hres ⊢
    cases opt with
    | none =>
      dsimp only [binop2Finish, exceptWP] at hres ⊢
      exact ⟨hs, isCanonicalPtr_errorState,
        Or.inr ⟨Lang.State.errorState, cek_step_binop2_err co v v1 op sEnv k' hres, ptrState_errorState_eq⟩⟩
    | some rs =>
      obtain ⟨rPtr, rStore⟩ := rs
      obtain ⟨hs', v', hopOk, hptr⟩ := hres
      dsimp only [binop2Finish, exceptWP] at hs' hptr ⊢
      refine ⟨hs', by rw [hptr]; exact isCanonicalPtr_of_wellFormedVal (encodeVal_wellFormedVal v'),
        Or.inr ⟨⟨.expr (.val v'), sEnv, k'⟩, cek_step_binop2_ok co v v1 v' op sEnv k' hopOk, ?_⟩⟩
      simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr, hptr]

private theorem ptrStepCore_agrees_val (store : Store) (co : Lang.CommOracle)
    (v : Lang.Val) (sEnv : Lang.Env) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hwf : State.WellFormed ⟨.expr (.val v), sEnv, k⟩)
    (hss : State.ShortSyms ⟨.expr (.val v), sEnv, k⟩)
    (hready : ValContStoreReady store co v k) :
    PtrStepCoreAgrees store co ⟨.expr (.val v), sEnv, k⟩ := by
  have hvalV : isValTag (Lang.encodeControl (.expr (.val v))).tag = true := by
    simp only [Lang.encodeControl, Lang.encodeExpr]; exact isValTag_encodeVal v
  cases k with
  | terminal => exact False.elim (hkTerm (Or.inl rfl))
  | error => exact False.elim (hkTerm (Or.inr rfl))
  | outermost =>
    unfold PtrStepCoreAgrees; dsimp only
    rw [ptrStepCore_val_outermost hvalV rfl]
    simp only [exceptWP]
    exact ⟨hs, by simp only [Lang.encodeControl, Lang.encodeExpr]; exact isCanonicalPtr_of_wellFormedVal (encodeVal_wellFormedVal v),
      Or.inr ⟨⟨.expr (.val v), [], .terminal⟩, rfl, by
        simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr,
          Lang.encodeEnv, Lang.encodeCont]⟩⟩
  | lookup _ _ =>
    unfold PtrStepCoreAgrees; dsimp only
    rw [ptrStepCore_val_lookup hvalV rfl]
    simp only [exceptWP]
    exact ⟨hs, isCanonicalPtr_errorState, Or.inr ⟨Lang.State.errorState, rfl, ptrState_errorState_eq⟩⟩
  | arg argE savedEnv k' =>
    unfold PtrStepCoreAgrees; dsimp only
    rw [ptrStepCore_val_arg hvalV rfl]
    dsimp only [ValContStoreReady] at hready
    simp only [Lang.encodeControl, Lang.encodeExpr, Lang.encodeCont, exceptWP, bind,
      Except.bind, unpair_eq hready.1, unpair_mkPair hready.2, Store.internPair]
    refine ⟨Store.internPair_consistent hs Tag.funcCont _ _,
      isCanonicalPtr_encodeControl (.expr argE),
      Or.inr ⟨⟨.expr argE, savedEnv, .func v k'⟩, rfl, ?_⟩⟩
    simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeCont]
  | func fnVal k' => exact ptrStepCore_agrees_val_func store co v fnVal sEnv k' hs hready
  | let_ body savedEnv k' =>
    unfold PtrStepCoreAgrees; dsimp only
    rw [ptrStepCore_val_let hvalV rfl]
    dsimp only [ValContStoreReady] at hready
    simp only [Lang.encodeControl, Lang.encodeExpr, Lang.encodeCont, exceptWP, bind,
      Except.bind, unpair_eq hready.1, unpair_mkPair hready.2, Store.internPair]
    refine ⟨Store.internPair_consistent hs Tag.envCons _ _,
      isCanonicalPtr_encodeControl (.expr body),
      Or.inr ⟨⟨.expr body, v :: savedEnv, k'⟩, rfl, ?_⟩⟩
    simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeEnv]
  | if_ thenE elseE savedEnv k' =>
    exact ptrStepCore_agrees_val_if store co v thenE elseE sEnv savedEnv k' hs hready
  | unop op k' => exact ptrStepCore_agrees_val_unop store co v op sEnv k' hs hready
  | binop1 op a2 savedEnv k' =>
    unfold PtrStepCoreAgrees; dsimp only
    rw [ptrStepCore_val_binop1 hvalV rfl]
    dsimp only [ValContStoreReady] at hready
    simp only [Lang.encodeControl, Lang.encodeExpr, Lang.encodeCont, exceptWP, bind,
      Except.bind, unpair_eq hready.1, unpair_mkPair hready.2.1, unpair_mkPair hready.2.2,
      Store.mkPair, Store.internPair]
    refine ⟨Store.internPair_consistent (Store.mkPair_consistent hs _ _) Tag.binop2Cont _ _,
      isCanonicalPtr_encodeControl (.expr a2),
      Or.inr ⟨⟨.expr a2, savedEnv, .binop2 op v k'⟩, rfl, ?_⟩⟩
    simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeCont, Lang.mkPair]
  | binop2 op v1 k' =>
    exact ptrStepCore_agrees_val_binop2 store co v v1 op sEnv k' hs hwf.2.2.1 hwf.1 hss.2.2.1 hss.1 hready

private theorem ptrStepCore_agrees_var_nil (store : Store) (co : Lang.CommOracle)
    (idx : Nat) (k : Lang.Cont) (hs : store.HashConsistent)
    (hkTerm : ¬ (k = .terminal ∨ k = .error)) :
    PtrStepCoreAgrees store co ⟨.expr (.var idx), [], k⟩ := by
  unfold PtrStepCoreAgrees; dsimp only
  rw [ptrStepCore_var (by simp [Lang.encodeControl, Lang.encodeExpr])]
  simp only [Lang.encodeEnv, envEmptyPtr,
    beq_false_of_ne (tag_ne_of_toNat_ne (by simp) : Tag.envEmpty ≠ Tag.envCons),
    Bool.false_eq_true, ↓reduceIte, exceptWP]
  exact ⟨hs, isCanonicalPtr_errorState,
    Or.inr ⟨Lang.State.errorState, by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢, ptrState_errorState_eq⟩⟩

private theorem ptrStepCore_agrees_var_zero (store : Store) (co : Lang.CommOracle)
    (v0 : Lang.Val) (rest0 : Lang.Env) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hp0 : storeHasPair store (Lang.encodeVal v0) (Lang.encodeEnv rest0)) :
    PtrStepCoreAgrees store co ⟨.expr (.var 0), v0 :: rest0, k⟩ := by
  unfold PtrStepCoreAgrees; dsimp only
  rw [ptrStepCore_var (by simp [Lang.encodeControl, Lang.encodeExpr])]
  have he0Tag : ((Lang.encodeEnv (v0 :: rest0)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  simp only [Lang.encodeControl, Lang.encodeExpr, he0Tag, ↓reduceIte, bind, Except.bind,
    unpair_encodeEnv_cons hp0, beq_self_eq_true, checkWellFormedValPtr,
    isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal v0), exceptWP]
  exact ⟨hs, isCanonicalPtr_of_wellFormedVal (encodeVal_wellFormedVal v0),
    Or.inr ⟨⟨.expr (.val v0), v0 :: rest0, k⟩, by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢,
      by simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr]⟩⟩

private theorem ptrStepCore_agrees_var_err1 (store : Store) (co : Lang.CommOracle)
    (idx1 : Nat) (v0 : Lang.Val) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hidxLt : idx1 + 1 < Pasta.q)
    (hp0 : storeHasPair store (Lang.encodeVal v0) (Lang.encodeEnv [])) :
    PtrStepCoreAgrees store co ⟨.expr (.var (idx1 + 1)), [v0], k⟩ := by
  unfold PtrStepCoreAgrees; dsimp only
  rw [ptrStepCore_var (by simp [Lang.encodeControl, Lang.encodeExpr])]
  have he0Tag : ((Lang.encodeEnv [v0]).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have hnilTag : ((Lang.encodeEnv []).tag == Tag.envCons) = false := by
    simp [Lang.encodeEnv, envEmptyPtr, tag_ne_of_toNat_ne]
  have hne0 : (VestaFp.ofNat (idx1 + 1) == VestaFp.ofNat 0) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  simp only [Lang.encodeControl, Lang.encodeExpr, he0Tag, ↓reduceIte, bind, Except.bind,
    unpair_encodeEnv_cons hp0, hne0, hnilTag, Bool.false_eq_true, exceptWP]
  exact ⟨hs, isCanonicalPtr_errorState,
    Or.inr ⟨Lang.State.errorState, by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢, ptrState_errorState_eq⟩⟩

private theorem ptrStepCore_agrees_var_one (store : Store) (co : Lang.CommOracle)
    (v0 v1 : Lang.Val) (rest1 : Lang.Env) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hp0 : storeHasPair store (Lang.encodeVal v0) (Lang.encodeEnv (v1 :: rest1)))
    (hp1 : storeHasPair store (Lang.encodeVal v1) (Lang.encodeEnv rest1)) :
    PtrStepCoreAgrees store co ⟨.expr (.var 1), v0 :: v1 :: rest1, k⟩ := by
  unfold PtrStepCoreAgrees; dsimp only
  rw [ptrStepCore_var (by simp [Lang.encodeControl, Lang.encodeExpr])]
  have he0Tag : ((Lang.encodeEnv (v0 :: v1 :: rest1)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he1Tag : ((Lang.encodeEnv (v1 :: rest1)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have hne0 : (VestaFp.ofNat 1 == VestaFp.ofNat 0) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small (lt_trans (by omega : 1 < 100) hundred_lt_pasta_q) (by omega) (by omega))
  simp only [Lang.encodeControl, Lang.encodeExpr, he0Tag, he1Tag, ↓reduceIte, bind, Except.bind,
    unpair_encodeEnv_cons hp0, unpair_encodeEnv_cons hp1, hne0, Bool.false_eq_true,
    beq_self_eq_true, checkWellFormedValPtr,
    isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal v1), exceptWP]
  exact ⟨hs, isCanonicalPtr_of_wellFormedVal (encodeVal_wellFormedVal v1),
    Or.inr ⟨⟨.expr (.val v1), v0 :: v1 :: rest1, k⟩, by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢,
      by simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr]⟩⟩

private theorem ptrStepCore_agrees_var_err2 (store : Store) (co : Lang.CommOracle)
    (idx2 : Nat) (v0 v1 : Lang.Val) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hidxLt : idx2 + 2 < Pasta.q)
    (hp0 : storeHasPair store (Lang.encodeVal v0) (Lang.encodeEnv [v1]))
    (hp1 : storeHasPair store (Lang.encodeVal v1) (Lang.encodeEnv [])) :
    PtrStepCoreAgrees store co ⟨.expr (.var (idx2 + 2)), [v0, v1], k⟩ := by
  unfold PtrStepCoreAgrees; dsimp only
  rw [ptrStepCore_var (by simp [Lang.encodeControl, Lang.encodeExpr])]
  have he0Tag : ((Lang.encodeEnv [v0, v1]).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he1Tag : ((Lang.encodeEnv [v1]).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have hnilTag : ((Lang.encodeEnv []).tag == Tag.envCons) = false := by
    simp [Lang.encodeEnv, envEmptyPtr, tag_ne_of_toNat_ne]
  have hne0 : (VestaFp.ofNat (idx2 + 2) == VestaFp.ofNat 0) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  have hne1 : (VestaFp.ofNat (idx2 + 2) == VestaFp.ofNat 1) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  simp only [Lang.encodeControl, Lang.encodeExpr, he0Tag, he1Tag, ↓reduceIte, bind, Except.bind,
    unpair_encodeEnv_cons hp0, unpair_encodeEnv_cons hp1, hne0, hne1, hnilTag, Bool.false_eq_true,
    exceptWP]
  exact ⟨hs, isCanonicalPtr_errorState,
    Or.inr ⟨Lang.State.errorState, by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢, ptrState_errorState_eq⟩⟩

private theorem ptrStepCore_agrees_var_two (store : Store) (co : Lang.CommOracle)
    (v0 v1 v2 : Lang.Val) (rest2 : Lang.Env) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hp0 : storeHasPair store (Lang.encodeVal v0) (Lang.encodeEnv (v1 :: v2 :: rest2)))
    (hp1 : storeHasPair store (Lang.encodeVal v1) (Lang.encodeEnv (v2 :: rest2)))
    (hp2 : storeHasPair store (Lang.encodeVal v2) (Lang.encodeEnv rest2)) :
    PtrStepCoreAgrees store co ⟨.expr (.var 2), v0 :: v1 :: v2 :: rest2, k⟩ := by
  unfold PtrStepCoreAgrees; dsimp only
  rw [ptrStepCore_var (by simp [Lang.encodeControl, Lang.encodeExpr])]
  have he0Tag : ((Lang.encodeEnv (v0 :: v1 :: v2 :: rest2)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he1Tag : ((Lang.encodeEnv (v1 :: v2 :: rest2)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he2Tag : ((Lang.encodeEnv (v2 :: rest2)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have hne0 : (VestaFp.ofNat 2 == VestaFp.ofNat 0) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small (lt_trans (by omega : 2 < 100) hundred_lt_pasta_q) (by omega) (by omega))
  have hne1 : (VestaFp.ofNat 2 == VestaFp.ofNat 1) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small (lt_trans (by omega : 2 < 100) hundred_lt_pasta_q) (by omega) (by omega))
  simp only [Lang.encodeControl, Lang.encodeExpr, he0Tag, he1Tag, he2Tag, ↓reduceIte,
    bind, Except.bind, unpair_encodeEnv_cons hp0, unpair_encodeEnv_cons hp1,
    unpair_encodeEnv_cons hp2, hne0, hne1, Bool.false_eq_true, beq_self_eq_true,
    checkWellFormedValPtr, isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal v2), exceptWP]
  exact ⟨hs, isCanonicalPtr_of_wellFormedVal (encodeVal_wellFormedVal v2),
    Or.inr ⟨⟨.expr (.val v2), v0 :: v1 :: v2 :: rest2, k⟩, by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢,
      by simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr]⟩⟩

private theorem ptrStepCore_agrees_var_err3 (store : Store) (co : Lang.CommOracle)
    (idx3 : Nat) (v0 v1 v2 : Lang.Val) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hidxLt : idx3 + 3 < Pasta.q)
    (hp0 : storeHasPair store (Lang.encodeVal v0) (Lang.encodeEnv [v1, v2]))
    (hp1 : storeHasPair store (Lang.encodeVal v1) (Lang.encodeEnv [v2]))
    (hp2 : storeHasPair store (Lang.encodeVal v2) (Lang.encodeEnv [])) :
    PtrStepCoreAgrees store co ⟨.expr (.var (idx3 + 3)), [v0, v1, v2], k⟩ := by
  unfold PtrStepCoreAgrees; dsimp only
  rw [ptrStepCore_var (by simp [Lang.encodeControl, Lang.encodeExpr])]
  have he0Tag : ((Lang.encodeEnv [v0, v1, v2]).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he1Tag : ((Lang.encodeEnv [v1, v2]).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he2Tag : ((Lang.encodeEnv [v2]).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have hnilTag : ((Lang.encodeEnv []).tag == Tag.envCons) = false := by
    simp [Lang.encodeEnv, envEmptyPtr, tag_ne_of_toNat_ne]
  have hne0 : (VestaFp.ofNat (idx3 + 3) == VestaFp.ofNat 0) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  have hne1 : (VestaFp.ofNat (idx3 + 3) == VestaFp.ofNat 1) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  have hne2 : (VestaFp.ofNat (idx3 + 3) == VestaFp.ofNat 2) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  simp only [Lang.encodeControl, Lang.encodeExpr, he0Tag, he1Tag, he2Tag, ↓reduceIte,
    bind, Except.bind, unpair_encodeEnv_cons hp0, unpair_encodeEnv_cons hp1,
    unpair_encodeEnv_cons hp2, hne0, hne1, hne2, hnilTag, Bool.false_eq_true, exceptWP]
  exact ⟨hs, isCanonicalPtr_errorState,
    Or.inr ⟨Lang.State.errorState, by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢, ptrState_errorState_eq⟩⟩

private theorem ptrStepCore_agrees_var_three (store : Store) (co : Lang.CommOracle)
    (v0 v1 v2 v3 : Lang.Val) (rest3 : Lang.Env) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hp0 : storeHasPair store (Lang.encodeVal v0) (Lang.encodeEnv (v1 :: v2 :: v3 :: rest3)))
    (hp1 : storeHasPair store (Lang.encodeVal v1) (Lang.encodeEnv (v2 :: v3 :: rest3)))
    (hp2 : storeHasPair store (Lang.encodeVal v2) (Lang.encodeEnv (v3 :: rest3)))
    (hp3 : storeHasPair store (Lang.encodeVal v3) (Lang.encodeEnv rest3)) :
    PtrStepCoreAgrees store co ⟨.expr (.var 3), v0 :: v1 :: v2 :: v3 :: rest3, k⟩ := by
  unfold PtrStepCoreAgrees; dsimp only
  rw [ptrStepCore_var (by simp [Lang.encodeControl, Lang.encodeExpr])]
  have he0Tag : ((Lang.encodeEnv (v0 :: v1 :: v2 :: v3 :: rest3)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he1Tag : ((Lang.encodeEnv (v1 :: v2 :: v3 :: rest3)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he2Tag : ((Lang.encodeEnv (v2 :: v3 :: rest3)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he3Tag : ((Lang.encodeEnv (v3 :: rest3)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have hne0 : (VestaFp.ofNat 3 == VestaFp.ofNat 0) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small (lt_trans (by omega : 3 < 100) hundred_lt_pasta_q) (by omega) (by omega))
  have hne1 : (VestaFp.ofNat 3 == VestaFp.ofNat 1) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small (lt_trans (by omega : 3 < 100) hundred_lt_pasta_q) (by omega) (by omega))
  have hne2 : (VestaFp.ofNat 3 == VestaFp.ofNat 2) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small (lt_trans (by omega : 3 < 100) hundred_lt_pasta_q) (by omega) (by omega))
  simp only [Lang.encodeControl, Lang.encodeExpr, he0Tag, he1Tag, he2Tag, he3Tag, ↓reduceIte,
    bind, Except.bind, unpair_encodeEnv_cons hp0, unpair_encodeEnv_cons hp1,
    unpair_encodeEnv_cons hp2, unpair_encodeEnv_cons hp3, hne0, hne1, hne2, Bool.false_eq_true,
    beq_self_eq_true, checkWellFormedValPtr,
    isWellFormedValPtr_of_wellFormedVal (encodeVal_wellFormedVal v3), exceptWP]
  exact ⟨hs, isCanonicalPtr_of_wellFormedVal (encodeVal_wellFormedVal v3),
    Or.inr ⟨⟨.expr (.val v3), v0 :: v1 :: v2 :: v3 :: rest3, k⟩,
      by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢,
      by simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr]⟩⟩

private theorem ptrStepCore_agrees_var_ge4 (store : Store) (co : Lang.CommOracle)
    (idx4 : Nat) (v0 v1 v2 v3 : Lang.Val) (rest3 : Lang.Env) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hidxLt : idx4 + 4 < Pasta.q)
    (hp0 : storeHasPair store (Lang.encodeVal v0) (Lang.encodeEnv (v1 :: v2 :: v3 :: rest3)))
    (hp1 : storeHasPair store (Lang.encodeVal v1) (Lang.encodeEnv (v2 :: v3 :: rest3)))
    (hp2 : storeHasPair store (Lang.encodeVal v2) (Lang.encodeEnv (v3 :: rest3)))
    (hp3 : storeHasPair store (Lang.encodeVal v3) (Lang.encodeEnv rest3)) :
    PtrStepCoreAgrees store co ⟨.expr (.var (idx4 + 4)), v0 :: v1 :: v2 :: v3 :: rest3, k⟩ := by
  unfold PtrStepCoreAgrees; dsimp only
  rw [ptrStepCore_var (by simp [Lang.encodeControl, Lang.encodeExpr])]
  have he0Tag : ((Lang.encodeEnv (v0 :: v1 :: v2 :: v3 :: rest3)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he1Tag : ((Lang.encodeEnv (v1 :: v2 :: v3 :: rest3)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he2Tag : ((Lang.encodeEnv (v2 :: v3 :: rest3)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have he3Tag : ((Lang.encodeEnv (v3 :: rest3)).tag == Tag.envCons) = true := by simp [Lang.encodeEnv]
  have hne0 : (VestaFp.ofNat (idx4 + 4) == VestaFp.ofNat 0) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  have hne1 : (VestaFp.ofNat (idx4 + 4) == VestaFp.ofNat 1) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  have hne2 : (VestaFp.ofNat (idx4 + 4) == VestaFp.ofNat 2) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  have hne3 : (VestaFp.ofNat (idx4 + 4) == VestaFp.ofNat 3) = false :=
    beq_false_of_ne (vestaFp_ofNat_ne_small hidxLt (by omega) (by omega))
  simp only [Lang.encodeControl, Lang.encodeExpr, he0Tag, he1Tag, he2Tag, he3Tag, ↓reduceIte,
    bind, Except.bind, unpair_encodeEnv_cons hp0, unpair_encodeEnv_cons hp1,
    unpair_encodeEnv_cons hp2, unpair_encodeEnv_cons hp3, hne0, hne1, hne2, hne3,
    Bool.false_eq_true, vestaFp_ofNat_add4_sub4, Store.internPair, exceptWP]
  refine ⟨Store.internPair_consistent hs Tag.lookupCont _ _,
    isCanonicalPtr_encodeControl (.lookup idx4),
    Or.inr ⟨⟨.lookup idx4, rest3, .lookup (v0 :: v1 :: v2 :: v3 :: rest3) k⟩,
      by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢, ?_⟩⟩
  simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeCont]

private theorem ptrStepCore_agrees_var (store : Store) (co : Lang.CommOracle)
    (idx : Nat) (sEnv : Lang.Env) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hidxLt : idx < Pasta.q)
    (hready : VarLookupStoreReady store ⟨.expr (.var idx), sEnv, k⟩) :
    PtrStepCoreAgrees store co ⟨.expr (.var idx), sEnv, k⟩ := by
  cases sEnv with
  | nil => exact ptrStepCore_agrees_var_nil store co idx k hs hkTerm
  | cons v0 rest0 =>
    have hp0 := hready.1 0 v0 rest0 (by omega) rfl
    cases idx with
    | zero => exact ptrStepCore_agrees_var_zero store co v0 rest0 k hs hkTerm hp0
    | succ idx1 =>
      cases rest0 with
      | nil => exact ptrStepCore_agrees_var_err1 store co idx1 v0 k hs hkTerm hidxLt hp0
      | cons v1 rest1 =>
        have hp1 := hready.1 1 v1 rest1 (by omega) rfl
        cases idx1 with
        | zero => exact ptrStepCore_agrees_var_one store co v0 v1 rest1 k hs hkTerm hp0 hp1
        | succ idx2 =>
          cases rest1 with
          | nil => exact ptrStepCore_agrees_var_err2 store co idx2 v0 v1 k hs hkTerm hidxLt hp0 hp1
          | cons v2 rest2 =>
            have hp2 := hready.1 2 v2 rest2 (by omega) rfl
            cases idx2 with
            | zero => exact ptrStepCore_agrees_var_two store co v0 v1 v2 rest2 k hs hkTerm hp0 hp1 hp2
            | succ idx3 =>
              cases rest2 with
              | nil => exact ptrStepCore_agrees_var_err3 store co idx3 v0 v1 v2 k hs hkTerm hidxLt hp0 hp1 hp2
              | cons v3 rest3 =>
                have hp3 := hready.1 3 v3 rest3 (by omega) rfl
                cases idx3 with
                | zero => exact ptrStepCore_agrees_var_three store co v0 v1 v2 v3 rest3 k hs hkTerm hp0 hp1 hp2 hp3
                | succ idx4 => exact ptrStepCore_agrees_var_ge4 store co idx4 v0 v1 v2 v3 rest3 k hs hkTerm hidxLt hp0 hp1 hp2 hp3

private theorem ptrStepCore_agrees_compound (store : Store) (co : Lang.CommOracle)
    (e : Lang.Expr) (sEnv : Lang.Env) (k : Lang.Cont)
    (hs : store.HashConsistent) (hkTerm : ¬ (k = .terminal ∨ k = .error))
    (hnotVal : ∀ v, e ≠ .val v) (hnotVar : ∀ idx, e ≠ .var idx)
    (hready : CompoundStoreReady store e) :
    PtrStepCoreAgrees store co ⟨.expr e, sEnv, k⟩ := by
  unfold PtrStepCoreAgrees
  dsimp only
  cases e with
  | val v => exact absurd rfl (hnotVal v)
  | var idx => exact absurd rfl (hnotVar idx)
  | lam body =>
    rw [ptrStepCore_lam rfl]
    dsimp only [CompoundStoreReady] at hready
    simp only [Lang.encodeControl, Lang.encodeExpr, exceptWP, bind, Except.bind,
      unpair_eq hready, Store.internPair]
    refine ⟨Store.internPair_consistent hs Tag.closure _ _,
      isCanonicalPtr_encodeControl (.expr (.val (.closure body sEnv))),
      Or.inr ⟨⟨.expr (.val (.closure body sEnv)), sEnv, k⟩, by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢, ?_⟩⟩
    simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr, Lang.encodeVal]
  | letrec fnBody body =>
    rw [ptrStepCore_letrec rfl]
    dsimp only [CompoundStoreReady] at hready
    simp only [Lang.encodeControl, Lang.encodeExpr, exceptWP, bind, Except.bind,
      unpair_eq hready, Store.internPair]
    refine ⟨Store.internPair_consistent (Store.internPair_consistent hs Tag.recClosure _ _) Tag.envCons _ _,
      isCanonicalPtr_encodeControl (.expr body),
      Or.inr ⟨⟨.expr body, .recClosure fnBody sEnv :: sEnv, k⟩, by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢, ?_⟩⟩
    simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeEnv, Lang.encodeVal]
  | app fnE argE =>
    rw [ptrStepCore_app rfl]
    dsimp only [CompoundStoreReady] at hready
    simp only [Lang.encodeControl, Lang.encodeExpr, exceptWP, bind, Except.bind,
      unpair_eq hready, Store.mkPair, Store.internPair]
    refine ⟨Store.internPair_consistent (Store.mkPair_consistent hs _ _) Tag.argCont _ _,
      isCanonicalPtr_encodeControl (.expr fnE),
      Or.inr ⟨⟨.expr fnE, sEnv, .arg argE sEnv k⟩, by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢, ?_⟩⟩
    simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeCont, Lang.mkPair]
  | let_ rhs body =>
    rw [ptrStepCore_let rfl]
    dsimp only [CompoundStoreReady] at hready
    simp only [Lang.encodeControl, Lang.encodeExpr, exceptWP, bind, Except.bind,
      unpair_eq hready, Store.mkPair, Store.internPair]
    refine ⟨Store.internPair_consistent (Store.mkPair_consistent hs _ _) Tag.letCont _ _,
      isCanonicalPtr_encodeControl (.expr rhs),
      Or.inr ⟨⟨.expr rhs, sEnv, .let_ body sEnv k⟩, by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢, ?_⟩⟩
    simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeCont, Lang.mkPair]
  | if_ condE thenE elseE =>
    rw [ptrStepCore_if rfl]
    dsimp only [CompoundStoreReady] at hready
    simp only [Lang.encodeControl, Lang.encodeExpr, exceptWP, bind, Except.bind,
      unpair_eq hready, Store.mkPair, Store.internPair]
    refine ⟨Store.internPair_consistent (Store.mkPair_consistent hs _ _) Tag.ifCont _ _,
      isCanonicalPtr_encodeControl (.expr condE),
      Or.inr ⟨⟨.expr condE, sEnv, .if_ thenE elseE sEnv k⟩, by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢, ?_⟩⟩
    simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeCont, Lang.mkPair]
  | unop op argE =>
    rw [ptrStepCore_unop rfl]
    dsimp only [CompoundStoreReady] at hready
    simp only [Lang.encodeControl, Lang.encodeExpr, exceptWP, bind, Except.bind,
      unpair_eq hready, Store.internPair]
    refine ⟨Store.internPair_consistent hs Tag.unopCont _ _,
      isCanonicalPtr_encodeControl (.expr argE),
      Or.inr ⟨⟨.expr argE, sEnv, .unop op k⟩, by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢, ?_⟩⟩
    simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeCont]
  | binop op arg1 arg2 =>
    rw [ptrStepCore_binop rfl]
    dsimp only [CompoundStoreReady] at hready
    simp only [Lang.encodeControl, Lang.encodeExpr, exceptWP, bind, Except.bind,
      unpair_eq hready.1, unpair_mkPair hready.2, Store.mkPair, Store.internPair]
    refine ⟨Store.internPair_consistent
        (Store.mkPair_consistent (Store.mkPair_consistent hs _ _) _ _) Tag.binop1Cont _ _,
      isCanonicalPtr_encodeControl (.expr arg1),
      Or.inr ⟨⟨.expr arg1, sEnv, .binop1 op arg2 sEnv k⟩, by cases k <;> simp [Lang.CEK.step?] at hkTerm ⊢, ?_⟩⟩
    simp [PtrState.toVec, Lang.encodeState, Lang.encodeControl, Lang.encodeCont, Lang.mkPair]

/-- Single-step agreement between `ptrStep` and `Lang.CEK.step?` (`vcgen` over `Except String`):
from any well-formed `Lang.State` whose `Store` is `Consistent` and satisfies `StepStoreReady`,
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
  rw [ptrState_ofVec_encodeState]
  rcases st with ⟨ctrl, sEnv, k⟩
  by_cases hkTerm : k = .terminal ∨ k = .error
  · rcases hkTerm with rfl | rfl <;>
      simp [ptrStep, Lang.encodeCont, terminalPtr, errorContPtr, Lang.CEK.step?,
        PtrState.toVec, Lang.encodeState, exceptWP, hs]
  · have hnotTerm : (Lang.encodeCont k).tag ≠ Tag.terminal ∧ (Lang.encodeCont k).tag ≠ Tag.error := by
      cases k <;> simp [Lang.encodeCont, outermostPtr, tag_ne_of_toNat_ne] at hkTerm ⊢
    have hstepCore : PtrStepCoreAgrees store co ⟨ctrl, sEnv, k⟩ := by
      unfold StepStoreReady at hready
      simp only [hkTerm, ↓reduceIte] at hready
      cases ctrl with
      | lookup idx => exact ptrStepCore_agrees_lookup store co idx sEnv k hs hkTerm hwf.1 hready
      | expr e =>
        cases e with
        | val v => exact ptrStepCore_agrees_val store co v sEnv k hs hkTerm hwf hss hready
        | var idx => exact ptrStepCore_agrees_var store co idx sEnv k hs hkTerm hwf.1 hready
        | lam _ | letrec _ _ | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
          exact ptrStepCore_agrees_compound store co _ sEnv k hs hkTerm
            (by intro v h; cases h) (by intro i h; cases h) hready
    unfold PtrStepCoreAgrees at hstepCore
    rw [exceptWP_iff] at hstepCore
    obtain ⟨ns, hns, hcons', hcan', hres⟩ := hstepCore
    unfold ptrStep
    have hnotTermB :
        (((Lang.encodeCont k).tag == Tag.terminal) || ((Lang.encodeCont k).tag == Tag.error)) = false := by
      simp [hnotTerm.1, hnotTerm.2]
    rw [hnotTermB]
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hns, checkCanonicalCtrl, hcan',
      exceptWP]
    exact ⟨hcons', hres⟩

end PtrStepVerification

/-! ## `ptrRunCheckpoints`, `prepareTrace`, and `ExactHonestStep` (`D78`) -/

section TraceAndExactHonestStep

/-- Every single verified CEK step with `StepStoreReady` satisfies `ExactHonestStep lurkStepCircuit`
(`D78`), connecting the pointer VM directly to Nova's IVC honest-step contract. -/
theorem lurkStep_exactHonestStep (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (store : Store) (st st' : Lang.State)
    (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hready : StepStoreReady store co st)
    (hNoCol : ¬ HasLane1Collision (eqStepQueries st))
    (hstep : Lang.CEK.step? co st = some st') :
    ExactHonestStep lurkStepCircuit store (Lang.encodeState st) (Lang.encodeState st') := by
  intro H proj n h env zIn hproj hzIn hh
  have ⟨hc, hres⟩ := lurkStepBody_complete_exact proj co hCoWF n h env zIn st
    hwf hss hzIn (by rw [hproj]; exact hready) hh
  rcases hres with hcol | ⟨st1, _, _, hstep1, hout⟩
  · exact False.elim (hNoCol hcol)
  · have heq : st1 = st' := Option.some.inj (hstep1.symm.trans hstep)
    subst heq
    exact ⟨hc, hout⟩

/-- Every `rc`-step CEK cycle with `StepStoreReady` along all `rc` frames satisfies
`ExactHonestStep (lurkMultiStepCircuit rc)` (`D78`). -/
theorem lurkMultiStep_exactHonestStep (rc : Nat) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co)
    (store : Store) (st st' : Lang.State)
    (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hNoCol : ¬ HasLane1Collision (cekEqTraceQueries co rc st))
    (hready : ∀ (k : Nat) (st_k : Lang.State), k < rc → Lang.CEK.Steps co k st st_k →
      StepStoreReady store co st_k)
    (hsteps : Lang.CEK.Steps co rc st st') :
    ExactHonestStep (lurkMultiStepCircuit rc) store (Lang.encodeState st) (Lang.encodeState st') := by
  intro H proj n h env zIn hproj hzIn hh
  have hNoPrev : ¬ HasLane1Collision (cekEqTraceQueries co (rc - 1) st) := by
    intro hcol
    apply hNoCol
    cases rc with
    | zero => exact hcol
    | succ r =>
      have hsub : ∀ q ∈ cekEqTraceQueries co r st, q ∈ cekEqTraceQueries co (r + 1) st := by
        clear hcol hNoCol hsteps hready hh hzIn hproj hwf hss
        induction r generalizing st with
        | zero => intro q hq; cases hq
        | succ r' ih =>
          intro q hq
          unfold cekEqTraceQueries at hq ⊢
          rcases List.mem_append.mp hq with h1 | h2
          · exact List.mem_append_left _ h1
          · apply List.mem_append_right
            cases hst : Lang.CEK.step? co st with
            | none => rw [hst] at h2; cases h2
            | some st1 => rw [hst] at h2; dsimp only at h2 ⊢; exact ih st1 q h2
      exact hcol.mono hsub
  have ⟨hc, hres⟩ := lurkMultiStepBody_complete_exact proj co hCoWF rc n h env zIn st
    hwf hss hzIn hNoPrev (fun k st_k hk hsk => by rw [hproj]; exact hready k st_k hk hsk) hh
  rcases hres with hcol | ⟨st1, hwf1, hss1, hsteps1, hout⟩
  · exact False.elim (hNoCol hcol)
  · have heq : st1 = st' := by
      clear hc hout hNoCol hNoPrev hready hh hzIn hproj hwf hss hwf1 hss1
      induction hsteps generalizing st1 with
      | refl _ => cases hsteps1; rfl
      | step h1 _ ih =>
        cases hsteps1 with
        | step h1' hrest' =>
          have hmid : _ = _ := Option.some.inj (h1'.symm.trans h1)
          subst hmid
          exact ih st1 hrest'
    subst heq
    exact ⟨hc, hout⟩

/-- `ptrRunCheckpoints.go` unconditionally preserves `Store.HashConsistent`. -/
theorem ptrRunCheckpoints_go_consistent (rc : Nat) :
    ∀ (remFuel steps : Nat) (s sEnd : Store) (cur pEnd : PtrState)
      (ckpts ckptsOut : Array (Vector VestaFp 6)) (numSteps : Nat),
      s.HashConsistent →
      ptrRunCheckpoints.go rc remFuel steps s cur ckpts = .ok (pEnd, sEnd, numSteps, ckptsOut) →
      sEnd.HashConsistent
  | remFuel, steps, s, sEnd, cur, pEnd, ckpts, ckptsOut, numSteps, hs, h => by
    unfold ptrRunCheckpoints.go at h
    split at h
    · cases h; exact hs
    · cases remFuel with
      | zero => cases h
      | succ remFuel' =>
        simp only [bind, Except.bind] at h
        cases hstep : ptrStep s cur with
        | error _ => rw [hstep] at h; cases h
        | ok ns =>
          rw [hstep] at h
          exact ptrRunCheckpoints_go_consistent rc remFuel' (steps + 1) ns.2 sEnd ns.1 pEnd _ ckptsOut
            numSteps (ptrStep_consistent hs hstep) h

/-- `ptrRunCheckpoints` unconditionally preserves `Store.HashConsistent`. -/
theorem ptrRunCheckpoints_consistent {rc fuel numSteps : Nat} {s sEnd : Store}
    {st pEnd : PtrState} {ckpts : Array (Vector VestaFp 6)}
    (hs : s.HashConsistent)
    (h : ptrRunCheckpoints rc fuel s st = .ok (pEnd, sEnd, numSteps, ckpts)) :
    sEnd.HashConsistent := by
  unfold ptrRunCheckpoints at h
  split at h
  · cases h
  · exact ptrRunCheckpoints_go_consistent rc fuel 0 s sEnd st pEnd #[] ckpts numSteps hs h

/-- Helper decomposing `prepareTrace rc expr fuel initComms = .ok tr` into its checked
preconditions and `ptrRunCheckpoints` result. -/
private theorem prepareTrace_ok_elim {rc fuel : Nat} {expr : Lang.Expr} {initComms : Lang.CommMap}
    {tr : LurkTrace}
    (h : prepareTrace rc expr fuel initComms = .ok tr) :
    expr.isWellFormed = true ∧ expr.hasShortSyms = true ∧ tr.rc = rc ∧
    let baseStore := Store.empty.internCommMap initComms
    let initRes := baseStore.internState (Lang.State.init expr)
    tr.z0 = initRes.1 ∧
    ∃ pEnd, ptrRunCheckpoints rc fuel initRes.2 (PtrState.ofVec initRes.1) =
      .ok (pEnd, tr.store, tr.numSteps, tr.ckpts) := by
  unfold prepareTrace at h
  by_cases hrc : (rc == 0) = true
  · simp [hrc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  by_cases hfuel : (fuel == 0) = true
  · simp [hrc, hfuel, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  by_cases hwf : expr.isWellFormed = true
  · by_cases hss : expr.hasShortSyms = true
    · simp only [hrc, hfuel, hwf, hss, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure] at h
      revert h
      generalize (forIn (m := Except String) initComms.toList PUnit.unit _) = loopRes
      intro h
      cases loopRes with
      | error _ => cases h
      | ok _ =>
        dsimp only at h
        cases hrun : ptrRunCheckpoints rc fuel
            ((Store.empty.internCommMap initComms).internState (Lang.State.init expr)).2
            (PtrState.ofVec ((Store.empty.internCommMap initComms).internState (Lang.State.init expr)).1) with
        | error _ => simp only [hrun] at h; cases h
        | ok res =>
          rcases res with ⟨pEnd, fullStore, numSteps, ckpts⟩
          simp only [hrun] at h
          by_cases h0 : (numSteps == 0 || ckpts.isEmpty) = true
          · simp [h0, throw, throwThe, MonadExceptOf.throw] at h
          by_cases hcomp : (pEnd.cont.tag == Tag.terminal || pEnd.cont.tag == Tag.error) = true
          · simp only [h0, hcomp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases h
            exact ⟨hwf, hss, rfl, rfl, pEnd, hrun⟩
          · simp [h0, hcomp, throw, throwThe, MonadExceptOf.throw] at h
    · simp [hrc, hfuel, hwf, hss, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [hrc, hfuel, hwf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- `prepareTrace` unconditionally produces a `Store.HashConsistent` trace store. -/
theorem prepareTrace_consistent {rc fuel : Nat} {expr : Lang.Expr} {initComms : Lang.CommMap}
    {tr : LurkTrace}
    (h : prepareTrace rc expr fuel initComms = .ok tr) :
    tr.store.HashConsistent := by
  obtain ⟨_, _, _, _, pEnd, hrun⟩ := prepareTrace_ok_elim h
  have hbase : (Store.empty.internCommMap initComms).HashConsistent :=
    Store.internCommMap_consistent Store.consistent_empty initComms
  have hst0 : ((Store.empty.internCommMap initComms).internState (Lang.State.init expr)).2.HashConsistent :=
    (Store.internState_spec (Lang.State.init expr) _).2 hbase
  exact ptrRunCheckpoints_consistent hst0 hrun

/-- Verified checkpoint-to-`ExactHonestStep` theorem for `ptrRunCheckpoints` / `prepareTrace`
(`D78`): given a `LurkTrace` whose checkpoint sequence tracks a CEK execution from
`Lang.State.init expr` under a well-formed `CommOracle` with `StepStoreReady tr.store co` along
every frame and no finite `cekEqTraceQueries` collision on each cycle, every `rc`-frame cycle
`(z_c, z_{c+1})` satisfies `ExactHonestStep (lurkMultiStepCircuit tr.rc) tr.store z_c z_{c+1}`. -/
theorem prepareTrace_exactHonestStep {rc fuel : Nat} {expr : Lang.Expr} {initComms : Lang.CommMap}
    {tr : LurkTrace} (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (hprep : prepareTrace rc expr fuel initComms = .ok tr)
    (states : Nat → Lang.State)
    (hinit : states 0 = Lang.State.init expr)
    (hstep : ∀ t, Lang.CEK.step? co (states t) = some (states (t + 1)))
    (hready : ∀ t, StepStoreReady tr.store co (states t))
    (hNoCol : ∀ c, c < tr.ckpts.size →
      ¬ HasLane1Collision (cekEqTraceQueries co tr.rc (states (c * tr.rc))))
    (hckpts : ∀ c (hc : c < tr.ckpts.size),
      tr.ckpts[c]'hc = Lang.encodeState (states ((c + 1) * tr.rc))) :
    tr.store.HashConsistent ∧
    tr.z0 = Lang.encodeState (states 0) ∧
    ∀ c (hc : c < tr.ckpts.size),
      let zPrev := if _h0 : c = 0 then tr.z0 else tr.ckpts[c - 1]'(by omega)
      ExactHonestStep (lurkMultiStepCircuit tr.rc) tr.store zPrev (tr.ckpts[c]'hc) := by
  have hcons := prepareTrace_consistent hprep
  obtain ⟨hwfB, hssB, _, hz0_eq, _, _⟩ := prepareTrace_ok_elim hprep
  have hwf0_ss0_z0 : State.WellFormed (states 0) ∧ State.ShortSyms (states 0) ∧
      tr.z0 = Lang.encodeState (states 0) := by
    rw [hinit]
    exact ⟨⟨(expr_isWellFormed_eq_true_iff expr).mp hwfB, trivial, trivial⟩,
      ⟨(expr_hasShortSyms_eq_true_iff expr).mp hssB, trivial, trivial⟩,
      hz0_eq.trans (Store.internState_spec (Lang.State.init expr) _).1⟩
  have hwf_all : ∀ t, State.WellFormed (states t) ∧ State.ShortSyms (states t) := by
    intro t
    induction t with
    | zero => exact ⟨hwf0_ss0_z0.1, hwf0_ss0_z0.2.1⟩
    | succ t ih => exact cek_step?_preserves_wf_shortSyms hCoWF ih.1 ih.2 (hstep t)
  have hsteps_of : ∀ base k, Lang.CEK.Steps co k (states base) (states (base + k)) := by
    intro base k
    induction k generalizing base with
    | zero => exact Lang.CEK.Steps.refl (states base)
    | succ k ih =>
      have h1 := hstep base
      have hrest := ih (base + 1)
      rw [show base + 1 + k = base + (k + 1) by omega] at hrest
      exact Lang.CEK.Steps.step h1 hrest
  refine ⟨hcons, hwf0_ss0_z0.2.2, fun c hc => ?_⟩
  dsimp only
  have hzPrev : (if h0 : c = 0 then tr.z0 else tr.ckpts[c - 1]'(by omega)) =
      Lang.encodeState (states (c * tr.rc)) := by
    split_ifs with h0
    · subst h0; simpa using hwf0_ss0_z0.2.2
    · have hprev := hckpts (c - 1) (by omega)
      have hc1 : c - 1 + 1 = c := by omega
      simpa [hc1] using hprev
  rw [hzPrev, hckpts c hc]
  have hmul : c * tr.rc + tr.rc = (c + 1) * tr.rc := by ring
  have hready_cyc : ∀ (k : Nat) (st_k : Lang.State), k < tr.rc →
      Lang.CEK.Steps co k (states (c * tr.rc)) st_k → StepStoreReady tr.store co st_k := by
    intro k st_k _ hsk
    have heq : st_k = states (c * tr.rc + k) := by
      have hdet : ∀ (j base : Nat) (s' : Lang.State),
          Lang.CEK.Steps co j (states base) s' → s' = states (base + j) := by
        intro j
        induction j with
        | zero => intro base s' hs'; cases hs'; rfl
        | succ j ih =>
          intro base s' hs'
          cases hs' with
          | step h1 hrest =>
            have hmid : _ = states (base + 1) := Option.some.inj (h1.symm.trans (hstep base))
            subst hmid
            have := ih (base + 1) s' hrest
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      exact hdet k (c * tr.rc) st_k hsk
    rw [heq]
    exact hready (c * tr.rc + k)
  intro H
  exact lurkMultiStep_exactHonestStep tr.rc co hCoWF tr.store
    (states (c * tr.rc)) (states ((c + 1) * tr.rc))
    (hwf_all (c * tr.rc)).1 (hwf_all (c * tr.rc)).2
    (hNoCol c hc) hready_cyc (hmul ▸ hsteps_of (c * tr.rc) tr.rc)

end TraceAndExactHonestStep

end LurkProofs.VM
