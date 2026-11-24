module

public import Lurk.VM.StepCircuit
public import LurkProofs.VM.Collision
public import LurkProofs.VM.StepOps
public import LurkProofs.VM.StepRules
public import LurkProofs.Lang.BigStep
public import LurkProofs.PublicInput
public import LurkProofs.Compiler

/-!
# Top-Level Soundness, Completeness, and `BigStep` Bridge for `lurkStepCircuit`

Completes milestone `E5f` (`docs/lurk-design.md` Section 8.2, decisions `D60`, `R10`):

1. **`Store.Consistent` and `Store.toCommOracle`**: store consistency, induced valid commitment
   oracle, oracle-store agreement (`Store.MatchesOracle`), step coverage (`CommOracleCoversStep`),
   and preservation of `State.WellFormed` and `State.ShortSyms` under `CEK.step?`.
2. **`stepValCont` verification**: soundness (`stepValCont_sound`), inactive/active completeness
   (`stepValCont_complete_inactive`, `stepValCont_complete_active`), and witness causality
   (`stepValCont_causal`).
3. **`lurkStepBody` verification**: `lurkStepBodySpec`, `lurkStepBody_sound`,
   `lurkStepBody_complete`, `lurkStepBody_implements`, `lurkStepBody_causal`, and
   `lurkStepBody_verified`.
4. **Compiled `R1CS.isSat` theorems & `BigStep` bridge**:
   - **Theorem 1 (`lurkStep_compile_sound`)**: single-step soundness with collision extraction.
   - **Theorem 2 (`lurkStep_compile_complete`)**: single-step completeness via `Compiled.witgen`.
   - **Theorem 3 (`lurkStep_multistep_bigStep_val`, `lurkStep_multistep_bigStep_err`)**:
     multi-step `BigStep` soundness corollary.
-/

@[expose] public section

namespace LurkProofs.VM

open Lurk Lurk.VM

/-! ## Section 1: Store Consistency, Commitment Oracle, and CEK Well-Formedness Preservation -/

section StoreAndOracle

/-- A `Store` is consistent when every pair preimage hashes to its key and every commitment
preimage decodes to a well-formed, short-symbol `Lang.Val` whose `commitHash` equals its key. -/
def Store.Consistent (store : Store) : Prop :=
  (∀ h a b, store.pairs[h]? = some (a, b) → Lang.hashPair a b = h) ∧
  (∀ h s p, store.comms[h]? = some (s, p) →
    ∃ v : Lang.Val, Lang.Val.WellFormed v ∧ Val.ShortSyms v ∧
      Lang.encodeVal v = p ∧ Lang.commitHash s v = h)

/-- `store` agrees with `co` on every commitment entry present in `co`. -/
def Store.MatchesOracle (store : Store) (co : Lang.CommOracle) : Prop :=
  ∀ h s v, co h = some (s, v) → store.comms[h]? = some (s, Lang.encodeVal v)

/-- Commitment oracle induced by a consistent `Store`. -/
noncomputable def Store.toCommOracle (store : Store) (hCons : Store.Consistent store) :
    Lang.CommOracle := fun h =>
  match hget : store.comms[h]? with
  | none => none
  | some (s, p) => some (s, Classical.choose (hCons.2 h s p hget))

theorem Store.toCommOracle_valid (store : Store) (hCons : Store.Consistent store) :
    (Store.toCommOracle store hCons).Valid := by
  intro h s v hco
  unfold Store.toCommOracle at hco
  revert hco
  split
  · intro hco; cases hco
  · rename_i s' p' hget
    intro hco
    cases hco
    exact (Classical.choose_spec (hCons.2 h s p' hget)).2.2.2

theorem Store.toCommOracle_wellFormed (store : Store) (hCons : Store.Consistent store) :
    CommOracle.WellFormed (Store.toCommOracle store hCons) := by
  refine ⟨Store.toCommOracle_valid store hCons, fun h s v hco => ?_⟩
  unfold Store.toCommOracle at hco
  revert hco
  split
  · intro hco; cases hco
  · rename_i s' p' hget
    intro hco
    cases hco
    have hspec := Classical.choose_spec (hCons.2 h s p' hget)
    exact ⟨hspec.1, hspec.2.1⟩

theorem Store.toCommOracle_matches (store : Store) (hCons : Store.Consistent store) :
    Store.MatchesOracle store (Store.toCommOracle store hCons) := by
  intro h s v hco
  unfold Store.toCommOracle at hco
  revert hco
  split
  · intro hco; cases hco
  · rename_i s' p' hget
    intro hco
    cases hco
    have hspec := Classical.choose_spec (hCons.2 h s p' hget)
    rw [hspec.2.2.1]
    exact hget

/-- `co` covers any commitment opened by a single CEK step on `st`. -/
def CommOracleCoversStep (co : Lang.CommOracle) (st : Lang.State) : Prop :=
  match st.control, st.cont with
  | .expr (.val (.comm h)), .unop .open_ _
  | .expr (.val (.num h)), .unop .open_ _
  | .expr (.val (.comm h)), .unop .secret _
  | .expr (.val (.num h)), .unop .secret _ => (co h).isSome
  | _, _ => True

/-- An uncovered lazy commitment opening (`AUD-26` Option 1): commitment digest `d` is absent
from `co` and witness-opens to a well-formed pointer `p` (`Ptr.WellFormedVal p`) whose tag is a
compound/symbol hash (`cons`, `sym`, `closure`, `recClosure`) outside the image of `encodeVal`
on well-formed short-symbol values. Non-value tags, non-canonical `nil`, and non-canonical `u64`
are unconditionally ruled out in-circuit even when `co d = none`. -/
def UncoveredOpaqueOpening (co : Lang.CommOracle) (d : VestaFp) : Prop :=
  co d = none ∧
  ∃ sec : VestaFp, ∃ p : Ptr VestaFp,
    Lang.poseidonCommHash sec p = d ∧ Ptr.WellFormedVal p ∧ IsUndecodedCompoundPtr p

/-- `st` executes `open` or `secret` on a digest `d` absent from `co` whose commitment preimage
is an opaque compound/symbol pointer not in the image of `encodeVal`. Always `False` for all
non-`open`/`secret` steps and for every step covered by `co`. -/
def StepOpensOpaqueCompound (co : Lang.CommOracle) (st : Lang.State) : Prop :=
  match st.control, st.cont with
  | .expr (.val (.comm d)), .unop .open_ _
  | .expr (.val (.num d)), .unop .open_ _
  | .expr (.val (.comm d)), .unop .secret _
  | .expr (.val (.num d)), .unop .secret _ => UncoveredOpaqueOpening co d
  | _, _ => False

/-- Extend a commitment oracle `co` at an uncovered digest `d` with `(sec, v)`. -/
def CommOracle.extendAt (co : Lang.CommOracle) (d sec : VestaFp) (v : Lang.Val) :
    Lang.CommOracle :=
  fun h => if h = d then some (sec, v) else co h

theorem CommOracle.extendAt_extends {co : Lang.CommOracle} {d sec : VestaFp} {v : Lang.Val}
    (hnone : co d = none) :
    LurkProofs.Lang.OracleExtends co (CommOracle.extendAt co d sec v) := by
  intro h p hco
  have hne : h ≠ d := fun heq => by subst heq; rw [hnone] at hco; cases hco
  simp [CommOracle.extendAt, hne, hco]

theorem CommOracle.extendAt_wellFormed {co : Lang.CommOracle} (hCoWF : CommOracle.WellFormed co)
    {d sec : VestaFp} {v : Lang.Val}
    (hwf : Lang.Val.WellFormed v) (hss : Val.ShortSyms v)
    (hhash : Lang.commitHash sec v = d) :
    CommOracle.WellFormed (CommOracle.extendAt co d sec v) := by
  refine ⟨?_, ?_⟩
  · intro h s v' hget
    unfold CommOracle.extendAt at hget
    split_ifs at hget with heq
    · cases hget; exact heq ▸ hhash
    · exact hCoWF.1 h s v' hget
  · intro h s v' hget
    unfold CommOracle.extendAt at hget
    split_ifs at hget with heq
    · cases hget; exact ⟨hwf, hss⟩
    · exact hCoWF.2 h s v' hget

/-- Store readiness for a single `stepValCont` transition on value `v` and continuation `k`. -/
def ValContStoreReady (store : Store) (co : Lang.CommOracle) (v : Lang.Val) : Lang.Cont → Prop
  | .outermost | .terminal | .error | .lookup _ _ => True
  | .arg argE savedEnv k' =>
      storeHasPair store (Lang.mkPair (Lang.encodeExpr argE) (Lang.encodeEnv savedEnv))
        (Lang.encodeCont k') ∧
      storeHasPair store (Lang.encodeExpr argE) (Lang.encodeEnv savedEnv)
  | .func fnVal k' =>
      storeHasPair store (Lang.encodeVal fnVal) (Lang.encodeCont k') ∧
      (∀ body cEnv, fnVal = .closure body cEnv →
        storeHasPair store (Lang.encodeExpr body) (Lang.encodeEnv cEnv)) ∧
      (∀ fnBody cEnv, fnVal = .recClosure fnBody cEnv →
        storeHasPair store (Lang.encodeExpr fnBody) (Lang.encodeEnv cEnv))
  | .let_ body savedEnv k' =>
      storeHasPair store (Lang.mkPair (Lang.encodeExpr body) (Lang.encodeEnv savedEnv))
        (Lang.encodeCont k') ∧
      storeHasPair store (Lang.encodeExpr body) (Lang.encodeEnv savedEnv)
  | .if_ t e savedEnv k' =>
      storeHasPair store
        (Lang.mkPair (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e)) (Lang.encodeEnv savedEnv))
        (Lang.encodeCont k') ∧
      storeHasPair store (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e))
        (Lang.encodeEnv savedEnv) ∧
      storeHasPair store (Lang.encodeExpr t) (Lang.encodeExpr e)
  | .unop op k' =>
      storeHasPair store (op1Ptr op) (Lang.encodeCont k') ∧
      ((op = .car ∨ op = .cdr) → ∀ a d, v = .cons a d →
        storeHasPair store (Lang.encodeVal a) (Lang.encodeVal d)) ∧
      ((op = .open_ ∨ op = .secret) → ∀ h, (v = .comm h ∨ v = .num h) →
        ∃ s v', co h = some (s, v') ∧ store.comms[h]? = some (s, Lang.encodeVal v'))
  | .binop1 op a2 savedEnv k' =>
      storeHasPair store
        (Lang.mkPair (op2Ptr op) (Lang.encodeExpr a2))
        (Lang.mkPair (Lang.encodeEnv savedEnv) (Lang.encodeCont k')) ∧
      storeHasPair store (op2Ptr op) (Lang.encodeExpr a2) ∧
      storeHasPair store (Lang.encodeEnv savedEnv) (Lang.encodeCont k')
  | .binop2 op v1 k' =>
      storeHasPair store (Lang.mkPair (op2Ptr op) (Lang.encodeVal v1)) (Lang.encodeCont k') ∧
      storeHasPair store (op2Ptr op) (Lang.encodeVal v1)

/-- Full store readiness for a single `lurkStepBody` transition on `st`. -/
def StepStoreReady (store : Store) (co : Lang.CommOracle) (st : Lang.State) : Prop :=
  if st.cont = .terminal ∨ st.cont = .error then True
  else match st.control with
    | .expr (.val v) => ValContStoreReady store co v st.cont
    | .expr (.var _) | .lookup _ => VarLookupStoreReady store st
    | .expr e => CompoundStoreReady store e

/-! ### Explicit Finite Poseidon Query Lists for Step Transitions (`AUD-27`) -/

/-- Explicit finite Poseidon query list for the commitment oracle entry consulted by a single
`CEK.step?` on `st`: `[commPermInput s (encodeVal v)]` when `st` runs `open`/`secret` on a digest
`d` with `co d = some (s, v)`, and `[]` for all other steps (`AUD-27`). -/
def oracleStepQueries (co : Lang.CommOracle) (st : Lang.State) : List (Vector VestaFp 5) :=
  match st.control, st.cont with
  | .expr (.val (.comm d)), .unop .open_ _
  | .expr (.val (.num d)), .unop .open_ _
  | .expr (.val (.comm d)), .unop .secret _
  | .expr (.val (.num d)), .unop .secret _ =>
    match co d with
    | some (s, v) => [commPermInput s (Lang.encodeVal v)]
    | none => []
  | _, _ => []

theorem allActiveDomainTags_oracleStepQueries (co : Lang.CommOracle) (st : Lang.State) :
    AllActiveDomainTags (oracleStepQueries co st) := by
  rcases st with ⟨ctrl, sEnv, k⟩
  cases ctrl with
  | lookup _ => exact allActiveDomainTags_nil
  | expr e =>
    cases e with
    | val v =>
      cases v with
      | comm d | num d =>
        cases k with
        | unop op _ =>
          cases op with
          | open_ | secret =>
            unfold oracleStepQueries
            dsimp only
            cases co d with
            | none => exact allActiveDomainTags_nil
            | some p =>
              exact allActiveDomainTags_cons
                (isActiveDomainTag_comm p.1 (Lang.encodeVal p.2)) allActiveDomainTags_nil
          | _ => exact allActiveDomainTags_nil
        | _ => exact allActiveDomainTags_nil
      | _ => exact allActiveDomainTags_nil
    | _ => exact allActiveDomainTags_nil

/-- Explicit finite Poseidon query list for an `eq` comparison at state `st`:
`valQueries v1 ++ valQueries v` when `st = ⟨.expr (.val v), _, .binop2 .eq v1 _⟩` with `v1 ≠ v`,
and `[]` for every other state (`AUD-27`). -/
def eqStepQueries (st : Lang.State) : List (Vector VestaFp 5) :=
  match st.control, st.cont with
  | .expr (.val v), .binop2 .eq v1 _ =>
    if v1 = v then [] else valQueries v1 ++ valQueries v
  | _, _ => []

theorem allActiveDomainTags_eqStepQueries (st : Lang.State) :
    AllActiveDomainTags (eqStepQueries st) := by
  rcases st with ⟨ctrl, sEnv, k⟩
  cases ctrl with
  | lookup _ => exact allActiveDomainTags_nil
  | expr e =>
    cases e with
    | val v =>
      cases k with
      | binop2 op v1 _ =>
        cases op with
        | eq =>
          unfold eqStepQueries
          dsimp only
          split_ifs
          · exact allActiveDomainTags_nil
          · exact allActiveDomainTags_append (allActiveDomainTags_valQueries v1)
              (allActiveDomainTags_valQueries v)
        | _ => exact allActiveDomainTags_nil
      | _ => exact allActiveDomainTags_nil
    | _ => exact allActiveDomainTags_nil

/-- Explicit finite Poseidon query list across all `eq` comparisons in the first `k` CEK steps
from `st` under `co` (`AUD-27`). Empty whenever the trace performs no `eq` on distinct values. -/
def cekEqTraceQueries (co : Lang.CommOracle) : Nat → Lang.State → List (Vector VestaFp 5)
  | 0, _ => []
  | k + 1, st =>
    eqStepQueries st ++
      match Lang.CEK.step? co st with
      | some st' => cekEqTraceQueries co k st'
      | none => []

theorem allActiveDomainTags_cekEqTraceQueries (co : Lang.CommOracle) :
    ∀ (k : Nat) (st : Lang.State), AllActiveDomainTags (cekEqTraceQueries co k st)
  | 0, _ => allActiveDomainTags_nil
  | k + 1, st => by
    unfold cekEqTraceQueries
    refine allActiveDomainTags_append (allActiveDomainTags_eqStepQueries st) ?_
    cases Lang.CEK.step? co st with
    | none => exact allActiveDomainTags_nil
    | some st' => exact allActiveDomainTags_cekEqTraceQueries co k st'

theorem not_hasLane1Collision_cekEqTraceQueries_zero (co : Lang.CommOracle) (st : Lang.State) :
    ¬ HasLane1Collision (cekEqTraceQueries co 0 st) :=
  not_hasLane1Collision_nil

end StoreAndOracle

/-! ## Section 2: `stepValCont` Verification -/

section StepValCont

private theorem sum_ite_eq_of_nodup (x : VestaFp) :
    ∀ (xs : List VestaFp), xs.Nodup →
      (xs.map fun t => if x = t then (1 : VestaFp) else 0).sum = if x ∈ xs then 1 else 0
  | [], _ => by simp
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, sum_ite_eq_of_nodup x as hnd.2, List.mem_cons]
    by_cases hxa : x = a
    · subst hxa
      simp [hnd.1]
    · simp [hxa]

private theorem nodup_of_map_toNat {xs : List VestaFp} (h : (xs.map VestaFp.toNat).Nodup) :
    xs.Nodup :=
  List.Nodup.of_map VestaFp.toNat h

private theorem valContTags_nodup :
    ([Tag.outermost, Tag.argCont, Tag.funcCont, Tag.letCont,
      Tag.ifCont, Tag.unopCont, Tag.binop1Cont, Tag.binop2Cont] : List VestaFp).Nodup := by
  apply nodup_of_map_toNat
  simp only [List.map_cons, List.map_nil, tag_outermost_toNat, tag_argCont_toNat,
    tag_funcCont_toNat, tag_letCont_toNat, tag_ifCont_toNat, tag_unopCont_toNat,
    tag_binop1Cont_toNat, tag_binop2Cont_toNat]
  decide

private theorem valCont_sum_eq_ite (x : VestaFp) :
    (if x = Tag.outermost then (1 : VestaFp) else 0) +
    (if x = Tag.argCont then 1 else 0) +
    (if x = Tag.funcCont then 1 else 0) +
    (if x = Tag.letCont then 1 else 0) +
    (if x = Tag.ifCont then 1 else 0) +
    (if x = Tag.unopCont then 1 else 0) +
    (if x = Tag.binop1Cont then 1 else 0) +
    (if x = Tag.binop2Cont then 1 else 0) =
      if x ∈ ([Tag.outermost, Tag.argCont, Tag.funcCont, Tag.letCont,
        Tag.ifCont, Tag.unopCont, Tag.binop1Cont, Tag.binop2Cont] : List VestaFp)
      then 1 else 0 := by
  have h := sum_ite_eq_of_nodup x _ valContTags_nodup
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [← h]
  ring

private theorem tag_closure_ne_recClosure : Tag.closure ≠ Tag.recClosure :=
  tag_ne_of_toNat_ne (by simp)

private theorem isBool_closSum (x : VestaFp) :
    IsBool ((if x = Tag.closure then (1 : VestaFp) else 0) +
      if x = Tag.recClosure then 1 else 0) :=
  isBool_add_of_disjoint (isBool_ite_eq _ _) (isBool_ite_eq _ _) fun ⟨h1, h2⟩ => by
    split_ifs at h1 h2 with hc hr
    · exact tag_closure_ne_recClosure (hc.symm.trans hr)
    · exact zero_ne_one h2
    · exact zero_ne_one h1
    · exact zero_ne_one h1

private theorem ptr_auxBelow_mono' {F : Type} {n m : Nat} {p : Ptr (Lin F)}
    (hp : AllWires.all (T := Ptr) (Lin.auxBelow n) p) (h : n ≤ m) :
    AllWires.all (T := Ptr) (Lin.auxBelow m) p :=
  ⟨hp.1.mono h, hp.2.mono h⟩

private theorem causal_bind_ptr_pair' {F H β : Type} {n : Nat}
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

private theorem causal_bind_ptr_lin' {F H β : Type} {n : Nat}
    {c : Circuit F H (Ptr (Lin F) × Lin F)}
    {f : Ptr (Lin F) × Lin F → Circuit F H β} {Q : Nat → β → Prop}
    (hc : OpsCausal n (c.ops n) ∧
      AllWires.all (T := Both Ptr Single) (Lin.auxBelow (n + c.size n)) (c.output n))
    (hf : ∀ m (pl : Ptr (Lin F) × Lin F), n ≤ m →
      AllWires.all (T := Both Ptr Single) (Lin.auxBelow m) pl →
      OpsCausal m ((f pl).ops m) ∧ Q (m + (f pl).size m) ((f pl).output m)) :
    OpsCausal n ((Bind.bind c f).ops n) ∧
      Q (n + (Bind.bind c f).size n) ((Bind.bind c f).output n) :=
  causal_bind (P := fun m pl => AllWires.all (T := Both Ptr Single) (Lin.auxBelow m) pl) hc hf

private theorem bind_honest_both {F H : Type} [PrimeField F] {In Out : Type → Type}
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

private theorem bind_condUnconsPair_honest_both {H : Type} (proj : H → Store)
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

private theorem bind_condUnconsHash_honest_both {H : Type} (proj : H → Store)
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

private theorem isBool_valCont_sub_outermost (x : VestaFp) :
    IsBool (
      ((if x = Tag.outermost then (1 : VestaFp) else 0) +
       (if x = Tag.argCont then 1 else 0) +
       (if x = Tag.funcCont then 1 else 0) +
       (if x = Tag.letCont then 1 else 0) +
       (if x = Tag.ifCont then 1 else 0) +
       (if x = Tag.unopCont then 1 else 0) +
       (if x = Tag.binop1Cont then 1 else 0) +
       (if x = Tag.binop2Cont then 1 else 0)) -
      (if x = Tag.outermost then 1 else 0)) := by
  by_cases h0 : x = Tag.outermost
  · subst h0; simp [tag_ne_of_toNat_ne, IsBool]
  by_cases h1 : x = Tag.argCont
  · subst h1; simp [tag_ne_of_toNat_ne, IsBool]
  by_cases h2 : x = Tag.funcCont
  · subst h2; simp [tag_ne_of_toNat_ne, IsBool]
  by_cases h3 : x = Tag.letCont
  · subst h3; simp [tag_ne_of_toNat_ne, IsBool]
  by_cases h4 : x = Tag.ifCont
  · subst h4; simp [tag_ne_of_toNat_ne, IsBool]
  by_cases h5 : x = Tag.unopCont
  · subst h5; simp [tag_ne_of_toNat_ne, IsBool]
  by_cases h6 : x = Tag.binop1Cont
  · subst h6; simp [tag_ne_of_toNat_ne, IsBool]
  by_cases h7 : x = Tag.binop2Cont
  · subst h7; simp [tag_ne_of_toNat_ne, IsBool]
  simp [h0, h1, h2, h3, h4, h5, h6, h7, IsBool]

private theorem isBool_valCont_pairK1_add_func (x : VestaFp) {f : VestaFp} (hf : IsBool f) :
    IsBool (
      (if x = Tag.argCont then (1 : VestaFp) else 0) +
      (if x = Tag.letCont then 1 else 0) +
      (if x = Tag.ifCont then 1 else 0) +
      (if x = Tag.binop1Cont then 1 else 0) +
      (if x = Tag.binop2Cont then 1 else 0) +
      (if (if x = Tag.funcCont then (1 : VestaFp) else 0) = 1 ∧ f = 1 then 1 else 0)) := by
  by_cases h1 : x = Tag.argCont
  · subst h1; simp [tag_ne_of_toNat_ne, IsBool]
  by_cases h2 : x = Tag.funcCont
  · subst h2; rcases hf with rfl | rfl <;> simp [tag_ne_of_toNat_ne, IsBool]
  by_cases h3 : x = Tag.letCont
  · subst h3; simp [tag_ne_of_toNat_ne, IsBool]
  by_cases h4 : x = Tag.ifCont
  · subst h4; simp [tag_ne_of_toNat_ne, IsBool]
  by_cases h6 : x = Tag.binop1Cont
  · subst h6; simp [tag_ne_of_toNat_ne, IsBool]
  by_cases h7 : x = Tag.binop2Cont
  · subst h7; simp [tag_ne_of_toNat_ne, IsBool]
  simp [h1, h2, h3, h4, h6, h7, IsBool]

private theorem isBool_valCont_if_or_b1 (x : VestaFp) :
    IsBool ((if x = Tag.ifCont then (1 : VestaFp) else 0) +
      (if x = Tag.binop1Cont then 1 else 0)) := by
  by_cases h4 : x = Tag.ifCont
  · subst h4; simp [tag_ne_of_toNat_ne, IsBool]
  by_cases h6 : x = Tag.binop1Cont
  · subst h6; simp [tag_ne_of_toNat_ne, IsBool]
  simp [h4, h6, IsBool]

private theorem encodeVal_u64_bound' (val : Lang.Val) :
    (Lang.encodeVal val).tag = Tag.u64 → (Lang.encodeVal val).hash.toNat < 2 ^ 64 := by
  intro htag
  cases val with
  | u64 u => exact vestaFp_ofNat_u64_lt u
  | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
    have := congrArg VestaFp.toNat htag
    simp [Lang.encodeVal, nilPtr] at this

private theorem val_tag_eq_nil_iff (v : Lang.Val) :
    (Lang.encodeVal v).tag = Tag.nil ↔ v = .nil := by
  cases v with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | _ =>
    refine ⟨fun h => ?_, fun h => nomatch h⟩
    have := congrArg VestaFp.toNat h; simp [Lang.encodeVal] at this

private theorem val_tag_eq_closure_iff (v : Lang.Val) :
    (Lang.encodeVal v).tag = Tag.closure ↔ ∃ body cEnv, v = .closure body cEnv := by
  cases v with
  | closure b e => exact ⟨fun _ => ⟨b, e, rfl⟩, fun _ => rfl⟩
  | _ =>
    refine ⟨fun h => ?_, fun ⟨_, _, h⟩ => nomatch h⟩
    have := congrArg VestaFp.toNat h; simp [Lang.encodeVal, nilPtr] at this

private theorem val_tag_eq_recClosure_iff (v : Lang.Val) :
    (Lang.encodeVal v).tag = Tag.recClosure ↔ ∃ fnBody cEnv, v = .recClosure fnBody cEnv := by
  cases v with
  | recClosure b e => exact ⟨fun _ => ⟨b, e, rfl⟩, fun _ => rfl⟩
  | _ =>
    refine ⟨fun h => ?_, fun ⟨_, _, h⟩ => nomatch h⟩
    have := congrArg VestaFp.toNat h; simp [Lang.encodeVal, nilPtr] at this

private theorem valCont_cases_sum_one {H : Type} (env : Env VestaFp)
    (c0 c1 c2 c3 c4 c5 c6 c7 k : Lin VestaFp)
    (o0 o1 o2 o3 o4 o5 o6 o7 o8 : StepOut (Lin VestaFp))
    (hk : k.eval env = c0.eval env + c1.eval env + c2.eval env + c3.eval env +
      c4.eval env + c5.eval env + c6.eval env + c7.eval env) :
    (caseSelectOneHotStepOutSpec (H := H)).pre
      (evalShape (In := ListOf (Both Single StepOut)) env
        [(c0, o0), (c1, o1), (c2, o2), (c3, o3), (c4, o4), (c5, o5), (c6, o6), (c7, o7), (1 - k, o8)]) := by
  right
  simp only [evalShape_listOf, evalShape_both, evalShape_single, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, Lin.eval_sub, Lin.eval_one, hk]
  ring

private theorem weightedSumStepOut_cons_zero (o : StepOut VestaFp)
    (rest : List (VestaFp × StepOut VestaFp)) :
    weightedSumStepOut ((0, o) :: rest) = weightedSumStepOut rest := by
  simp [weightedSumStepOut, weightedSumPtr, weightedSum]

private theorem weightedSumStepOut_cons_one (o : StepOut VestaFp)
    (rest : List (VestaFp × StepOut VestaFp))
    (hrest : ∀ p ∈ rest, p.1 = 0) :
    weightedSumStepOut ((1, o) :: rest) = o := by
  cases o with
  | mk ctrl env cont isErr =>
    cases ctrl; cases env; cases cont
    have h0 : weightedSumStepOut rest = ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0⟩ := by
      unfold weightedSumStepOut
      have hw : ∀ (f : StepOut VestaFp → VestaFp),
          weightedSum (rest.map fun p => (p.1, f p.2)) = 0 := fun f =>
        weightedSum_of_allZero _ fun q hq => by
          simp only [List.mem_map] at hq
          obtain ⟨p, hp, rfl⟩ := hq
          exact hrest p hp
      simp only [weightedSumPtr, List.map_map, Function.comp_def, StepOut.mk.injEq, Ptr.mk.injEq]
      exact ⟨⟨hw (fun s => s.ctrl.tag), hw (fun s => s.ctrl.hash)⟩,
        ⟨hw (fun s => s.env.tag), hw (fun s => s.env.hash)⟩,
        ⟨hw (fun s => s.cont.tag), hw (fun s => s.cont.hash)⟩, hw StepOut.isErr⟩
    unfold weightedSumStepOut at h0 ⊢
    simp only [weightedSumPtr, weightedSum, List.map_cons, List.sum_cons, one_mul] at h0 ⊢
    have h1 := congrArg (fun x : StepOut VestaFp => x.ctrl.tag) h0
    have h2 := congrArg (fun x : StepOut VestaFp => x.ctrl.hash) h0
    have h3 := congrArg (fun x : StepOut VestaFp => x.env.tag) h0
    have h4 := congrArg (fun x : StepOut VestaFp => x.env.hash) h0
    have h5 := congrArg (fun x : StepOut VestaFp => x.cont.tag) h0
    have h6 := congrArg (fun x : StepOut VestaFp => x.cont.hash) h0
    have h7 := congrArg (fun x : StepOut VestaFp => x.isErr) h0
    simp only at h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, h3, h4, h5, h6, h7]
    simp

private theorem bind_opaque_sound {F H α β : Type} [PrimeField F]
    {c : Circuit F H α} {f : α → Circuit F H β} {P : β → Prop} {n : Nat} {env : Env F}
    (hc : ConstraintsHold env ((Bind.bind c f).ops n))
    (hcont : ∀ (out : α) (m : Nat), out = c.output n →
      ConstraintsHold env (c.ops n) →
      ConstraintsHold env ((f out).ops m) →
      P ((f out).output m)) :
    P ((Bind.bind c f).output n) := by
  rw [Circuit.constraintsHold_bind_eq] at hc
  rw [Circuit.output_bind_eq]
  exact hcont (c.output n) (n + c.size n) rfl hc.1 hc.2

private theorem bind_opaque_complete {F H α β : Type} [PrimeField F]
    {c : Circuit F H α} {f : α → Circuit F H β} {n : Nat} {h : H} {env : Env F}
    (hh : Honest h env n ((Bind.bind c f).ops n))
    (hcont : ∀ (out : α) (m : Nat), out = c.output n →
      Honest h env n (c.ops n) →
      Honest h env m ((f out).ops m) →
      ConstraintsHold env (c.ops n) ∧ ConstraintsHold env ((f out).ops m)) :
    ConstraintsHold env ((Bind.bind c f).ops n) := by
  rw [Circuit.honest_bind_eq] at hh
  rw [Circuit.constraintsHold_bind_eq]
  exact hcont (c.output n) (n + c.size n) rfl hh.1 hh.2

variable {H : Type}

private theorem evalShape_stepOut_single (env : Env VestaFp)
    (x : StepOut (Lin VestaFp) × Lin VestaFp) :
    evalShape (In := Both StepOut Single) env x =
      (evalShape (In := StepOut) env x.1, x.2.eval env) := rfl

private theorem evalShape_listOf_stepOutCase (env : Env VestaFp)
    (cases : List (Lin VestaFp × StepOut (Lin VestaFp))) :
    evalShape (In := ListOf (Both Single StepOut)) env cases =
      cases.map fun p => (p.1.eval env, evalShape (In := StepOut) env p.2) := rfl

set_option maxHeartbeats 800000 in
/-- Soundness of `stepValCont` without `CommOracleCoversStep` (`AUD-26`, `AUD-27`): when
`active = 1` on an encoded well-formed short-symbol non-stutter state `st` with
`st.control = .expr (.val v)` and well-formed oracle `co`, either `HasLane1Collision` holds on the
explicit finite query list `stateQueries st ++ oracleStepQueries co st ++ circuitPoseidonQueries env ((stepValCont ...).ops n)`,
or `co` steps (possibly extended monotonically to `co'`) matching `out.1`, or `out.1.isErr = 0` and
once the pooled 64-bit `u64` bound in `lurkStepBody` is discharged, either `co` extends
monotonically to a valid well-formed oracle `co'` stepping `st` or `StepOpensOpaqueCompound co st`
holds. -/
theorem stepValCont_sound (proj : H → Store) (n : Nat) (env : Env VestaFp)
    (active : Lin VestaFp) (vPtr envPtr cont : Ptr (Lin VestaFp))
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (st : Lang.State) (v : Lang.Val)
    (hctrl_v : st.control = .expr (.val v))
    (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hcont_ne : st.cont ≠ .terminal ∧ st.cont ≠ .error)
    (hv : evalShape (In := Ptr) env vPtr = Lang.encodeVal v)
    (henv : evalShape (In := Ptr) env envPtr = Lang.encodeEnv st.env)
    (hcont : evalShape (In := Ptr) env cont = Lang.encodeCont st.cont)
    (hact : active.eval env = 1)
    (hc : ConstraintsHold env ((stepValCont proj active vPtr envPtr cont).ops n)) :
    let out := evalShape (In := Both StepOut Single) env
      ((stepValCont proj active vPtr envPtr cont).output n)
    HasLane1Collision
        (stateQueries st ++ oracleStepQueries co st ++
          circuitPoseidonQueries env ((stepValCont proj active vPtr envPtr cont).ops n)) ∨
      (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
        Lang.CEK.step? co' st = some st' ∧ stepOutMatchesState out.1 st') ∨
      (out.1.isErr = 0 ∧
        (((if out.1.ctrl.tag = Tag.u64 then out.1.ctrl.hash else 0) + out.2).toNat < 2 ^ 64 →
          (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
            Lang.CEK.step? co' st = some st' ∧ stepOutMatchesState out.1 st') ∨
          StepOpensOpaqueCompound co st)) := by
  let qs := stateQueries st ++ oracleStepQueries co st ++
    circuitPoseidonQueries env ((stepValCont proj active vPtr envPtr cont).ops n)
  have hqs0 : ∀ q ∈ circuitPoseidonQueries env ((stepValCont proj active vPtr envPtr cont).ops n),
      q ∈ qs := fun _ hq => List.mem_append_right _ hq
  have hstQs : ∀ q ∈ stateQueries st, q ∈ qs :=
    fun _ hq => List.mem_append_left _ (List.mem_append_left _ hq)
  have horQs : ∀ q ∈ oracleStepQueries co st, q ∈ qs :=
    fun _ hq => List.mem_append_left _ (List.mem_append_right _ hq)
  have hactB : IsBool (active.eval env) := Or.inr hact
  let P : StepOut (Lin VestaFp) × Lin VestaFp → Prop := fun res =>
    let out := evalShape (In := Both StepOut Single) env res
    HasLane1Collision qs ∨
      (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
        Lang.CEK.step? co' st = some st' ∧ stepOutMatchesState out.1 st') ∨
      (out.1.isErr = 0 ∧
        (((if out.1.ctrl.tag = Tag.u64 then out.1.ctrl.hash else 0) + out.2).toNat < 2 ^ 64 →
          (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
            Lang.CEK.step? co' st = some st' ∧ stepOutMatchesState out.1 st') ∨
          StepOpensOpaqueCompound co st))
  change P ((stepValCont proj active vPtr envPtr cont).output n)
  dsimp only [stepValCont] at hc hqs0 ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  have hisEq := (isEqual_verified (F := VestaFp) (H := H)).implements.sound
  have hAnd := boolAnd_sound (F := VestaFp) (H := H)
  have hHash := poseidonHashPtrsCompact_sound (F := VestaFp) (H := H) Lang.poseidonT5Params
  refine bind_sound_step_q (P := P) (x := (cont.tag, .const Tag.outermost)) hisEq hc
    (fun q hq => hqs0 q (mem_circuitPoseidonQueries_scope hq)) trivial fun isOutermost _ hisOutermost hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (cont.tag, .const Tag.argCont)) hisEq hc hqs trivial fun isArgCont _ hisArgCont hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (cont.tag, .const Tag.funcCont)) hisEq hc hqs trivial fun isFuncCont _ hisFuncCont hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (cont.tag, .const Tag.letCont)) hisEq hc hqs trivial fun isLetCont _ hisLetCont hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (cont.tag, .const Tag.ifCont)) hisEq hc hqs trivial fun isIfCont _ hisIfCont hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (cont.tag, .const Tag.unopCont)) hisEq hc hqs trivial fun isUnopCont _ hisUnopCont hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (cont.tag, .const Tag.binop1Cont)) hisEq hc hqs trivial fun isBinop1Cont _ hisBinop1Cont hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (cont.tag, .const Tag.binop2Cont)) hisEq hc hqs trivial fun isBinop2Cont _ hisBinop2Cont hc hqs => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const]
    at hisOutermost hisArgCont hisFuncCont hisLetCont hisIfCont hisUnopCont hisBinop1Cont hisBinop2Cont
  have hOutB : IsBool (isOutermost.eval env) := by rw [hisOutermost]; exact isBool_ite_eq _ _
  have hArgB : IsBool (isArgCont.eval env) := by rw [hisArgCont]; exact isBool_ite_eq _ _
  have hFuncB : IsBool (isFuncCont.eval env) := by rw [hisFuncCont]; exact isBool_ite_eq _ _
  have hLetB : IsBool (isLetCont.eval env) := by rw [hisLetCont]; exact isBool_ite_eq _ _
  have hIfB : IsBool (isIfCont.eval env) := by rw [hisIfCont]; exact isBool_ite_eq _ _
  have hUnopB : IsBool (isUnopCont.eval env) := by rw [hisUnopCont]; exact isBool_ite_eq _ _
  have hB1B : IsBool (isBinop1Cont.eval env) := by rw [hisBinop1Cont]; exact isBool_ite_eq _ _
  have hB2B : IsBool (isBinop2Cont.eval env) := by rw [hisBinop2Cont]; exact isBool_ite_eq _ _
  refine bind_sound_step_q (P := P)
    (materialize_sound (F := VestaFp) (H := H) "knownValCont") hc hqs trivial
    fun knownCont _ hknownCont hc hqs => ?_
  simp only [materializeSpec, evalShape_single, Lin.eval_add] at hknownCont
  -- Shared opening #1: cont -> (k1, k2)
  have hNonOutB : IsBool ((knownCont - isOutermost).eval env) := by
    simp only [Lin.eval_sub, hknownCont, hisOutermost, hisArgCont, hisFuncCont, hisLetCont,
      hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont]
    exact isBool_valCont_sub_outermost (cont.tag.eval env)
  refine bind_sound_step_q (P := P) (x := (active, knownCont - isOutermost)) hAnd hc hqs
    ⟨hactB, hNonOutB⟩ fun activeUnconsCont mU1 hactiveUnconsCont hc hqs => ?_
  refine bind_sound_step_q_self (P := P) (x := (activeUnconsCont, cont.hash))
    (condUnconsHash_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hc hqs trivial
    fun kPair _ hkPairOut _ hkPairQs hkPair hc hqs => ?_
  have hkPairMem : pairPermInput (evalShape (In := Ptr) env kPair.1) (evalShape (In := Ptr) env kPair.2) ∈ qs := by
    have hm := condUnconsHash_query_mem proj mU1 env activeUnconsCont cont.hash
    rw [← hkPairOut] at hm
    exact hkPairQs _ (by simpa [evalShape_both] using hm)
  -- Function value tag checks
  refine bind_sound_step_q (P := P) (x := (kPair.1.tag, .const Tag.closure)) hisEq hc hqs trivial
    fun fnIsClos _ hfnIsClos hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (kPair.1.tag, .const Tag.recClosure)) hisEq hc hqs trivial
    fun fnIsRecClos _ hfnIsRecClos hc hqs => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hfnIsClos hfnIsRecClos
  have hfnClosB : IsBool (fnIsClos.eval env) := by rw [hfnIsClos]; exact isBool_ite_eq _ _
  have hfnRecClosB : IsBool (fnIsRecClos.eval env) := by rw [hfnIsRecClos]; exact isBool_ite_eq _ _
  have hClosSumB : IsBool ((fnIsClos + fnIsRecClos).eval env) := by
    simp only [Lin.eval_add, hfnIsClos, hfnIsRecClos]; exact isBool_closSum _
  refine bind_sound_step_q (P := P) (x := (isFuncCont, fnIsClos + fnIsRecClos)) hAnd hc hqs
    ⟨hFuncB, hClosSumB⟩ fun funcClosOrRec _ hfuncClosOrRec hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_add] at hfuncClosOrRec
  -- Shared opening #2: k1 -> (u2A, u2B)
  have hU2SelB : IsBool (((isArgCont + isLetCont + isIfCont + isBinop1Cont + isBinop2Cont) +
      funcClosOrRec).eval env) := by
    simp only [Lin.eval_add, hisArgCont, hisLetCont, hisIfCont, hisBinop1Cont, hisBinop2Cont,
      hfuncClosOrRec, hisFuncCont]
    exact isBool_valCont_pairK1_add_func (cont.tag.eval env) hClosSumB
  refine bind_sound_step_q (P := P)
    (x := (active, (isArgCont + isLetCont + isIfCont + isBinop1Cont + isBinop2Cont) + funcClosOrRec))
    hAnd hc hqs ⟨hactB, hU2SelB⟩ fun activeU2 mU2 hactiveU2 hc hqs => ?_
  refine bind_sound_step_q_self (P := P) (x := (activeU2, kPair.1.hash))
    (condUnconsHash_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hc hqs trivial
    fun u2Pair _ hu2PairOut _ hu2PairQs hu2Pair hc hqs => ?_
  have hu2PairMem : pairPermInput (evalShape (In := Ptr) env u2Pair.1) (evalShape (In := Ptr) env u2Pair.2) ∈ qs := by
    have hm := condUnconsHash_query_mem proj mU2 env activeU2 kPair.1.hash
    rw [← hu2PairOut] at hm
    exact hu2PairQs _ (by simpa [evalShape_both] using hm)
  -- Shared opening #3: u3Target -> (u3A, u3B)
  have hU3SelB : IsBool ((isIfCont + isBinop1Cont).eval env) := by
    simp only [Lin.eval_add, hisIfCont, hisBinop1Cont]
    exact isBool_valCont_if_or_b1 (cont.tag.eval env)
  refine bind_sound_step_q (P := P) (x := (active, isIfCont + isBinop1Cont)) hAnd hc hqs
    ⟨hactB, hU3SelB⟩ fun activeU3 _ hactiveU3 hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (isBinop1Cont, kPair.2, u2Pair.1))
    (selectPtr_sound (H := H)) hc hqs hB1B fun u3Target mU3 hu3Target hc hqs => ?_
  refine bind_sound_step_q_self (P := P) (x := (activeU3, u3Target.hash))
    (condUnconsHash_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hc hqs trivial
    fun u3Pair _ hu3PairOut _ hu3PairQs hu3Pair hc hqs => ?_
  have hu3PairMem : pairPermInput (evalShape (In := Ptr) env u3Pair.1) (evalShape (In := Ptr) env u3Pair.2) ∈ qs := by
    have hm := condUnconsHash_query_mem proj mU3 env activeU3 u3Target.hash
    rw [← hu3PairOut] at hm
    exact hu3PairQs _ (by simpa [evalShape_both] using hm)
  -- ifCont branch
  refine bind_sound_step_q (P := P) (x := (vPtr.tag, .const Tag.nil)) hisEq hc hqs trivial
    fun vIsNil _ hvIsNil hc hqs => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hvIsNil
  have hvIsNilB : IsBool (vIsNil.eval env) := by rw [hvIsNil]; exact isBool_ite_eq _ _
  refine bind_sound_step_q (P := P) (x := (vIsNil, u3Pair.2, u3Pair.1))
    (selectPtr_sound (H := H)) hc hqs hvIsNilB fun branch _ hbranch hc hqs => ?_
  -- unopCont and binop2Cont
  refine bind_sound_step_q (P := P) (x := (active, isUnopCont)) hAnd hc hqs ⟨hactB, hUnopB⟩
    fun activeUnop mOp1 hactiveUnop hc hqs => ?_
  rw [Circuit.constraintsHold_bind_eq] at hc
  rw [Circuit.ops_bind] at hqs
  rw [Circuit.output_bind_eq]
  obtain ⟨hcOp1, hc⟩ := hc
  have hqsOp1 : ∀ q ∈ circuitPoseidonQueries env ((stepOp1 proj activeUnop kPair.1 vPtr).ops mOp1), q ∈ qs :=
    fun q hq => hqs q (mem_circuitPoseidonQueries_append_left hq)
  set op1Res := (stepOp1 proj activeUnop kPair.1 vPtr).output mOp1
  refine bind_sound_step (P := P) (x := (active, isBinop2Cont)) hAnd hc ⟨hactB, hB2B⟩
    fun activeB2 mOp2 hactiveB2 hc => ?_
  rw [Circuit.constraintsHold_bind_eq] at hc
  rw [Circuit.output_bind_eq]
  obtain ⟨hcOp2, hc⟩ := hc
  set op2Res := (stepOp2 activeB2 u2Pair.1 u2Pair.2 vPtr).output mOp2
  -- Shared hash #1
  refine bind_sound_step (P := P) (x := (isFuncCont, fnIsRecClos)) hAnd hc
    ⟨hFuncB, hfnRecClosB⟩ fun funcRecClos _ hfuncRecClos hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hfuncRecClos
  have hFuncRecB : IsBool (funcRecClos.eval env) := by rw [hfuncRecClos]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (funcRecClos, kPair.1, vPtr))
    (selectPtr_sound (H := H)) hc hFuncRecB fun h1A0 _ hh1A0 hc => ?_
  refine bind_sound_step (P := P) (x := (isBinop1Cont, u2Pair.1, h1A0))
    (selectPtr_sound (H := H)) hc hB1B fun h1A _ hh1A hc => ?_
  refine bind_sound_step (P := P) (x := (isArgCont, kPair.2, u2Pair.2))
    (selectPtr_sound (H := H)) hc hArgB fun h1B0 _ hh1B0 hc => ?_
  refine bind_sound_step (P := P) (x := (isBinop1Cont, vPtr, h1B0))
    (selectPtr_sound (H := H)) hc hB1B fun h1B _ hh1B hc => ?_
  refine bind_sound_step (P := P) (x := (h1A, h1B)) hHash hc trivial fun h1 _ hh1 hc => ?_
  -- Shared hash #2
  refine bind_sound_step (P := P) (x := (isBinop1Cont, ⟨.const Tag.pair, h1⟩, vPtr))
    (selectPtr_sound (H := H)) hc hB1B fun h2A _ hh2A hc => ?_
  refine bind_sound_step (P := P) (x := (isBinop1Cont, u3Pair.2, ⟨.const Tag.envCons, h1⟩))
    (selectPtr_sound (H := H)) hc hB1B fun h2B _ hh2B hc => ?_
  refine bind_sound_step (P := P) (x := (h2A, h2B)) hHash hc trivial fun h2 _ hh2 hc => ?_
  -- funcCont new env hash
  refine bind_sound_step (P := P) (x := (fnIsClos, h1, h2))
    (select_sound (F := VestaFp) (H := H)) hc hfnClosB fun fnNewEnvH _ hfnNewEnvH hc => ?_
  -- final caseSelectOneHotStepOut + pure (out, secU64Hash)
  have hsum1 := valCont_cases_sum_one (H := H) env
    isOutermost isArgCont isFuncCont isLetCont isIfCont isUnopCont isBinop1Cont isBinop2Cont knownCont
    ⟨vPtr, envEmptyPtrLin, terminalPtrLin, 0⟩
    ⟨u2Pair.1, u2Pair.2, ⟨.const Tag.funcCont, h1⟩, 0⟩
    ⟨u2Pair.1, ⟨.const Tag.envCons, fnNewEnvH⟩, kPair.2, 1 - (fnIsClos + fnIsRecClos)⟩
    ⟨u2Pair.1, ⟨.const Tag.envCons, h1⟩, kPair.2, 0⟩
    ⟨branch, u2Pair.2, kPair.2, 0⟩
    ⟨op1Res.1.1, envPtr, kPair.2, op1Res.1.2⟩
    ⟨u2Pair.2, u3Pair.1, ⟨.const Tag.binop2Cont, h2⟩, 0⟩
    ⟨op2Res.1, envPtr, kPair.2, op2Res.2⟩
    errorStepOut hknownCont
  refine bind_sound_step (P := P) (caseSelectOneHotStepOut_sound (H := H)) hc hsum1
    fun out _ hsel _ => ?_
  simp only [caseSelectOneHotStepOutSpec] at hsel
  dsimp only [P]
  rw [Circuit.output_pure, evalShape_stepOut_single]
  dsimp only
  rw [hsel]
  simp only [evalShape_listOf_stepOutCase, List.map_cons, List.map_nil, Lin.eval_sub, Lin.eval_one]
  -- Simplify all intermediate specs
  simp only [boolAndSpec, condUnconsHashSpec, poseidonHashPtrsCompactSpec, selectPtrSpec,
    selectSpec, evalShape_both, evalShape_single, evalShape_ptr, Lin.eval_const, Lin.eval_add,
    Lin.eval_sub]
    at hactiveUnconsCont hkPair hactiveU2 hu2Pair hactiveU3 hu3Target hu3Pair hbranch hactiveUnop
      hactiveB2 hh1A0 hh1A hh1B0 hh1B hh1 hh2A hh2B hh2 hfnNewEnvH
  have hvTag : vPtr.tag.eval env = (Lang.encodeVal v).tag := congrArg Ptr.tag hv
  have hcontTag : cont.tag.eval env = (Lang.encodeCont st.cont).tag := congrArg Ptr.tag hcont
  have hcontHash : cont.hash.eval env = (Lang.encodeCont st.cont).hash := congrArg Ptr.hash hcont
  rcases st with ⟨sCtrl, sEnv, sCont⟩
  simp only at hctrl_v hwf hss hcont_ne henv hcont hcontTag hcontHash hstQs horQs
  subst hctrl_v
  have liftSame : ∀ {outS : StepOut VestaFp} {secH : VestaFp},
      (HasLane1Collision qs ∨
        ∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, sCont⟩ = some st' ∧
          stepOutMatchesState outS st') →
      HasLane1Collision qs ∨
        (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
          Lang.CEK.step? co' ⟨.expr (.val v), sEnv, sCont⟩ = some st' ∧ stepOutMatchesState outS st') ∨
        (outS.isErr = 0 ∧
          (((if outS.ctrl.tag = Tag.u64 then outS.ctrl.hash else 0) + secH).toNat < 2 ^ 64 →
            (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
              Lang.CEK.step? co' ⟨.expr (.val v), sEnv, sCont⟩ = some st' ∧ stepOutMatchesState outS st') ∨
            StepOpensOpaqueCompound co ⟨.expr (.val v), sEnv, sCont⟩)) := by
    intro outS secH h
    rcases h with hcol | ⟨st', hst', hm⟩
    · exact Or.inl hcol
    · exact Or.inr (Or.inl ⟨co, st', LurkProofs.Lang.OracleExtends.refl co, hCoWF, hst', hm⟩)
  cases sCont with
  | terminal => exact absurd rfl hcont_ne.1
  | error => exact absurd rfl hcont_ne.2
  | outermost =>
    apply liftSame
    have htag : cont.tag.eval env = Tag.outermost := by simpa [Lang.encodeCont, outermostPtr] using hcontTag
    have h0 : isOutermost.eval env = 1 := by simp [hisOutermost, htag]
    have h1' : isArgCont.eval env = 0 := by simp [hisArgCont, htag, tag_ne_of_toNat_ne]
    have h2' : isFuncCont.eval env = 0 := by simp [hisFuncCont, htag, tag_ne_of_toNat_ne]
    have h3 : isLetCont.eval env = 0 := by simp [hisLetCont, htag, tag_ne_of_toNat_ne]
    have h4 : isIfCont.eval env = 0 := by simp [hisIfCont, htag, tag_ne_of_toNat_ne]
    have h5 : isUnopCont.eval env = 0 := by simp [hisUnopCont, htag, tag_ne_of_toNat_ne]
    have h6 : isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, htag, tag_ne_of_toNat_ne]
    have h7 : isBinop2Cont.eval env = 0 := by simp [hisBinop2Cont, htag, tag_ne_of_toNat_ne]
    have hk : knownCont.eval env = 1 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self, weightedSumStepOut_cons_one _ _ (by simp)]
    refine Or.inr ⟨⟨.expr (.val v), [], .terminal⟩, rfl, ?_⟩
    refine ⟨Or.inl (by simp), ?_⟩
    simp only [evalShape_stepOut, evalShape_envEmptyPtrLin, evalShape_terminalPtrLin,
      Lin.eval_zero, zero_ne_one, ↓reduceIte, Lang.encodeControl, Lang.encodeExpr,
      Lang.encodeEnv, Lang.encodeCont]
    exact ⟨hv, trivial, trivial⟩
  | lookup _ _ =>
    apply liftSame
    have htag : cont.tag.eval env = Tag.lookupCont := by simpa [Lang.encodeCont] using hcontTag
    have h0 : isOutermost.eval env = 0 := by simp [hisOutermost, htag, tag_ne_of_toNat_ne]
    have h1' : isArgCont.eval env = 0 := by simp [hisArgCont, htag, tag_ne_of_toNat_ne]
    have h2' : isFuncCont.eval env = 0 := by simp [hisFuncCont, htag, tag_ne_of_toNat_ne]
    have h3 : isLetCont.eval env = 0 := by simp [hisLetCont, htag, tag_ne_of_toNat_ne]
    have h4 : isIfCont.eval env = 0 := by simp [hisIfCont, htag, tag_ne_of_toNat_ne]
    have h5 : isUnopCont.eval env = 0 := by simp [hisUnopCont, htag, tag_ne_of_toNat_ne]
    have h6 : isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, htag, tag_ne_of_toNat_ne]
    have h7 : isBinop2Cont.eval env = 0 := by simp [hisBinop2Cont, htag, tag_ne_of_toNat_ne]
    have hk : knownCont.eval env = 0 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_zero]
    simp only [weightedSumStepOut_cons_zero]
    rw [weightedSumStepOut_cons_one _ _ (by simp)]
    refine Or.inr ⟨Lang.State.errorState, rfl, ?_⟩
    simp [stepOutMatchesState, errorStepOut, IsBool]
  | arg argE savedEnv k' =>
    apply liftSame
    have htag : cont.tag.eval env = Tag.argCont := by simpa [Lang.encodeCont] using hcontTag
    have h0 : isOutermost.eval env = 0 := by simp [hisOutermost, htag, tag_ne_of_toNat_ne]
    have h1' : isArgCont.eval env = 1 := by simp [hisArgCont, htag]
    have h2' : isFuncCont.eval env = 0 := by simp [hisFuncCont, htag, tag_ne_of_toNat_ne]
    have h3 : isLetCont.eval env = 0 := by simp [hisLetCont, htag, tag_ne_of_toNat_ne]
    have h4 : isIfCont.eval env = 0 := by simp [hisIfCont, htag, tag_ne_of_toNat_ne]
    have h5 : isUnopCont.eval env = 0 := by simp [hisUnopCont, htag, tag_ne_of_toNat_ne]
    have h6 : isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, htag, tag_ne_of_toNat_ne]
    have h7 : isBinop2Cont.eval env = 0 := by simp [hisBinop2Cont, htag, tag_ne_of_toNat_ne]
    have hk : knownCont.eval env = 1 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    have hactU1 : activeUnconsCont.eval env = 1 := by simp [hactiveUnconsCont, hact, hk, h0]
    have hfc0 : funcClosOrRec.eval env = 0 := by simp [hfuncClosOrRec, h2']
    have hactU2 : activeU2.eval env = 1 := by simp [hactiveU2, hact, h1', h3, h4, h6, h7, hfc0]
    have hfr0 : funcRecClos.eval env = 0 := by simp [hfuncRecClos, h2']
    have hp1 := hkPair hactU1
    rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hpArgEnv, hk'⟩ | hcol
    · have hp2 := hu2Pair hactU2
      have hp2h : kPair.1.hash.eval env = Lang.hashPair (Lang.encodeExpr argE) (Lang.encodeEnv savedEnv) := by
        simpa [Lang.mkPair] using congrArg Ptr.hash hpArgEnv
      rw [hp2h] at hp2
      rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hargE, hsaved⟩ | hcol
      · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]
        simp only [weightedSumStepOut_cons_zero]
        rw [weightedSumStepOut_cons_one _ _ (by simp)]
        refine Or.inr ⟨⟨.expr argE, savedEnv, .func v k'⟩, rfl, ?_⟩
        refine ⟨Or.inl (by simp), ?_⟩
        simp only [evalShape_stepOut, evalShape_ptr, Lin.eval_zero, Lin.eval_const, zero_ne_one,
          ↓reduceIte, hh1, hh1A, hh1A0, hh1B, hh1B0, hfr0, h1', h6,
          Lang.encodeControl, Lang.encodeCont, Lang.hashPair]
        exact ⟨hargE, hsaved, by rw [show (⟨vPtr.tag.eval env, vPtr.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeVal v from hv, hk']⟩
      · exact Or.inl (HasLane1Collision.of_two hu2PairMem (hstQs _ (by simp [stateQueries, contQueries])) hcol)
    · exact Or.inl (HasLane1Collision.of_two hkPairMem (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | func fnVal k' =>
    apply liftSame
    have htag : cont.tag.eval env = Tag.funcCont := by simpa [Lang.encodeCont] using hcontTag
    have h0 : isOutermost.eval env = 0 := by simp [hisOutermost, htag, tag_ne_of_toNat_ne]
    have h1' : isArgCont.eval env = 0 := by simp [hisArgCont, htag, tag_ne_of_toNat_ne]
    have h2' : isFuncCont.eval env = 1 := by simp [hisFuncCont, htag]
    have h3 : isLetCont.eval env = 0 := by simp [hisLetCont, htag, tag_ne_of_toNat_ne]
    have h4 : isIfCont.eval env = 0 := by simp [hisIfCont, htag, tag_ne_of_toNat_ne]
    have h5 : isUnopCont.eval env = 0 := by simp [hisUnopCont, htag, tag_ne_of_toNat_ne]
    have h6 : isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, htag, tag_ne_of_toNat_ne]
    have h7 : isBinop2Cont.eval env = 0 := by simp [hisBinop2Cont, htag, tag_ne_of_toNat_ne]
    have hk : knownCont.eval env = 1 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    have hactU1 : activeUnconsCont.eval env = 1 := by simp [hactiveUnconsCont, hact, hk, h0]
    have hp1 := hkPair hactU1
    rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hfnEq, hk'⟩ | hcol
    · have hfnTag : kPair.1.tag.eval env = (Lang.encodeVal fnVal).tag := congrArg Ptr.tag hfnEq
      have hfnHash : kPair.1.hash.eval env = (Lang.encodeVal fnVal).hash := congrArg Ptr.hash hfnEq
      rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]
      simp only [weightedSumStepOut_cons_zero]
      rw [weightedSumStepOut_cons_one _ _ (by simp)]
      cases fnVal with
      | closure body cEnv =>
        have hc1 : fnIsClos.eval env = 1 := by simp [hfnIsClos, hfnTag, Lang.encodeVal]
        have hr0 : fnIsRecClos.eval env = 0 := by simp [hfnIsRecClos, hfnTag, Lang.encodeVal, tag_closure_ne_recClosure]
        have hfc1 : funcClosOrRec.eval env = 1 := by simp [hfuncClosOrRec, h2', hc1, hr0]
        have hactU2 : activeU2.eval env = 1 := by simp [hactiveU2, hact, h1', h3, h4, h6, h7, hfc1]
        have hfr0 : funcRecClos.eval env = 0 := by simp [hfuncRecClos, hr0]
        have hcp := hu2Pair hactU2
        rw [hfnHash] at hcp; simp only [Lang.encodeVal] at hcp
        rcases hashPair_eq_imp_eq_or_collision hcp with ⟨hbody, hcenv⟩ | hcol
        · refine Or.inr ⟨⟨.expr body, v :: cEnv, k'⟩, rfl, ?_⟩
          refine ⟨by simp [hc1, hr0, IsBool], ?_⟩
          simp only [evalShape_stepOut, evalShape_ptr, Lin.eval_sub, Lin.eval_add, Lin.eval_one,
            Lin.eval_const, hc1, hr0, add_zero, sub_self, zero_ne_one, ↓reduceIte, hfnNewEnvH,
            hh1, hh1A, hh1A0, hh1B, hh1B0, hfr0, h1', h6,
            Lang.encodeControl, Lang.encodeEnv, Lang.hashPair]
          exact ⟨hbody, by rw [show (⟨vPtr.tag.eval env, vPtr.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeVal v from hv, hcenv], hk'⟩
        · exact Or.inl (HasLane1Collision.of_two hu2PairMem
            (hstQs _ (by simp [stateQueries, contQueries, valQueries])) hcol)
      | recClosure fnBody cEnv =>
        have hc0 : fnIsClos.eval env = 0 := by simp [hfnIsClos, hfnTag, Lang.encodeVal, tag_closure_ne_recClosure.symm]
        have hr1 : fnIsRecClos.eval env = 1 := by simp [hfnIsRecClos, hfnTag, Lang.encodeVal]
        have hfc1 : funcClosOrRec.eval env = 1 := by simp [hfuncClosOrRec, h2', hc0, hr1]
        have hactU2 : activeU2.eval env = 1 := by simp [hactiveU2, hact, h1', h3, h4, h6, h7, hfc1]
        have hfr1 : funcRecClos.eval env = 1 := by simp [hfuncRecClos, h2', hr1]
        have hrp := hu2Pair hactU2
        rw [hfnHash] at hrp; simp only [Lang.encodeVal] at hrp
        rcases hashPair_eq_imp_eq_or_collision hrp with ⟨hbody, hrenv⟩ | hcol
        · refine Or.inr ⟨⟨.expr fnBody, v :: .recClosure fnBody cEnv :: cEnv, k'⟩, rfl, ?_⟩
          refine ⟨by simp [hc0, hr1, IsBool], ?_⟩
          simp only [evalShape_stepOut, evalShape_ptr, Lin.eval_sub, Lin.eval_add, Lin.eval_one,
            Lin.eval_const, hc0, hr1, zero_add, sub_self, zero_ne_one, ↓reduceIte, hfnNewEnvH,
            hh2, hh2A, hh2B, hh1, hh1A, hh1A0, hh1B, hh1B0, hfr1, h1', h6,
            Lang.encodeControl, Lang.encodeEnv, Lang.hashPair]
          refine ⟨hbody, ?_, hk'⟩
          rw [show (⟨vPtr.tag.eval env, vPtr.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeVal v from hv,
            hfnEq, hrenv]
        · exact Or.inl (HasLane1Collision.of_two hu2PairMem
            (hstQs _ (by simp [stateQueries, contQueries, valQueries])) hcol)
      | nil | cons _ _ | sym _ | num _ | u64 _ | comm _ =>
        have hc0 : fnIsClos.eval env = 0 := by
          rw [hfnIsClos, hfnTag]; simp [tag_ne_of_toNat_ne, Lang.encodeVal, nilPtr]
        have hr0 : fnIsRecClos.eval env = 0 := by
          rw [hfnIsRecClos, hfnTag]; simp [tag_ne_of_toNat_ne, Lang.encodeVal, nilPtr]
        refine Or.inr ⟨Lang.State.errorState, rfl, ?_⟩
        simp [stepOutMatchesState, hc0, hr0, IsBool]
    · exact Or.inl (HasLane1Collision.of_two hkPairMem (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | let_ body savedEnv k' =>
    apply liftSame
    have htag : cont.tag.eval env = Tag.letCont := by simpa [Lang.encodeCont] using hcontTag
    have h0 : isOutermost.eval env = 0 := by simp [hisOutermost, htag, tag_ne_of_toNat_ne]
    have h1' : isArgCont.eval env = 0 := by simp [hisArgCont, htag, tag_ne_of_toNat_ne]
    have h2' : isFuncCont.eval env = 0 := by simp [hisFuncCont, htag, tag_ne_of_toNat_ne]
    have h3 : isLetCont.eval env = 1 := by simp [hisLetCont, htag]
    have h4 : isIfCont.eval env = 0 := by simp [hisIfCont, htag, tag_ne_of_toNat_ne]
    have h5 : isUnopCont.eval env = 0 := by simp [hisUnopCont, htag, tag_ne_of_toNat_ne]
    have h6 : isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, htag, tag_ne_of_toNat_ne]
    have h7 : isBinop2Cont.eval env = 0 := by simp [hisBinop2Cont, htag, tag_ne_of_toNat_ne]
    have hk : knownCont.eval env = 1 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    have hactU1 : activeUnconsCont.eval env = 1 := by simp [hactiveUnconsCont, hact, hk, h0]
    have hfc0 : funcClosOrRec.eval env = 0 := by simp [hfuncClosOrRec, h2']
    have hactU2 : activeU2.eval env = 1 := by simp [hactiveU2, hact, h1', h3, h4, h6, h7, hfc0]
    have hfr0 : funcRecClos.eval env = 0 := by simp [hfuncRecClos, h2']
    have hp1 := hkPair hactU1
    rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hpBodyEnv, hk'⟩ | hcol
    · have hp2 := hu2Pair hactU2
      have hp2h : kPair.1.hash.eval env = Lang.hashPair (Lang.encodeExpr body) (Lang.encodeEnv savedEnv) := by
        simpa [Lang.mkPair] using congrArg Ptr.hash hpBodyEnv
      rw [hp2h] at hp2
      rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hbody, hsaved⟩ | hcol
      · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]
        simp only [weightedSumStepOut_cons_zero]
        rw [weightedSumStepOut_cons_one _ _ (by simp)]
        refine Or.inr ⟨⟨.expr body, v :: savedEnv, k'⟩, rfl, ?_⟩
        refine ⟨Or.inl (by simp), ?_⟩
        simp only [evalShape_stepOut, evalShape_ptr, Lin.eval_zero, Lin.eval_const, zero_ne_one,
          ↓reduceIte, hh1, hh1A, hh1A0, hh1B, hh1B0, hfr0, h1', h6,
          Lang.encodeControl, Lang.encodeEnv, Lang.hashPair]
        exact ⟨hbody, by rw [show (⟨vPtr.tag.eval env, vPtr.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeVal v from hv, hsaved], hk'⟩
      · exact Or.inl (HasLane1Collision.of_two hu2PairMem (hstQs _ (by simp [stateQueries, contQueries])) hcol)
    · exact Or.inl (HasLane1Collision.of_two hkPairMem (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | if_ thenE elseE savedEnv k' =>
    apply liftSame
    have htag : cont.tag.eval env = Tag.ifCont := by simpa [Lang.encodeCont] using hcontTag
    have h0 : isOutermost.eval env = 0 := by simp [hisOutermost, htag, tag_ne_of_toNat_ne]
    have h1' : isArgCont.eval env = 0 := by simp [hisArgCont, htag, tag_ne_of_toNat_ne]
    have h2' : isFuncCont.eval env = 0 := by simp [hisFuncCont, htag, tag_ne_of_toNat_ne]
    have h3 : isLetCont.eval env = 0 := by simp [hisLetCont, htag, tag_ne_of_toNat_ne]
    have h4 : isIfCont.eval env = 1 := by simp [hisIfCont, htag]
    have h5 : isUnopCont.eval env = 0 := by simp [hisUnopCont, htag, tag_ne_of_toNat_ne]
    have h6 : isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, htag, tag_ne_of_toNat_ne]
    have h7 : isBinop2Cont.eval env = 0 := by simp [hisBinop2Cont, htag, tag_ne_of_toNat_ne]
    have hk : knownCont.eval env = 1 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    have hactU1 : activeUnconsCont.eval env = 1 := by simp [hactiveUnconsCont, hact, hk, h0]
    have hfc0 : funcClosOrRec.eval env = 0 := by simp [hfuncClosOrRec, h2']
    have hactU2 : activeU2.eval env = 1 := by simp [hactiveU2, hact, h1', h3, h4, h6, h7, hfc0]
    have hactU3 : activeU3.eval env = 1 := by simp [hactiveU3, hact, h4, h6]
    have hp1 := hkPair hactU1
    rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hpBEnv, hk'⟩ | hcol
    · have hp2 := hu2Pair hactU2
      have hp2h : kPair.1.hash.eval env =
          Lang.hashPair (Lang.mkPair (Lang.encodeExpr thenE) (Lang.encodeExpr elseE))
            (Lang.encodeEnv savedEnv) := by
        simpa [Lang.mkPair] using congrArg Ptr.hash hpBEnv
      rw [hp2h] at hp2
      rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hpBr, hsaved⟩ | hcol
      · have hp3 := hu3Pair hactU3
        have hu3h : u3Target.hash.eval env = u2Pair.1.hash.eval env := by
          have := congrArg Ptr.hash hu3Target; simpa [h6] using this
        have hp3h : u3Target.hash.eval env =
            Lang.hashPair (Lang.encodeExpr thenE) (Lang.encodeExpr elseE) := by
          rw [hu3h]; simpa [Lang.mkPair] using congrArg Ptr.hash hpBr
        rw [hp3h] at hp3
        rcases hashPair_eq_imp_eq_or_collision hp3 with ⟨hthen, helse⟩ | hcol
        · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]
          simp only [weightedSumStepOut_cons_zero]
          rw [weightedSumStepOut_cons_one _ _ (by simp)]
          by_cases hvnil : v = .nil
          · subst hvnil
            have hn1 : vIsNil.eval env = 1 := by simp [hvIsNil, hvTag, Lang.encodeVal, nilPtr]
            refine Or.inr ⟨⟨.expr elseE, savedEnv, k'⟩, by simp [Lang.CEK.step?], ?_⟩
            refine ⟨Or.inl (by simp), ?_⟩
            simp only [evalShape_stepOut, evalShape_ptr, Lin.eval_zero, zero_ne_one, ↓reduceIte,
              hbranch, hn1, Lang.encodeControl]
            exact ⟨helse, hsaved, hk'⟩
          · have htagNe : (Lang.encodeVal v).tag ≠ Tag.nil := fun h => hvnil ((val_tag_eq_nil_iff v).mp h)
            have hn0 : vIsNil.eval env = 0 := by simp [hvIsNil, hvTag, htagNe]
            have hbeq : (v == .nil) = false := beq_false_of_ne hvnil
            refine Or.inr ⟨⟨.expr thenE, savedEnv, k'⟩, by simp [Lang.CEK.step?, hbeq], ?_⟩
            refine ⟨Or.inl (by simp), ?_⟩
            simp only [evalShape_stepOut, evalShape_ptr, Lin.eval_zero, zero_ne_one, ↓reduceIte,
              hbranch, hn0, Lang.encodeControl]
            exact ⟨hthen, hsaved, hk'⟩
        · exact Or.inl (HasLane1Collision.of_two hu3PairMem (hstQs _ (by simp [stateQueries, contQueries])) hcol)
      · exact Or.inl (HasLane1Collision.of_two hu2PairMem (hstQs _ (by simp [stateQueries, contQueries])) hcol)
    · exact Or.inl (HasLane1Collision.of_two hkPairMem (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | unop op k' =>
    have htag : cont.tag.eval env = Tag.unopCont := by simpa [Lang.encodeCont] using hcontTag
    have h0 : isOutermost.eval env = 0 := by simp [hisOutermost, htag, tag_ne_of_toNat_ne]
    have h1' : isArgCont.eval env = 0 := by simp [hisArgCont, htag, tag_ne_of_toNat_ne]
    have h2' : isFuncCont.eval env = 0 := by simp [hisFuncCont, htag, tag_ne_of_toNat_ne]
    have h3 : isLetCont.eval env = 0 := by simp [hisLetCont, htag, tag_ne_of_toNat_ne]
    have h4 : isIfCont.eval env = 0 := by simp [hisIfCont, htag, tag_ne_of_toNat_ne]
    have h5 : isUnopCont.eval env = 1 := by simp [hisUnopCont, htag]
    have h6 : isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, htag, tag_ne_of_toNat_ne]
    have h7 : isBinop2Cont.eval env = 0 := by simp [hisBinop2Cont, htag, tag_ne_of_toNat_ne]
    have hk : knownCont.eval env = 1 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    have hactU1 : activeUnconsCont.eval env = 1 := by simp [hactiveUnconsCont, hact, hk, h0]
    have hact1 : activeUnop.eval env = 1 := by simp [hactiveUnop, hact, h5]
    have hp1 := hkPair hactU1
    rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hopEq, hk'⟩ | hcol
    · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]
      simp only [weightedSumStepOut_cons_zero]
      rw [weightedSumStepOut_cons_one _ _ (by simp)]
      have hrel := stepOp1_sound proj mOp1 env activeUnop kPair.1 vPtr op v hact1 hopEq hv hcOp1
      dsimp only at hrel
      change StepOp1SoundRel
        (valQueries v ++ circuitPoseidonQueries env ((stepOp1 proj activeUnop kPair.1 vPtr).ops mOp1))
        op v (evalShape (In := Ptr) env op1Res.1.1)
        (op1Res.1.2.eval env) (op1Res.2.eval env) at hrel
      have hop1Sub : ∀ q ∈ valQueries v ++
          circuitPoseidonQueries env ((stepOp1 proj activeUnop kPair.1 vPtr).ops mOp1), q ∈ qs := by
        intro q hq
        rcases List.mem_append.mp hq with hq1 | hq2
        · exact hstQs _ (by simp [stateQueries, controlQueries, exprQueries, hq1])
        · exact hqsOp1 _ hq2
      have finishOk : ∀ v' : Lang.Val, Lang.evalOp1 co op v = .ok v' →
          op1Res.1.2.eval env = 0 ∧ evalShape (In := Ptr) env op1Res.1.1 = Lang.encodeVal v' →
          HasLane1Collision qs ∨
            ∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, .unop op k'⟩ = some st' ∧
              stepOutMatchesState
                (evalShape (In := StepOut) env ⟨op1Res.1.1, envPtr, kPair.2, op1Res.1.2⟩) st' := by
        intro v' hop ⟨he0, hr⟩
        refine Or.inr ⟨⟨.expr (.val v'), sEnv, k'⟩, by simp [Lang.CEK.step?, hop], ?_⟩
        refine ⟨Or.inl he0, ?_⟩
        simp only [evalShape_stepOut, he0, zero_ne_one, ↓reduceIte, Lang.encodeControl, Lang.encodeExpr]
        exact ⟨hr, henv, hk'⟩
      have finishErr : Lang.evalOp1 co op v = .typeError → op1Res.1.2.eval env = 1 →
          HasLane1Collision qs ∨
            ∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, .unop op k'⟩ = some st' ∧
              stepOutMatchesState
                (evalShape (In := StepOut) env ⟨op1Res.1.1, envPtr, kPair.2, op1Res.1.2⟩) st' := by
        intro hop he1
        refine Or.inr ⟨Lang.State.errorState, by simp [Lang.CEK.step?, hop], ?_⟩
        simp [stepOutMatchesState, he1, IsBool]
      cases op with
      | car =>
        apply liftSame
        cases v with
        | cons a d =>
          rcases hrel with hcol | hok
          · exact Or.inl (hcol.mono hop1Sub)
          · exact finishOk a rfl hok
        | nil => exact finishOk .nil rfl hrel
        | _ => exact finishErr rfl hrel
      | cdr =>
        apply liftSame
        cases v with
        | cons a d =>
          rcases hrel with hcol | hok
          · exact Or.inl (hcol.mono hop1Sub)
          · exact finishOk d rfl hok
        | nil => exact finishOk .nil rfl hrel
        | _ => exact finishErr rfl hrel
      | atom =>
        apply liftSame
        cases v with
        | cons _ _ => exact finishOk .nil rfl hrel
        | _ => exact finishOk (.sym "t") rfl hrel
      | commit =>
        exact liftSame (finishOk (.comm (Lang.commitHash 0 v)) rfl hrel)
      | open_ =>
        cases v with
        | comm d | num d =>
          obtain ⟨he0, ⟨sec, hcomm, hcommMem⟩, hvt, hnc, hsec0⟩ := hrel
          cases hco : co d with
          | some p' =>
            rcases p' with ⟨s', v'⟩
            apply liftSame
            have hvalid := hCoWF.1 d s' v' hco
            have heqH : Lang.poseidonCommHash sec (evalShape (In := Ptr) env op1Res.1.1) =
                Lang.poseidonCommHash s' (Lang.encodeVal v') := hcomm.trans hvalid.symm
            rcases poseidonCommHash_eq_imp_eq_or_collision heqH with ⟨_, hp⟩ | hcol
            · exact finishOk v' (by simp [Lang.evalOp1, hco]) ⟨he0, hp⟩
            · exact Or.inl (HasLane1Collision.of_two (hop1Sub _ hcommMem)
                (horQs _ (by simp [oracleStepQueries, hco])) hcol)
          | none =>
            refine Or.inr (Or.inr ⟨he0, fun hPool => ?_⟩)
            have hu64B : (evalShape (In := Ptr) env op1Res.1.1).tag = Tag.u64 →
                (evalShape (In := Ptr) env op1Res.1.1).hash.toNat < 2 ^ 64 := by
              intro hu
              have hu' : op1Res.1.1.tag.eval env = Tag.u64 := hu
              simpa only [evalShape_stepOut, evalShape_ptr, hu', ↓reduceIte, hsec0, add_zero] using hPool
            have hwfP : Ptr.WellFormedVal (evalShape (In := Ptr) env op1Res.1.1) :=
              ⟨hvt, hnc, hu64B⟩
            rcases wellFormedVal_decodes_or_undecodedCompound hwfP with
              ⟨v', hwfV', hssV', hvEq⟩ | hundec
            · let co' := CommOracle.extendAt co d sec v'
              have hext : LurkProofs.Lang.OracleExtends co co' :=
                CommOracle.extendAt_extends hco
              have hCoWF' : CommOracle.WellFormed co' :=
                CommOracle.extendAt_wellFormed hCoWF hwfV' hssV'
                  (by unfold Lang.commitHash; rw [hvEq]; exact hcomm)
              have hco' : co' d = some (sec, v') := by simp [co', CommOracle.extendAt]
              refine Or.inl ⟨co', ⟨.expr (.val v'), sEnv, k'⟩, hext, hCoWF',
                by simp [Lang.CEK.step?, Lang.evalOp1, hco'], ?_⟩
              refine ⟨Or.inl he0, ?_⟩
              simp only [evalShape_stepOut, he0, zero_ne_one, ↓reduceIte, Lang.encodeControl,
                Lang.encodeExpr]
              exact ⟨hvEq.symm, henv, hk'⟩
            · exact Or.inr ⟨hco, sec, evalShape (In := Ptr) env op1Res.1.1, hcomm, hwfP, hundec⟩
        | _ => exact liftSame (finishErr rfl hrel)
      | secret =>
        cases v with
        | comm d | num d =>
          obtain ⟨he0, sec, payload, hcomm, hcommMem, hres, hvt, hnc, hsecEq⟩ := hrel
          cases hco : co d with
          | some p' =>
            rcases p' with ⟨s', v'⟩
            apply liftSame
            have hvalid := hCoWF.1 d s' v' hco
            have heqH : Lang.poseidonCommHash sec payload =
                Lang.poseidonCommHash s' (Lang.encodeVal v') := hcomm.trans hvalid.symm
            rcases poseidonCommHash_eq_imp_eq_or_collision heqH with ⟨hsec, _⟩ | hcol
            · exact finishOk (.num s') (by simp [Lang.evalOp1, hco]) ⟨he0, by rw [hres, hsec]; rfl⟩
            · exact Or.inl (HasLane1Collision.of_two (hop1Sub _ hcommMem)
                (horQs _ (by simp [oracleStepQueries, hco])) hcol)
          | none =>
            refine Or.inr (Or.inr ⟨he0, fun hPool => ?_⟩)
            have hctrlTag : op1Res.1.1.tag.eval env = Tag.num :=
              congrArg Ptr.tag hres
            have hu64B : payload.tag = Tag.u64 → payload.hash.toNat < 2 ^ 64 := by
              intro hu
              have hne : Tag.num ≠ Tag.u64 := by decide
              simpa only [evalShape_stepOut, evalShape_ptr, hctrlTag, hne, ↓reduceIte,
                hsecEq, hu, zero_add] using hPool
            have hwfP : Ptr.WellFormedVal payload := ⟨hvt, hnc, hu64B⟩
            rcases wellFormedVal_decodes_or_undecodedCompound hwfP with
              ⟨v', hwfV', hssV', hvEq⟩ | hundec
            · let co' := CommOracle.extendAt co d sec v'
              have hext : LurkProofs.Lang.OracleExtends co co' :=
                CommOracle.extendAt_extends hco
              have hCoWF' : CommOracle.WellFormed co' :=
                CommOracle.extendAt_wellFormed hCoWF hwfV' hssV'
                  (by unfold Lang.commitHash; rw [hvEq]; exact hcomm)
              have hco' : co' d = some (sec, v') := by simp [co', CommOracle.extendAt]
              refine Or.inl ⟨co', ⟨.expr (.val (.num sec)), sEnv, k'⟩, hext, hCoWF',
                by simp [Lang.CEK.step?, Lang.evalOp1, hco'], ?_⟩
              refine ⟨Or.inl he0, ?_⟩
              simp only [evalShape_stepOut, he0, zero_ne_one, ↓reduceIte, Lang.encodeControl,
                Lang.encodeExpr, Lang.encodeVal]
              exact ⟨hres, henv, hk'⟩
            · exact Or.inr ⟨hco, sec, payload, hcomm, hwfP, hundec⟩
        | _ => exact liftSame (finishErr rfl hrel)
      | num =>
        apply liftSame
        cases v <;> first | exact finishOk _ rfl hrel | exact finishErr rfl hrel
      | u64 =>
        apply liftSame
        cases v <;> first | exact finishOk _ rfl hrel | exact finishErr rfl hrel
      | comm =>
        apply liftSame
        cases v <;> first | exact finishOk _ rfl hrel | exact finishErr rfl hrel
    · exact Or.inl (HasLane1Collision.of_two hkPairMem (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | binop1 op a2 savedEnv k' =>
    apply liftSame
    have htag : cont.tag.eval env = Tag.binop1Cont := by simpa [Lang.encodeCont] using hcontTag
    have h0 : isOutermost.eval env = 0 := by simp [hisOutermost, htag, tag_ne_of_toNat_ne]
    have h1' : isArgCont.eval env = 0 := by simp [hisArgCont, htag, tag_ne_of_toNat_ne]
    have h2' : isFuncCont.eval env = 0 := by simp [hisFuncCont, htag, tag_ne_of_toNat_ne]
    have h3 : isLetCont.eval env = 0 := by simp [hisLetCont, htag, tag_ne_of_toNat_ne]
    have h4 : isIfCont.eval env = 0 := by simp [hisIfCont, htag, tag_ne_of_toNat_ne]
    have h5 : isUnopCont.eval env = 0 := by simp [hisUnopCont, htag, tag_ne_of_toNat_ne]
    have h6 : isBinop1Cont.eval env = 1 := by simp [hisBinop1Cont, htag]
    have h7 : isBinop2Cont.eval env = 0 := by simp [hisBinop2Cont, htag, tag_ne_of_toNat_ne]
    have hk : knownCont.eval env = 1 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    have hactU1 : activeUnconsCont.eval env = 1 := by simp [hactiveUnconsCont, hact, hk, h0]
    have hfc0 : funcClosOrRec.eval env = 0 := by simp [hfuncClosOrRec, h2']
    have hactU2 : activeU2.eval env = 1 := by simp [hactiveU2, hact, h1', h3, h4, h6, h7, hfc0]
    have hactU3 : activeU3.eval env = 1 := by simp [hactiveU3, hact, h4, h6]
    have hp1 := hkPair hactU1
    rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hpOpA2, hpEnvK⟩ | hcol
    · have hp2 := hu2Pair hactU2
      have hp2h : kPair.1.hash.eval env = Lang.hashPair (op2Ptr op) (Lang.encodeExpr a2) := by
        simpa [Lang.mkPair] using congrArg Ptr.hash hpOpA2
      rw [hp2h] at hp2
      rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hopEq, ha2⟩ | hcol
      · have hp3 := hu3Pair hactU3
        have hu3h : u3Target.hash.eval env = kPair.2.hash.eval env := by
          have := congrArg Ptr.hash hu3Target; simpa [h6] using this
        have hp3h : u3Target.hash.eval env = Lang.hashPair (Lang.encodeEnv savedEnv) (Lang.encodeCont k') := by
          rw [hu3h]; simpa [Lang.mkPair] using congrArg Ptr.hash hpEnvK
        rw [hp3h] at hp3
        rcases hashPair_eq_imp_eq_or_collision hp3 with ⟨hsaved, hk'⟩ | hcol
        · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]
          simp only [weightedSumStepOut_cons_zero]
          rw [weightedSumStepOut_cons_one _ _ (by simp)]
          refine Or.inr ⟨⟨.expr a2, savedEnv, .binop2 op v k'⟩, rfl, ?_⟩
          refine ⟨Or.inl (by simp), ?_⟩
          simp only [evalShape_stepOut, evalShape_ptr, Lin.eval_zero, Lin.eval_const, zero_ne_one,
            ↓reduceIte, hh2, hh2A, hh2B, hh1, hh1A, hh1B, h6,
            Lang.encodeControl, Lang.encodeCont, Lang.mkPair, Lang.hashPair]
          refine ⟨ha2, hsaved, ?_⟩
          rw [hopEq, show (⟨vPtr.tag.eval env, vPtr.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeVal v from hv, hk']
        · exact Or.inl (HasLane1Collision.of_two hu3PairMem (hstQs _ (by simp [stateQueries, contQueries])) hcol)
      · exact Or.inl (HasLane1Collision.of_two hu2PairMem (hstQs _ (by simp [stateQueries, contQueries])) hcol)
    · exact Or.inl (HasLane1Collision.of_two hkPairMem (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | binop2 op v1 k' =>
    apply liftSame
    have htag : cont.tag.eval env = Tag.binop2Cont := by simpa [Lang.encodeCont] using hcontTag
    have h0 : isOutermost.eval env = 0 := by simp [hisOutermost, htag, tag_ne_of_toNat_ne]
    have h1' : isArgCont.eval env = 0 := by simp [hisArgCont, htag, tag_ne_of_toNat_ne]
    have h2' : isFuncCont.eval env = 0 := by simp [hisFuncCont, htag, tag_ne_of_toNat_ne]
    have h3 : isLetCont.eval env = 0 := by simp [hisLetCont, htag, tag_ne_of_toNat_ne]
    have h4 : isIfCont.eval env = 0 := by simp [hisIfCont, htag, tag_ne_of_toNat_ne]
    have h5 : isUnopCont.eval env = 0 := by simp [hisUnopCont, htag, tag_ne_of_toNat_ne]
    have h6 : isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, htag, tag_ne_of_toNat_ne]
    have h7 : isBinop2Cont.eval env = 1 := by simp [hisBinop2Cont, htag]
    have hk : knownCont.eval env = 1 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    have hactU1 : activeUnconsCont.eval env = 1 := by simp [hactiveUnconsCont, hact, hk, h0]
    have hfc0 : funcClosOrRec.eval env = 0 := by simp [hfuncClosOrRec, h2']
    have hactU2 : activeU2.eval env = 1 := by simp [hactiveU2, hact, h1', h3, h4, h6, h7, hfc0]
    have hact1 : activeB2.eval env = 1 := by simp [hactiveB2, hact, h7]
    have hp1 := hkPair hactU1
    rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hpOpV1, hk'⟩ | hcol
    · have hp2 := hu2Pair hactU2
      have hp2h : kPair.1.hash.eval env = Lang.hashPair (op2Ptr op) (Lang.encodeVal v1) := by
        simpa [Lang.mkPair] using congrArg Ptr.hash hpOpV1
      rw [hp2h] at hp2
      rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hopEq, hv1⟩ | hcol
      · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]
        simp only [weightedSumStepOut_cons_zero]
        rw [weightedSumStepOut_cons_one _ _ (by simp)]
        have hrel := stepOp2_sound mOp2 env activeB2 u2Pair.1 u2Pair.2 vPtr op v1 v
          hwf.2.2.1 hwf.1 hss.2.2.1 hss.1 hact1 hopEq hv1 hv hcOp2
        dsimp only at hrel
        cases hop : Lang.evalOp2 op v1 v with
        | ok v' =>
          rw [hop] at hrel
          rcases hrel with ⟨he0, hr⟩ | hcol
          · have he0' : op2Res.2.eval env = 0 := he0
            have hr' : evalShape (In := Ptr) env op2Res.1 = Lang.encodeVal v' := hr
            refine Or.inr ⟨⟨.expr (.val v'), sEnv, k'⟩, by simp [Lang.CEK.step?, hop], ?_⟩
            refine ⟨Or.inl he0', ?_⟩
            simp only [evalShape_stepOut, he0', zero_ne_one, ↓reduceIte, Lang.encodeControl, Lang.encodeExpr]
            exact ⟨hr', henv, hk'⟩
          · exact Or.inl (hcol.mono fun q hq => hstQs _ <| by
              rcases List.mem_append.mp hq with hq1 | hq2
              · simp [stateQueries, contQueries, hq1]
              · simp [stateQueries, controlQueries, exprQueries, hq2])
        | error =>
          rw [hop] at hrel
          have hrel' : op2Res.2.eval env = 1 := hrel
          refine Or.inr ⟨Lang.State.errorState, by simp [Lang.CEK.step?, hop], ?_⟩
          simp [stepOutMatchesState, hrel', IsBool]
      · exact Or.inl (HasLane1Collision.of_two hu2PairMem (hstQs _ (by simp [stateQueries, contQueries])) hcol)
    · exact Or.inl (HasLane1Collision.of_two hkPairMem (hstQs _ (by simp [stateQueries, contQueries])) hcol)

/-- Inactive-branch completeness of `stepValCont`: whenever `active = 0`, an honest witness ALWAYS
satisfies all constraints AND sets `secU64Hash = 0`, for arbitrary inputs and any `h : H`. -/
theorem stepValCont_complete_inactive (proj : H → Store) (n : Nat) (h : H) (env : Env VestaFp)
    (active : Lin VestaFp) (vPtr envPtr cont : Ptr (Lin VestaFp))
    (hact0 : active.eval env = 0)
    (hh : Honest h env n ((stepValCont proj active vPtr envPtr cont).ops n)) :
    ConstraintsHold env ((stepValCont proj active vPtr envPtr cont).ops n) ∧
      ((stepValCont proj active vPtr envPtr cont).output n).2.eval env = 0 := by
  dsimp only [stepValCont] at hh ⊢
  simp only [honest_scope, constraintsHold_scope, output_scope] at hh ⊢
  let P : StepOut (Lin VestaFp) × Lin VestaFp → Prop := fun res => res.2.eval env = 0
  change ConstraintsHold env _ ∧ P _
  have hisEq := (isEqual_verified (F := VestaFp) (H := H)).implements
  have hAnd := boolAnd_implements (F := VestaFp) (H := H)
  have hHash := poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params
  refine bind_honest_both (P := P) (x := (cont.tag, .const Tag.outermost)) hisEq hh trivial trivial fun isOutermost _ hisOutermost hh => ?_
  refine bind_honest_both (P := P) (x := (cont.tag, .const Tag.argCont)) hisEq hh trivial trivial fun isArgCont _ hisArgCont hh => ?_
  refine bind_honest_both (P := P) (x := (cont.tag, .const Tag.funcCont)) hisEq hh trivial trivial fun isFuncCont _ hisFuncCont hh => ?_
  refine bind_honest_both (P := P) (x := (cont.tag, .const Tag.letCont)) hisEq hh trivial trivial fun isLetCont _ hisLetCont hh => ?_
  refine bind_honest_both (P := P) (x := (cont.tag, .const Tag.ifCont)) hisEq hh trivial trivial fun isIfCont _ hisIfCont hh => ?_
  refine bind_honest_both (P := P) (x := (cont.tag, .const Tag.unopCont)) hisEq hh trivial trivial fun isUnopCont _ hisUnopCont hh => ?_
  refine bind_honest_both (P := P) (x := (cont.tag, .const Tag.binop1Cont)) hisEq hh trivial trivial fun isBinop1Cont _ hisBinop1Cont hh => ?_
  refine bind_honest_both (P := P) (x := (cont.tag, .const Tag.binop2Cont)) hisEq hh trivial trivial fun isBinop2Cont _ hisBinop2Cont hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const]
    at hisOutermost hisArgCont hisFuncCont hisLetCont hisIfCont hisUnopCont hisBinop1Cont hisBinop2Cont
  have hArgB : IsBool (isArgCont.eval env) := by rw [hisArgCont]; exact isBool_ite_eq _ _
  have hFuncB : IsBool (isFuncCont.eval env) := by rw [hisFuncCont]; exact isBool_ite_eq _ _
  have hUnopB : IsBool (isUnopCont.eval env) := by rw [hisUnopCont]; exact isBool_ite_eq _ _
  have hB1B : IsBool (isBinop1Cont.eval env) := by rw [hisBinop1Cont]; exact isBool_ite_eq _ _
  have hB2B : IsBool (isBinop2Cont.eval env) := by rw [hisBinop2Cont]; exact isBool_ite_eq _ _
  refine bind_honest_both (P := P) (materialize_implements (F := VestaFp) (H := H) "knownValCont") hh
    trivial trivial fun knownCont _ hknownCont hh => ?_
  simp only [materializeSpec, evalShape_single, Lin.eval_add] at hknownCont
  -- Shared opening #1
  have hNonOutB : IsBool ((knownCont - isOutermost).eval env) := by
    simp only [Lin.eval_sub, hknownCont, hisOutermost, hisArgCont, hisFuncCont, hisLetCont,
      hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont]
    exact isBool_valCont_sub_outermost (cont.tag.eval env)
  refine bind_honest_both (P := P) (x := (active, knownCont - isOutermost)) hAnd hh
    ⟨Or.inl hact0, hNonOutB⟩ trivial fun activeUnconsCont _ hactiveUnconsCont hh => ?_
  have hu10 : activeUnconsCont.eval env = 0 := by simp [boolAndSpec, hact0] at hactiveUnconsCont; exact hactiveUnconsCont
  refine bind_honest_both (P := P) (x := (activeUnconsCont, cont.hash))
    (condUnconsHash_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hh
    trivial (Or.inl hu10) fun kPair _ _ hh => ?_
  -- Function tag checks
  refine bind_honest_both (P := P) (x := (kPair.1.tag, .const Tag.closure)) hisEq hh trivial trivial fun fnIsClos _ hfnIsClos hh => ?_
  refine bind_honest_both (P := P) (x := (kPair.1.tag, .const Tag.recClosure)) hisEq hh trivial trivial fun fnIsRecClos _ hfnIsRecClos hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hfnIsClos hfnIsRecClos
  have hfnClosB : IsBool (fnIsClos.eval env) := by rw [hfnIsClos]; exact isBool_ite_eq _ _
  have hfnRecClosB : IsBool (fnIsRecClos.eval env) := by rw [hfnIsRecClos]; exact isBool_ite_eq _ _
  have hClosSumB : IsBool ((fnIsClos + fnIsRecClos).eval env) := by
    simp only [Lin.eval_add, hfnIsClos, hfnIsRecClos]; exact isBool_closSum _
  refine bind_honest_both (P := P) (x := (isFuncCont, fnIsClos + fnIsRecClos)) hAnd hh
    ⟨hFuncB, hClosSumB⟩ trivial fun funcClosOrRec _ hfuncClosOrRec hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_add] at hfuncClosOrRec
  -- Shared opening #2
  have hU2SelB : IsBool (((isArgCont + isLetCont + isIfCont + isBinop1Cont + isBinop2Cont) +
      funcClosOrRec).eval env) := by
    simp only [Lin.eval_add, hisArgCont, hisLetCont, hisIfCont, hisBinop1Cont, hisBinop2Cont,
      hfuncClosOrRec, hisFuncCont]
    exact isBool_valCont_pairK1_add_func (cont.tag.eval env) hClosSumB
  refine bind_honest_both (P := P)
    (x := (active, (isArgCont + isLetCont + isIfCont + isBinop1Cont + isBinop2Cont) + funcClosOrRec))
    hAnd hh ⟨Or.inl hact0, hU2SelB⟩ trivial fun activeU2 _ hactiveU2 hh => ?_
  have hu20 : activeU2.eval env = 0 := by simp [boolAndSpec, hact0] at hactiveU2; exact hactiveU2
  refine bind_honest_both (P := P) (x := (activeU2, kPair.1.hash))
    (condUnconsHash_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hh
    trivial (Or.inl hu20) fun u2Pair _ _ hh => ?_
  -- Shared opening #3
  have hU3SelB : IsBool ((isIfCont + isBinop1Cont).eval env) := by
    simp only [Lin.eval_add, hisIfCont, hisBinop1Cont]
    exact isBool_valCont_if_or_b1 (cont.tag.eval env)
  refine bind_honest_both (P := P) (x := (active, isIfCont + isBinop1Cont)) hAnd hh
    ⟨Or.inl hact0, hU3SelB⟩ trivial fun activeU3 _ hactiveU3 hh => ?_
  have hu30 : activeU3.eval env = 0 := by simp [boolAndSpec, hact0] at hactiveU3; exact hactiveU3
  refine bind_honest_both (P := P) (x := (isBinop1Cont, kPair.2, u2Pair.1))
    (selectPtr_implements (H := H)) hh hB1B trivial fun u3Target _ _ hh => ?_
  refine bind_honest_both (P := P) (x := (activeU3, u3Target.hash))
    (condUnconsHash_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hh
    trivial (Or.inl hu30) fun u3Pair _ _ hh => ?_
  -- ifCont branch
  refine bind_honest_both (P := P) (x := (vPtr.tag, .const Tag.nil)) hisEq hh trivial trivial fun vIsNil _ hvIsNil hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hvIsNil
  have hvIsNilB : IsBool (vIsNil.eval env) := by rw [hvIsNil]; exact isBool_ite_eq _ _
  refine bind_honest_both (P := P) (x := (vIsNil, u3Pair.2, u3Pair.1))
    (selectPtr_implements (H := H)) hh hvIsNilB trivial fun branch _ _ hh => ?_
  -- unopCont and binop2Cont
  refine bind_honest_both (P := P) (x := (active, isUnopCont)) hAnd hh ⟨Or.inl hact0, hUnopB⟩ trivial fun activeUnop _ hactiveUnop hh => ?_
  have hunop0 : activeUnop.eval env = 0 := by simp [boolAndSpec, hact0] at hactiveUnop; exact hactiveUnop
  refine bind_honest_both (P := P) (x := (activeUnop, kPair.1, vPtr))
    (stepOp1Ptr_implements (H := H) proj) hh (by simp [stepOp1PtrSpec, hunop0, IsBool])
    (Or.inl hunop0) fun op1Res _ hop1Post hh => ?_
  have hsec0 : op1Res.2.eval env = 0 := hop1Post.2.1 hunop0
  refine bind_honest_both (P := P) (x := (active, isBinop2Cont)) hAnd hh ⟨Or.inl hact0, hB2B⟩ trivial fun activeB2 _ hactiveB2 hh => ?_
  have hb20 : activeB2.eval env = 0 := by simp [boolAndSpec, hact0] at hactiveB2; exact hactiveB2
  refine bind_honest_both (P := P) (x := (activeB2, u2Pair.1, u2Pair.2, vPtr))
    (stepOp2Ptr_implements (H := H)) hh (by simp [stepOp2PtrSpec, stepOp2PtrPre, hb20, IsBool])
    trivial fun op2Res _ _ hh => ?_
  -- Shared hash #1
  refine bind_honest_both (P := P) (x := (isFuncCont, fnIsRecClos)) hAnd hh ⟨hFuncB, hfnRecClosB⟩ trivial fun funcRecClos _ hfuncRecClos hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hfuncRecClos
  have hFuncRecB : IsBool (funcRecClos.eval env) := by rw [hfuncRecClos]; split_ifs <;> simp [IsBool]
  refine bind_honest_both (P := P) (x := (funcRecClos, kPair.1, vPtr))
    (selectPtr_implements (H := H)) hh hFuncRecB trivial fun h1A0 _ _ hh => ?_
  refine bind_honest_both (P := P) (x := (isBinop1Cont, u2Pair.1, h1A0))
    (selectPtr_implements (H := H)) hh hB1B trivial fun h1A _ _ hh => ?_
  refine bind_honest_both (P := P) (x := (isArgCont, kPair.2, u2Pair.2))
    (selectPtr_implements (H := H)) hh hArgB trivial fun h1B0 _ _ hh => ?_
  refine bind_honest_both (P := P) (x := (isBinop1Cont, vPtr, h1B0))
    (selectPtr_implements (H := H)) hh hB1B trivial fun h1B _ _ hh => ?_
  refine bind_honest_both (P := P) (x := (h1A, h1B)) hHash hh trivial trivial fun h1 _ _ hh => ?_
  -- Shared hash #2
  refine bind_honest_both (P := P) (x := (isBinop1Cont, ⟨.const Tag.pair, h1⟩, vPtr))
    (selectPtr_implements (H := H)) hh hB1B trivial fun h2A _ _ hh => ?_
  refine bind_honest_both (P := P) (x := (isBinop1Cont, u3Pair.2, ⟨.const Tag.envCons, h1⟩))
    (selectPtr_implements (H := H)) hh hB1B trivial fun h2B _ _ hh => ?_
  refine bind_honest_both (P := P) (x := (h2A, h2B)) hHash hh trivial trivial fun h2 _ _ hh => ?_
  -- funcCont new env hash
  refine bind_honest_both (P := P) (x := (fnIsClos, h1, h2))
    (select_implements (F := VestaFp) (H := H)) hh hfnClosB trivial fun fnNewEnvH _ _ hh => ?_
  -- final caseSelectOneHotStepOut + pure (out, secU64Hash)
  refine bind_honest_both (P := P) (caseSelectOneHotStepOut_implements (H := H)) hh
    (valCont_cases_sum_one (H := H) env isOutermost isArgCont isFuncCont isLetCont isIfCont
      isUnopCont isBinop1Cont isBinop2Cont knownCont _ _ _ _ _ _ _ _ _ hknownCont)
    trivial fun _ _ _ _ => ?_
  exact ⟨by simp [Circuit.ops_pure, constraintsHold_nil], by
    dsimp only [P]; rw [Circuit.output_pure]; exact hsec0⟩

private theorem ptr_wellFormedCanon_of_isCanonicalPtr {p : Ptr VestaFp}
    (h : isCanonicalPtr p = true) : Ptr.WellFormedCanon p := by
  unfold isCanonicalPtr at h
  refine ⟨?_, ?_⟩
  · intro hnil
    simpa [hnil] using h
  · intro hu64
    have hne : (Tag.u64 == Tag.nil) = false := by decide
    simpa [hu64, hne] using h

private theorem ptr_wellFormedCanon_of_checkWellFormedValPtr {what : String} {p q : Ptr VestaFp}
    (h : checkWellFormedValPtr what p = .ok q) : q = p ∧ Ptr.WellFormedCanon p := by
  unfold checkWellFormedValPtr isWellFormedValPtr at h
  split at h
  · cases h
    exact ⟨rfl, ptr_wellFormedCanon_of_isCanonicalPtr (Bool.and_eq_true_iff.mp ‹_›).2⟩
  · cases h

private theorem ptr_wellFormedCanon_of_ne {p : Ptr VestaFp}
    (h1 : p.tag ≠ Tag.nil) (h2 : p.tag ≠ Tag.u64) : Ptr.WellFormedCanon p :=
  ⟨fun h => absurd h h1, fun h => absurd h h2⟩

private theorem evalPtrOp1_res_wellFormedCanon (store : Store) (opPtr vPtr res' : Ptr VestaFp)
    (s' : Store) (hv : Ptr.WellFormedVal vPtr)
    (h : evalPtrOp1 store opPtr vPtr = .ok (some (res', s'))) :
    Ptr.WellFormedCanon res' := by
  have hnilNeU64 : Tag.nil ≠ Tag.u64 := by decide
  have hnilWF : Ptr.WellFormedCanon nilPtr := ⟨fun _ => rfl, fun h' => absurd h' hnilNeU64⟩
  have htWF : Ptr.WellFormedCanon tPtr :=
    ptr_wellFormedCanon_of_ne (by show Tag.sym ≠ Tag.nil; decide) (by show Tag.sym ≠ Tag.u64; decide)
  unfold evalPtrOp1 at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; exact hnilWF
      · split at h
        · cases hget : unpair store "car" vPtr with
          | error e => simp [hget, bind, Except.bind] at h
          | ok ab =>
            simp only [hget, bind, Except.bind] at h
            cases hchk : checkWellFormedValPtr "car" ab.1 with
            | error e => simp [hchk] at h
            | ok a =>
              simp only [hchk] at h
              cases h
              obtain ⟨rfl, hwf⟩ := ptr_wellFormedCanon_of_checkWellFormedValPtr hchk
              exact hwf
        · cases h
    · split at h
      · cases h; exact hnilWF
      · split at h
        · cases hget : unpair store "cdr" vPtr with
          | error e => simp [hget, bind, Except.bind] at h
          | ok ab =>
            simp only [hget, bind, Except.bind] at h
            cases hchk : checkWellFormedValPtr "cdr" ab.2 with
            | error e => simp [hchk] at h
            | ok b =>
              simp only [hchk] at h
              cases h
              obtain ⟨rfl, hwf⟩ := ptr_wellFormedCanon_of_checkWellFormedValPtr hchk
              exact hwf
        · cases h
    · split at h
      · cases h; exact hnilWF
      · cases h; exact htWF
    · cases h
      exact ptr_wellFormedCanon_of_ne (by show Tag.comm ≠ Tag.nil; decide) (by show Tag.comm ≠ Tag.u64; decide)
    · split at h
      · cases hget : openComm store vPtr.hash with
        | error e => simp [hget, bind, Except.bind] at h
        | ok sp =>
          simp only [hget, bind, Except.bind] at h
          cases hchk : checkWellFormedValPtr "open" sp.2 with
          | error e => simp [hchk] at h
          | ok p =>
            simp only [hchk] at h
            cases h
            obtain ⟨rfl, hwf⟩ := ptr_wellFormedCanon_of_checkWellFormedValPtr hchk
            exact hwf
      · cases h
    · split at h
      · cases hget : openComm store vPtr.hash with
        | error e => simp [hget, bind, Except.bind] at h
        | ok sp =>
          simp only [hget, bind, Except.bind] at h
          cases hchk : checkWellFormedValPtr "secret" sp.2 with
          | error e => simp [hchk] at h
          | ok p =>
            simp only [hchk] at h
            cases h
            exact ptr_wellFormedCanon_of_ne (by show Tag.num ≠ Tag.nil; decide) (by show Tag.num ≠ Tag.u64; decide)
      · cases h
    · split at h
      · cases h; exact ptr_wellFormedCanon_of_ne (by show Tag.num ≠ Tag.nil; decide) (by show Tag.num ≠ Tag.u64; decide)
      · cases h
    · split at h
      · cases h
        have hu : vPtr.tag = Tag.u64 := eq_of_beq ‹_›
        exact ⟨fun h' => absurd (hu.symm.trans h') hnilNeU64.symm, fun _ => hv.2.2 hu⟩
      · split at h
        · cases h
          refine ⟨fun h' => absurd h' hnilNeU64.symm, fun _ => ?_⟩
          have hlt : (UInt64.ofNat vPtr.hash.toNat).toNat < 2 ^ 64 := UInt64.toNat_lt _
          have hq : 2 ^ 64 < Pasta.q := by unfold Pasta.q; omega
          rw [vestaFp_ofNat_toNat_of_lt (lt_trans hlt hq)]
          exact hlt
        · cases h
    · split at h
      · cases h; exact ptr_wellFormedCanon_of_ne (by show Tag.comm ≠ Tag.nil; decide) (by show Tag.comm ≠ Tag.u64; decide)
      · cases h
    · cases h

private theorem stepOp2PtrPost_wellFormedCanon {opPtr v1 v2 res : Ptr VestaFp}
    (hpre : stepOp2PtrPre (1, opPtr, v1, v2))
    (hpost : stepOp2PtrPost (1, opPtr, v1, v2) (res, 0)) :
    Ptr.WellFormedCanon res := by
  have hnilNeU64 : Tag.nil ≠ Tag.u64 := by decide
  have hq : 2 ^ 64 < Pasta.q := by unfold Pasta.q; omega
  have hpos64 : 0 < 2 ^ 64 := Nat.pow_pos (by omega)
  have h1 := hpost.2 rfl
  have ⟨hv1b, _⟩ := hpre.2 rfl
  have hnil : Ptr.WellFormedCanon nilPtr := ⟨fun _ => rfl, fun h => absurd h hnilNeU64⟩
  have ht : Ptr.WellFormedCanon tPtr :=
    ptr_wellFormedCanon_of_ne (by show Tag.sym ≠ Tag.nil; decide) (by show Tag.sym ≠ Tag.u64; decide)
  have hbool : ∀ (c : Prop) [Decidable c], Ptr.WellFormedCanon (if c then tPtr else nilPtr) := fun c _ => by
    by_cases hc : c
    · simp only [hc, ↓reduceIte]; exact ht
    · simp only [hc, ↓reduceIte]; exact hnil
  have hmod : ∀ n : Nat, Ptr.WellFormedCanon ⟨Tag.u64, VestaFp.ofNat (n % 2 ^ 64)⟩ := fun n =>
    ⟨fun h => absurd h hnilNeU64.symm, fun _ => by
      have hlt : n % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt n hpos64
      rw [vestaFp_ofNat_toNat_of_lt (lt_trans hlt hq)]
      exact hlt⟩
  have hdiv : ∀ (h1u : v1.tag = Tag.u64),
      Ptr.WellFormedCanon ⟨Tag.u64, VestaFp.ofNat (v1.hash.toNat / v2.hash.toNat)⟩ := fun h1u =>
    ⟨fun h => absurd h hnilNeU64.symm, fun _ => by
      have hlt : v1.hash.toNat / v2.hash.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hv1b h1u)
      rw [vestaFp_ofNat_toNat_of_lt (lt_trans hlt hq)]
      exact hlt⟩
  have hrem : ∀ (h1u : v1.tag = Tag.u64),
      Ptr.WellFormedCanon ⟨Tag.u64, VestaFp.ofNat (v1.hash.toNat % v2.hash.toNat)⟩ := fun h1u =>
    ⟨fun h => absurd h hnilNeU64.symm, fun _ => by
      have hlt : v1.hash.toNat % v2.hash.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mod_le _ _) (hv1b h1u)
      rw [vestaFp_ofNat_toNat_of_lt (lt_trans hlt hq)]
      exact hlt⟩
  have hnum : ∀ x : VestaFp, Ptr.WellFormedCanon ⟨Tag.num, x⟩ := fun _ =>
    ptr_wellFormedCanon_of_ne (by show Tag.num ≠ Tag.nil; decide) (by show Tag.num ≠ Tag.u64; decide)
  have hcons : ∀ x : VestaFp, Ptr.WellFormedCanon ⟨Tag.cons, x⟩ := fun _ =>
    ptr_wellFormedCanon_of_ne (by show Tag.cons ≠ Tag.nil; decide) (by show Tag.cons ≠ Tag.u64; decide)
  have hcomm : ∀ x : VestaFp, Ptr.WellFormedCanon ⟨Tag.comm, x⟩ := fun _ =>
    ptr_wellFormedCanon_of_ne (by show Tag.comm ≠ Tag.nil; decide) (by show Tag.comm ≠ Tag.u64; decide)
  have ofIf : ∀ {P Q R : Prop} [Decidable P], (if P then Q else R) → (P ∧ Q) ∨ (¬ P ∧ R) := by
    intro P Q R _ h
    by_cases hp : P
    · exact Or.inl ⟨hp, by simpa [hp] using h⟩
    · exact Or.inr ⟨hp, by simpa [hp] using h⟩
  rcases ofIf h1 with ⟨_, h1⟩ | ⟨_, h1⟩
  · exact absurd h1 zero_ne_one
  rcases ofIf h1 with ⟨_, _, rfl⟩ | ⟨_, h1⟩
  · exact hcons _
  rcases ofIf h1 with ⟨_, h1⟩ | ⟨_, h1⟩
  · rcases ofIf h1 with ⟨_, _, rfl⟩ | ⟨_, h1⟩
    · exact hcomm _
    · exact absurd h1 zero_ne_one
  rcases ofIf h1 with ⟨_, _, rfl⟩ | ⟨_, h1⟩
  · exact hbool _
  rcases ofIf h1 with ⟨_, h1⟩ | ⟨_, h1⟩
  · rcases ofIf h1 with ⟨_, _, rfl⟩ | ⟨_, h1⟩
    · exact hbool _
    · exact absurd h1 zero_ne_one
  rcases ofIf h1 with ⟨_, h1⟩ | ⟨_, h1⟩
  · rcases ofIf h1 with ⟨_, _, rfl⟩ | ⟨_, h1⟩
    · exact hnum _
    rcases ofIf h1 with ⟨_, _, rfl⟩ | ⟨_, h1⟩
    · exact hmod _
    · exact absurd h1 zero_ne_one
  rcases ofIf h1 with ⟨_, h1⟩ | ⟨_, h1⟩
  · rcases ofIf h1 with ⟨_, _, rfl⟩ | ⟨_, h1⟩
    · exact hnum _
    rcases ofIf h1 with ⟨_, _, rfl⟩ | ⟨_, h1⟩
    · exact hmod _
    · exact absurd h1 zero_ne_one
  rcases ofIf h1 with ⟨_, h1⟩ | ⟨_, h1⟩
  · rcases ofIf h1 with ⟨_, _, rfl⟩ | ⟨_, h1⟩
    · exact hnum _
    rcases ofIf h1 with ⟨_, _, rfl⟩ | ⟨_, h1⟩
    · exact hmod _
    · exact absurd h1 zero_ne_one
  rcases ofIf h1 with ⟨_, h1⟩ | ⟨_, h1⟩
  · rcases ofIf h1 with ⟨_, _, rfl⟩ | ⟨_, h1⟩
    · exact hnum _
    rcases ofIf h1 with ⟨hu, _, rfl⟩ | ⟨_, h1⟩
    · exact hdiv hu.1
    · exact absurd h1 zero_ne_one
  rcases ofIf h1 with ⟨_, h1⟩ | ⟨_, h1⟩
  · rcases ofIf h1 with ⟨hu, _, rfl⟩ | ⟨_, h1⟩
    · exact hrem hu.1
    · exact absurd h1 zero_ne_one
  rcases ofIf h1 with ⟨_, h1⟩ | ⟨_, h1⟩
  · rcases ofIf h1 with ⟨_, _, rfl⟩ | ⟨_, h1⟩
    · exact hbool _
    · exact absurd h1 zero_ne_one
  rcases ofIf h1 with ⟨_, h1⟩ | ⟨_, h1⟩
  · rcases ofIf h1 with ⟨_, _, rfl⟩ | ⟨_, h1⟩
    · exact hbool _
    · exact absurd h1 zero_ne_one
  rcases ofIf h1 with ⟨_, h1⟩ | ⟨_, h1⟩
  · rcases ofIf h1 with ⟨_, _, rfl⟩ | ⟨_, h1⟩
    · exact hbool _
    · exact absurd h1 zero_ne_one
  rcases ofIf h1 with ⟨_, h1⟩ | ⟨_, h1⟩
  · rcases ofIf h1 with ⟨_, _, rfl⟩ | ⟨_, h1⟩
    · exact hbool _
    · exact absurd h1 zero_ne_one
  exact absurd h1 zero_ne_one

private theorem checkWellFormedValPtr_encodeVal (what : String) (v : Lang.Val) :
    checkWellFormedValPtr what (Lang.encodeVal v) = .ok (Lang.encodeVal v) := by
  have hwf := encodeVal_wellFormedVal v
  have htag : isValTag (Lang.encodeVal v).tag = true := by
    rcases (tag_toNat_lt_8_iff _).mp hwf.1 with h | h | h | h | h | h | h | h <;>
      simp [isValTag, h]
  have hcan : isCanonicalPtr (Lang.encodeVal v) = true := by
    unfold isCanonicalPtr
    split_ifs with h1 h2
    · exact beq_iff_eq.mpr (hwf.2.1 (beq_iff_eq.mp h1))
    · exact decide_eq_true (hwf.2.2 (beq_iff_eq.mp h2))
    · rfl
  simp [checkWellFormedValPtr, isWellFormedValPtr, htag, hcan]

private theorem evalPtrOp1_matches_evalOp1 (store : Store) (co : Lang.CommOracle)
    (op : Lang.Op1) (v : Lang.Val)
    (hcons : (op = .car ∨ op = .cdr) → ∀ a d, v = .cons a d →
      storeHasPair store (Lang.encodeVal a) (Lang.encodeVal d))
    (hcomm : (op = .open_ ∨ op = .secret) → ∀ d, (v = .comm d ∨ v = .num d) →
      ∃ s v', co d = some (s, v') ∧ store.comms[d]? = some (s, Lang.encodeVal v')) :
    match evalPtrOp1 store (op1Ptr op) (Lang.encodeVal v) with
    | .ok (some (res', _)) => ∃ v', Lang.evalOp1 co op v = .ok v' ∧ res' = Lang.encodeVal v'
    | .ok none => Lang.evalOp1 co op v = .typeError
    | .error _ => False := by
  cases op with
  | car =>
    have htag : (op1Ptr .car).tag = Tag.op := rfl
    have hc : (op1Ptr .car).hash.toNat = 0 := by
      simp [op1Ptr, Lang.Op1.code]; exact vestaFp_ofNat_toNat_of_lt (by decide)
    unfold evalPtrOp1
    rw [htag, hc]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | nil =>
      simp only [Lang.encodeVal, nilPtr, beq_self_eq_true, ↓reduceIte]
      exact ⟨.nil, rfl, rfl⟩
    | cons a d =>
      have hne : (Tag.cons == Tag.nil) = false := by decide
      have hp : store.pairs[Lang.hashPair (Lang.encodeVal a) (Lang.encodeVal d)]? =
          some (Lang.encodeVal a, Lang.encodeVal d) := hcons (Or.inl rfl) a d rfl
      simp only [Lang.encodeVal, hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        unpair, hp, bind, Except.bind, checkWellFormedValPtr_encodeVal]
      exact ⟨a, rfl, rfl⟩
    | sym _ | num _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      rfl
  | cdr =>
    have htag : (op1Ptr .cdr).tag = Tag.op := rfl
    have hc : (op1Ptr .cdr).hash.toNat = 1 := by
      simp [op1Ptr, Lang.Op1.code]; exact vestaFp_ofNat_toNat_of_lt (by decide)
    unfold evalPtrOp1
    rw [htag, hc]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | nil =>
      simp only [Lang.encodeVal, nilPtr, beq_self_eq_true, ↓reduceIte]
      exact ⟨.nil, rfl, rfl⟩
    | cons a d =>
      have hne : (Tag.cons == Tag.nil) = false := by decide
      have hp : store.pairs[Lang.hashPair (Lang.encodeVal a) (Lang.encodeVal d)]? =
          some (Lang.encodeVal a, Lang.encodeVal d) := hcons (Or.inr rfl) a d rfl
      simp only [Lang.encodeVal, hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        unpair, hp, bind, Except.bind, checkWellFormedValPtr_encodeVal]
      exact ⟨d, rfl, rfl⟩
    | sym _ | num _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      rfl
  | atom =>
    have htag : (op1Ptr .atom).tag = Tag.op := rfl
    have hc : (op1Ptr .atom).hash.toNat = 2 := by
      simp [op1Ptr, Lang.Op1.code]; exact vestaFp_ofNat_toNat_of_lt (by decide)
    unfold evalPtrOp1
    rw [htag, hc]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | cons _ _ =>
      simp only [Lang.encodeVal, beq_self_eq_true, ↓reduceIte]
      exact ⟨.nil, rfl, rfl⟩
    | nil =>
      have hne : (Tag.nil == Tag.cons) = false := by decide
      simp only [Lang.encodeVal, nilPtr, hne, Bool.false_eq_true, ↓reduceIte]
      exact ⟨.sym "t", rfl, rfl⟩
    | sym _ | num _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      simp only [Lang.encodeVal, nilPtr]; split_ifs
      · exact absurd ‹_› (by decide)
      · exact ⟨.sym "t", rfl, rfl⟩
  | commit =>
    have htag : (op1Ptr .commit).tag = Tag.op := rfl
    have hc : (op1Ptr .commit).hash.toNat = 3 := by
      simp [op1Ptr, Lang.Op1.code]; exact vestaFp_ofNat_toNat_of_lt (by decide)
    unfold evalPtrOp1
    rw [htag, hc]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Store.internComm]
    exact ⟨.comm (Lang.commitHash 0 v), rfl, rfl⟩
  | open_ =>
    have htag : (op1Ptr .open_).tag = Tag.op := rfl
    have hc : (op1Ptr .open_).hash.toNat = 4 := by
      simp [op1Ptr, Lang.Op1.code]; exact vestaFp_ofNat_toNat_of_lt (by decide)
    unfold evalPtrOp1
    rw [htag, hc]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | comm d =>
      obtain ⟨s, v', hco, hst⟩ := hcomm (Or.inl rfl) d (Or.inl rfl)
      simp only [Lang.encodeVal, beq_self_eq_true, Bool.true_or, ↓reduceIte,
        openComm, hst, bind, Except.bind, checkWellFormedValPtr_encodeVal]
      exact ⟨v', by simp [Lang.evalOp1, hco], rfl⟩
    | num d =>
      obtain ⟨s, v', hco, hst⟩ := hcomm (Or.inl rfl) d (Or.inr rfl)
      simp only [Lang.encodeVal, beq_self_eq_true, Bool.or_true, ↓reduceIte,
        openComm, hst, bind, Except.bind, checkWellFormedValPtr_encodeVal]
      exact ⟨v', by simp [Lang.evalOp1, hco], rfl⟩
    | nil | cons _ _ | sym _ | u64 _ | closure _ _ | recClosure _ _ =>
      rfl
  | secret =>
    have htag : (op1Ptr .secret).tag = Tag.op := rfl
    have hc : (op1Ptr .secret).hash.toNat = 5 := by
      simp [op1Ptr, Lang.Op1.code]; exact vestaFp_ofNat_toNat_of_lt (by decide)
    unfold evalPtrOp1
    rw [htag, hc]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | comm d =>
      obtain ⟨s, v', hco, hst⟩ := hcomm (Or.inr rfl) d (Or.inl rfl)
      simp only [Lang.encodeVal, beq_self_eq_true, Bool.true_or, ↓reduceIte,
        openComm, hst, bind, Except.bind, checkWellFormedValPtr_encodeVal]
      exact ⟨.num s, by simp [Lang.evalOp1, hco], rfl⟩
    | num d =>
      obtain ⟨s, v', hco, hst⟩ := hcomm (Or.inr rfl) d (Or.inr rfl)
      simp only [Lang.encodeVal, beq_self_eq_true, Bool.or_true, ↓reduceIte,
        openComm, hst, bind, Except.bind, checkWellFormedValPtr_encodeVal]
      exact ⟨.num s, by simp [Lang.evalOp1, hco], rfl⟩
    | nil | cons _ _ | sym _ | u64 _ | closure _ _ | recClosure _ _ =>
      rfl
  | num =>
    have htag : (op1Ptr .num).tag = Tag.op := rfl
    have hc : (op1Ptr .num).hash.toNat = 6 := by
      simp [op1Ptr, Lang.Op1.code]; exact vestaFp_ofNat_toNat_of_lt (by decide)
    unfold evalPtrOp1
    rw [htag, hc]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | num n =>
      simp only [Lang.encodeVal, beq_self_eq_true, Bool.true_or, ↓reduceIte]
      exact ⟨.num n, rfl, rfl⟩
    | u64 u =>
      simp only [Lang.encodeVal, beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte]
      exact ⟨.num (VestaFp.ofNat u.toNat), rfl, rfl⟩
    | comm d =>
      simp only [Lang.encodeVal, beq_self_eq_true, Bool.or_true, ↓reduceIte]
      exact ⟨.num d, rfl, rfl⟩
    | nil | cons _ _ | sym _ | closure _ _ | recClosure _ _ =>
      rfl
  | u64 =>
    have htag : (op1Ptr .u64).tag = Tag.op := rfl
    have hc : (op1Ptr .u64).hash.toNat = 7 := by
      simp [op1Ptr, Lang.Op1.code]; exact vestaFp_ofNat_toNat_of_lt (by decide)
    unfold evalPtrOp1
    rw [htag, hc]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | u64 u =>
      simp only [Lang.encodeVal, beq_self_eq_true, ↓reduceIte]
      exact ⟨.u64 u, rfl, rfl⟩
    | num n =>
      have hne : (Tag.num == Tag.u64) = false := by decide
      simp only [Lang.encodeVal, hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      exact ⟨.u64 (UInt64.ofNat n.toNat), rfl, rfl⟩
    | nil | cons _ _ | sym _ | comm _ | closure _ _ | recClosure _ _ =>
      rfl
  | comm =>
    have htag : (op1Ptr .comm).tag = Tag.op := rfl
    have hc : (op1Ptr .comm).hash.toNat = 8 := by
      simp [op1Ptr, Lang.Op1.code]; exact vestaFp_ofNat_toNat_of_lt (by decide)
    unfold evalPtrOp1
    rw [htag, hc]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | comm d =>
      simp only [Lang.encodeVal, beq_self_eq_true, Bool.true_or, ↓reduceIte]
      exact ⟨.comm d, rfl, rfl⟩
    | num n =>
      simp only [Lang.encodeVal, beq_self_eq_true, Bool.or_true, ↓reduceIte]
      exact ⟨.comm n, rfl, rfl⟩
    | nil | cons _ _ | sym _ | u64 _ | closure _ _ | recClosure _ _ =>
      rfl

/-- Active-branch completeness of `stepValCont` (`AUD-26`, `AUD-27`): when `active = 1` on an
encoded non-stutter state with `st.control = .expr (.val v)`, valid `co`, and ready `proj h`, an
honest witness ALWAYS satisfies all constraints of `stepValCont`, matches `CEK.step? co st`
directly (up to `eq` collision on distinct values), produces a boolean `isErr` wire, produces a
canonical `ctrl` pointer whenever `isErr = 0`, and bounds `secU64Hash`. -/
theorem stepValCont_complete_active (proj : H → Store) (n : Nat) (h : H) (env : Env VestaFp)
    (active : Lin VestaFp) (vPtr envPtr cont : Ptr (Lin VestaFp))
    (co : Lang.CommOracle) (hCoValid : co.Valid)
    (v : Lang.Val) (sEnv : Lang.Env) (k : Lang.Cont)
    (hwfV : Lang.Val.WellFormed v) (hssV : Val.ShortSyms v)
    (hwfK : Cont.WellFormed k) (hssK : Cont.ShortSyms k)
    (hk_ne : k ≠ .terminal ∧ k ≠ .error)
    (hv : evalShape (In := Ptr) env vPtr = Lang.encodeVal v)
    (henv : evalShape (In := Ptr) env envPtr = Lang.encodeEnv sEnv)
    (hcont : evalShape (In := Ptr) env cont = Lang.encodeCont k)
    (hact1 : active.eval env = 1)
    (hstore : ValContStoreReady (proj h) co v k)
    (hh : Honest h env n ((stepValCont proj active vPtr envPtr cont).ops n)) :
    ConstraintsHold env ((stepValCont proj active vPtr envPtr cont).ops n) ∧
      let out := evalShape (In := Both StepOut Single) env
        ((stepValCont proj active vPtr envPtr cont).output n)
      (HasLane1Collision (eqStepQueries ⟨.expr (.val v), sEnv, k⟩) ∨
        ∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, k⟩ = some st' ∧
          stepOutMatchesState out.1 st') ∧
      IsBool out.1.isErr ∧
      (out.1.isErr = 0 → Ptr.WellFormedCanon out.1.ctrl) ∧
      out.2.toNat < 2 ^ 64 ∧
      (out.2 ≠ 0 → out.1.isErr = 0 ∧ out.1.ctrl.tag = Tag.num) := by
  dsimp only [stepValCont] at hh ⊢
  simp only [honest_scope, constraintsHold_scope, output_scope] at hh ⊢
  let P : StepOut (Lin VestaFp) × Lin VestaFp → Prop := fun res =>
    let out := evalShape (In := Both StepOut Single) env res
    (HasLane1Collision (eqStepQueries ⟨.expr (.val v), sEnv, k⟩) ∨
      ∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, k⟩ = some st' ∧
        stepOutMatchesState out.1 st') ∧
    IsBool out.1.isErr ∧
    (out.1.isErr = 0 → Ptr.WellFormedCanon out.1.ctrl) ∧
    out.2.toNat < 2 ^ 64 ∧
    (out.2 ≠ 0 → out.1.isErr = 0 ∧ out.1.ctrl.tag = Tag.num)
  change ConstraintsHold env _ ∧ P _
  have hisEq := (isEqual_verified (F := VestaFp) (H := H)).implements
  have hAnd := boolAnd_implements (F := VestaFp) (H := H)
  have hHash := poseidonHashPtrsCompact_implements (F := VestaFp) (H := H) Lang.poseidonT5Params
  have hcontTag : cont.tag.eval env = (Lang.encodeCont k).tag := congrArg Ptr.tag hcont
  have hcontHash : cont.hash.eval env = (Lang.encodeCont k).hash := congrArg Ptr.hash hcont
  refine bind_honest_both (P := P) (x := (cont.tag, .const Tag.outermost)) hisEq hh trivial trivial fun isOutermost _ hisOutermost hh => ?_
  refine bind_honest_both (P := P) (x := (cont.tag, .const Tag.argCont)) hisEq hh trivial trivial fun isArgCont _ hisArgCont hh => ?_
  refine bind_honest_both (P := P) (x := (cont.tag, .const Tag.funcCont)) hisEq hh trivial trivial fun isFuncCont _ hisFuncCont hh => ?_
  refine bind_honest_both (P := P) (x := (cont.tag, .const Tag.letCont)) hisEq hh trivial trivial fun isLetCont _ hisLetCont hh => ?_
  refine bind_honest_both (P := P) (x := (cont.tag, .const Tag.ifCont)) hisEq hh trivial trivial fun isIfCont _ hisIfCont hh => ?_
  refine bind_honest_both (P := P) (x := (cont.tag, .const Tag.unopCont)) hisEq hh trivial trivial fun isUnopCont _ hisUnopCont hh => ?_
  refine bind_honest_both (P := P) (x := (cont.tag, .const Tag.binop1Cont)) hisEq hh trivial trivial fun isBinop1Cont _ hisBinop1Cont hh => ?_
  refine bind_honest_both (P := P) (x := (cont.tag, .const Tag.binop2Cont)) hisEq hh trivial trivial fun isBinop2Cont _ hisBinop2Cont hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const]
    at hisOutermost hisArgCont hisFuncCont hisLetCont hisIfCont hisUnopCont hisBinop1Cont hisBinop2Cont
  have hArgB : IsBool (isArgCont.eval env) := by rw [hisArgCont]; exact isBool_ite_eq _ _
  have hFuncB : IsBool (isFuncCont.eval env) := by rw [hisFuncCont]; exact isBool_ite_eq _ _
  have hLetB : IsBool (isLetCont.eval env) := by rw [hisLetCont]; exact isBool_ite_eq _ _
  have hIfB : IsBool (isIfCont.eval env) := by rw [hisIfCont]; exact isBool_ite_eq _ _
  have hUnopB : IsBool (isUnopCont.eval env) := by rw [hisUnopCont]; exact isBool_ite_eq _ _
  have hB1B : IsBool (isBinop1Cont.eval env) := by rw [hisBinop1Cont]; exact isBool_ite_eq _ _
  have hB2B : IsBool (isBinop2Cont.eval env) := by rw [hisBinop2Cont]; exact isBool_ite_eq _ _
  refine bind_honest_both (P := P) (materialize_implements (F := VestaFp) (H := H) "knownValCont") hh
    trivial trivial fun knownCont _ hknownCont hh => ?_
  simp only [materializeSpec, evalShape_single, Lin.eval_add] at hknownCont
  -- Shared opening #1: cont -> (k1, k2)
  have hNonOutB : IsBool ((knownCont - isOutermost).eval env) := by
    simp only [Lin.eval_sub, hknownCont, hisOutermost, hisArgCont, hisFuncCont, hisLetCont,
      hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont]
    exact isBool_valCont_sub_outermost (cont.tag.eval env)
  refine bind_honest_both (P := P) (x := (active, knownCont - isOutermost)) hAnd hh
    ⟨Or.inr hact1, hNonOutB⟩ trivial fun activeUnconsCont _ hactiveUnconsCont hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub] at hactiveUnconsCont
  have hU1Adv : activeUnconsCont.eval env = 0 ∨
      (activeUnconsCont.eval env = 1 ∧
        ∃ a b, (proj h).pairs[cont.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = cont.hash.eval env) := by
    cases k with
    | terminal => exact absurd rfl hk_ne.1
    | error => exact absurd rfl hk_ne.2
    | outermost =>
      left
      have ht : cont.tag.eval env = Tag.outermost := by simpa [Lang.encodeCont, outermostPtr] using hcontTag
      simp [hactiveUnconsCont, hknownCont, hisOutermost, hisArgCont, hisFuncCont, hisLetCont,
        hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    | lookup _ _ =>
      left
      have ht : cont.tag.eval env = Tag.lookupCont := by simpa [Lang.encodeCont] using hcontTag
      simp [hactiveUnconsCont, hknownCont, hisOutermost, hisArgCont, hisFuncCont, hisLetCont,
        hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    | arg argE savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.argCont := by simpa [Lang.encodeCont] using hcontTag
      exact ⟨by simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne],
        Lang.mkPair (Lang.encodeExpr argE) (Lang.encodeEnv savedEnv), Lang.encodeCont k',
        by rw [hcontHash]; exact hstore.1, by rw [hcontHash]; rfl⟩
    | func fnVal k' =>
      right
      have ht : cont.tag.eval env = Tag.funcCont := by simpa [Lang.encodeCont] using hcontTag
      exact ⟨by simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne],
        Lang.encodeVal fnVal, Lang.encodeCont k',
        by rw [hcontHash]; exact hstore.1, by rw [hcontHash]; rfl⟩
    | let_ body savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.letCont := by simpa [Lang.encodeCont] using hcontTag
      exact ⟨by simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne],
        Lang.mkPair (Lang.encodeExpr body) (Lang.encodeEnv savedEnv), Lang.encodeCont k',
        by rw [hcontHash]; exact hstore.1, by rw [hcontHash]; rfl⟩
    | if_ t e savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.ifCont := by simpa [Lang.encodeCont] using hcontTag
      exact ⟨by simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne],
        Lang.mkPair (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e)) (Lang.encodeEnv savedEnv),
        Lang.encodeCont k', by rw [hcontHash]; exact hstore.1, by rw [hcontHash]; rfl⟩
    | unop op k' =>
      right
      have ht : cont.tag.eval env = Tag.unopCont := by simpa [Lang.encodeCont] using hcontTag
      exact ⟨by simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne],
        op1Ptr op, Lang.encodeCont k',
        by rw [hcontHash]; exact hstore.1, by rw [hcontHash]; rfl⟩
    | binop1 op a2 savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.binop1Cont := by simpa [Lang.encodeCont] using hcontTag
      exact ⟨by simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne],
        Lang.mkPair (op2Ptr op) (Lang.encodeExpr a2),
        Lang.mkPair (Lang.encodeEnv savedEnv) (Lang.encodeCont k'),
        by rw [hcontHash]; exact hstore.1, by rw [hcontHash]; rfl⟩
    | binop2 op v1 k' =>
      right
      have ht : cont.tag.eval env = Tag.binop2Cont := by simpa [Lang.encodeCont] using hcontTag
      exact ⟨by simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne],
        Lang.mkPair (op2Ptr op) (Lang.encodeVal v1), Lang.encodeCont k',
        by rw [hcontHash]; exact hstore.1, by rw [hcontHash]; rfl⟩
  refine bind_condUnconsHash_honest_both (P := P) proj hh hU1Adv fun kPair _ hkPairOut hh => ?_
  -- Function value tag checks
  refine bind_honest_both (P := P) (x := (kPair.1.tag, .const Tag.closure)) hisEq hh trivial trivial fun fnIsClos _ hfnIsClos hh => ?_
  refine bind_honest_both (P := P) (x := (kPair.1.tag, .const Tag.recClosure)) hisEq hh trivial trivial fun fnIsRecClos _ hfnIsRecClos hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hfnIsClos hfnIsRecClos
  have hfnClosB : IsBool (fnIsClos.eval env) := by rw [hfnIsClos]; exact isBool_ite_eq _ _
  have hfnRecClosB : IsBool (fnIsRecClos.eval env) := by rw [hfnIsRecClos]; exact isBool_ite_eq _ _
  have hClosSumB : IsBool ((fnIsClos + fnIsRecClos).eval env) := by
    simp only [Lin.eval_add, hfnIsClos, hfnIsRecClos]; exact isBool_closSum _
  refine bind_honest_both (P := P) (x := (isFuncCont, fnIsClos + fnIsRecClos)) hAnd hh
    ⟨hFuncB, hClosSumB⟩ trivial fun funcClosOrRec _ hfuncClosOrRec hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_add] at hfuncClosOrRec
  -- Shared opening #2: k1 -> (u2A, u2B)
  have hU2SelB : IsBool (((isArgCont + isLetCont + isIfCont + isBinop1Cont + isBinop2Cont) +
      funcClosOrRec).eval env) := by
    simp only [Lin.eval_add, hisArgCont, hisLetCont, hisIfCont, hisBinop1Cont, hisBinop2Cont,
      hfuncClosOrRec, hisFuncCont]
    exact isBool_valCont_pairK1_add_func (cont.tag.eval env) hClosSumB
  refine bind_honest_both (P := P)
    (x := (active, (isArgCont + isLetCont + isIfCont + isBinop1Cont + isBinop2Cont) + funcClosOrRec))
    hAnd hh ⟨Or.inr hact1, hU2SelB⟩ trivial fun activeU2 _ hactiveU2 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_add] at hactiveU2
  have hU2Adv : activeU2.eval env = 0 ∨
      (activeU2.eval env = 1 ∧
        ∃ a b, (proj h).pairs[kPair.1.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = kPair.1.hash.eval env) := by
    cases k with
    | terminal => exact absurd rfl hk_ne.1
    | error => exact absurd rfl hk_ne.2
    | outermost =>
      left
      have ht : cont.tag.eval env = Tag.outermost := by simpa [Lang.encodeCont, outermostPtr] using hcontTag
      simp [hactiveU2, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont, hisIfCont,
        hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    | lookup _ _ =>
      left
      have ht : cont.tag.eval env = Tag.lookupCont := by simpa [Lang.encodeCont] using hcontTag
      simp [hactiveU2, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont, hisIfCont,
        hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    | unop _ _ =>
      left
      have ht : cont.tag.eval env = Tag.unopCont := by simpa [Lang.encodeCont] using hcontTag
      simp [hactiveU2, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont, hisIfCont,
        hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    | arg argE savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.argCont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have ⟨hp1, _⟩ := hkPairOut (Lang.mkPair (Lang.encodeExpr argE) (Lang.encodeEnv savedEnv))
        (Lang.encodeCont k') hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : kPair.1.hash.eval env = Lang.hashPair (Lang.encodeExpr argE) (Lang.encodeEnv savedEnv) :=
        congrArg Ptr.hash hp1
      exact ⟨by simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
          hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne],
        Lang.encodeExpr argE, Lang.encodeEnv savedEnv, by rw [hp1h]; exact hstore.2, hp1h.symm⟩
    | func fnVal k' =>
      have ht : cont.tag.eval env = Tag.funcCont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have ⟨hfnEq, _⟩ := hkPairOut (Lang.encodeVal fnVal) (Lang.encodeCont k') hu1
        (by rw [hcontHash]; exact hstore.1)
      have hft : kPair.1.tag.eval env = (Lang.encodeVal fnVal).tag := congrArg Ptr.tag hfnEq
      have hfh : kPair.1.hash.eval env = (Lang.encodeVal fnVal).hash := congrArg Ptr.hash hfnEq
      cases fnVal with
      | closure body cEnv =>
        right
        exact ⟨by simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
            hisIfCont, hisBinop1Cont, hisBinop2Cont, hfnIsClos, hfnIsRecClos, ht, hft,
            Lang.encodeVal, tag_ne_of_toNat_ne],
          Lang.encodeExpr body, Lang.encodeEnv cEnv,
          by rw [hfh]; exact hstore.2.1 body cEnv rfl, by rw [hfh]; rfl⟩
      | recClosure fnBody cEnv =>
        right
        exact ⟨by simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
            hisIfCont, hisBinop1Cont, hisBinop2Cont, hfnIsClos, hfnIsRecClos, ht, hft,
            Lang.encodeVal, tag_ne_of_toNat_ne, tag_closure_ne_recClosure.symm],
          Lang.encodeExpr fnBody, Lang.encodeEnv cEnv,
          by rw [hfh]; exact hstore.2.2 fnBody cEnv rfl, by rw [hfh]; rfl⟩
      | nil | cons _ _ | sym _ | num _ | u64 _ | comm _ =>
        left
        have hnc : kPair.1.tag.eval env ≠ Tag.closure := by
          rw [hft]; simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne]
        have hnr : kPair.1.tag.eval env ≠ Tag.recClosure := by
          rw [hft]; simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne]
        simp [hactiveU2, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont, hisIfCont,
          hisBinop1Cont, hisBinop2Cont, hfnIsClos, hfnIsRecClos, ht, hnc, hnr, tag_ne_of_toNat_ne]
    | let_ body savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.letCont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have ⟨hp1, _⟩ := hkPairOut (Lang.mkPair (Lang.encodeExpr body) (Lang.encodeEnv savedEnv))
        (Lang.encodeCont k') hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : kPair.1.hash.eval env = Lang.hashPair (Lang.encodeExpr body) (Lang.encodeEnv savedEnv) :=
        congrArg Ptr.hash hp1
      exact ⟨by simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
          hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne],
        Lang.encodeExpr body, Lang.encodeEnv savedEnv, by rw [hp1h]; exact hstore.2, hp1h.symm⟩
    | if_ t e savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.ifCont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have ⟨hp1, _⟩ := hkPairOut
        (Lang.mkPair (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e)) (Lang.encodeEnv savedEnv))
        (Lang.encodeCont k') hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : kPair.1.hash.eval env =
          Lang.hashPair (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e)) (Lang.encodeEnv savedEnv) :=
        congrArg Ptr.hash hp1
      exact ⟨by simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
          hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne],
        Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e), Lang.encodeEnv savedEnv,
        by rw [hp1h]; exact hstore.2.1, hp1h.symm⟩
    | binop1 op a2 savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.binop1Cont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have ⟨hp1, _⟩ := hkPairOut (Lang.mkPair (op2Ptr op) (Lang.encodeExpr a2))
        (Lang.mkPair (Lang.encodeEnv savedEnv) (Lang.encodeCont k')) hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : kPair.1.hash.eval env = Lang.hashPair (op2Ptr op) (Lang.encodeExpr a2) :=
        congrArg Ptr.hash hp1
      exact ⟨by simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
          hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne],
        op2Ptr op, Lang.encodeExpr a2, by rw [hp1h]; exact hstore.2.1, hp1h.symm⟩
    | binop2 op v1 k' =>
      right
      have ht : cont.tag.eval env = Tag.binop2Cont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have ⟨hp1, _⟩ := hkPairOut (Lang.mkPair (op2Ptr op) (Lang.encodeVal v1))
        (Lang.encodeCont k') hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : kPair.1.hash.eval env = Lang.hashPair (op2Ptr op) (Lang.encodeVal v1) :=
        congrArg Ptr.hash hp1
      exact ⟨by simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
          hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne],
        op2Ptr op, Lang.encodeVal v1, by rw [hp1h]; exact hstore.2, hp1h.symm⟩
  refine bind_condUnconsHash_honest_both (P := P) proj hh hU2Adv fun u2Pair _ hu2PairOut hh => ?_
  -- Shared opening #3: u3Target -> (u3A, u3B)
  have hU3SelB : IsBool ((isIfCont + isBinop1Cont).eval env) := by
    simp only [Lin.eval_add, hisIfCont, hisBinop1Cont]
    exact isBool_valCont_if_or_b1 (cont.tag.eval env)
  refine bind_honest_both (P := P) (x := (active, isIfCont + isBinop1Cont)) hAnd hh
    ⟨Or.inr hact1, hU3SelB⟩ trivial fun activeU3 _ hactiveU3 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_add] at hactiveU3
  refine bind_honest_both (P := P) (x := (isBinop1Cont, kPair.2, u2Pair.1))
    (selectPtr_implements (H := H)) hh hB1B trivial fun u3Target _ hu3Target hh => ?_
  simp only [selectPtrSpec, evalShape_both, evalShape_single, evalShape_ptr] at hu3Target
  have hU3Adv : activeU3.eval env = 0 ∨
      (activeU3.eval env = 1 ∧
        ∃ a b, (proj h).pairs[u3Target.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = u3Target.hash.eval env) := by
    cases k with
    | if_ t e savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.ifCont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have hu2 : activeU2.eval env = 1 := by
        simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
          hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have ⟨hp1, _⟩ := hkPairOut
        (Lang.mkPair (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e)) (Lang.encodeEnv savedEnv))
        (Lang.encodeCont k') hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : kPair.1.hash.eval env =
          Lang.hashPair (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e)) (Lang.encodeEnv savedEnv) :=
        congrArg Ptr.hash hp1
      have ⟨hp2, _⟩ := hu2PairOut (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e))
        (Lang.encodeEnv savedEnv) hu2 (by rw [hp1h]; exact hstore.2.1)
      have hb10 : isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, ht, tag_ne_of_toNat_ne]
      have hu3h : u3Target.hash.eval env = Lang.hashPair (Lang.encodeExpr t) (Lang.encodeExpr e) := by
        have := congrArg Ptr.hash hu3Target
        simp only [hb10, zero_ne_one, ↓reduceIte] at this
        rw [this]; exact congrArg Ptr.hash hp2
      exact ⟨by simp [hactiveU3, hact1, hisIfCont, hisBinop1Cont, ht, tag_ne_of_toNat_ne],
        Lang.encodeExpr t, Lang.encodeExpr e, by rw [hu3h]; exact hstore.2.2, hu3h.symm⟩
    | binop1 op a2 savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.binop1Cont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have ⟨_, hp2⟩ := hkPairOut (Lang.mkPair (op2Ptr op) (Lang.encodeExpr a2))
        (Lang.mkPair (Lang.encodeEnv savedEnv) (Lang.encodeCont k')) hu1 (by rw [hcontHash]; exact hstore.1)
      have hb11 : isBinop1Cont.eval env = 1 := by simp [hisBinop1Cont, ht]
      have hu3h : u3Target.hash.eval env = Lang.hashPair (Lang.encodeEnv savedEnv) (Lang.encodeCont k') := by
        have := congrArg Ptr.hash hu3Target
        simp only [hb11, ↓reduceIte] at this
        rw [this]; exact congrArg Ptr.hash hp2
      exact ⟨by simp [hactiveU3, hact1, hisIfCont, hisBinop1Cont, ht, tag_ne_of_toNat_ne],
        Lang.encodeEnv savedEnv, Lang.encodeCont k', by rw [hu3h]; exact hstore.2.2, hu3h.symm⟩
    | _ =>
      left
      have hni : cont.tag.eval env ≠ Tag.ifCont := by
        rw [hcontTag]; simp [Lang.encodeCont, outermostPtr, terminalPtr, errorContPtr, tag_ne_of_toNat_ne]
      have hnb : cont.tag.eval env ≠ Tag.binop1Cont := by
        rw [hcontTag]; simp [Lang.encodeCont, outermostPtr, terminalPtr, errorContPtr, tag_ne_of_toNat_ne]
      simp [hactiveU3, hisIfCont, hisBinop1Cont, hni, hnb]
  refine bind_condUnconsHash_honest_both (P := P) proj hh hU3Adv fun u3Pair _ hu3PairOut hh => ?_
  -- ifCont branch
  refine bind_honest_both (P := P) (x := (vPtr.tag, .const Tag.nil)) hisEq hh trivial trivial fun vIsNil _ hvIsNil hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hvIsNil
  have hvIsNilB : IsBool (vIsNil.eval env) := by rw [hvIsNil]; exact isBool_ite_eq _ _
  refine bind_honest_both (P := P) (x := (vIsNil, u3Pair.2, u3Pair.1)) (selectPtr_implements (H := H)) hh hvIsNilB trivial fun branch _ hbranch hh => ?_
  simp only [selectPtrSpec, evalShape_both, evalShape_single] at hbranch
  -- unopCont
  refine bind_honest_both (P := P) (x := (active, isUnopCont)) hAnd hh ⟨Or.inr hact1, hUnopB⟩ trivial fun activeUnop _ hactiveUnop hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveUnop
  have hop1Pre : (stepOp1PtrSpec (H := H) proj).pre
      (evalShape (In := Triple Single Ptr Ptr) env (activeUnop, kPair.1, vPtr)) := by
    simp only [stepOp1PtrSpec, evalShape_both, evalShape_single]
    rw [hactiveUnop]; split_ifs <;> simp [IsBool]
  have hop1Adv : (stepOp1PtrSpec (H := H) proj).advice h
      (evalShape (In := Triple Single Ptr Ptr) env (activeUnop, kPair.1, vPtr)) := by
    simp only [stepOp1PtrSpec, stepOp1PtrAdvice, evalShape_both, evalShape_single]
    cases k with
    | unop op k' =>
      right
      have ht : cont.tag.eval env = Tag.unopCont := by simpa [Lang.encodeCont] using hcontTag
      have h1 : activeUnop.eval env = 1 := by simp [hactiveUnop, hact1, hisUnopCont, ht]
      have hu1 : activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have ⟨hopEq, _⟩ := hkPairOut (op1Ptr op) (Lang.encodeCont k') hu1 (by rw [hcontHash]; exact hstore.1)
      rw [hopEq, hv]
      refine ⟨h1, ?_, ?_⟩
      · intro _ h01 hvcons
        have hop_or : op = .car ∨ op = .cdr := by
          cases op with
          | car => exact Or.inl rfl
          | cdr => exact Or.inr rfl
          | _ =>
            rcases h01 with h0 | h1'
            · exact absurd h0 (vestaFp_ofNat_ne_of_lt_100 (by decide) (by decide) (by decide))
            · exact absurd h1' (vestaFp_ofNat_ne_of_lt_100 (by decide) (by decide) (by decide))
        cases v with
        | cons a d =>
          exact ⟨Lang.encodeVal a, Lang.encodeVal d, hstore.2.1 hop_or a d rfl, rfl,
            encodeVal_wellFormedVal a, encodeVal_wellFormedVal d⟩
        | _ =>
          have := congrArg VestaFp.toNat hvcons; simp [Lang.encodeVal, nilPtr] at this
      · intro _ h45 hvcn
        have hop_or : op = .open_ ∨ op = .secret := by
          cases op with
          | open_ => exact Or.inl rfl
          | secret => exact Or.inr rfl
          | _ =>
            rcases h45 with h4 | h5
            · exact absurd h4 (vestaFp_ofNat_ne_of_lt_100 (by decide) (by decide) (by decide))
            · exact absurd h5 (vestaFp_ofNat_ne_of_lt_100 (by decide) (by decide) (by decide))
        cases v with
        | comm d =>
          obtain ⟨s, v', hco, hcm⟩ := hstore.2.2 hop_or d (Or.inl rfl)
          exact ⟨s, Lang.encodeVal v', hcm, hCoValid d s v' hco, encodeVal_wellFormedVal v'⟩
        | num d =>
          obtain ⟨s, v', hco, hcm⟩ := hstore.2.2 hop_or d (Or.inr rfl)
          exact ⟨s, Lang.encodeVal v', hcm, hCoValid d s v' hco, encodeVal_wellFormedVal v'⟩
        | _ =>
          rcases hvcn with hc' | hn'
          · have := congrArg VestaFp.toNat hc'; simp [Lang.encodeVal, nilPtr] at this
          · have := congrArg VestaFp.toNat hn'; simp [Lang.encodeVal, nilPtr] at this
    | _ =>
      left
      have ht : cont.tag.eval env ≠ Tag.unopCont := by
        rw [hcontTag]; simp [Lang.encodeCont, outermostPtr, terminalPtr, errorContPtr, tag_ne_of_toNat_ne]
      simp [hactiveUnop, hisUnopCont, ht]
  rw [Circuit.honest_bind_eq] at hh
  rw [Circuit.constraintsHold_bind_eq, Circuit.output_bind_eq]
  have ⟨hcOp1, hop1SecBound, hop1Eval⟩ := stepOp1_complete proj _ h env activeUnop kPair.1 vPtr
    hop1Pre hop1Adv hh.1
  have hop1Post := stepOp1Ptr_sound proj _ env (activeUnop, kPair.1, vPtr) hop1Pre hcOp1
  have hop1ErrB : IsBool ((evalShape (In := Both (Both Ptr Single) Single) env
      ((stepOp1 proj activeUnop kPair.1 vPtr).output _)).1.2) := hop1Post.1
  refine (fun hrest : ConstraintsHold env _ ∧ P _ => ⟨⟨hcOp1, hrest.1⟩, hrest.2⟩) ?_
  set op1Res := (stepOp1 proj activeUnop kPair.1 vPtr).output _
  have hh := hh.2
  -- binop2Cont
  refine bind_honest_both (P := P) (x := (active, isBinop2Cont)) hAnd hh ⟨Or.inr hact1, hB2B⟩ trivial fun activeB2 mOp2 hactiveB2 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveB2
  have hop2Pre : (stepOp2PtrSpec (H := H)).pre
      (evalShape (In := Quad Single Ptr Ptr Ptr) env (activeB2, u2Pair.1, u2Pair.2, vPtr)) := by
    simp only [stepOp2PtrSpec, stepOp2PtrPre, evalShape_both, evalShape_single]
    refine ⟨by rw [hactiveB2]; split_ifs <;> simp [IsBool], fun h1 => ?_⟩
    cases k with
    | binop2 op v1 k' =>
      have ht : cont.tag.eval env = Tag.binop2Cont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have hu2 : activeU2.eval env = 1 := by
        simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
          hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have ⟨hp1, _⟩ := hkPairOut (Lang.mkPair (op2Ptr op) (Lang.encodeVal v1))
        (Lang.encodeCont k') hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : kPair.1.hash.eval env = Lang.hashPair (op2Ptr op) (Lang.encodeVal v1) :=
        congrArg Ptr.hash hp1
      have ⟨_, hv1⟩ := hu2PairOut (op2Ptr op) (Lang.encodeVal v1) hu2 (by rw [hp1h]; exact hstore.2)
      rw [hv1, hv]
      exact ⟨encodeVal_u64_bound' v1, encodeVal_u64_bound' v⟩
    | _ =>
      have ht : cont.tag.eval env ≠ Tag.binop2Cont := by
        rw [hcontTag]; simp [Lang.encodeCont, outermostPtr, terminalPtr, errorContPtr, tag_ne_of_toNat_ne]
      have h0 : activeB2.eval env = 0 := by simp [hactiveB2, hisBinop2Cont, ht]
      exact absurd (h0.symm.trans h1) zero_ne_one
  rw [Circuit.honest_bind_eq] at hh
  have hcOp2 := stepOp2Ptr_complete (H := H) mOp2 h env (activeB2, u2Pair.1, u2Pair.2, vPtr)
    hop2Pre trivial hh.1
  have hop2Post := stepOp2Ptr_sound (H := H) mOp2 env (activeB2, u2Pair.1, u2Pair.2, vPtr)
    hop2Pre hcOp2
  rw [Circuit.constraintsHold_bind_eq, Circuit.output_bind_eq]
  refine (fun hrest : ConstraintsHold env _ ∧ P _ => ⟨⟨hcOp2, hrest.1⟩, hrest.2⟩) ?_
  set op2Res := (stepOp2 activeB2 u2Pair.1 u2Pair.2 vPtr).output mOp2
  have hh := hh.2
  have hop2ErrB : IsBool (op2Res.2.eval env) := hop2Post.1
  -- Shared hash #1
  refine bind_honest_both (P := P) (x := (isFuncCont, fnIsRecClos)) hAnd hh
    ⟨hFuncB, hfnRecClosB⟩ trivial fun funcRecClos _ hfuncRecClos hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hfuncRecClos
  have hFuncRecB : IsBool (funcRecClos.eval env) := by rw [hfuncRecClos]; split_ifs <;> simp [IsBool]
  refine bind_honest_both (P := P) (x := (funcRecClos, kPair.1, vPtr))
    (selectPtr_implements (H := H)) hh hFuncRecB trivial fun h1A0 _ hh1A0 hh => ?_
  refine bind_honest_both (P := P) (x := (isBinop1Cont, u2Pair.1, h1A0))
    (selectPtr_implements (H := H)) hh hB1B trivial fun h1A _ hh1A hh => ?_
  refine bind_honest_both (P := P) (x := (isArgCont, kPair.2, u2Pair.2))
    (selectPtr_implements (H := H)) hh hArgB trivial fun h1B0 _ hh1B0 hh => ?_
  refine bind_honest_both (P := P) (x := (isBinop1Cont, vPtr, h1B0))
    (selectPtr_implements (H := H)) hh hB1B trivial fun h1B _ hh1B hh => ?_
  refine bind_honest_both (P := P) (x := (h1A, h1B)) hHash hh trivial trivial fun h1 _ hh1 hh => ?_
  -- Shared hash #2
  refine bind_honest_both (P := P) (x := (isBinop1Cont, ⟨.const Tag.pair, h1⟩, vPtr))
    (selectPtr_implements (H := H)) hh hB1B trivial fun h2A _ hh2A hh => ?_
  refine bind_honest_both (P := P) (x := (isBinop1Cont, u3Pair.2, ⟨.const Tag.envCons, h1⟩))
    (selectPtr_implements (H := H)) hh hB1B trivial fun h2B _ hh2B hh => ?_
  refine bind_honest_both (P := P) (x := (h2A, h2B)) hHash hh trivial trivial fun h2 _ hh2 hh => ?_
  -- funcCont new env hash
  refine bind_honest_both (P := P) (x := (fnIsClos, h1, h2))
    (select_implements (F := VestaFp) (H := H)) hh hfnClosB trivial fun fnNewEnvH _ hfnNewEnvH hh => ?_
  -- final caseSelectOneHotStepOut + pure (out, secU64Hash)
  refine bind_honest_both (P := P) (caseSelectOneHotStepOut_implements (H := H)) hh
    (valCont_cases_sum_one (H := H) env isOutermost isArgCont isFuncCont isLetCont
      isIfCont isUnopCont isBinop1Cont isBinop2Cont knownCont _ _ _ _ _ _ _ _ _ hknownCont)
    trivial fun out _ hSelPost _ => ?_
  refine ⟨by simp [Circuit.ops_pure, constraintsHold_nil], ?_⟩
  dsimp only [P]
  rw [Circuit.output_pure, evalShape_stepOut_single]
  dsimp only
  simp only [caseSelectOneHotStepOutSpec, evalShape_listOf_stepOutCase,
    List.map_cons, List.map_nil, Lin.eval_sub, Lin.eval_one] at hSelPost
  simp only [selectPtrSpec, selectSpec, poseidonHashPtrsCompactSpec, evalShape_both,
    evalShape_single, evalShape_ptr, Lin.eval_const]
    at hh1A0 hh1A hh1B0 hh1B hh1 hh2A hh2B hh2 hfnNewEnvH
  have hvTag : vPtr.tag.eval env = (Lang.encodeVal v).tag := congrArg Ptr.tag hv
  have hfnErrB : IsBool (1 - (fnIsClos.eval env + fnIsRecClos.eval env)) := by
    rw [hfnIsClos, hfnIsRecClos]; exact isBool_one_sub (isBool_closSum _)
  have hnotUnopSec0 : cont.tag.eval env ≠ Tag.unopCont → op1Res.2.eval env = 0 := by
    intro hne
    have h0 : activeUnop.eval env = 0 := by simp [hactiveUnop, hisUnopCont, hne]
    exact hop1Post.2.1 h0
  cases k with
  | terminal => exact absurd rfl hk_ne.1
  | error => exact absurd rfl hk_ne.2
  | outermost =>
    have ht : cont.tag.eval env = Tag.outermost := by simpa [Lang.encodeCont, outermostPtr] using hcontTag
    have hsec0 : op1Res.2.eval env = 0 := hnotUnopSec0 (by rw [ht]; exact tag_ne_of_toNat_ne (by decide))
    have hsel : evalShape (In := StepOut) env out =
        evalShape (In := StepOut) env ⟨vPtr, envEmptyPtrLin, terminalPtrLin, 0⟩ := by
      rw [hSelPost]
      simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
        hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne]
      exact weightedSumStepOut_cons_one _ _ (by simp)
    rw [hsel, hsec0]
    refine ⟨Or.inr ⟨⟨.expr (.val v), [], .terminal⟩, rfl, Or.inl (by simp [evalShape_stepOut]), ?_⟩,
      IsBool.zero, fun _ => ?_, by decide, fun h => absurd rfl h⟩
    · simp only [evalShape_stepOut, evalShape_envEmptyPtrLin, evalShape_terminalPtrLin,
        Lin.eval_zero, zero_ne_one, ↓reduceIte, Lang.encodeControl, Lang.encodeExpr,
        Lang.encodeEnv, Lang.encodeCont]
      exact ⟨hv, trivial, trivial⟩
    · simp only [evalShape_stepOut]; rw [hv]; exact (encodeVal_wellFormedVal v).2
  | lookup _ _ =>
    have ht : cont.tag.eval env = Tag.lookupCont := by simpa [Lang.encodeCont] using hcontTag
    have hsec0 : op1Res.2.eval env = 0 := hnotUnopSec0 (by rw [ht]; exact tag_ne_of_toNat_ne (by decide))
    have hsel : evalShape (In := StepOut) env out = evalShape (In := StepOut) env errorStepOut := by
      rw [hSelPost]
      simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
        hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
      exact weightedSumStepOut_cons_one _ _ (by simp)
    rw [hsel, hsec0]
    refine ⟨Or.inr ⟨Lang.State.errorState, rfl, ?_⟩, IsBool.one, fun h => absurd h one_ne_zero,
      by decide, fun h => absurd rfl h⟩
    simp [stepOutMatchesState, errorStepOut, IsBool]
  | arg argE savedEnv k' =>
    have ht : cont.tag.eval env = Tag.argCont := by simpa [Lang.encodeCont] using hcontTag
    have hsec0 : op1Res.2.eval env = 0 := hnotUnopSec0 (by rw [ht]; exact tag_ne_of_toNat_ne (by decide))
    have hu1 : activeUnconsCont.eval env = 1 := by
      simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
        hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    have hu2 : activeU2.eval env = 1 := by
      simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
        hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    have h1' : isArgCont.eval env = 1 := by simp [hisArgCont, ht]
    have h2' : isFuncCont.eval env = 0 := by simp [hisFuncCont, ht, tag_ne_of_toNat_ne]
    have h6 : isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, ht, tag_ne_of_toNat_ne]
    have hfr0 : funcRecClos.eval env = 0 := by simp [hfuncRecClos, h2']
    have ⟨hp1, hk'⟩ := hkPairOut (Lang.mkPair (Lang.encodeExpr argE) (Lang.encodeEnv savedEnv))
      (Lang.encodeCont k') hu1 (by rw [hcontHash]; exact hstore.1)
    have hp1h : kPair.1.hash.eval env = Lang.hashPair (Lang.encodeExpr argE) (Lang.encodeEnv savedEnv) :=
      congrArg Ptr.hash hp1
    have ⟨harg, hsaved⟩ := hu2PairOut (Lang.encodeExpr argE) (Lang.encodeEnv savedEnv) hu2
      (by rw [hp1h]; exact hstore.2)
    have hsel : evalShape (In := StepOut) env out =
        evalShape (In := StepOut) env ⟨u2Pair.1, u2Pair.2, ⟨.const Tag.funcCont, h1⟩, 0⟩ := by
      rw [hSelPost]
      simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
        hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
      exact weightedSumStepOut_cons_one _ _ (by simp)
    rw [hsel, hsec0]
    refine ⟨Or.inr ⟨⟨.expr argE, savedEnv, .func v k'⟩, rfl, Or.inl (by simp [evalShape_stepOut]), ?_⟩,
      IsBool.zero, fun _ => ?_, by decide, fun h => absurd rfl h⟩
    · simp only [evalShape_stepOut, evalShape_ptr, Lin.eval_zero, Lin.eval_const, zero_ne_one,
        ↓reduceIte, hh1, hh1A, hh1A0, hh1B, hh1B0, hfr0, h1', h6,
        Lang.encodeControl, Lang.encodeCont, Lang.hashPair]
      exact ⟨harg, hsaved, by
        rw [show (⟨vPtr.tag.eval env, vPtr.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeVal v from hv,
          show (⟨kPair.2.tag.eval env, kPair.2.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeCont k' from hk']⟩
    · simp only [evalShape_stepOut]; rw [harg]; exact encodeControl_wellFormedCanon (.expr argE)
  | func fnVal k' =>
    have ht : cont.tag.eval env = Tag.funcCont := by simpa [Lang.encodeCont] using hcontTag
    have hsec0 : op1Res.2.eval env = 0 := hnotUnopSec0 (by rw [ht]; exact tag_ne_of_toNat_ne (by decide))
    have hu1 : activeUnconsCont.eval env = 1 := by
      simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
        hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    have h1' : isArgCont.eval env = 0 := by simp [hisArgCont, ht, tag_ne_of_toNat_ne]
    have h2' : isFuncCont.eval env = 1 := by simp [hisFuncCont, ht]
    have h6 : isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, ht, tag_ne_of_toNat_ne]
    have ⟨hfnEq, hk'⟩ := hkPairOut (Lang.encodeVal fnVal) (Lang.encodeCont k') hu1
      (by rw [hcontHash]; exact hstore.1)
    have hft : kPair.1.tag.eval env = (Lang.encodeVal fnVal).tag := congrArg Ptr.tag hfnEq
    have hfh : kPair.1.hash.eval env = (Lang.encodeVal fnVal).hash := congrArg Ptr.hash hfnEq
    have hsel : evalShape (In := StepOut) env out =
        evalShape (In := StepOut) env
          ⟨u2Pair.1, ⟨.const Tag.envCons, fnNewEnvH⟩, kPair.2, 1 - (fnIsClos + fnIsRecClos)⟩ := by
      rw [hSelPost]
      simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
        hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
      exact weightedSumStepOut_cons_one _ _ (by simp)
    rw [hsel, hsec0]
    refine ⟨Or.inr ?_, hfnErrB, fun herr0 => ?_, by decide, fun h => absurd rfl h⟩
    · cases fnVal with
      | closure body cEnv =>
        have hc1 : fnIsClos.eval env = 1 := by simp [hfnIsClos, hft, Lang.encodeVal]
        have hr0 : fnIsRecClos.eval env = 0 := by simp [hfnIsRecClos, hft, Lang.encodeVal, tag_closure_ne_recClosure]
        have hu2 : activeU2.eval env = 1 := by
          simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
            hisIfCont, hisBinop1Cont, hisBinop2Cont, hfnIsClos, hfnIsRecClos, ht, hft,
            Lang.encodeVal, tag_ne_of_toNat_ne]
        have hfr0 : funcRecClos.eval env = 0 := by simp [hfuncRecClos, hr0]
        have ⟨hbody, hcenv⟩ := hu2PairOut (Lang.encodeExpr body) (Lang.encodeEnv cEnv) hu2
          (by rw [hfh]; exact hstore.2.1 body cEnv rfl)
        refine ⟨⟨.expr body, v :: cEnv, k'⟩, rfl, by simp [evalShape_stepOut, hc1, hr0, IsBool], ?_⟩
        simp only [evalShape_stepOut, evalShape_ptr, Lin.eval_sub, Lin.eval_add, Lin.eval_one,
          Lin.eval_const, hc1, hr0, add_zero, sub_self, zero_ne_one, ↓reduceIte, hfnNewEnvH,
          hh1, hh1A, hh1A0, hh1B, hh1B0, hfr0, h1', h6,
          Lang.encodeControl, Lang.encodeEnv, Lang.hashPair]
        exact ⟨hbody, by
          rw [show (⟨vPtr.tag.eval env, vPtr.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeVal v from hv,
            show (⟨u2Pair.2.tag.eval env, u2Pair.2.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeEnv cEnv from hcenv], hk'⟩
      | recClosure fnBody cEnv =>
        have hc0 : fnIsClos.eval env = 0 := by simp [hfnIsClos, hft, Lang.encodeVal, tag_closure_ne_recClosure.symm]
        have hr1 : fnIsRecClos.eval env = 1 := by simp [hfnIsRecClos, hft, Lang.encodeVal]
        have hu2 : activeU2.eval env = 1 := by
          simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
            hisIfCont, hisBinop1Cont, hisBinop2Cont, hfnIsClos, hfnIsRecClos, ht, hft,
            Lang.encodeVal, tag_ne_of_toNat_ne, tag_closure_ne_recClosure.symm]
        have hfr1 : funcRecClos.eval env = 1 := by simp [hfuncRecClos, h2', hr1]
        have ⟨hbody, hrenv⟩ := hu2PairOut (Lang.encodeExpr fnBody) (Lang.encodeEnv cEnv) hu2
          (by rw [hfh]; exact hstore.2.2 fnBody cEnv rfl)
        refine ⟨⟨.expr fnBody, v :: .recClosure fnBody cEnv :: cEnv, k'⟩, rfl,
          by simp [evalShape_stepOut, hc0, hr1, IsBool], ?_⟩
        simp only [evalShape_stepOut, evalShape_ptr, Lin.eval_sub, Lin.eval_add, Lin.eval_one,
          Lin.eval_const, hc0, hr1, zero_add, sub_self, zero_ne_one, ↓reduceIte, hfnNewEnvH,
          hh2, hh2A, hh2B, hh1, hh1A, hh1A0, hh1B, hh1B0, hfr1, h1', h6,
          Lang.encodeControl, Lang.encodeEnv, Lang.hashPair]
        refine ⟨hbody, ?_, hk'⟩
        rw [show (⟨vPtr.tag.eval env, vPtr.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeVal v from hv,
          show (⟨kPair.1.tag.eval env, kPair.1.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeVal (.recClosure fnBody cEnv) from hfnEq,
          show (⟨u2Pair.2.tag.eval env, u2Pair.2.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeEnv cEnv from hrenv]
      | nil | cons _ _ | sym _ | num _ | u64 _ | comm _ =>
        have hc0 : fnIsClos.eval env = 0 := by
          rw [hfnIsClos, hft]; simp [tag_ne_of_toNat_ne, Lang.encodeVal, nilPtr]
        have hr0 : fnIsRecClos.eval env = 0 := by
          rw [hfnIsRecClos, hft]; simp [tag_ne_of_toNat_ne, Lang.encodeVal, nilPtr]
        refine ⟨Lang.State.errorState, rfl, ?_⟩
        simp [stepOutMatchesState, hc0, hr0, IsBool]
    · simp only [evalShape_stepOut, Lin.eval_sub, Lin.eval_add, Lin.eval_one] at herr0 ⊢
      cases fnVal with
      | closure body cEnv =>
        have hu2 : activeU2.eval env = 1 := by
          simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
            hisIfCont, hisBinop1Cont, hisBinop2Cont, hfnIsClos, hfnIsRecClos, ht, hft,
            Lang.encodeVal, tag_ne_of_toNat_ne]
        have ⟨hbody, _⟩ := hu2PairOut (Lang.encodeExpr body) (Lang.encodeEnv cEnv) hu2
          (by rw [hfh]; exact hstore.2.1 body cEnv rfl)
        rw [hbody]; exact encodeControl_wellFormedCanon (.expr body)
      | recClosure fnBody cEnv =>
        have hu2 : activeU2.eval env = 1 := by
          simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
            hisIfCont, hisBinop1Cont, hisBinop2Cont, hfnIsClos, hfnIsRecClos, ht, hft,
            Lang.encodeVal, tag_ne_of_toNat_ne, tag_closure_ne_recClosure.symm]
        have ⟨hbody, _⟩ := hu2PairOut (Lang.encodeExpr fnBody) (Lang.encodeEnv cEnv) hu2
          (by rw [hfh]; exact hstore.2.2 fnBody cEnv rfl)
        rw [hbody]; exact encodeControl_wellFormedCanon (.expr fnBody)
      | nil | cons _ _ | sym _ | num _ | u64 _ | comm _ =>
        have hnc : kPair.1.tag.eval env ≠ Tag.closure := by
          rw [hft]; simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne]
        have hnr : kPair.1.tag.eval env ≠ Tag.recClosure := by
          rw [hft]; simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne]
        simp [hfnIsClos, hfnIsRecClos, hnc, hnr] at herr0
  | let_ body savedEnv k' =>
    have ht : cont.tag.eval env = Tag.letCont := by simpa [Lang.encodeCont] using hcontTag
    have hsec0 : op1Res.2.eval env = 0 := hnotUnopSec0 (by rw [ht]; exact tag_ne_of_toNat_ne (by decide))
    have hu1 : activeUnconsCont.eval env = 1 := by
      simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
        hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    have hu2 : activeU2.eval env = 1 := by
      simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
        hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    have h1' : isArgCont.eval env = 0 := by simp [hisArgCont, ht, tag_ne_of_toNat_ne]
    have h2' : isFuncCont.eval env = 0 := by simp [hisFuncCont, ht, tag_ne_of_toNat_ne]
    have h6 : isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, ht, tag_ne_of_toNat_ne]
    have hfr0 : funcRecClos.eval env = 0 := by simp [hfuncRecClos, h2']
    have ⟨hp1, hk'⟩ := hkPairOut (Lang.mkPair (Lang.encodeExpr body) (Lang.encodeEnv savedEnv))
      (Lang.encodeCont k') hu1 (by rw [hcontHash]; exact hstore.1)
    have hp1h : kPair.1.hash.eval env = Lang.hashPair (Lang.encodeExpr body) (Lang.encodeEnv savedEnv) :=
      congrArg Ptr.hash hp1
    have ⟨hbody, hsaved⟩ := hu2PairOut (Lang.encodeExpr body) (Lang.encodeEnv savedEnv) hu2
      (by rw [hp1h]; exact hstore.2)
    have hsel : evalShape (In := StepOut) env out =
        evalShape (In := StepOut) env ⟨u2Pair.1, ⟨.const Tag.envCons, h1⟩, kPair.2, 0⟩ := by
      rw [hSelPost]
      simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
        hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
      exact weightedSumStepOut_cons_one _ _ (by simp)
    rw [hsel, hsec0]
    refine ⟨Or.inr ⟨⟨.expr body, v :: savedEnv, k'⟩, rfl, Or.inl (by simp [evalShape_stepOut]), ?_⟩,
      IsBool.zero, fun _ => ?_, by decide, fun h => absurd rfl h⟩
    · simp only [evalShape_stepOut, evalShape_ptr, Lin.eval_zero, Lin.eval_const, zero_ne_one,
        ↓reduceIte, hh1, hh1A, hh1A0, hh1B, hh1B0, hfr0, h1', h6,
        Lang.encodeControl, Lang.encodeEnv, Lang.hashPair]
      exact ⟨hbody, by
        rw [show (⟨vPtr.tag.eval env, vPtr.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeVal v from hv,
          show (⟨u2Pair.2.tag.eval env, u2Pair.2.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeEnv savedEnv from hsaved], hk'⟩
    · simp only [evalShape_stepOut]; rw [hbody]; exact encodeControl_wellFormedCanon (.expr body)
  | if_ t e savedEnv k' =>
    have ht : cont.tag.eval env = Tag.ifCont := by simpa [Lang.encodeCont] using hcontTag
    have hsec0 : op1Res.2.eval env = 0 := hnotUnopSec0 (by rw [ht]; exact tag_ne_of_toNat_ne (by decide))
    have hu1 : activeUnconsCont.eval env = 1 := by
      simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
        hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    have hu2 : activeU2.eval env = 1 := by
      simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
        hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    have hu3 : activeU3.eval env = 1 := by
      simp [hactiveU3, hact1, hisIfCont, hisBinop1Cont, ht, tag_ne_of_toNat_ne]
    have ⟨hp1, hk'⟩ := hkPairOut
      (Lang.mkPair (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e)) (Lang.encodeEnv savedEnv))
      (Lang.encodeCont k') hu1 (by rw [hcontHash]; exact hstore.1)
    have hp1h : kPair.1.hash.eval env =
        Lang.hashPair (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e)) (Lang.encodeEnv savedEnv) :=
      congrArg Ptr.hash hp1
    have ⟨hp2, hsaved⟩ := hu2PairOut (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e))
      (Lang.encodeEnv savedEnv) hu2 (by rw [hp1h]; exact hstore.2.1)
    have hb10 : isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, ht, tag_ne_of_toNat_ne]
    have hu3h : u3Target.hash.eval env = Lang.hashPair (Lang.encodeExpr t) (Lang.encodeExpr e) := by
      have := congrArg Ptr.hash hu3Target
      simp only [hb10, zero_ne_one, ↓reduceIte] at this
      rw [this]; exact congrArg Ptr.hash hp2
    have ⟨htE, heE⟩ := hu3PairOut (Lang.encodeExpr t) (Lang.encodeExpr e) hu3
      (by rw [hu3h]; exact hstore.2.2)
    have hsel : evalShape (In := StepOut) env out =
        evalShape (In := StepOut) env ⟨branch, u2Pair.2, kPair.2, 0⟩ := by
      rw [hSelPost]
      simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
        hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
      exact weightedSumStepOut_cons_one _ _ (by simp)
    rw [hsel, hsec0]
    refine ⟨Or.inr ?_, IsBool.zero, fun _ => ?_, by decide, fun h => absurd rfl h⟩
    · by_cases hvnil : v = .nil
      · subst hvnil
        have hn1 : vIsNil.eval env = 1 := by simp [hvIsNil, hvTag, Lang.encodeVal, nilPtr]
        refine ⟨⟨.expr e, savedEnv, k'⟩, by simp [Lang.CEK.step?], Or.inl (by simp [evalShape_stepOut]), ?_⟩
        simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ↓reduceIte, Lang.encodeControl]
        rw [hbranch, hn1]
        exact ⟨by simpa using heE, hsaved, hk'⟩
      · have htagNe : (Lang.encodeVal v).tag ≠ Tag.nil := fun h => hvnil ((val_tag_eq_nil_iff v).mp h)
        have hn0 : vIsNil.eval env = 0 := by simp [hvIsNil, hvTag, htagNe]
        have hbeq : (v == .nil) = false := beq_false_of_ne hvnil
        refine ⟨⟨.expr t, savedEnv, k'⟩, by simp [Lang.CEK.step?, hbeq], Or.inl (by simp [evalShape_stepOut]), ?_⟩
        simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ↓reduceIte, Lang.encodeControl]
        rw [hbranch, hn0]
        exact ⟨by simpa using htE, hsaved, hk'⟩
    · simp only [evalShape_stepOut]; rw [hbranch]; split_ifs
      · rw [heE]; exact encodeControl_wellFormedCanon (.expr e)
      · rw [htE]; exact encodeControl_wellFormedCanon (.expr t)
  | unop op k' =>
    have ht : cont.tag.eval env = Tag.unopCont := by simpa [Lang.encodeCont] using hcontTag
    have hu1 : activeUnconsCont.eval env = 1 := by
      simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
        hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    have ⟨hopEq, hk'⟩ := hkPairOut (op1Ptr op) (Lang.encodeCont k') hu1
      (by rw [hcontHash]; exact hstore.1)
    have hactU : activeUnop.eval env = 1 := by simp [hactiveUnop, hact1, hisUnopCont, ht]
    have hsel : evalShape (In := StepOut) env out =
        evalShape (In := StepOut) env ⟨op1Res.1.1, envPtr, kPair.2, op1Res.1.2⟩ := by
      rw [hSelPost]
      simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
        hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
      exact weightedSumStepOut_cons_one _ _ (by simp)
    rw [hsel]
    refine ⟨Or.inr ?_, hop1ErrB, fun herr0 => ?_, hop1SecBound.1, hop1SecBound.2⟩
    · have heval := hop1Eval hactU
      have hmatch := evalPtrOp1_matches_evalOp1 (proj h) co op v hstore.2.1 hstore.2.2
      rw [hopEq, hv] at heval
      cases hres : evalPtrOp1 (proj h) (op1Ptr op) (Lang.encodeVal v) with
      | error e => rw [hres] at heval; exact False.elim heval
      | ok opt =>
        rw [hres] at heval hmatch
        cases opt with
        | none =>
          have he1 : op1Res.1.2.eval env = 1 := heval
          refine ⟨Lang.State.errorState, by simp [Lang.CEK.step?, hmatch], ?_⟩
          simp [stepOutMatchesState, he1, IsBool]
        | some rs =>
          obtain ⟨v', hopOk, hptrEq⟩ := hmatch
          have he0 : op1Res.1.2.eval env = 0 := heval.1
          have hr : evalShape (In := Ptr) env op1Res.1.1 = Lang.encodeVal v' := heval.2.trans hptrEq
          refine ⟨⟨.expr (.val v'), sEnv, k'⟩, by simp [Lang.CEK.step?, hopOk],
            Or.inl (by simpa [evalShape_stepOut] using he0), ?_⟩
          simp only [evalShape_stepOut, he0, zero_ne_one, ↓reduceIte, Lang.encodeControl,
            Lang.encodeExpr]
          exact ⟨hr, henv, hk'⟩
    · simp only [evalShape_stepOut] at herr0 ⊢
      have heval := hop1Eval hactU
      cases hres : evalPtrOp1 (proj h) (evalShape (In := Ptr) env kPair.1) (evalShape (In := Ptr) env vPtr) with
      | error e => rw [hres] at heval; exact False.elim heval
      | ok opt =>
        cases opt with
        | none =>
          rw [hres] at heval
          exact absurd (herr0.symm.trans heval) zero_ne_one
        | some rs =>
          rw [hres] at heval
          have hptrEq : evalShape (In := Ptr) env op1Res.1.1 = rs.1 := heval.2
          rw [hptrEq]
          exact evalPtrOp1_res_wellFormedCanon (proj h) _ _ rs.1 rs.2
            (by rw [hv]; exact encodeVal_wellFormedVal v) hres
  | binop1 op a2 savedEnv k' =>
    have ht : cont.tag.eval env = Tag.binop1Cont := by simpa [Lang.encodeCont] using hcontTag
    have hsec0 : op1Res.2.eval env = 0 := hnotUnopSec0 (by rw [ht]; exact tag_ne_of_toNat_ne (by decide))
    have hu1 : activeUnconsCont.eval env = 1 := by
      simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
        hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    have hu2 : activeU2.eval env = 1 := by
      simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
        hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    have hu3 : activeU3.eval env = 1 := by
      simp [hactiveU3, hact1, hisIfCont, hisBinop1Cont, ht, tag_ne_of_toNat_ne]
    have h6 : isBinop1Cont.eval env = 1 := by simp [hisBinop1Cont, ht]
    have ⟨hp1, hp2k⟩ := hkPairOut (Lang.mkPair (op2Ptr op) (Lang.encodeExpr a2))
      (Lang.mkPair (Lang.encodeEnv savedEnv) (Lang.encodeCont k')) hu1 (by rw [hcontHash]; exact hstore.1)
    have hp1h : kPair.1.hash.eval env = Lang.hashPair (op2Ptr op) (Lang.encodeExpr a2) :=
      congrArg Ptr.hash hp1
    have ⟨hopEq, ha2⟩ := hu2PairOut (op2Ptr op) (Lang.encodeExpr a2) hu2
      (by rw [hp1h]; exact hstore.2.1)
    have hu3h : u3Target.hash.eval env = Lang.hashPair (Lang.encodeEnv savedEnv) (Lang.encodeCont k') := by
      have := congrArg Ptr.hash hu3Target
      simp only [h6, ↓reduceIte] at this
      rw [this]; exact congrArg Ptr.hash hp2k
    have ⟨hsaved, hk'⟩ := hu3PairOut (Lang.encodeEnv savedEnv) (Lang.encodeCont k') hu3
      (by rw [hu3h]; exact hstore.2.2)
    have hsel : evalShape (In := StepOut) env out =
        evalShape (In := StepOut) env ⟨u2Pair.2, u3Pair.1, ⟨.const Tag.binop2Cont, h2⟩, 0⟩ := by
      rw [hSelPost]
      simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
        hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
      exact weightedSumStepOut_cons_one _ _ (by simp)
    rw [hsel, hsec0]
    refine ⟨Or.inr ⟨⟨.expr a2, savedEnv, .binop2 op v k'⟩, rfl, Or.inl (by simp [evalShape_stepOut]), ?_⟩,
      IsBool.zero, fun _ => ?_, by decide, fun h => absurd rfl h⟩
    · simp only [evalShape_stepOut, evalShape_ptr, Lin.eval_zero, Lin.eval_const, zero_ne_one,
        ↓reduceIte, hh2, hh2A, hh2B, hh1, hh1A, hh1B, h6,
        Lang.encodeControl, Lang.encodeCont, Lang.mkPair, Lang.hashPair]
      refine ⟨ha2, hsaved, ?_⟩
      rw [show (⟨u2Pair.1.tag.eval env, u2Pair.1.hash.eval env⟩ : Ptr VestaFp) = op2Ptr op from hopEq,
        show (⟨vPtr.tag.eval env, vPtr.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeVal v from hv,
        show (⟨u3Pair.2.tag.eval env, u3Pair.2.hash.eval env⟩ : Ptr VestaFp) = Lang.encodeCont k' from hk']
    · simp only [evalShape_stepOut]; rw [ha2]; exact encodeControl_wellFormedCanon (.expr a2)
  | binop2 op v1 k' =>
    have ht : cont.tag.eval env = Tag.binop2Cont := by simpa [Lang.encodeCont] using hcontTag
    have hsec0 : op1Res.2.eval env = 0 := hnotUnopSec0 (by rw [ht]; exact tag_ne_of_toNat_ne (by decide))
    have hu1 : activeUnconsCont.eval env = 1 := by
      simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
        hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    have hu2 : activeU2.eval env = 1 := by
      simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
        hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
    have ⟨hp1, hk'⟩ := hkPairOut (Lang.mkPair (op2Ptr op) (Lang.encodeVal v1))
      (Lang.encodeCont k') hu1 (by rw [hcontHash]; exact hstore.1)
    have hp1h : kPair.1.hash.eval env = Lang.hashPair (op2Ptr op) (Lang.encodeVal v1) :=
      congrArg Ptr.hash hp1
    have ⟨hopEq, hv1⟩ := hu2PairOut (op2Ptr op) (Lang.encodeVal v1) hu2 (by rw [hp1h]; exact hstore.2)
    have hactB2 : activeB2.eval env = 1 := by simp [hactiveB2, hact1, hisBinop2Cont, ht]
    have hsel : evalShape (In := StepOut) env out =
        evalShape (In := StepOut) env ⟨op2Res.1, envPtr, kPair.2, op2Res.2⟩ := by
      rw [hSelPost]
      simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
        hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
      exact weightedSumStepOut_cons_one _ _ (by simp)
    rw [hsel, hsec0]
    refine ⟨?_, hop2ErrB, fun herr0 => ?_, by decide, fun h => absurd rfl h⟩
    · by_cases hNoEq : op = .eq → v1 ≠ v → Lang.encodeVal v1 ≠ Lang.encodeVal v
      · right
        have hrel := stepOp2_sound_exact mOp2 env activeB2 u2Pair.1 u2Pair.2 vPtr op v1 v
          hNoEq hactB2 hopEq hv1 hv hcOp2
        dsimp only at hrel
        cases hop : Lang.evalOp2 op v1 v with
        | ok v' =>
          rw [hop] at hrel
          have he0 : op2Res.2.eval env = 0 := hrel.1
          have hr : evalShape (In := Ptr) env op2Res.1 = Lang.encodeVal v' := hrel.2
          refine ⟨⟨.expr (.val v'), sEnv, k'⟩, by simp [Lang.CEK.step?, hop], Or.inl he0, ?_⟩
          simp only [evalShape_stepOut, he0, zero_ne_one, ↓reduceIte, Lang.encodeControl, Lang.encodeExpr]
          exact ⟨hr, henv, hk'⟩
        | error =>
          rw [hop] at hrel
          have he1 : op2Res.2.eval env = 1 := hrel
          refine ⟨Lang.State.errorState, by simp [Lang.CEK.step?, hop], ?_⟩
          simp [stepOutMatchesState, he1, IsBool]
      · left
        push Not at hNoEq
        obtain ⟨rfl, hne, henc⟩ := hNoEq
        rcases encodeVal_eq_imp_eq_or_collision hwfK.1 hwfV hssK.1 hssV henc with rfl | hcol
        · exact absurd rfl hne
        · simpa [eqStepQueries, hne] using hcol
    · simp only [evalShape_stepOut] at herr0 ⊢
      have hpost' := hop2Post
      simp only [stepOp2PtrSpec, evalShape_both, evalShape_single, hactB2] at hpost'
      have hpair : evalShape (In := Both Ptr Single) env op2Res =
          (evalShape (In := Ptr) env op2Res.1, 0) := Prod.ext rfl herr0
      rw [hpair] at hpost'
      exact stepOp2PtrPost_wellFormedCanon
        (by simpa [stepOp2PtrSpec, evalShape_both, evalShape_single, hactB2] using hop2Pre)
        hpost'

/-- Witness causality (`GadgetCausal`) for `stepValCont proj`. -/
theorem stepValCont_causal (proj : H → Store) :
    GadgetCausal (F := VestaFp) (H := H)
      (In := Quad Single Ptr Ptr Ptr) (Out := Both StepOut Single)
      (fun inp => stepValCont proj inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) := by
  intro n ⟨active, vPtr, envPtr, cont⟩ hinp
  simp only [stepValCont, allWires_both, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at hinp ⊢
  obtain ⟨hact, hv, henv, hcont⟩ := hinp
  let Qout : Nat → StepOut (Lin VestaFp) × Lin VestaFp → Prop := fun m o =>
    AllWires.all (T := StepOut) (Lin.auxBelow m) o.1 ∧ o.2.auxBelow m
  have hisEq := isEqual_causal (F := VestaFp) (H := H)
  have hAnd := boolAnd_causal (F := VestaFp) (H := H)
  have hHash := poseidonHashPtrsCompact_causal (F := VestaFp) (H := H) Lang.poseidonT5Params
  refine causal_bind_lin (Q := Qout) (hisEq n (cont.tag, .const Tag.outermost) ⟨hcont.1, trivial⟩) fun m1 isOutermost h1 hisOutermost => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m1 (cont.tag, .const Tag.argCont) ⟨hcont.1.mono (by omega), trivial⟩) fun m2 isArgCont h2 hisArgCont => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m2 (cont.tag, .const Tag.funcCont) ⟨hcont.1.mono (by omega), trivial⟩) fun m3 isFuncCont h3 hisFuncCont => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m3 (cont.tag, .const Tag.letCont) ⟨hcont.1.mono (by omega), trivial⟩) fun m4 isLetCont h4 hisLetCont => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m4 (cont.tag, .const Tag.ifCont) ⟨hcont.1.mono (by omega), trivial⟩) fun m5 isIfCont h5 hisIfCont => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m5 (cont.tag, .const Tag.unopCont) ⟨hcont.1.mono (by omega), trivial⟩) fun m6 isUnopCont h6 hisUnopCont => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m6 (cont.tag, .const Tag.binop1Cont) ⟨hcont.1.mono (by omega), trivial⟩) fun m7 isBinop1Cont h7 hisBinop1Cont => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m7 (cont.tag, .const Tag.binop2Cont) ⟨hcont.1.mono (by omega), trivial⟩) fun m8 isBinop2Cont h8 hisBinop2Cont => ?_
  refine causal_bind_lin (Q := Qout)
    (materialize_causal (F := VestaFp) (H := H) "knownValCont" m8 _
      ⟨⟨⟨⟨⟨⟨⟨hisOutermost.mono (by omega), hisArgCont.mono (by omega)⟩,
        hisFuncCont.mono (by omega)⟩, hisLetCont.mono (by omega)⟩,
        hisIfCont.mono (by omega)⟩, hisUnopCont.mono (by omega)⟩,
        hisBinop1Cont.mono (by omega)⟩, hisBinop2Cont⟩)
    fun m9 knownCont h9 hknownCont => ?_
  -- Shared opening #1: cont -> (k1, k2)
  refine causal_bind_lin (Q := Qout) (hAnd m9 (active, knownCont - isOutermost) ⟨hact.mono (by omega), ⟨hknownCont, hisOutermost.mono (by omega)⟩⟩) fun m10 activeUnconsCont h10 hactiveUnconsCont => ?_
  refine causal_bind_ptr_pair' (Q := Qout) (condUnconsHash_causal proj Lang.poseidonT5Params m10 (activeUnconsCont, cont.hash) ⟨hactiveUnconsCont, hcont.2.mono (by omega)⟩) fun m11 kPair h11 hkPair => ?_
  -- Function tag checks
  refine causal_bind_lin (Q := Qout) (hisEq m11 (kPair.1.tag, .const Tag.closure) ⟨hkPair.1.1, trivial⟩) fun m12 fnIsClos h12 hfnIsClos => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m12 (kPair.1.tag, .const Tag.recClosure) ⟨hkPair.1.1.mono (by omega), trivial⟩) fun m13 fnIsRecClos h13 hfnIsRecClos => ?_
  refine causal_bind_lin (Q := Qout) (hAnd m13 (isFuncCont, fnIsClos + fnIsRecClos) ⟨hisFuncCont.mono (by omega), ⟨hfnIsClos.mono (by omega), hfnIsRecClos⟩⟩) fun m14 funcClosOrRec h14 hfuncClosOrRec => ?_
  -- Shared opening #2: k1 -> (u2A, u2B)
  refine causal_bind_lin (Q := Qout) (hAnd m14 (active, (isArgCont + isLetCont + isIfCont + isBinop1Cont + isBinop2Cont) + funcClosOrRec)
    ⟨hact.mono (by omega), ⟨⟨⟨⟨⟨hisArgCont.mono (by omega), hisLetCont.mono (by omega)⟩, hisIfCont.mono (by omega)⟩, hisBinop1Cont.mono (by omega)⟩, hisBinop2Cont.mono (by omega)⟩, hfuncClosOrRec⟩⟩)
    fun m15 activeU2 h15 hactiveU2 => ?_
  refine causal_bind_ptr_pair' (Q := Qout) (condUnconsHash_causal proj Lang.poseidonT5Params m15 (activeU2, kPair.1.hash) ⟨hactiveU2, hkPair.1.2.mono (by omega)⟩) fun m16 u2Pair h16 hu2Pair => ?_
  -- Shared opening #3: u3Target -> (u3A, u3B)
  refine causal_bind_lin (Q := Qout) (hAnd m16 (active, isIfCont + isBinop1Cont) ⟨hact.mono (by omega), ⟨hisIfCont.mono (by omega), hisBinop1Cont.mono (by omega)⟩⟩) fun m17 activeU3 h17 hactiveU3 => ?_
  refine causal_bind_ptr (Q := Qout) (selectPtr_causal (H := H) m17 (isBinop1Cont, kPair.2, u2Pair.1) ⟨hisBinop1Cont.mono (by omega), ptr_auxBelow_mono' hkPair.2 (by omega), ptr_auxBelow_mono' hu2Pair.1 (by omega)⟩) fun m18 u3Target h18 hu3Target => ?_
  refine causal_bind_ptr_pair' (Q := Qout) (condUnconsHash_causal proj Lang.poseidonT5Params m18 (activeU3, u3Target.hash) ⟨hactiveU3.mono (by omega), hu3Target.2⟩) fun m19 u3Pair h19 hu3Pair => ?_
  -- ifCont branch
  refine causal_bind_lin (Q := Qout) (hisEq m19 (vPtr.tag, .const Tag.nil) ⟨hv.1.mono (by omega), trivial⟩) fun m20 vIsNil h20 hvIsNil => ?_
  refine causal_bind_ptr (Q := Qout) (selectPtr_causal (H := H) m20 (vIsNil, u3Pair.2, u3Pair.1) ⟨hvIsNil, ptr_auxBelow_mono' hu3Pair.2 (by omega), ptr_auxBelow_mono' hu3Pair.1 (by omega)⟩) fun m21 branch h21 hbranch => ?_
  -- unopCont and binop2Cont
  refine causal_bind_lin (Q := Qout) (hAnd m21 (active, isUnopCont) ⟨hact.mono (by omega), hisUnopCont.mono (by omega)⟩) fun m22 activeUnop h22 hactiveUnop => ?_
  refine causal_bind (P := fun m o => AllWires.all (T := Both (Both Ptr Single) Single) (Lin.auxBelow m) o) (Q := Qout)
    (stepOp1_causal proj m22 (activeUnop, kPair.1, vPtr) ⟨hactiveUnop, ptr_auxBelow_mono' hkPair.1 (by omega), ptr_auxBelow_mono' hv (by omega)⟩)
    fun m23 op1Res h23 hop1Res => ?_
  refine causal_bind_lin (Q := Qout) (hAnd m23 (active, isBinop2Cont) ⟨hact.mono (by omega), hisBinop2Cont.mono (by omega)⟩) fun m24 activeB2 h24 hactiveB2 => ?_
  refine causal_bind_ptr_lin' (Q := Qout) (stepOp2_causal m24 (activeB2, u2Pair.1, u2Pair.2, vPtr) ⟨hactiveB2, ptr_auxBelow_mono' hu2Pair.1 (by omega), ptr_auxBelow_mono' hu2Pair.2 (by omega), ptr_auxBelow_mono' hv (by omega)⟩) fun m25 op2Res h25 hop2Res => ?_
  -- Shared hash #1
  refine causal_bind_lin (Q := Qout) (hAnd m25 (isFuncCont, fnIsRecClos) ⟨hisFuncCont.mono (by omega), hfnIsRecClos.mono (by omega)⟩) fun m26 funcRecClos h26 hfuncRecClos => ?_
  refine causal_bind_ptr (Q := Qout) (selectPtr_causal (H := H) m26 (funcRecClos, kPair.1, vPtr) ⟨hfuncRecClos, ptr_auxBelow_mono' hkPair.1 (by omega), ptr_auxBelow_mono' hv (by omega)⟩) fun m27 h1A0 h27 hh1A0 => ?_
  refine causal_bind_ptr (Q := Qout) (selectPtr_causal (H := H) m27 (isBinop1Cont, u2Pair.1, h1A0) ⟨hisBinop1Cont.mono (by omega), ptr_auxBelow_mono' hu2Pair.1 (by omega), hh1A0⟩) fun m28 h1A h28 hh1A => ?_
  refine causal_bind_ptr (Q := Qout) (selectPtr_causal (H := H) m28 (isArgCont, kPair.2, u2Pair.2) ⟨hisArgCont.mono (by omega), ptr_auxBelow_mono' hkPair.2 (by omega), ptr_auxBelow_mono' hu2Pair.2 (by omega)⟩) fun m29 h1B0 h29 hh1B0 => ?_
  refine causal_bind_ptr (Q := Qout) (selectPtr_causal (H := H) m29 (isBinop1Cont, vPtr, h1B0) ⟨hisBinop1Cont.mono (by omega), ptr_auxBelow_mono' hv (by omega), hh1B0⟩) fun m30 h1B h30 hh1B => ?_
  refine causal_bind_lin (Q := Qout) (hHash m30 (h1A, h1B) ⟨ptr_auxBelow_mono' hh1A (by omega), hh1B⟩) fun m31 h1 h31 hh1 => ?_
  -- Shared hash #2
  refine causal_bind_ptr (Q := Qout) (selectPtr_causal (H := H) m31 (isBinop1Cont, ⟨.const Tag.pair, h1⟩, vPtr) ⟨hisBinop1Cont.mono (by omega), ⟨trivial, hh1⟩, ptr_auxBelow_mono' hv (by omega)⟩) fun m32 h2A h32 hh2A => ?_
  refine causal_bind_ptr (Q := Qout) (selectPtr_causal (H := H) m32 (isBinop1Cont, u3Pair.2, ⟨.const Tag.envCons, h1⟩) ⟨hisBinop1Cont.mono (by omega), ptr_auxBelow_mono' hu3Pair.2 (by omega), ⟨trivial, hh1.mono (by omega)⟩⟩) fun m33 h2B h33 hh2B => ?_
  refine causal_bind_lin (Q := Qout) (hHash m33 (h2A, h2B) ⟨ptr_auxBelow_mono' hh2A (by omega), hh2B⟩) fun m34 h2 h34 hh2 => ?_
  -- funcCont new env hash
  refine causal_bind_lin (Q := Qout) (select_causal (F := VestaFp) (H := H) m34 (fnIsClos, h1, h2) ⟨hfnIsClos.mono (by omega), hh1.mono (by omega), hh2⟩) fun m35 fnNewEnvH h35 hfnNewEnvH => ?_
  -- caseSelectOneHotStepOut + pure (out, secU64Hash)
  refine causal_bind (P := fun m o => AllWires.all (T := StepOut) (Lin.auxBelow m) o) (Q := Qout)
    (caseSelectOneHotStepOut_causal (H := H) m35 _ (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hisOutermost.mono (by omega), ⟨ptr_auxBelow_mono' hv (by omega), ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩⟩
      · exact ⟨hisArgCont.mono (by omega), ⟨ptr_auxBelow_mono' hu2Pair.1 (by omega), ptr_auxBelow_mono' hu2Pair.2 (by omega), ⟨trivial, hh1.mono (by omega)⟩, trivial⟩⟩
      · exact ⟨hisFuncCont.mono (by omega), ⟨ptr_auxBelow_mono' hu2Pair.1 (by omega), ⟨trivial, hfnNewEnvH⟩, ptr_auxBelow_mono' hkPair.2 (by omega), ⟨trivial, hfnIsClos.mono (by omega), hfnIsRecClos.mono (by omega)⟩⟩⟩
      · exact ⟨hisLetCont.mono (by omega), ⟨ptr_auxBelow_mono' hu2Pair.1 (by omega), ⟨trivial, hh1.mono (by omega)⟩, ptr_auxBelow_mono' hkPair.2 (by omega), trivial⟩⟩
      · exact ⟨hisIfCont.mono (by omega), ⟨ptr_auxBelow_mono' hbranch (by omega), ptr_auxBelow_mono' hu2Pair.2 (by omega), ptr_auxBelow_mono' hkPair.2 (by omega), trivial⟩⟩
      · exact ⟨hisUnopCont.mono (by omega), ⟨ptr_auxBelow_mono' hop1Res.1.1 (by omega), ptr_auxBelow_mono' henv (by omega), ptr_auxBelow_mono' hkPair.2 (by omega), hop1Res.1.2.mono (by omega)⟩⟩
      · exact ⟨hisBinop1Cont.mono (by omega), ⟨ptr_auxBelow_mono' hu2Pair.2 (by omega), ptr_auxBelow_mono' hu3Pair.1 (by omega), ⟨trivial, hh2.mono (by omega)⟩, trivial⟩⟩
      · exact ⟨hisBinop2Cont.mono (by omega), ⟨ptr_auxBelow_mono' hop2Res.1 (by omega), ptr_auxBelow_mono' henv (by omega), ptr_auxBelow_mono' hkPair.2 (by omega), hop2Res.2.mono (by omega)⟩⟩
      · exact ⟨⟨trivial, hknownCont.mono (by omega)⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩⟩))
    fun m36 out h36 hout => ?_
  refine ⟨by simp [Circuit.ops_pure], ?_⟩
  dsimp only [Qout]
  rw [Circuit.output_pure, Circuit.size_pure, Nat.add_zero]
  exact ⟨hout, hop1Res.2.mono (by omega)⟩

end StepValCont

/-! ## Section 3: Top-Level `lurkStepBody` Verification -/

section LurkStepBody

private theorem stepVarLookup_varOk_isBool (x c0 c1 c2 c3 : VestaFp)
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
  have h01 : (0 : VestaFp) ≠ VestaFp.ofNat 1 := by
    have : VestaFp.ofNat 0 ≠ VestaFp.ofNat 1 :=
      vestaFp_ofNat_ne_of_lt (by decide) (by decide) (by omega)
    exact this
  have h02 : (0 : VestaFp) ≠ VestaFp.ofNat 2 := by
    have : VestaFp.ofNat 0 ≠ VestaFp.ofNat 2 :=
      vestaFp_ofNat_ne_of_lt (by decide) (by decide) (by omega)
    exact this
  have h12 : VestaFp.ofNat 1 ≠ VestaFp.ofNat 2 :=
    vestaFp_ofNat_ne_of_lt (by decide) (by decide) (by omega)
  by_cases h0 : x = 0
  · subst h0; rcases hc0 with rfl | rfl <;> simp [h01, h02, IsBool]
  · by_cases h1 : x = VestaFp.ofNat 1
    · subst h1; rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> simp [h0, h12, IsBool]
    · by_cases h2 : x = VestaFp.ofNat 2
      · subst h2; rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
          simp [h0, h1, IsBool]
      · rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
          rcases hc3 with rfl | rfl <;> simp [h0, h1, h2, IsBool]

private theorem bind_skip_sound {F H α β : Type} [PrimeField F]
    {c : Circuit F H α} {f : α → Circuit F H β} {P : β → Prop}
    {n : Nat} {env : Env F}
    (hc : ConstraintsHold env ((Bind.bind c f).ops n))
    (hcont : ∀ (a : α) (m : Nat), ConstraintsHold env ((f a).ops m) → P ((f a).output m)) :
    P ((Bind.bind c f).output n) := by
  rw [Circuit.constraintsHold_bind_eq] at hc
  rw [Circuit.output_bind_eq]
  exact hcont _ _ hc.2

private theorem stepVarLookup_isErr_isBool {H : Type} (proj : H → Store) (n : Nat) (env : Env VestaFp)
    (activeVar activeLookup : Lin VestaFp) (ctrl envPtr cont : Ptr (Lin VestaFp))
    (hc : ConstraintsHold env ((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).ops n)) :
    IsBool (((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).output n).1.isErr.eval env) ∧
    IsBool (((stepVarLookup proj activeVar activeLookup ctrl envPtr cont).output n).2.isErr.eval env) := by
  dsimp only [stepVarLookup] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let P : StepOut (Lin VestaFp) × StepOut (Lin VestaFp) → Prop := fun res =>
    IsBool (res.1.isErr.eval env) ∧ IsBool (res.2.isErr.eval env)
  refine bind_sound_step (P := P) (x := (cont.tag, .const Tag.lookupCont))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc trivial
    fun contIsLookup _ hcontIsLookup hc => ?_
  refine bind_sound_step (P := P) (x := ctrl.hash)
    (isZero_sound (F := VestaFp) (H := H)) hc trivial fun is0 _ his0 hc => ?_
  refine bind_sound_step (P := P) (x := (ctrl.hash, .const (VestaFp.ofNat 1)))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc trivial fun is1 _ his1 hc => ?_
  refine bind_sound_step (P := P) (x := (ctrl.hash, .const (VestaFp.ofNat 2)))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc trivial fun is2 _ his2 hc => ?_
  refine bind_skip_sound (P := P) hc fun _ _ hc => ?_ -- is3
  refine bind_skip_sound (P := P) hc fun _ _ hc => ?_ -- activeLookupContOk
  simp only [isEqualSpec, isZeroSpec, evalShape_both, evalShape_single, Lin.eval_const]
    at hcontIsLookup his0 his1 his2
  have hcontB : IsBool (contIsLookup.eval env) := by rw [hcontIsLookup]; split_ifs <;> simp [IsBool]
  have his0B : IsBool (is0.eval env) := by rw [his0]; split_ifs <;> simp [IsBool]
  have his1B : IsBool (is1.eval env) := by rw [his1]; split_ifs <;> simp [IsBool]
  have his2B : IsBool (is2.eval env) := by rw [his2]; split_ifs <;> simp [IsBool]
  -- Hop 0
  refine bind_sound_step (P := P) (x := (envPtr.tag, .const Tag.envCons))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc trivial fun c0 _ hc0 hc => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hc0
  have hc0B : IsBool (c0.eval env) := by rw [hc0]; split_ifs <;> simp [IsBool]
  refine bind_skip_sound (P := P) hc fun _ _ hc => ?_ -- act0
  refine bind_skip_sound (P := P) hc fun ⟨_, r0⟩ _ hc => ?_ -- condUnconsHash 0
  -- Hop 1
  refine bind_sound_step (P := P) (x := (r0.tag, .const Tag.envCons))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc trivial fun c1 _ hc1 hc => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hc1
  have hc1B : IsBool (c1.eval env) := by rw [hc1]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (c0, 1 - is0))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨hc0B, by simpa [Lin.eval_sub, Lin.eval_one] using isBool_one_sub his0B⟩
    fun need1 _ hneed1 hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] at hneed1
  have hneed1B : IsBool (need1.eval env) := by rw [hneed1]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (need1, c1))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨hneed1B, hc1B⟩ fun ok1 _ hok1 hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hok1
  have hok1B : IsBool (ok1.eval env) := by rw [hok1]; split_ifs <;> simp [IsBool]
  refine bind_skip_sound (P := P) hc fun _ _ hc => ?_ -- act1
  refine bind_skip_sound (P := P) hc fun ⟨_, r1⟩ _ hc => ?_ -- condUnconsHash 1
  -- Hop 2
  refine bind_sound_step (P := P) (x := (r1.tag, .const Tag.envCons))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc trivial fun c2 _ hc2 hc => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hc2
  have hc2B : IsBool (c2.eval env) := by rw [hc2]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (ok1, 1 - is1))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨hok1B, by simpa [Lin.eval_sub, Lin.eval_one] using isBool_one_sub his1B⟩
    fun need2 _ hneed2 hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] at hneed2
  have hneed2B : IsBool (need2.eval env) := by rw [hneed2]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (need2, c2))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨hneed2B, hc2B⟩ fun ok2 _ hok2 hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hok2
  have hok2B : IsBool (ok2.eval env) := by rw [hok2]; split_ifs <;> simp [IsBool]
  refine bind_skip_sound (P := P) hc fun _ _ hc => ?_ -- act2
  refine bind_skip_sound (P := P) hc fun ⟨_, r2⟩ _ hc => ?_ -- condUnconsHash 2
  -- Hop 3
  refine bind_sound_step (P := P) (x := (r2.tag, .const Tag.envCons))
    (isEqual_verified.implements.sound (F := VestaFp) (H := H)) hc trivial fun c3 _ hc3 hc => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hc3
  have hc3B : IsBool (c3.eval env) := by rw [hc3]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (ok2, 1 - is2))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨hok2B, by simpa [Lin.eval_sub, Lin.eval_one] using isBool_one_sub his2B⟩
    fun need3 _ hneed3 hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] at hneed3
  have hneed3B : IsBool (need3.eval env) := by rw [hneed3]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (need3, c3))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨hneed3B, hc3B⟩ fun ok3 _ hok3 hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hok3
  refine bind_skip_sound (P := P) hc fun _ _ hc => ?_ -- act3
  refine bind_skip_sound (P := P) hc fun ⟨_, _⟩ _ hc => ?_ -- condUnconsHash 3
  -- Validity
  refine bind_sound_step (P := P) (x := (is0, c0))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨his0B, hc0B⟩ fun ok0 _ hok0 hc => ?_
  refine bind_sound_step (P := P) (x := (is1, ok1))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨his1B, hok1B⟩ fun ok1Hit _ hok1Hit hc => ?_
  refine bind_sound_step (P := P) (x := (is2, ok2))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨his2B, hok2B⟩ fun ok2Hit _ hok2Hit hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hok0 hok1Hit hok2Hit
  have hvarOkB : IsBool ((ok0 + ok1Hit + ok2Hit + ok3).eval env) := by
    simp only [Lin.eval_add, hok0, hok1Hit, hok2Hit, hok3, hneed3, hok2, hneed2, hok1, hneed1,
      his0, his1, his2]
    exact stepVarLookup_varOk_isBool _ _ _ _ _ hc0B hc1B hc2B hc3B
  refine bind_sound_step (P := P) (x := (contIsLookup, ok0 + ok1Hit + ok2Hit + ok3))
    (boolAnd_sound (F := VestaFp) (H := H)) hc ⟨hcontB, hvarOkB⟩ fun lookupOk _ hlookupOk _ => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hlookupOk
  have hlkOkB : IsBool (lookupOk.eval env) := by rw [hlookupOk]; split_ifs <;> simp [IsBool]
  simp only [P, Circuit.output_bind_eq, Circuit.output_pure, Lin.eval_sub, Lin.eval_one]
  exact ⟨isBool_one_sub hvarOkB, isBool_one_sub hlkOkB⟩

private theorem stepCompoundExpr_isErr_zero {H : Type} (proj : H → Store) (n : Nat) (env : Env VestaFp)
    (s0 s1 s2 s3 s4 s5 s6 : Lin VestaFp) (ctrl envPtr cont : Ptr (Lin VestaFp)) :
    let out := (stepCompoundExpr proj s0 s1 s2 s3 s4 s5 s6 ctrl envPtr cont).output n
    out.lam.isErr.eval env = 0 ∧ out.letrec.isErr.eval env = 0 ∧ out.app.isErr.eval env = 0 ∧
    out.let_.isErr.eval env = 0 ∧ out.ifExpr.isErr.eval env = 0 ∧ out.unopExpr.isErr.eval env = 0 ∧
    out.binopExpr.isErr.eval env = 0 := by
  simp [stepCompoundExpr, output_scope]

private theorem valTags_nodup :
    ([Tag.nil, Tag.cons, Tag.sym, Tag.num, Tag.u64, Tag.comm, Tag.closure, Tag.recClosure] :
      List VestaFp).Nodup := by
  apply nodup_of_map_toNat
  simp only [List.map_cons, List.map_nil, tag_nil_toNat, tag_cons_toNat, tag_sym_toNat,
    tag_num_toNat, tag_u64_toNat, tag_comm_toNat, tag_closure_toNat, tag_recClosure_toNat]
  decide

private theorem allCtrlTags_nodup :
    ([Tag.nil, Tag.cons, Tag.sym, Tag.num, Tag.u64, Tag.comm, Tag.closure, Tag.recClosure,
      Tag.var, Tag.lookupCtrl, Tag.lam, Tag.letrec, Tag.app, Tag.let_, Tag.ifExpr,
      Tag.unopExpr, Tag.binopExpr] : List VestaFp).Nodup := by
  apply nodup_of_map_toNat
  simp only [List.map_cons, List.map_nil, tag_nil_toNat, tag_cons_toNat, tag_sym_toNat,
    tag_num_toNat, tag_u64_toNat, tag_comm_toNat, tag_closure_toNat, tag_recClosure_toNat,
    tag_var_toNat, tag_lookupCtrl_toNat, tag_lam_toNat, tag_letrec_toNat, tag_app_toNat,
    tag_let_toNat, tag_ifExpr_toNat, tag_unopExpr_toNat, tag_binopExpr_toNat]
  decide

private theorem valTags_sum_eq_ite (x : VestaFp) :
    (if x = Tag.nil then (1 : VestaFp) else 0) +
    (if x = Tag.cons then 1 else 0) +
    (if x = Tag.sym then 1 else 0) +
    (if x = Tag.num then 1 else 0) +
    (if x = Tag.u64 then 1 else 0) +
    (if x = Tag.comm then 1 else 0) +
    (if x = Tag.closure then 1 else 0) +
    (if x = Tag.recClosure then 1 else 0) =
      if x ∈ ([Tag.nil, Tag.cons, Tag.sym, Tag.num, Tag.u64, Tag.comm,
        Tag.closure, Tag.recClosure] : List VestaFp)
      then 1 else 0 := by
  have h := sum_ite_eq_of_nodup x _ valTags_nodup
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [← h]; ring

private theorem allCtrlTags_sum_eq_ite (x : VestaFp) :
    ((if x = Tag.nil then (1 : VestaFp) else 0) +
     (if x = Tag.cons then 1 else 0) +
     (if x = Tag.sym then 1 else 0) +
     (if x = Tag.num then 1 else 0) +
     (if x = Tag.u64 then 1 else 0) +
     (if x = Tag.comm then 1 else 0) +
     (if x = Tag.closure then 1 else 0) +
     (if x = Tag.recClosure then 1 else 0)) +
    (if x = Tag.var then 1 else 0) +
    (if x = Tag.lookupCtrl then 1 else 0) +
    (if x = Tag.lam then 1 else 0) +
    (if x = Tag.letrec then 1 else 0) +
    (if x = Tag.app then 1 else 0) +
    (if x = Tag.let_ then 1 else 0) +
    (if x = Tag.ifExpr then 1 else 0) +
    (if x = Tag.unopExpr then 1 else 0) +
    (if x = Tag.binopExpr then 1 else 0) =
      if x ∈ ([Tag.nil, Tag.cons, Tag.sym, Tag.num, Tag.u64, Tag.comm, Tag.closure, Tag.recClosure,
        Tag.var, Tag.lookupCtrl, Tag.lam, Tag.letrec, Tag.app, Tag.let_, Tag.ifExpr,
        Tag.unopExpr, Tag.binopExpr] : List VestaFp)
      then 1 else 0 := by
  have h := sum_ite_eq_of_nodup x _ allCtrlTags_nodup
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [← h]; ring

private theorem tag_terminal_ne_error : Tag.terminal ≠ Tag.error :=
  tag_ne_of_toNat_ne (by simp)

private theorem isBool_stutterSum (x : VestaFp) :
    IsBool ((if x = Tag.terminal then (1 : VestaFp) else 0) +
      if x = Tag.error then 1 else 0) :=
  isBool_add_of_disjoint (isBool_ite_eq _ _) (isBool_ite_eq _ _) fun ⟨h1, h2⟩ => by
    split_ifs at h1 h2 with ht he
    · exact tag_terminal_ne_error (ht.symm.trans he)
    · exact zero_ne_one h2
    · exact zero_ne_one h1
    · exact zero_ne_one h1

private theorem encodeVal_tag_mem_valTags (v : Lang.Val) :
    (Lang.encodeVal v).tag ∈
      ([Tag.nil, Tag.cons, Tag.sym, Tag.num, Tag.u64, Tag.comm,
        Tag.closure, Tag.recClosure] : List VestaFp) := by
  cases v <;> simp [Lang.encodeVal, nilPtr]

private theorem encodeVal_tag_ne_nonVal (v : Lang.Val) (t : VestaFp) (ht : 8 ≤ t.toNat) :
    (Lang.encodeVal v).tag ≠ t := by
  intro h
  have hle := encodeVal_tag_le_7 v
  have := congrArg VestaFp.toNat h
  omega

private theorem nonVal_tag_not_mem_valTags (t : VestaFp) (ht : 8 ≤ t.toNat) :
    t ∉ ([Tag.nil, Tag.cons, Tag.sym, Tag.num, Tag.u64, Tag.comm,
      Tag.closure, Tag.recClosure] : List VestaFp) := by
  intro hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at ht

private theorem boolAnd_eq_mul {a b : VestaFp} (ha : IsBool a) (hb : IsBool b) :
    (if a = 1 ∧ b = 1 then (1 : VestaFp) else 0) = a * b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private theorem lurkStep_sels_oneHot {H : Type} (env : Env VestaFp)
    (isStutter isRunning ctrlIsVal ctrlIsVar ctrlIsLookup ctrlIsLam ctrlIsLetrec ctrlIsApp
     ctrlIsLet ctrlIsIf ctrlIsUnop ctrlIsBinop knownCtrl
     selVal selVar selLookup selLam selLetrec selApp selLet selIf selUnop selBinop selUnknown :
      Lin VestaFp)
    (hStutB : IsBool (isStutter.eval env))
    (hRun : isRunning.eval env = 1 - isStutter.eval env)
    (hValB : IsBool (ctrlIsVal.eval env))
    (hVarB : IsBool (ctrlIsVar.eval env))
    (hLkB : IsBool (ctrlIsLookup.eval env))
    (hLamB : IsBool (ctrlIsLam.eval env))
    (hLrB : IsBool (ctrlIsLetrec.eval env))
    (hAppB : IsBool (ctrlIsApp.eval env))
    (hLetB : IsBool (ctrlIsLet.eval env))
    (hIfB : IsBool (ctrlIsIf.eval env))
    (hUnB : IsBool (ctrlIsUnop.eval env))
    (hBinB : IsBool (ctrlIsBinop.eval env))
    (hKnownB : IsBool (knownCtrl.eval env))
    (hKnown : knownCtrl.eval env =
      ctrlIsVal.eval env + ctrlIsVar.eval env + ctrlIsLookup.eval env + ctrlIsLam.eval env +
      ctrlIsLetrec.eval env + ctrlIsApp.eval env + ctrlIsLet.eval env + ctrlIsIf.eval env +
      ctrlIsUnop.eval env + ctrlIsBinop.eval env)
    (hsVal : selVal.eval env = if isRunning.eval env = 1 ∧ ctrlIsVal.eval env = 1 then 1 else 0)
    (hsVar : selVar.eval env = if isRunning.eval env = 1 ∧ ctrlIsVar.eval env = 1 then 1 else 0)
    (hsLk : selLookup.eval env = if isRunning.eval env = 1 ∧ ctrlIsLookup.eval env = 1 then 1 else 0)
    (hsLam : selLam.eval env = if isRunning.eval env = 1 ∧ ctrlIsLam.eval env = 1 then 1 else 0)
    (hsLr : selLetrec.eval env = if isRunning.eval env = 1 ∧ ctrlIsLetrec.eval env = 1 then 1 else 0)
    (hsApp : selApp.eval env = if isRunning.eval env = 1 ∧ ctrlIsApp.eval env = 1 then 1 else 0)
    (hsLet : selLet.eval env = if isRunning.eval env = 1 ∧ ctrlIsLet.eval env = 1 then 1 else 0)
    (hsIf : selIf.eval env = if isRunning.eval env = 1 ∧ ctrlIsIf.eval env = 1 then 1 else 0)
    (hsUn : selUnop.eval env = if isRunning.eval env = 1 ∧ ctrlIsUnop.eval env = 1 then 1 else 0)
    (hsBin : selBinop.eval env = if isRunning.eval env = 1 ∧ ctrlIsBinop.eval env = 1 then 1 else 0)
    (hsUnk : selUnknown.eval env =
      if isRunning.eval env = 1 ∧ (1 - knownCtrl.eval env) = 1 then 1 else 0) :
    (assertOneHotStrictSpec (F := VestaFp) (H := H)).prop
      (evalShape (In := ListOf Single) env [
        isStutter, selVal, selVar, selLookup, selLam, selLetrec,
        selApp, selLet, selIf, selUnop, selBinop, selUnknown]) := by
  have hRunB : IsBool (isRunning.eval env) := by rw [hRun]; exact isBool_one_sub hStutB
  have hUnkB : IsBool (1 - knownCtrl.eval env) := isBool_one_sub hKnownB
  simp only [assertOneHotStrictSpec, evalShape_listOf, evalShape_single, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, List.sum_cons, List.sum_nil, add_zero]
  refine ⟨?_, ?_, by simp only [List.length_cons, List.length_nil]; decide⟩
  · intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hStutB
    · rw [hsVal]; split_ifs <;> simp [IsBool]
    · rw [hsVar]; split_ifs <;> simp [IsBool]
    · rw [hsLk]; split_ifs <;> simp [IsBool]
    · rw [hsLam]; split_ifs <;> simp [IsBool]
    · rw [hsLr]; split_ifs <;> simp [IsBool]
    · rw [hsApp]; split_ifs <;> simp [IsBool]
    · rw [hsLet]; split_ifs <;> simp [IsBool]
    · rw [hsIf]; split_ifs <;> simp [IsBool]
    · rw [hsUn]; split_ifs <;> simp [IsBool]
    · rw [hsBin]; split_ifs <;> simp [IsBool]
    · rw [hsUnk]; split_ifs <;> simp [IsBool]
  · rw [hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk,
      boolAnd_eq_mul hRunB hValB, boolAnd_eq_mul hRunB hVarB, boolAnd_eq_mul hRunB hLkB,
      boolAnd_eq_mul hRunB hLamB, boolAnd_eq_mul hRunB hLrB, boolAnd_eq_mul hRunB hAppB,
      boolAnd_eq_mul hRunB hLetB, boolAnd_eq_mul hRunB hIfB, boolAnd_eq_mul hRunB hUnB,
      boolAnd_eq_mul hRunB hBinB, boolAnd_eq_mul hRunB hUnkB, hRun, hKnown]
    ring

private theorem finish_stepOut_route (env : Env VestaFp)
    (chosen : StepOut (Lin VestaFp)) (outCtrl outEnv outCont : Ptr (Lin VestaFp))
    (st' : Lang.State)
    (hmatch : stepOutMatchesState (evalShape (In := StepOut) env chosen) st')
    (hCtrl : evalShape (In := Ptr) env outCtrl =
      if chosen.isErr.eval env = 1 then nilPtr else evalShape (In := Ptr) env chosen.ctrl)
    (hEnv : evalShape (In := Ptr) env outEnv =
      if chosen.isErr.eval env = 1 then envEmptyPtr else evalShape (In := Ptr) env chosen.env)
    (hCont : evalShape (In := Ptr) env outCont =
      if chosen.isErr.eval env = 1 then errorContPtr else evalShape (In := Ptr) env chosen.cont) :
    evalShape (In := Vec 6) env
      #v[outCtrl.tag, outCtrl.hash, outEnv.tag, outEnv.hash, outCont.tag, outCont.hash] =
    Lang.encodeState st' := by
  obtain ⟨hBool, hBody⟩ := hmatch
  simp only [evalShape_stepOut] at hBool hBody
  have hc0 : outCtrl.tag.eval env = (evalShape (In := Ptr) env outCtrl).tag := rfl
  have hc1 : outCtrl.hash.eval env = (evalShape (In := Ptr) env outCtrl).hash := rfl
  have he0 : outEnv.tag.eval env = (evalShape (In := Ptr) env outEnv).tag := rfl
  have he1 : outEnv.hash.eval env = (evalShape (In := Ptr) env outEnv).hash := rfl
  have hk0 : outCont.tag.eval env = (evalShape (In := Ptr) env outCont).tag := rfl
  have hk1 : outCont.hash.eval env = (evalShape (In := Ptr) env outCont).hash := rfl
  ext i hi
  simp only [evalShape_vecOf, evalShape_single, Vector.getElem_map]
  rcases hBool with h0 | h1
  · simp only [h0, zero_ne_one, ↓reduceIte] at hBody hCtrl hEnv hCont
    obtain ⟨hC, hE, hK⟩ := hBody
    rw [hC] at hCtrl; rw [hE] at hEnv; rw [hK] at hCont
    match i with
    | 0 => simpa [Lang.encodeState] using congrArg Ptr.tag hCtrl
    | 1 => simpa [Lang.encodeState] using congrArg Ptr.hash hCtrl
    | 2 => simpa [Lang.encodeState] using congrArg Ptr.tag hEnv
    | 3 => simpa [Lang.encodeState] using congrArg Ptr.hash hEnv
    | 4 => simpa [Lang.encodeState] using congrArg Ptr.tag hCont
    | 5 => simpa [Lang.encodeState] using congrArg Ptr.hash hCont
  · simp only [h1, ↓reduceIte] at hBody hCtrl hEnv hCont
    subst hBody
    match i with
    | 0 => simpa [Lang.encodeState, Lang.State.errorState, Lang.encodeControl, Lang.encodeExpr,
        Lang.encodeVal] using congrArg Ptr.tag hCtrl
    | 1 => simpa [Lang.encodeState, Lang.State.errorState, Lang.encodeControl, Lang.encodeExpr,
        Lang.encodeVal] using congrArg Ptr.hash hCtrl
    | 2 => simpa [Lang.encodeState, Lang.State.errorState, Lang.encodeEnv] using congrArg Ptr.tag hEnv
    | 3 => simpa [Lang.encodeState, Lang.State.errorState, Lang.encodeEnv] using congrArg Ptr.hash hEnv
    | 4 => simpa [Lang.encodeState, Lang.State.errorState, Lang.encodeCont] using congrArg Ptr.tag hCont
    | 5 => simpa [Lang.encodeState, Lang.State.errorState, Lang.encodeCont] using congrArg Ptr.hash hCont

variable {H : Type}

/-- Explicit finite Poseidon query list for one `lurkStepBody` frame (`AUD-27`, revising `D60`):
all AST/environment/continuation encoding queries for `st`, all commitment oracle preimage
queries for `st`, and all live Poseidon permutation calls executed by the R1CS constraints of
`lurkStepBody proj zIn` under `env`. Every entry carries one of the three active Lurk domain tags. -/
def lurkStepQueries (proj : H → Store) (co : Lang.CommOracle)
    (st : Lang.State) (n : Nat) (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6) :
    List (Vector VestaFp 5) :=
  stateQueries st ++ oracleStepQueries co st ++
    circuitPoseidonQueries env ((lurkStepBody proj zIn).ops n)

theorem allActiveDomainTags_lurkStepQueries (proj : H → Store) (co : Lang.CommOracle)
    (st : Lang.State) (n : Nat) (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6) :
    AllActiveDomainTags (lurkStepQueries proj co st n env zIn) :=
  allActiveDomainTags_append
    (allActiveDomainTags_append (allActiveDomainTags_stateQueries st)
      (allActiveDomainTags_oracleStepQueries co st))
    (allActiveDomainTags_circuitPoseidonQueries env _)

/-- Non-vacuous relational postcondition for `lurkStepBody` (`AUD-27`, `AUD-31`):
there exists a concrete witness assignment `env` satisfying the `lurkStepBody` constraints on an
input wire vector evaluating to `zIn` whose output wire vector evaluates to `zOut`.
This avoids putting an existential `HasLane1Collision` inside `Spec.post` (which would be
vacuously true by pigeonhole) while letting `Nova/IVC.lean`'s `StepChain` carry concrete per-cycle
witnesses straight into `lurkStepBody_sound_queries` for finite-query collision extraction. -/
def LurkStepBodyRel (zIn zOut : Vector VestaFp 6) : Prop :=
  ∃ (H' : Type) (proj' : H' → Store) (n : Nat) (zInW : Vector (Lin VestaFp) 6) (env : Env VestaFp),
    evalShape (In := Vec 6) env zInW = zIn ∧
    ConstraintsHold env ((lurkStepBody proj' zInW).ops n) ∧
    evalShape (In := Vec 6) env ((lurkStepBody proj' zInW).output n) = zOut

/-- Top-level `Spec` for `lurkStepBody proj` relative to a well-formed commitment oracle `co`
(without `CommOracleCoversStep`, `AUD-26` Option 1; non-vacuous `LurkStepBodyRel`, `AUD-27`). -/
def lurkStepBodySpec (proj : H → Store) (co : Lang.CommOracle) :
    Spec VestaFp H (Vec 6) (Vec 6) where
  pre _ := True
  advice h zIn :=
    ∃ st : Lang.State, State.WellFormed st ∧ State.ShortSyms st ∧
      zIn = Lang.encodeState st ∧ StepStoreReady (proj h) co st
  post := LurkStepBodyRel

private theorem bind_opaque_sound_q {α β : Type}
    {c : Circuit VestaFp H α} {f : α → Circuit VestaFp H β} {P : β → Prop}
    {n : Nat} {env : Env VestaFp} {qs : List (Vector VestaFp 5)}
    (hc : ConstraintsHold env ((Bind.bind c f).ops n))
    (hqs : ∀ q ∈ circuitPoseidonQueries env ((Bind.bind c f).ops n), q ∈ qs)
    (hcont : ∀ (a : α) (m : Nat), a = c.output n →
      ConstraintsHold env (c.ops n) →
      (∀ q ∈ circuitPoseidonQueries env (c.ops n), q ∈ qs) →
      ConstraintsHold env ((f a).ops m) →
      (∀ q ∈ circuitPoseidonQueries env ((f a).ops m), q ∈ qs) →
      P ((f a).output m)) :
    P ((Bind.bind c f).output n) := by
  rw [Circuit.constraintsHold_bind_eq] at hc
  rw [Circuit.ops_bind] at hqs
  rw [Circuit.output_bind_eq]
  exact hcont (c.output n) (n + c.size n) rfl hc.1
    (fun q hq => hqs q (mem_circuitPoseidonQueries_append_left hq))
    hc.2
    (fun q hq => hqs q (mem_circuitPoseidonQueries_append_right hq))

private theorem evalShape_listOf_both_stepOut_cons (env : Env VestaFp)
    (p : Lin VestaFp × StepOut (Lin VestaFp)) (ps : List (Lin VestaFp × StepOut (Lin VestaFp))) :
    evalShape (In := ListOf (Both Single StepOut)) env (p :: ps) =
      (p.1.eval env, evalShape (In := StepOut) env p.2) ::
        evalShape (In := ListOf (Both Single StepOut)) env ps := rfl

private theorem evalShape_listOf_both_stepOut_nil (env : Env VestaFp) :
    evalShape (In := ListOf (Both Single StepOut)) env [] = [] := rfl

private theorem list_sum_map_fst_evalShape_eq (env : Env VestaFp)
    (l : List (Lin VestaFp × StepOut (Lin VestaFp))) :
    (List.map Prod.fst (evalShape (In := ListOf (Both Single StepOut)) env l)).sum =
      (evalShape (In := ListOf Single) env (l.map Prod.fst)).sum := by
  congr 1
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rw [evalShape_listOf_both_stepOut_cons, List.map_cons, List.map_cons, evalShape_listOf,
      List.map_cons, evalShape_single]
    rw [← evalShape_listOf (S := Single), ih]

set_option maxHeartbeats 4000000 in
/-- Semantic soundness of `lurkStepBody proj` with explicit finite-query collision extraction
(`AUD-27`, revising `D60`): any witness `env` satisfying `lurkStepBody proj zIn` on an encoded
well-formed short-symbol state `st` yields either:
1. `HasLane1Collision (lurkStepQueries proj co st n env zIn)` over the explicit finite query list
   of `st`, `co`, and live Poseidon calls in `lurkStepBody`, OR
2. a valid monotonic oracle extension `co'` and next state `st'` with `CEK.step? co' st = some st'`
   whose encoding equals the evaluated output wires, OR
3. `StepOpensOpaqueCompound co st`. -/
theorem lurkStepBody_sound_queries (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co)
    (n : Nat) (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6)
    (st : Lang.State) (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hzIn : evalShape (In := Vec 6) env zIn = Lang.encodeState st)
    (hc : ConstraintsHold env ((lurkStepBody proj zIn).ops n)) :
    HasLane1Collision (lurkStepQueries proj co st n env zIn) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
        CommOracle.WellFormed co' ∧
        ∃ st' : Lang.State, State.WellFormed st' ∧ State.ShortSyms st' ∧
          Lang.CEK.step? co' st = some st' ∧
          evalShape (In := Vec 6) env ((lurkStepBody proj zIn).output n) = Lang.encodeState st') ∨
      StepOpensOpaqueCompound co st := by
  have hctrl : evalShape (In := Ptr) env ⟨zIn[0], zIn[1]⟩ = Lang.encodeControl st.control := by
    have h0 := congrArg (fun v : Vector VestaFp 6 => v[0]) hzIn
    have h1 := congrArg (fun v : Vector VestaFp 6 => v[1]) hzIn
    cases hc' : Lang.encodeControl st.control
    simp only [evalShape_vec, Vector.getElem_map, Lang.encodeState, hc'] at h0 h1
    simp [evalShape_ptr, h0, h1]
  have henv : evalShape (In := Ptr) env ⟨zIn[2], zIn[3]⟩ = Lang.encodeEnv st.env := by
    have h2 := congrArg (fun v : Vector VestaFp 6 => v[2]) hzIn
    have h3 := congrArg (fun v : Vector VestaFp 6 => v[3]) hzIn
    cases he' : Lang.encodeEnv st.env
    simp only [evalShape_vec, Vector.getElem_map, Lang.encodeState, he'] at h2 h3
    simp [evalShape_ptr, h2, h3]
  have hcont : evalShape (In := Ptr) env ⟨zIn[4], zIn[5]⟩ = Lang.encodeCont st.cont := by
    have h4 := congrArg (fun v : Vector VestaFp 6 => v[4]) hzIn
    have h5 := congrArg (fun v : Vector VestaFp 6 => v[5]) hzIn
    cases hk' : Lang.encodeCont st.cont
    simp only [evalShape_vec, Vector.getElem_map, Lang.encodeState, hk'] at h4 h5
    simp [evalShape_ptr, h4, h5]
  set qs := lurkStepQueries proj co st n env zIn
  have hstQs : ∀ q ∈ stateQueries st, q ∈ qs := fun q hq =>
    List.mem_append_left _ (List.mem_append_left _ hq)
  have horQs : ∀ q ∈ oracleStepQueries co st, q ∈ qs := fun q hq =>
    List.mem_append_left _ (List.mem_append_right _ hq)
  have hqs : ∀ q ∈ circuitPoseidonQueries env ((lurkStepBody proj zIn).ops n), q ∈ qs :=
    fun q hq => List.mem_append_right _ hq
  let P : Vector (Lin VestaFp) 6 → Prop := fun res =>
    HasLane1Collision qs ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
        CommOracle.WellFormed co' ∧
        ∃ st' : Lang.State, State.WellFormed st' ∧ State.ShortSyms st' ∧
          Lang.CEK.step? co' st = some st' ∧ evalShape (In := Vec 6) env res = Lang.encodeState st') ∨
      StepOpensOpaqueCompound co st
  change P ((lurkStepBody proj zIn).output n)
  dsimp only [lurkStepBody] at hc hqs ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  have hqs := fun q hq => hqs q (mem_circuitPoseidonQueries_scope hq)
  have hisEq := (isEqual_verified (F := VestaFp) (H := H)).implements.sound
  have hAnd := boolAnd_sound (F := VestaFp) (H := H)
  -- Stutter
  refine bind_sound_step_q (P := P) (x := (zIn[4], .const Tag.terminal)) hisEq hc hqs trivial fun isTerminal _ hisTerminal hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (zIn[4], .const Tag.error)) hisEq hc hqs trivial fun isError _ hisError hc hqs => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hisTerminal hisError
  have hStutB : IsBool ((isTerminal + isError).eval env) := by
    rw [Lin.eval_add, hisTerminal, hisError]; exact isBool_stutterSum _
  have hRunB : IsBool ((1 - (isTerminal + isError)).eval env) := by
    simp only [Lin.eval_sub, Lin.eval_one]; exact isBool_one_sub hStutB
  -- Control tags
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.nil)) hisEq hc hqs trivial fun cNil _ hcNil hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.cons)) hisEq hc hqs trivial fun cCons _ hcCons hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.sym)) hisEq hc hqs trivial fun cSym _ hcSym hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.num)) hisEq hc hqs trivial fun cNum _ hcNum hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.u64)) hisEq hc hqs trivial fun cU64 _ hcU64 hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.comm)) hisEq hc hqs trivial fun cComm _ hcComm hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.closure)) hisEq hc hqs trivial fun cClos _ hcClos hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.recClosure)) hisEq hc hqs trivial fun cRecClos _ hcRecClos hc hqs => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const]
    at hcNil hcCons hcSym hcNum hcU64 hcComm hcClos hcRecClos
  refine bind_sound_step_q (P := P) (materialize_sound (F := VestaFp) (H := H) "ctrlIsVal") hc hqs trivial fun ctrlIsVal _ hctrlIsVal hc hqs => ?_
  simp only [materializeSpec, evalShape_single, Lin.eval_add] at hctrlIsVal
  have hValB : IsBool (ctrlIsVal.eval env) := by
    rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos, valTags_sum_eq_ite]
    split_ifs <;> simp [IsBool]
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.var)) hisEq hc hqs trivial fun ctrlIsVar _ hctrlIsVar hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.lookupCtrl)) hisEq hc hqs trivial fun ctrlIsLookup _ hctrlIsLookup hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.lam)) hisEq hc hqs trivial fun ctrlIsLam _ hctrlIsLam hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.letrec)) hisEq hc hqs trivial fun ctrlIsLetrec _ hctrlIsLetrec hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.app)) hisEq hc hqs trivial fun ctrlIsApp _ hctrlIsApp hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.let_)) hisEq hc hqs trivial fun ctrlIsLet _ hctrlIsLet hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.ifExpr)) hisEq hc hqs trivial fun ctrlIsIf _ hctrlIsIf hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.unopExpr)) hisEq hc hqs trivial fun ctrlIsUnop _ hctrlIsUnop hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (zIn[0], .const Tag.binopExpr)) hisEq hc hqs trivial fun ctrlIsBinop _ hctrlIsBinop hc hqs => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const]
    at hctrlIsVar hctrlIsLookup hctrlIsLam hctrlIsLetrec hctrlIsApp hctrlIsLet hctrlIsIf hctrlIsUnop hctrlIsBinop
  have hVarB : IsBool (ctrlIsVar.eval env) := by rw [hctrlIsVar]; exact isBool_ite_eq _ _
  have hLkB : IsBool (ctrlIsLookup.eval env) := by rw [hctrlIsLookup]; exact isBool_ite_eq _ _
  have hLamB : IsBool (ctrlIsLam.eval env) := by rw [hctrlIsLam]; exact isBool_ite_eq _ _
  have hLrB : IsBool (ctrlIsLetrec.eval env) := by rw [hctrlIsLetrec]; exact isBool_ite_eq _ _
  have hAppB : IsBool (ctrlIsApp.eval env) := by rw [hctrlIsApp]; exact isBool_ite_eq _ _
  have hLetB : IsBool (ctrlIsLet.eval env) := by rw [hctrlIsLet]; exact isBool_ite_eq _ _
  have hIfB : IsBool (ctrlIsIf.eval env) := by rw [hctrlIsIf]; exact isBool_ite_eq _ _
  have hUnB : IsBool (ctrlIsUnop.eval env) := by rw [hctrlIsUnop]; exact isBool_ite_eq _ _
  have hBinB : IsBool (ctrlIsBinop.eval env) := by rw [hctrlIsBinop]; exact isBool_ite_eq _ _
  refine bind_sound_step_q (P := P) (materialize_sound (F := VestaFp) (H := H) "knownCtrl") hc hqs trivial fun knownCtrl _ hknownCtrl hc hqs => ?_
  simp only [materializeSpec, evalShape_single, Lin.eval_add] at hknownCtrl
  have hKnownB : IsBool (knownCtrl.eval env) := by
    rw [hknownCtrl, hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
      hctrlIsVar, hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
      hctrlIsUnop, hctrlIsBinop, allCtrlTags_sum_eq_ite]
    split_ifs <;> simp [IsBool]
  have hUnkB : IsBool ((1 - knownCtrl).eval env) := by
    simp only [Lin.eval_sub, Lin.eval_one]; exact isBool_one_sub hKnownB
  -- Active rule selectors
  refine bind_sound_step_q (P := P) (x := (1 - (isTerminal + isError), ctrlIsVal)) hAnd hc hqs ⟨hRunB, hValB⟩ fun selVal _ hselVal hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (1 - (isTerminal + isError), ctrlIsVar)) hAnd hc hqs ⟨hRunB, hVarB⟩ fun selVar _ hselVar hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (1 - (isTerminal + isError), ctrlIsLookup)) hAnd hc hqs ⟨hRunB, hLkB⟩ fun selLookup _ hselLookup hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (1 - (isTerminal + isError), ctrlIsLam)) hAnd hc hqs ⟨hRunB, hLamB⟩ fun selLam _ hselLam hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (1 - (isTerminal + isError), ctrlIsLetrec)) hAnd hc hqs ⟨hRunB, hLrB⟩ fun selLetrec _ hselLetrec hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (1 - (isTerminal + isError), ctrlIsApp)) hAnd hc hqs ⟨hRunB, hAppB⟩ fun selApp _ hselApp hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (1 - (isTerminal + isError), ctrlIsLet)) hAnd hc hqs ⟨hRunB, hLetB⟩ fun selLet _ hselLet hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (1 - (isTerminal + isError), ctrlIsIf)) hAnd hc hqs ⟨hRunB, hIfB⟩ fun selIf _ hselIf hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (1 - (isTerminal + isError), ctrlIsUnop)) hAnd hc hqs ⟨hRunB, hUnB⟩ fun selUnop _ hselUnop hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (1 - (isTerminal + isError), ctrlIsBinop)) hAnd hc hqs ⟨hRunB, hBinB⟩ fun selBinop _ hselBinop hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (1 - (isTerminal + isError), 1 - knownCtrl)) hAnd hc hqs ⟨hRunB, hUnkB⟩ fun selUnknown _ hselUnknown hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_add, Lin.eval_one]
    at hselVal hselVar hselLookup hselLam hselLetrec hselApp hselLet hselIf hselUnop hselBinop hselUnknown
  -- assertOneHotStrict
  refine bind_opaque_sound_q (P := P) hc hqs fun _ mVal _ hcOneHot _ hc hqs => ?_
  have hOneHot := (assertOneHotStrict_implements (F := VestaFp) (H := H)).sound _ env _ trivial hcOneHot
  -- Sub-gadgets
  refine bind_opaque_sound_q (P := P) hc hqs fun valRes mVarLk hvalResEq hcVal hqsVal hc hqs => ?_
  refine bind_opaque_sound_q (P := P) hc hqs fun varLkOut mComp hvarLkOutEq hcVarLk hqsVarLk hc hqs => ?_
  refine bind_opaque_sound_q (P := P) hc hqs fun compOut _ hcompOutEq hcComp hqsComp hc _ => ?_
  -- caseSelectOneHotStepOut
  have hSumOne : (caseSelectOneHotStepOutSpec (H := H)).pre
      (evalShape (In := ListOf (Both Single StepOut)) env [
        (isTerminal + isError, ⟨⟨zIn[0], zIn[1]⟩, ⟨zIn[2], zIn[3]⟩, ⟨zIn[4], zIn[5]⟩, 0⟩),
        (selVal, valRes.1), (selVar, varLkOut.1), (selLookup, varLkOut.2),
        (selLam, compOut.lam), (selLetrec, compOut.letrec), (selApp, compOut.app),
        (selLet, compOut.let_), (selIf, compOut.ifExpr), (selUnop, compOut.unopExpr),
        (selBinop, compOut.binopExpr), (selUnknown, errorStepOut)]) := by
    right
    rw [list_sum_map_fst_evalShape_eq]
    exact hOneHot.2.1
  refine bind_sound_step (P := P) (caseSelectOneHotStepOut_sound (H := H)) hc hSumOne
    fun chosen _ hchosen hc => ?_
  simp only [caseSelectOneHotStepOutSpec, evalShape_listOf_both_stepOut_cons,
    evalShape_listOf_both_stepOut_nil, Lin.eval_add] at hchosen
  have hvalSub : ∀ q ∈ stateQueries st ++ oracleStepQueries co st ++
      circuitPoseidonQueries env
        ((stepValCont proj selVal ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩).ops mVal),
      q ∈ qs := by
    intro q hq
    rcases List.mem_append.mp hq with hq1 | hq2
    · rcases List.mem_append.mp hq1 with hq1a | hq1b
      · exact hstQs q hq1a
      · exact horQs q hq1b
    · exact hqsVal q hq2
  have hvarLkSub : ∀ q ∈ stateQueries st ++
      circuitPoseidonQueries env
        ((stepVarLookup proj selVar selLookup ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩).ops mVarLk),
      q ∈ qs := by
    intro q hq
    rcases List.mem_append.mp hq with hq1 | hq2
    · exact hstQs q hq1
    · exact hqsVarLk q hq2
  have hcompSub : ∀ q ∈ stateQueries st ++
      circuitPoseidonQueries env
        ((stepCompoundExpr proj selLam selLetrec selApp selLet selIf selUnop selBinop
          ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩).ops mComp),
      q ∈ qs := by
    intro q hq
    rcases List.mem_append.mp hq with hq1 | hq2
    · exact hstQs q hq1
    · exact hqsComp q hq2
  -- Derive step transition (or finite-query collision, or uncovered open/secret awaiting pooled u64 check)
  have hStep : HasLane1Collision qs ∨
      (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
        Lang.CEK.step? co' st = some st' ∧
        stepOutMatchesState (evalShape (In := StepOut) env chosen) st') ∨
      ((1 - (isTerminal + isError)).eval env = 1 ∧ chosen.isErr.eval env = 0 ∧
        (((if chosen.ctrl.tag.eval env = Tag.u64 then chosen.ctrl.hash.eval env else 0) +
            valRes.2.eval env).toNat < 2 ^ 64 →
          (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
            Lang.CEK.step? co' st = some st' ∧
            stepOutMatchesState (evalShape (In := StepOut) env chosen) st') ∨
          StepOpensOpaqueCompound co st)) := by
    have liftStep :
        (HasLane1Collision qs ∨
          ∃ st', Lang.CEK.step? co st = some st' ∧
            stepOutMatchesState (evalShape (In := StepOut) env chosen) st') →
        HasLane1Collision qs ∨
          (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
            Lang.CEK.step? co' st = some st' ∧
            stepOutMatchesState (evalShape (In := StepOut) env chosen) st') ∨
          ((1 - (isTerminal + isError)).eval env = 1 ∧ chosen.isErr.eval env = 0 ∧
            (((if chosen.ctrl.tag.eval env = Tag.u64 then chosen.ctrl.hash.eval env else 0) +
                valRes.2.eval env).toNat < 2 ^ 64 →
              (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
                Lang.CEK.step? co' st = some st' ∧
                stepOutMatchesState (evalShape (In := StepOut) env chosen) st') ∨
              StepOpensOpaqueCompound co st)) := by
      intro h
      rcases h with hcol | ⟨st', hst', hm⟩
      · exact Or.inl hcol
      · exact Or.inr (Or.inl ⟨co, st', LurkProofs.Lang.OracleExtends.refl co, hCoWF, hst', hm⟩)
    have hcontTag : zIn[4].eval env = (Lang.encodeCont st.cont).tag := congrArg Ptr.tag hcont
    have hctrlTag : zIn[0].eval env = (Lang.encodeControl st.control).tag := congrArg Ptr.tag hctrl
    by_cases hstop : st.cont = .terminal ∨ st.cont = .error
    · apply liftStep
      have hst1 : isTerminal.eval env + isError.eval env = 1 := by
        rcases hstop with ht | he
        · simp [hisTerminal, hisError, hcontTag, ht, Lang.encodeCont, terminalPtr, tag_terminal_ne_error]
        · simp [hisTerminal, hisError, hcontTag, he, Lang.encodeCont, errorContPtr, tag_terminal_ne_error.symm]
      have hrun0 : 1 - (isTerminal.eval env + isError.eval env) = 0 := by rw [hst1, sub_self]
      rw [hchosen, hst1]
      simp only [hselVal, hselVar, hselLookup, hselLam, hselLetrec, hselApp, hselLet, hselIf,
        hselUnop, hselBinop, hselUnknown, hrun0, zero_ne_one, false_and, ↓reduceIte]
      rw [weightedSumStepOut_cons_one _ _ (by simp)]
      refine Or.inr ⟨st, ?_, ?_⟩
      · rcases st with ⟨c, e, k⟩; simp only at hstop
        rcases hstop with rfl | rfl <;> rfl
      · refine ⟨Or.inl (by simp), ?_⟩
        simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ↓reduceIte]
        exact ⟨hctrl, henv, hcont⟩
    · push Not at hstop
      have hst0 : isTerminal.eval env + isError.eval env = 0 := by
        have hnt : zIn[4].eval env ≠ Tag.terminal := by
          rw [hcontTag]; intro h
          have heq : Lang.encodeCont st.cont = ⟨Tag.terminal, (Lang.encodeCont st.cont).hash⟩ := by
            cases hk' : Lang.encodeCont st.cont; rw [hk'] at h; simp at h; subst h; rfl
          exact hstop.1 (encodeCont_eq_terminal heq).1
        have hne : zIn[4].eval env ≠ Tag.error := by
          rw [hcontTag]; intro h
          have heq : Lang.encodeCont st.cont = ⟨Tag.error, (Lang.encodeCont st.cont).hash⟩ := by
            cases hk' : Lang.encodeCont st.cont; rw [hk'] at h; simp at h; subst h; rfl
          exact hstop.2 (encodeCont_eq_error heq).1
        simp [hisTerminal, hisError, hnt, hne]
      have hrun1 : 1 - (isTerminal.eval env + isError.eval env) = 1 := by rw [hst0, sub_zero]
      -- Helper to close each non-stutter branch by dispatching on `st.control`
      cases hstCtrl : st.control with
      | lookup idx =>
        apply liftStep
        have ht : zIn[0].eval env = Tag.lookupCtrl := by rw [hctrlTag, hstCtrl]; rfl
        have hcv0 : ctrlIsVal.eval env = 0 := by
          rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
            valTags_sum_eq_ite, ht]
          simp [nonVal_tag_not_mem_valTags Tag.lookupCtrl (by simp)]
        have hsel_lk : selLookup.eval env = 1 := by simp [hselLookup, hrun1, hctrlIsLookup, ht]
        have hsel_v0 : selVar.eval env = 0 := by simp [hselVar, hctrlIsVar, ht, tag_ne_of_toNat_ne]
        have hchosen_eq : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env varLkOut.2 := by
          rw [hchosen, hst0, hselVal, hselVar, hselLookup, hselLam, hselLetrec, hselApp, hselLet,
            hselIf, hselUnop, hselBinop, hselUnknown, hknownCtrl, hrun1, hcv0, hctrlIsVar,
            hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
            hctrlIsUnop, hctrlIsBinop, ht]
          simp [tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
          exact weightedSumStepOut_cons_one _ _ (by simp)
        rw [hchosen_eq]
        have hres := stepVarLookup_sound proj mVarLk env selVar selLookup ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩
          ⟨zIn[4], zIn[5]⟩ co st hwf hstop hctrl henv hcont
          (Or.inr ⟨hsel_v0, hsel_lk, by rw [hstCtrl]; rfl⟩) hcVarLk
        rw [hvarLkOutEq]
        rcases hres with hcol | ⟨st', hst', hm⟩
        · exact Or.inl (hcol.mono hvarLkSub)
        · exact Or.inr ⟨st', hst', by simpa [hsel_v0] using hm⟩
      | expr e =>
        cases e with
        | val v =>
          have hmem := encodeVal_tag_mem_valTags v
          have hcv1 : ctrlIsVal.eval env = 1 := by
            rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
              valTags_sum_eq_ite, hctrlTag, hstCtrl]
            simp [Lang.encodeControl, Lang.encodeExpr, hmem]
          have hne_nv : ∀ t : VestaFp, 8 ≤ t.toNat → zIn[0].eval env ≠ t := fun t ht => by
            rw [hctrlTag, hstCtrl]; exact encodeVal_tag_ne_nonVal v t ht
          have hsel_val : selVal.eval env = 1 := by simp [hselVal, hrun1, hcv1]
          have hchosen_eq : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env valRes.1 := by
            rw [hchosen, hst0, hselVal, hselVar, hselLookup, hselLam, hselLetrec, hselApp, hselLet,
              hselIf, hselUnop, hselBinop, hselUnknown, hknownCtrl, hrun1, hcv1, hctrlIsVar,
              hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop]
            simp only [hne_nv Tag.var (by simp), hne_nv Tag.lookupCtrl (by simp), hne_nv Tag.lam (by simp),
              hne_nv Tag.letrec (by simp), hne_nv Tag.app (by simp), hne_nv Tag.let_ (by simp),
              hne_nv Tag.ifExpr (by simp), hne_nv Tag.unopExpr (by simp), hne_nv Tag.binopExpr (by simp),
              ↓reduceIte, add_zero, sub_self, and_true, weightedSumStepOut_cons_zero]
            exact weightedSumStepOut_cons_one _ _ (by simp)
          have hvs := stepValCont_sound proj mVal env selVal ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩
            ⟨zIn[4], zIn[5]⟩ co hCoWF st v hstCtrl hwf hss hstop
            (by simpa [hstCtrl, Lang.encodeControl, Lang.encodeExpr] using hctrl) henv hcont hsel_val hcVal
          dsimp only at hvs
          rw [← hvalResEq] at hvs
          have hchosenErr : chosen.isErr.eval env = valRes.1.isErr.eval env := congrArg StepOut.isErr hchosen_eq
          have hchosenCtrlT : chosen.ctrl.tag.eval env = valRes.1.ctrl.tag.eval env :=
            congrArg (fun s => s.ctrl.tag) hchosen_eq
          have hchosenCtrlH : chosen.ctrl.hash.eval env = valRes.1.ctrl.hash.eval env :=
            congrArg (fun s => s.ctrl.hash) hchosen_eq
          rcases hvs with hcol | ⟨co', st', hext, hCoWF', hst', hm⟩ | ⟨he0, hcontPool⟩
          · exact Or.inl (hcol.mono hvalSub)
          · exact Or.inr (Or.inl ⟨co', st', hext, hCoWF', hst', by rw [hchosen_eq]; exact hm⟩)
          · refine Or.inr (Or.inr ⟨by simp [Lin.eval_sub, Lin.eval_add, Lin.eval_one, hrun1],
              by rw [hchosenErr]; exact he0, fun hPool => ?_⟩)
            rcases hcontPool (by
                rw [evalShape_stepOut_single]
                dsimp only
                rw [evalShape_stepOut, evalShape_ptr]
                simpa only [hchosenCtrlT, hchosenCtrlH] using hPool) with
              ⟨co', st', hext, hCoWF', hst', hm⟩ | hopaque
            · exact Or.inl ⟨co', st', hext, hCoWF', hst', by rw [hchosen_eq]; exact hm⟩
            · exact Or.inr hopaque
        | var idx =>
          apply liftStep
          have ht : zIn[0].eval env = Tag.var := by rw [hctrlTag, hstCtrl]; rfl
          have hcv0 : ctrlIsVal.eval env = 0 := by
            rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
              valTags_sum_eq_ite, ht]
            simp [nonVal_tag_not_mem_valTags Tag.var (by simp)]
          have hsel_v1 : selVar.eval env = 1 := by simp [hselVar, hrun1, hctrlIsVar, ht]
          have hsel_lk0 : selLookup.eval env = 0 := by simp [hselLookup, hctrlIsLookup, ht, tag_ne_of_toNat_ne]
          have hchosen_eq : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env varLkOut.1 := by
            rw [hchosen, hst0, hselVal, hselVar, hselLookup, hselLam, hselLetrec, hselApp, hselLet,
              hselIf, hselUnop, hselBinop, hselUnknown, hknownCtrl, hrun1, hcv0, hctrlIsVar,
              hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, ht]
            simp [tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
            exact weightedSumStepOut_cons_one _ _ (by simp)
          rw [hchosen_eq]
          have hres := stepVarLookup_sound proj mVarLk env selVar selLookup ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩
            ⟨zIn[4], zIn[5]⟩ co st hwf hstop hctrl henv hcont
            (Or.inl ⟨hsel_v1, hsel_lk0, by rw [hstCtrl]; rfl⟩) hcVarLk
          rw [hvarLkOutEq]
          rcases hres with hcol | ⟨st', hst', hm⟩
          · exact Or.inl (hcol.mono hvarLkSub)
          · exact Or.inr ⟨st', hst', by simpa [hsel_v1] using hm⟩
        | lam body =>
          apply liftStep
          have ht : zIn[0].eval env = Tag.lam := by rw [hctrlTag, hstCtrl]; rfl
          have hcv0 : ctrlIsVal.eval env = 0 := by
            rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
              valTags_sum_eq_ite, ht]
            simp [nonVal_tag_not_mem_valTags Tag.lam (by simp)]
          have hchosen_eq : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env compOut.lam := by
            rw [hchosen, hst0, hselVal, hselVar, hselLookup, hselLam, hselLetrec, hselApp, hselLet,
              hselIf, hselUnop, hselBinop, hselUnknown, hknownCtrl, hrun1, hcv0, hctrlIsVar,
              hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, ht]
            simp [tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
            exact weightedSumStepOut_cons_one _ _ (by simp)
          rw [hchosen_eq, hcompOutEq]
          have hselC : CompoundSelActive (selLam.eval env) (selLetrec.eval env) (selApp.eval env)
              (selLet.eval env) (selIf.eval env) (selUnop.eval env) (selBinop.eval env) (.lam body) := by
            simp [CompoundSelActive, hselLam, hselLetrec, hselApp, hselLet, hselIf, hselUnop,
              hselBinop, hrun1, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, ht, tag_ne_of_toNat_ne]
          rcases stepCompoundExpr_sound proj mComp env selLam selLetrec selApp selLet selIf selUnop selBinop
            ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ co st (.lam body) hstCtrl hstop
            hctrl henv hcont hselC hcComp with hcol | ⟨st', hst', _, hm⟩
          · exact Or.inl (hcol.mono hcompSub)
          · exact Or.inr ⟨st', hst', hm⟩
        | letrec fnBody body =>
          apply liftStep
          have ht : zIn[0].eval env = Tag.letrec := by rw [hctrlTag, hstCtrl]; rfl
          have hcv0 : ctrlIsVal.eval env = 0 := by
            rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
              valTags_sum_eq_ite, ht]
            simp [nonVal_tag_not_mem_valTags Tag.letrec (by simp)]
          have hchosen_eq : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env compOut.letrec := by
            rw [hchosen, hst0, hselVal, hselVar, hselLookup, hselLam, hselLetrec, hselApp, hselLet,
              hselIf, hselUnop, hselBinop, hselUnknown, hknownCtrl, hrun1, hcv0, hctrlIsVar,
              hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, ht]
            simp [tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
            exact weightedSumStepOut_cons_one _ _ (by simp)
          rw [hchosen_eq, hcompOutEq]
          have hselC : CompoundSelActive (selLam.eval env) (selLetrec.eval env) (selApp.eval env)
              (selLet.eval env) (selIf.eval env) (selUnop.eval env) (selBinop.eval env) (.letrec fnBody body) := by
            simp [CompoundSelActive, hselLam, hselLetrec, hselApp, hselLet, hselIf, hselUnop,
              hselBinop, hrun1, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, ht, tag_ne_of_toNat_ne]
          rcases stepCompoundExpr_sound proj mComp env selLam selLetrec selApp selLet selIf selUnop selBinop
            ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ co st (.letrec fnBody body) hstCtrl hstop
            hctrl henv hcont hselC hcComp with hcol | ⟨st', hst', _, hm⟩
          · exact Or.inl (hcol.mono hcompSub)
          · exact Or.inr ⟨st', hst', hm⟩
        | app fnE argE =>
          apply liftStep
          have ht : zIn[0].eval env = Tag.app := by rw [hctrlTag, hstCtrl]; rfl
          have hcv0 : ctrlIsVal.eval env = 0 := by
            rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
              valTags_sum_eq_ite, ht]
            simp [nonVal_tag_not_mem_valTags Tag.app (by simp)]
          have hchosen_eq : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env compOut.app := by
            rw [hchosen, hst0, hselVal, hselVar, hselLookup, hselLam, hselLetrec, hselApp, hselLet,
              hselIf, hselUnop, hselBinop, hselUnknown, hknownCtrl, hrun1, hcv0, hctrlIsVar,
              hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, ht]
            simp [tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
            exact weightedSumStepOut_cons_one _ _ (by simp)
          rw [hchosen_eq, hcompOutEq]
          have hselC : CompoundSelActive (selLam.eval env) (selLetrec.eval env) (selApp.eval env)
              (selLet.eval env) (selIf.eval env) (selUnop.eval env) (selBinop.eval env) (.app fnE argE) := by
            simp [CompoundSelActive, hselLam, hselLetrec, hselApp, hselLet, hselIf, hselUnop,
              hselBinop, hrun1, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, ht, tag_ne_of_toNat_ne]
          rcases stepCompoundExpr_sound proj mComp env selLam selLetrec selApp selLet selIf selUnop selBinop
            ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ co st (.app fnE argE) hstCtrl hstop
            hctrl henv hcont hselC hcComp with hcol | ⟨st', hst', _, hm⟩
          · exact Or.inl (hcol.mono hcompSub)
          · exact Or.inr ⟨st', hst', hm⟩
        | let_ rhs body =>
          apply liftStep
          have ht : zIn[0].eval env = Tag.let_ := by rw [hctrlTag, hstCtrl]; rfl
          have hcv0 : ctrlIsVal.eval env = 0 := by
            rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
              valTags_sum_eq_ite, ht]
            simp [nonVal_tag_not_mem_valTags Tag.let_ (by simp)]
          have hchosen_eq : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env compOut.let_ := by
            rw [hchosen, hst0, hselVal, hselVar, hselLookup, hselLam, hselLetrec, hselApp, hselLet,
              hselIf, hselUnop, hselBinop, hselUnknown, hknownCtrl, hrun1, hcv0, hctrlIsVar,
              hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, ht]
            simp [tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
            exact weightedSumStepOut_cons_one _ _ (by simp)
          rw [hchosen_eq, hcompOutEq]
          have hselC : CompoundSelActive (selLam.eval env) (selLetrec.eval env) (selApp.eval env)
              (selLet.eval env) (selIf.eval env) (selUnop.eval env) (selBinop.eval env) (.let_ rhs body) := by
            simp [CompoundSelActive, hselLam, hselLetrec, hselApp, hselLet, hselIf, hselUnop,
              hselBinop, hrun1, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, ht, tag_ne_of_toNat_ne]
          rcases stepCompoundExpr_sound proj mComp env selLam selLetrec selApp selLet selIf selUnop selBinop
            ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ co st (.let_ rhs body) hstCtrl hstop
            hctrl henv hcont hselC hcComp with hcol | ⟨st', hst', _, hm⟩
          · exact Or.inl (hcol.mono hcompSub)
          · exact Or.inr ⟨st', hst', hm⟩
        | if_ c t el =>
          apply liftStep
          have ht : zIn[0].eval env = Tag.ifExpr := by rw [hctrlTag, hstCtrl]; rfl
          have hcv0 : ctrlIsVal.eval env = 0 := by
            rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
              valTags_sum_eq_ite, ht]
            simp [nonVal_tag_not_mem_valTags Tag.ifExpr (by simp)]
          have hchosen_eq : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env compOut.ifExpr := by
            rw [hchosen, hst0, hselVal, hselVar, hselLookup, hselLam, hselLetrec, hselApp, hselLet,
              hselIf, hselUnop, hselBinop, hselUnknown, hknownCtrl, hrun1, hcv0, hctrlIsVar,
              hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, ht]
            simp [tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
            exact weightedSumStepOut_cons_one _ _ (by simp)
          rw [hchosen_eq, hcompOutEq]
          have hselC : CompoundSelActive (selLam.eval env) (selLetrec.eval env) (selApp.eval env)
              (selLet.eval env) (selIf.eval env) (selUnop.eval env) (selBinop.eval env) (.if_ c t el) := by
            simp [CompoundSelActive, hselLam, hselLetrec, hselApp, hselLet, hselIf, hselUnop,
              hselBinop, hrun1, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, ht, tag_ne_of_toNat_ne]
          rcases stepCompoundExpr_sound proj mComp env selLam selLetrec selApp selLet selIf selUnop selBinop
            ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ co st (.if_ c t el) hstCtrl hstop
            hctrl henv hcont hselC hcComp with hcol | ⟨st', hst', _, hm⟩
          · exact Or.inl (hcol.mono hcompSub)
          · exact Or.inr ⟨st', hst', hm⟩
        | unop op argE =>
          apply liftStep
          have ht : zIn[0].eval env = Tag.unopExpr := by rw [hctrlTag, hstCtrl]; rfl
          have hcv0 : ctrlIsVal.eval env = 0 := by
            rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
              valTags_sum_eq_ite, ht]
            simp [nonVal_tag_not_mem_valTags Tag.unopExpr (by simp)]
          have hchosen_eq : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env compOut.unopExpr := by
            rw [hchosen, hst0, hselVal, hselVar, hselLookup, hselLam, hselLetrec, hselApp, hselLet,
              hselIf, hselUnop, hselBinop, hselUnknown, hknownCtrl, hrun1, hcv0, hctrlIsVar,
              hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, ht]
            simp [tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
            exact weightedSumStepOut_cons_one _ _ (by simp)
          rw [hchosen_eq, hcompOutEq]
          have hselC : CompoundSelActive (selLam.eval env) (selLetrec.eval env) (selApp.eval env)
              (selLet.eval env) (selIf.eval env) (selUnop.eval env) (selBinop.eval env) (.unop op argE) := by
            simp [CompoundSelActive, hselLam, hselLetrec, hselApp, hselLet, hselIf, hselUnop,
              hselBinop, hrun1, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, ht, tag_ne_of_toNat_ne]
          rcases stepCompoundExpr_sound proj mComp env selLam selLetrec selApp selLet selIf selUnop selBinop
            ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ co st (.unop op argE) hstCtrl hstop
            hctrl henv hcont hselC hcComp with hcol | ⟨st', hst', _, hm⟩
          · exact Or.inl (hcol.mono hcompSub)
          · exact Or.inr ⟨st', hst', hm⟩
        | binop op a1 a2 =>
          apply liftStep
          have ht : zIn[0].eval env = Tag.binopExpr := by rw [hctrlTag, hstCtrl]; rfl
          have hcv0 : ctrlIsVal.eval env = 0 := by
            rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
              valTags_sum_eq_ite, ht]
            simp [nonVal_tag_not_mem_valTags Tag.binopExpr (by simp)]
          have hchosen_eq : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env compOut.binopExpr := by
            rw [hchosen, hst0, hselVal, hselVar, hselLookup, hselLam, hselLetrec, hselApp, hselLet,
              hselIf, hselUnop, hselBinop, hselUnknown, hknownCtrl, hrun1, hcv0, hctrlIsVar,
              hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, ht]
            simp [tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
            exact weightedSumStepOut_cons_one _ _ (by simp)
          rw [hchosen_eq, hcompOutEq]
          have hselC : CompoundSelActive (selLam.eval env) (selLetrec.eval env) (selApp.eval env)
              (selLet.eval env) (selIf.eval env) (selUnop.eval env) (selBinop.eval env) (.binop op a1 a2) := by
            simp [CompoundSelActive, hselLam, hselLetrec, hselApp, hselLet, hselIf, hselUnop,
              hselBinop, hrun1, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, ht, tag_ne_of_toNat_ne]
          rcases stepCompoundExpr_sound proj mComp env selLam selLetrec selApp selLet selIf selUnop selBinop
            ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ co st (.binop op a1 a2) hstCtrl hstop
            hctrl henv hcont hselC hcComp with hcol | ⟨st', hst', _, hm⟩
          · exact Or.inl (hcol.mono hcompSub)
          · exact Or.inr ⟨st', hst', hm⟩
  rcases hStep with hcol | ⟨co', st', hext, hCoWF', hst', hmatch⟩ | ⟨hrun1, he0, hPoolCont⟩
  · exact Or.inl hcol
  · have hErrB : IsBool (chosen.isErr.eval env) := hmatch.1
    refine bind_sound_step (P := P) (x := (chosen.isErr, nilPtrLin, chosen.ctrl))
      (selectPtr_sound (H := H)) hc hErrB fun outCtrl _ houtCtrl hc => ?_
    refine bind_sound_step (P := P) (x := (chosen.isErr, envEmptyPtrLin, chosen.env))
      (selectPtr_sound (H := H)) hc hErrB fun outEnv _ houtEnv hc => ?_
    refine bind_sound_step (P := P) (x := (chosen.isErr, errorContPtrLin, chosen.cont))
      (selectPtr_sound (H := H)) hc hErrB fun outCont _ houtCont hc => ?_
    refine bind_skip_sound (P := P) hc fun _ _ hc => ?_
    refine bind_skip_sound (P := P) hc fun _ _ hc => ?_
    refine bind_skip_sound (P := P) hc fun _ _ _ => ?_
    simp only [selectPtrSpec, evalShape_both, evalShape_single, evalShape_nilPtrLin,
      evalShape_envEmptyPtrLin, evalShape_errorContPtrLin] at houtCtrl houtEnv houtCont
    have ⟨hwf', hss'⟩ := cek_step?_preserves_wf_shortSyms hCoWF' hwf hss hst'
    simp only [P, Circuit.output_pure]
    exact Or.inr (Or.inl ⟨co', hext, hCoWF', st', hwf', hss', hst',
      finish_stepOut_route env chosen outCtrl outEnv outCont st' hmatch houtCtrl houtEnv houtCont⟩)
  · have hErrB : IsBool (chosen.isErr.eval env) := Or.inl he0
    refine bind_sound_step (P := P) (x := (chosen.isErr, nilPtrLin, chosen.ctrl))
      (selectPtr_sound (H := H)) hc hErrB fun outCtrl _ houtCtrl hc => ?_
    refine bind_sound_step (P := P) (x := (chosen.isErr, envEmptyPtrLin, chosen.env))
      (selectPtr_sound (H := H)) hc hErrB fun outEnv _ houtEnv hc => ?_
    refine bind_sound_step (P := P) (x := (chosen.isErr, errorContPtrLin, chosen.cont))
      (selectPtr_sound (H := H)) hc hErrB fun outCont _ houtCont hc => ?_
    simp only [selectPtrSpec, evalShape_both, evalShape_single, evalShape_nilPtrLin,
      evalShape_envEmptyPtrLin, evalShape_errorContPtrLin] at houtCtrl houtEnv houtCont
    refine bind_skip_sound (P := P) hc fun _ _ hc => ?_
    refine bind_sound_step (P := P) (x := (1 - (isTerminal + isError), outCtrl))
      (condU64HashGate_sound (F := VestaFp) (H := H) Tag.u64) hc hRunB
      fun outU64Hash _ houtU64Hash hc => ?_
    simp only [condU64HashGateSpec, evalShape_both, evalShape_single, evalShape_ptr] at houtU64Hash
    refine bind_sound_step (P := P) (x := outU64Hash + valRes.2)
      (toBits_sound_canonical (F := VestaFp) (H := H) 64 vestaFp_mod_ge_64) hc trivial
      fun _ _ hbits _ => ?_
    simp only [toBitsCanonicalSpec, evalShape_single, Lin.eval_add] at hbits
    have houtCtrlEq : evalShape (In := Ptr) env outCtrl = evalShape (In := Ptr) env chosen.ctrl := by
      simpa [he0] using houtCtrl
    have houtCtrlT : outCtrl.tag.eval env = chosen.ctrl.tag.eval env := congrArg Ptr.tag houtCtrlEq
    have houtCtrlH : outCtrl.hash.eval env = chosen.ctrl.hash.eval env := congrArg Ptr.hash houtCtrlEq
    have hPool : ((if chosen.ctrl.tag.eval env = Tag.u64 then chosen.ctrl.hash.eval env else 0) +
        valRes.2.eval env).toNat < 2 ^ 64 := by
      have hb := hbits.2.1
      rw [houtU64Hash, hrun1, houtCtrlT, houtCtrlH] at hb
      simpa [true_and, vestaFp_toNat_eq] using hb
    simp only [P, Circuit.output_pure]
    rcases hPoolCont hPool with ⟨co', st', hext, hCoWF', hst', hmatch⟩ | hopaque
    · have ⟨hwf', hss'⟩ := cek_step?_preserves_wf_shortSyms hCoWF' hwf hss hst'
      exact Or.inr (Or.inl ⟨co', hext, hCoWF', st', hwf', hss', hst',
        finish_stepOut_route env chosen outCtrl outEnv outCont st' hmatch houtCtrl houtEnv houtCont⟩)
    · exact Or.inr (Or.inr hopaque)

/-- `Spec.Sound` for `lurkStepBody proj` against the non-vacuous `LurkStepBodyRel` postcondition. -/
theorem lurkStepBody_sound (proj : H → Store) (co : Lang.CommOracle) :
    (lurkStepBodySpec (H := H) proj co).Sound (lurkStepBody proj) := by
  intro n env zIn _ hc
  exact ⟨H, proj, n, zIn, env, rfl, hc, rfl⟩

set_option maxHeartbeats 800000 in
/-- Regression check (`AUD-27`): `LurkStepBodyRel` is genuinely non-vacuous — on `State.errorState`
the stutter transition is forced uniquely with zero collision disjuncts, so false transitions
such as `State.errorState → State.init (.val .nil)` are provably refutable (unlike the old
`PoseidonCollision`-disjoined postcondition). -/
theorem lurkStepBodyRel_errorState_unique {zOut : Vector VestaFp 6}
    (h : LurkStepBodyRel (Lang.encodeState Lang.State.errorState) zOut) :
    zOut = Lang.encodeState Lang.State.errorState := by
  obtain ⟨H', proj', n, zIn, env, hzIn, hc, hzOut⟩ := h
  subst hzOut
  have h4 : zIn[4].eval env = Tag.error := by
    have := congrArg (fun v : Vector VestaFp 6 => v[4]) hzIn
    simpa [evalShape_vecOf, evalShape_single, Lang.encodeState, Lang.State.errorState,
      Lang.encodeCont, errorContPtr] using this
  dsimp only [lurkStepBody] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let P : Vector (Lin VestaFp) 6 → Prop := fun res =>
    evalShape (In := Vec 6) env res = Lang.encodeState Lang.State.errorState
  change P _
  have hisEq := (isEqual_verified (F := VestaFp) (H := H')).implements.sound
  have hAnd := boolAnd_sound (F := VestaFp) (H := H')
  refine bind_sound_step (P := P) (x := (zIn[4], .const Tag.terminal)) hisEq hc trivial fun isTerminal _ hisTerminal hc => ?_
  refine bind_sound_step (P := P) (x := (zIn[4], .const Tag.error)) hisEq hc trivial fun isError _ hisError hc => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hisTerminal hisError
  have hst1 : isTerminal.eval env + isError.eval env = 1 := by
    simp [hisTerminal, hisError, h4, tag_terminal_ne_error.symm]
  have hrun0 : (1 - (isTerminal + isError)).eval env = 0 := by
    simp [Lin.eval_sub, Lin.eval_add, Lin.eval_one, hst1]
  have hRunB : IsBool ((1 - (isTerminal + isError)).eval env) := Or.inl hrun0
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.nil)) hisEq hc trivial fun cNil _ hcNil hc => ?_
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.cons)) hisEq hc trivial fun cCons _ hcCons hc => ?_
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.sym)) hisEq hc trivial fun cSym _ hcSym hc => ?_
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.num)) hisEq hc trivial fun cNum _ hcNum hc => ?_
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.u64)) hisEq hc trivial fun cU64 _ hcU64 hc => ?_
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.comm)) hisEq hc trivial fun cComm _ hcComm hc => ?_
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.closure)) hisEq hc trivial fun cClos _ hcClos hc => ?_
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.recClosure)) hisEq hc trivial fun cRecClos _ hcRecClos hc => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const]
    at hcNil hcCons hcSym hcNum hcU64 hcComm hcClos hcRecClos
  refine bind_sound_step (P := P) (materialize_sound (F := VestaFp) (H := H') "ctrlIsVal") hc trivial fun ctrlIsVal _ hctrlIsVal hc => ?_
  simp only [materializeSpec, evalShape_single, Lin.eval_add] at hctrlIsVal
  have hValB : IsBool (ctrlIsVal.eval env) := by
    rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos, valTags_sum_eq_ite]
    split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.var)) hisEq hc trivial fun ctrlIsVar _ hctrlIsVar hc => ?_
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.lookupCtrl)) hisEq hc trivial fun ctrlIsLookup _ hctrlIsLookup hc => ?_
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.lam)) hisEq hc trivial fun ctrlIsLam _ hctrlIsLam hc => ?_
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.letrec)) hisEq hc trivial fun ctrlIsLetrec _ hctrlIsLetrec hc => ?_
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.app)) hisEq hc trivial fun ctrlIsApp _ hctrlIsApp hc => ?_
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.let_)) hisEq hc trivial fun ctrlIsLet _ hctrlIsLet hc => ?_
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.ifExpr)) hisEq hc trivial fun ctrlIsIf _ hctrlIsIf hc => ?_
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.unopExpr)) hisEq hc trivial fun ctrlIsUnop _ hctrlIsUnop hc => ?_
  refine bind_sound_step (P := P) (x := (zIn[0], .const Tag.binopExpr)) hisEq hc trivial fun ctrlIsBinop _ hctrlIsBinop hc => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const]
    at hctrlIsVar hctrlIsLookup hctrlIsLam hctrlIsLetrec hctrlIsApp hctrlIsLet hctrlIsIf hctrlIsUnop hctrlIsBinop
  have hVarB : IsBool (ctrlIsVar.eval env) := by rw [hctrlIsVar]; exact isBool_ite_eq _ _
  have hLkB : IsBool (ctrlIsLookup.eval env) := by rw [hctrlIsLookup]; exact isBool_ite_eq _ _
  have hLamB : IsBool (ctrlIsLam.eval env) := by rw [hctrlIsLam]; exact isBool_ite_eq _ _
  have hLrB : IsBool (ctrlIsLetrec.eval env) := by rw [hctrlIsLetrec]; exact isBool_ite_eq _ _
  have hAppB : IsBool (ctrlIsApp.eval env) := by rw [hctrlIsApp]; exact isBool_ite_eq _ _
  have hLetB : IsBool (ctrlIsLet.eval env) := by rw [hctrlIsLet]; exact isBool_ite_eq _ _
  have hIfB : IsBool (ctrlIsIf.eval env) := by rw [hctrlIsIf]; exact isBool_ite_eq _ _
  have hUnB : IsBool (ctrlIsUnop.eval env) := by rw [hctrlIsUnop]; exact isBool_ite_eq _ _
  have hBinB : IsBool (ctrlIsBinop.eval env) := by rw [hctrlIsBinop]; exact isBool_ite_eq _ _
  refine bind_sound_step (P := P) (materialize_sound (F := VestaFp) (H := H') "knownCtrl") hc trivial fun knownCtrl _ hknownCtrl hc => ?_
  simp only [materializeSpec, evalShape_single, Lin.eval_add] at hknownCtrl
  have hKnownB : IsBool (knownCtrl.eval env) := by
    rw [hknownCtrl, hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
      hctrlIsVar, hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
      hctrlIsUnop, hctrlIsBinop, allCtrlTags_sum_eq_ite]
    split_ifs <;> simp [IsBool]
  have hUnkB : IsBool ((1 - knownCtrl).eval env) := by
    simp only [Lin.eval_sub, Lin.eval_one]; exact isBool_one_sub hKnownB
  refine bind_sound_step (P := P) (x := (1 - (isTerminal + isError), ctrlIsVal)) hAnd hc ⟨hRunB, hValB⟩ fun selVal _ hselVal hc => ?_
  refine bind_sound_step (P := P) (x := (1 - (isTerminal + isError), ctrlIsVar)) hAnd hc ⟨hRunB, hVarB⟩ fun selVar _ hselVar hc => ?_
  refine bind_sound_step (P := P) (x := (1 - (isTerminal + isError), ctrlIsLookup)) hAnd hc ⟨hRunB, hLkB⟩ fun selLookup _ hselLookup hc => ?_
  refine bind_sound_step (P := P) (x := (1 - (isTerminal + isError), ctrlIsLam)) hAnd hc ⟨hRunB, hLamB⟩ fun selLam _ hselLam hc => ?_
  refine bind_sound_step (P := P) (x := (1 - (isTerminal + isError), ctrlIsLetrec)) hAnd hc ⟨hRunB, hLrB⟩ fun selLetrec _ hselLetrec hc => ?_
  refine bind_sound_step (P := P) (x := (1 - (isTerminal + isError), ctrlIsApp)) hAnd hc ⟨hRunB, hAppB⟩ fun selApp _ hselApp hc => ?_
  refine bind_sound_step (P := P) (x := (1 - (isTerminal + isError), ctrlIsLet)) hAnd hc ⟨hRunB, hLetB⟩ fun selLet _ hselLet hc => ?_
  refine bind_sound_step (P := P) (x := (1 - (isTerminal + isError), ctrlIsIf)) hAnd hc ⟨hRunB, hIfB⟩ fun selIf _ hselIf hc => ?_
  refine bind_sound_step (P := P) (x := (1 - (isTerminal + isError), ctrlIsUnop)) hAnd hc ⟨hRunB, hUnB⟩ fun selUnop _ hselUnop hc => ?_
  refine bind_sound_step (P := P) (x := (1 - (isTerminal + isError), ctrlIsBinop)) hAnd hc ⟨hRunB, hBinB⟩ fun selBinop _ hselBinop hc => ?_
  refine bind_sound_step (P := P) (x := (1 - (isTerminal + isError), 1 - knownCtrl)) hAnd hc ⟨hRunB, hUnkB⟩ fun selUnknown _ hselUnknown hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, hrun0, zero_ne_one, false_and, ↓reduceIte]
    at hselVal hselVar hselLookup hselLam hselLetrec hselApp hselLet hselIf hselUnop hselBinop hselUnknown
  refine bind_opaque_sound (P := P) hc fun _ _ _ hcOneHot hc => ?_
  have hOneHot := (assertOneHotStrict_implements (F := VestaFp) (H := H')).sound _ env _ trivial hcOneHot
  refine bind_skip_sound (P := P) hc fun valRes _ hc => ?_
  refine bind_skip_sound (P := P) hc fun varLkOut _ hc => ?_
  refine bind_skip_sound (P := P) hc fun compOut _ hc => ?_
  have hSumOne : (caseSelectOneHotStepOutSpec (H := H')).pre
      (evalShape (In := ListOf (Both Single StepOut)) env [
        (isTerminal + isError, ⟨⟨zIn[0], zIn[1]⟩, ⟨zIn[2], zIn[3]⟩, ⟨zIn[4], zIn[5]⟩, 0⟩),
        (selVal, valRes.1), (selVar, varLkOut.1), (selLookup, varLkOut.2),
        (selLam, compOut.lam), (selLetrec, compOut.letrec), (selApp, compOut.app),
        (selLet, compOut.let_), (selIf, compOut.ifExpr), (selUnop, compOut.unopExpr),
        (selBinop, compOut.binopExpr), (selUnknown, errorStepOut)]) := by
    right; rw [list_sum_map_fst_evalShape_eq]; exact hOneHot.2.1
  refine bind_sound_step (P := P) (caseSelectOneHotStepOut_sound (H := H')) hc hSumOne
    fun chosen _ hchosen hc => ?_
  simp only [caseSelectOneHotStepOutSpec, evalShape_listOf_both_stepOut_cons,
    evalShape_listOf_both_stepOut_nil, Lin.eval_add, hst1, hselVal, hselVar, hselLookup, hselLam,
    hselLetrec, hselApp, hselLet, hselIf, hselUnop, hselBinop, hselUnknown] at hchosen
  rw [weightedSumStepOut_cons_one _ _ (by simp)] at hchosen
  have hErr0 : chosen.isErr.eval env = 0 := by
    simpa [evalShape_stepOut] using congrArg StepOut.isErr hchosen
  refine bind_sound_step (P := P) (x := (chosen.isErr, nilPtrLin, chosen.ctrl))
    (selectPtr_sound (H := H')) hc (Or.inl hErr0) fun outCtrl _ houtCtrl hc => ?_
  refine bind_sound_step (P := P) (x := (chosen.isErr, envEmptyPtrLin, chosen.env))
    (selectPtr_sound (H := H')) hc (Or.inl hErr0) fun outEnv _ houtEnv hc => ?_
  refine bind_sound_step (P := P) (x := (chosen.isErr, errorContPtrLin, chosen.cont))
    (selectPtr_sound (H := H')) hc (Or.inl hErr0) fun outCont _ houtCont hc => ?_
  refine bind_skip_sound (P := P) hc fun _ _ hc => ?_
  refine bind_skip_sound (P := P) hc fun _ _ hc => ?_
  refine bind_skip_sound (P := P) hc fun _ _ _ => ?_
  simp only [selectPtrSpec, evalShape_both, evalShape_single, hErr0, zero_ne_one, ↓reduceIte]
    at houtCtrl houtEnv houtCont
  have hC : evalShape (In := Ptr) env outCtrl = evalShape (In := Ptr) env ⟨zIn[0], zIn[1]⟩ :=
    houtCtrl.trans (congrArg StepOut.ctrl hchosen)
  have hE : evalShape (In := Ptr) env outEnv = evalShape (In := Ptr) env ⟨zIn[2], zIn[3]⟩ :=
    houtEnv.trans (congrArg StepOut.env hchosen)
  have hK : evalShape (In := Ptr) env outCont = evalShape (In := Ptr) env ⟨zIn[4], zIn[5]⟩ :=
    houtCont.trans (congrArg StepOut.cont hchosen)
  simp only [P, Circuit.output_pure]
  rw [← hzIn]
  ext i hi
  simp only [evalShape_vec, Vector.getElem_map]
  match i with
  | 0 => exact congrArg Ptr.tag hC
  | 1 => exact congrArg Ptr.hash hC
  | 2 => exact congrArg Ptr.tag hE
  | 3 => exact congrArg Ptr.hash hE
  | 4 => exact congrArg Ptr.tag hK
  | 5 => exact congrArg Ptr.hash hK

theorem not_lurkStepBodyRel_error_to_nil :
    ¬ LurkStepBodyRel (Lang.encodeState Lang.State.errorState)
        (Lang.encodeState (Lang.State.init (.val .nil))) := by
  intro h
  have heq := congrArg (fun v : Vector VestaFp 6 => v[4]) (lurkStepBodyRel_errorState_unique h)
  have hne : Tag.outermost ≠ Tag.error := tag_ne_of_toNat_ne (by simp)
  exact hne (by simpa [Lang.encodeState, Lang.State.init, Lang.State.errorState,
    Lang.encodeCont, outermostPtr, errorContPtr] using heq)

private theorem bind_opaque_honest_both {F H α β : Type} [PrimeField F]
    {c : Circuit F H α} {f : α → Circuit F H β} {P : β → Prop}
    {n : Nat} {h : H} {env : Env F}
    (hh : Honest h env n ((Bind.bind c f).ops n))
    (hcont : ∀ (a : α) (m : Nat), a = c.output n →
      Honest h env n (c.ops n) →
      Honest h env m ((f a).ops m) →
      ConstraintsHold env (c.ops n) ∧ (ConstraintsHold env ((f a).ops m) ∧ P ((f a).output m))) :
    ConstraintsHold env ((Bind.bind c f).ops n) ∧ P ((Bind.bind c f).output n) := by
  rw [Circuit.honest_bind_eq] at hh
  rw [Circuit.constraintsHold_bind_eq, Circuit.output_bind_eq]
  have ⟨h1, h2, hp⟩ := hcont (c.output n) (n + c.size n) rfl hh.1 hh.2
  exact ⟨⟨h1, h2⟩, hp⟩

set_option maxHeartbeats 4800000 in
/-- Exact honest completeness of `lurkStepBody proj` (`AUD-27`, `R10`): on any encoded well-formed
short-symbol state `st` whose required store preimages are present (`StepStoreReady`), an honest
witness ALWAYS satisfies all constraints of `lurkStepBody proj` AND its evaluated output matches
`CEK.step? co st` directly (up to a concrete finite-query `eq` collision on distinct values when
executing `binop2 .eq`, which is empty for all other states). -/
theorem lurkStepBody_complete_exact (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co)
    (n : Nat) (h : H) (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6)
    (st : Lang.State) (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hzIn : evalShape (In := Vec 6) env zIn = Lang.encodeState st)
    (hready : StepStoreReady (proj h) co st)
    (hh : Honest h env n ((lurkStepBody proj zIn).ops n)) :
    ConstraintsHold env ((lurkStepBody proj zIn).ops n) ∧
      (HasLane1Collision (eqStepQueries st) ∨
        ∃ st' : Lang.State, State.WellFormed st' ∧ State.ShortSyms st' ∧
          Lang.CEK.step? co st = some st' ∧
          evalShape (In := Vec 6) env ((lurkStepBody proj zIn).output n) =
            Lang.encodeState st') := by
  have hctrl : evalShape (In := Ptr) env ⟨zIn[0], zIn[1]⟩ = Lang.encodeControl st.control := by
    have h0 := congrArg (fun v : Vector VestaFp 6 => v[0]) hzIn
    have h1 := congrArg (fun v : Vector VestaFp 6 => v[1]) hzIn
    cases hc' : Lang.encodeControl st.control
    simp only [evalShape_vec, Vector.getElem_map, Lang.encodeState, hc'] at h0 h1
    simp [evalShape_ptr, h0, h1]
  have henv : evalShape (In := Ptr) env ⟨zIn[2], zIn[3]⟩ = Lang.encodeEnv st.env := by
    have h2 := congrArg (fun v : Vector VestaFp 6 => v[2]) hzIn
    have h3 := congrArg (fun v : Vector VestaFp 6 => v[3]) hzIn
    cases he' : Lang.encodeEnv st.env
    simp only [evalShape_vec, Vector.getElem_map, Lang.encodeState, he'] at h2 h3
    simp [evalShape_ptr, h2, h3]
  have hcont : evalShape (In := Ptr) env ⟨zIn[4], zIn[5]⟩ = Lang.encodeCont st.cont := by
    have h4 := congrArg (fun v : Vector VestaFp 6 => v[4]) hzIn
    have h5 := congrArg (fun v : Vector VestaFp 6 => v[5]) hzIn
    cases hk' : Lang.encodeCont st.cont
    simp only [evalShape_vec, Vector.getElem_map, Lang.encodeState, hk'] at h4 h5
    simp [evalShape_ptr, h4, h5]
  have hcontTag : zIn[4].eval env = (Lang.encodeCont st.cont).tag := congrArg Ptr.tag hcont
  have hctrlTag : zIn[0].eval env = (Lang.encodeControl st.control).tag := congrArg Ptr.tag hctrl
  let P : Vector (Lin VestaFp) 6 → Prop := fun res =>
    HasLane1Collision (eqStepQueries st) ∨
      ∃ st' : Lang.State, State.WellFormed st' ∧ State.ShortSyms st' ∧
        Lang.CEK.step? co st = some st' ∧ evalShape (In := Vec 6) env res = Lang.encodeState st'
  dsimp only [lurkStepBody] at hh ⊢
  simp only [honest_scope, constraintsHold_scope, output_scope] at hh ⊢
  change ConstraintsHold env _ ∧ P _
  have hisEq := (isEqual_verified (F := VestaFp) (H := H)).implements
  have hAnd := boolAnd_implements (F := VestaFp) (H := H)
  -- Stutter
  refine bind_honest_both (P := P) (x := (zIn[4], .const Tag.terminal)) hisEq hh trivial trivial fun isTerminal _ hisTerminal hh => ?_
  refine bind_honest_both (P := P) (x := (zIn[4], .const Tag.error)) hisEq hh trivial trivial fun isError _ hisError hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hisTerminal hisError
  have hStutB : IsBool ((isTerminal + isError).eval env) := by
    rw [Lin.eval_add, hisTerminal, hisError]; exact isBool_stutterSum _
  have hRunB : IsBool ((1 - (isTerminal + isError)).eval env) := by
    simp only [Lin.eval_sub, Lin.eval_one]; exact isBool_one_sub hStutB
  -- Control tags
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.nil)) hisEq hh trivial trivial fun cNil _ hcNil hh => ?_
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.cons)) hisEq hh trivial trivial fun cCons _ hcCons hh => ?_
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.sym)) hisEq hh trivial trivial fun cSym _ hcSym hh => ?_
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.num)) hisEq hh trivial trivial fun cNum _ hcNum hh => ?_
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.u64)) hisEq hh trivial trivial fun cU64 _ hcU64 hh => ?_
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.comm)) hisEq hh trivial trivial fun cComm _ hcComm hh => ?_
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.closure)) hisEq hh trivial trivial fun cClos _ hcClos hh => ?_
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.recClosure)) hisEq hh trivial trivial fun cRecClos _ hcRecClos hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const]
    at hcNil hcCons hcSym hcNum hcU64 hcComm hcClos hcRecClos
  refine bind_honest_both (P := P) (materialize_implements (F := VestaFp) (H := H) "ctrlIsVal") hh trivial trivial fun ctrlIsVal _ hctrlIsVal hh => ?_
  simp only [materializeSpec, evalShape_single, Lin.eval_add] at hctrlIsVal
  have hValB : IsBool (ctrlIsVal.eval env) := by
    rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos, valTags_sum_eq_ite]
    split_ifs <;> simp [IsBool]
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.var)) hisEq hh trivial trivial fun ctrlIsVar _ hctrlIsVar hh => ?_
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.lookupCtrl)) hisEq hh trivial trivial fun ctrlIsLookup _ hctrlIsLookup hh => ?_
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.lam)) hisEq hh trivial trivial fun ctrlIsLam _ hctrlIsLam hh => ?_
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.letrec)) hisEq hh trivial trivial fun ctrlIsLetrec _ hctrlIsLetrec hh => ?_
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.app)) hisEq hh trivial trivial fun ctrlIsApp _ hctrlIsApp hh => ?_
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.let_)) hisEq hh trivial trivial fun ctrlIsLet _ hctrlIsLet hh => ?_
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.ifExpr)) hisEq hh trivial trivial fun ctrlIsIf _ hctrlIsIf hh => ?_
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.unopExpr)) hisEq hh trivial trivial fun ctrlIsUnop _ hctrlIsUnop hh => ?_
  refine bind_honest_both (P := P) (x := (zIn[0], .const Tag.binopExpr)) hisEq hh trivial trivial fun ctrlIsBinop _ hctrlIsBinop hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const]
    at hctrlIsVar hctrlIsLookup hctrlIsLam hctrlIsLetrec hctrlIsApp hctrlIsLet hctrlIsIf hctrlIsUnop hctrlIsBinop
  have hVarB : IsBool (ctrlIsVar.eval env) := by rw [hctrlIsVar]; exact isBool_ite_eq _ _
  have hLkB : IsBool (ctrlIsLookup.eval env) := by rw [hctrlIsLookup]; exact isBool_ite_eq _ _
  have hLamB : IsBool (ctrlIsLam.eval env) := by rw [hctrlIsLam]; exact isBool_ite_eq _ _
  have hLrB : IsBool (ctrlIsLetrec.eval env) := by rw [hctrlIsLetrec]; exact isBool_ite_eq _ _
  have hAppB : IsBool (ctrlIsApp.eval env) := by rw [hctrlIsApp]; exact isBool_ite_eq _ _
  have hLetB : IsBool (ctrlIsLet.eval env) := by rw [hctrlIsLet]; exact isBool_ite_eq _ _
  have hIfB : IsBool (ctrlIsIf.eval env) := by rw [hctrlIsIf]; exact isBool_ite_eq _ _
  have hUnB : IsBool (ctrlIsUnop.eval env) := by rw [hctrlIsUnop]; exact isBool_ite_eq _ _
  have hBinB : IsBool (ctrlIsBinop.eval env) := by rw [hctrlIsBinop]; exact isBool_ite_eq _ _
  refine bind_honest_both (P := P) (materialize_implements (F := VestaFp) (H := H) "knownCtrl") hh trivial trivial fun knownCtrl _ hknownCtrl hh => ?_
  simp only [materializeSpec, evalShape_single, Lin.eval_add] at hknownCtrl
  have hKnownB : IsBool (knownCtrl.eval env) := by
    rw [hknownCtrl, hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
      hctrlIsVar, hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
      hctrlIsUnop, hctrlIsBinop, allCtrlTags_sum_eq_ite]
    split_ifs <;> simp [IsBool]
  have hUnkB : IsBool ((1 - knownCtrl).eval env) := by
    simp only [Lin.eval_sub, Lin.eval_one]; exact isBool_one_sub hKnownB
  -- Active rule selectors
  refine bind_honest_both (P := P) (x := (1 - (isTerminal + isError), ctrlIsVal)) hAnd hh ⟨hRunB, hValB⟩ trivial fun selVal _ hselVal hh => ?_
  refine bind_honest_both (P := P) (x := (1 - (isTerminal + isError), ctrlIsVar)) hAnd hh ⟨hRunB, hVarB⟩ trivial fun selVar _ hselVar hh => ?_
  refine bind_honest_both (P := P) (x := (1 - (isTerminal + isError), ctrlIsLookup)) hAnd hh ⟨hRunB, hLkB⟩ trivial fun selLookup _ hselLookup hh => ?_
  refine bind_honest_both (P := P) (x := (1 - (isTerminal + isError), ctrlIsLam)) hAnd hh ⟨hRunB, hLamB⟩ trivial fun selLam _ hselLam hh => ?_
  refine bind_honest_both (P := P) (x := (1 - (isTerminal + isError), ctrlIsLetrec)) hAnd hh ⟨hRunB, hLrB⟩ trivial fun selLetrec _ hselLetrec hh => ?_
  refine bind_honest_both (P := P) (x := (1 - (isTerminal + isError), ctrlIsApp)) hAnd hh ⟨hRunB, hAppB⟩ trivial fun selApp _ hselApp hh => ?_
  refine bind_honest_both (P := P) (x := (1 - (isTerminal + isError), ctrlIsLet)) hAnd hh ⟨hRunB, hLetB⟩ trivial fun selLet _ hselLet hh => ?_
  refine bind_honest_both (P := P) (x := (1 - (isTerminal + isError), ctrlIsIf)) hAnd hh ⟨hRunB, hIfB⟩ trivial fun selIf _ hselIf hh => ?_
  refine bind_honest_both (P := P) (x := (1 - (isTerminal + isError), ctrlIsUnop)) hAnd hh ⟨hRunB, hUnB⟩ trivial fun selUnop _ hselUnop hh => ?_
  refine bind_honest_both (P := P) (x := (1 - (isTerminal + isError), ctrlIsBinop)) hAnd hh ⟨hRunB, hBinB⟩ trivial fun selBinop _ hselBinop hh => ?_
  refine bind_honest_both (P := P) (x := (1 - (isTerminal + isError), 1 - knownCtrl)) hAnd hh ⟨hRunB, hUnkB⟩ trivial fun selUnknown _ hselUnknown hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_add, Lin.eval_one]
    at hselVal hselVar hselLookup hselLam hselLetrec hselApp hselLet hselIf hselUnop hselBinop hselUnknown
  have hOneHotProp := lurkStep_sels_oneHot (H := H) env
    (isTerminal + isError) (1 - (isTerminal + isError))
    ctrlIsVal ctrlIsVar ctrlIsLookup ctrlIsLam ctrlIsLetrec ctrlIsApp ctrlIsLet ctrlIsIf
    ctrlIsUnop ctrlIsBinop knownCtrl
    selVal selVar selLookup selLam selLetrec selApp selLet selIf selUnop selBinop selUnknown
    hStutB (by simp only [Lin.eval_sub, Lin.eval_one])
    hValB hVarB hLkB hLamB hLrB hAppB hLetB hIfB hUnB hBinB hKnownB hknownCtrl
    (by rw [hselVal, Lin.eval_sub, Lin.eval_add, Lin.eval_one])
    (by rw [hselVar, Lin.eval_sub, Lin.eval_add, Lin.eval_one])
    (by rw [hselLookup, Lin.eval_sub, Lin.eval_add, Lin.eval_one])
    (by rw [hselLam, Lin.eval_sub, Lin.eval_add, Lin.eval_one])
    (by rw [hselLetrec, Lin.eval_sub, Lin.eval_add, Lin.eval_one])
    (by rw [hselApp, Lin.eval_sub, Lin.eval_add, Lin.eval_one])
    (by rw [hselLet, Lin.eval_sub, Lin.eval_add, Lin.eval_one])
    (by rw [hselIf, Lin.eval_sub, Lin.eval_add, Lin.eval_one])
    (by rw [hselUnop, Lin.eval_sub, Lin.eval_add, Lin.eval_one])
    (by rw [hselBinop, Lin.eval_sub, Lin.eval_add, Lin.eval_one])
    (by rw [hselUnknown, Lin.eval_sub, Lin.eval_add, Lin.eval_one])
  refine bind_opaque_honest_both (P := P) hh fun _ nVal _ hhOneHot hh => ?_
  have hcOneHot := (assertOneHotStrict_implements (F := VestaFp) (H := H)).complete _ h env _ trivial hOneHotProp trivial hhOneHot
  refine ⟨hcOneHot, ?_⟩
  -- Compute active/inactive status of the 3 sub-gadgets
  have hStutCases :
      (isTerminal.eval env + isError.eval env = 1 ∧ (st.cont = .terminal ∨ st.cont = .error)) ∨
      (isTerminal.eval env + isError.eval env = 0 ∧ (st.cont ≠ .terminal ∧ st.cont ≠ .error)) := by
    by_cases hstop : st.cont = .terminal ∨ st.cont = .error
    · left; refine ⟨?_, hstop⟩
      rcases hstop with ht | he
      · simp [hisTerminal, hisError, hcontTag, ht, Lang.encodeCont, terminalPtr, tag_terminal_ne_error]
      · simp [hisTerminal, hisError, hcontTag, he, Lang.encodeCont, errorContPtr, tag_terminal_ne_error.symm]
    · push Not at hstop; right; refine ⟨?_, hstop⟩
      have hnt : zIn[4].eval env ≠ Tag.terminal := by
        rw [hcontTag]; intro h'
        have heq : Lang.encodeCont st.cont = ⟨Tag.terminal, (Lang.encodeCont st.cont).hash⟩ := by
          cases hk' : Lang.encodeCont st.cont; rw [hk'] at h'; simp at h'; subst h'; rfl
        exact hstop.1 (encodeCont_eq_terminal heq).1
      have hne : zIn[4].eval env ≠ Tag.error := by
        rw [hcontTag]; intro h'
        have heq : Lang.encodeCont st.cont = ⟨Tag.error, (Lang.encodeCont st.cont).hash⟩ := by
          cases hk' : Lang.encodeCont st.cont; rw [hk'] at h'; simp at h'; subst h'; rfl
        exact hstop.2 (encodeCont_eq_error heq).1
      simp [hisTerminal, hisError, hnt, hne]
  -- stepValCont
  refine bind_opaque_honest_both (P := P) hh fun valRes nVarLk hvalResEq hhVal hh => ?_
  have hcValBoth :
      ConstraintsHold env
        ((stepValCont proj selVal ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩).ops nVal) ∧
      (selVal.eval env = 1 →
        (HasLane1Collision (eqStepQueries st) ∨
          ∃ st', Lang.CEK.step? co st = some st' ∧
            stepOutMatchesState (evalShape (In := StepOut) env valRes.1) st') ∧
        IsBool (valRes.1.isErr.eval env) ∧
        (valRes.1.isErr.eval env = 0 → Ptr.WellFormedCanon (evalShape (In := Ptr) env valRes.1.ctrl)) ∧
        (valRes.2.eval env).toNat < 2 ^ 64 ∧
        (valRes.2.eval env ≠ 0 → valRes.1.isErr.eval env = 0 ∧ valRes.1.ctrl.tag.eval env = Tag.num)) ∧
      (selVal.eval env = 0 → valRes.2.eval env = 0) := by
    by_cases h1 : selVal.eval env = 1
    · rcases hStutCases with ⟨hst1, _⟩ | ⟨hst0, hstop⟩
      · have : selVal.eval env = 0 := by simp [hselVal, hst1]
        exact absurd (this.symm.trans h1) zero_ne_one
      · cases hstCtrl : st.control with
        | lookup idx =>
          have ht : zIn[0].eval env = Tag.lookupCtrl := by rw [hctrlTag, hstCtrl]; rfl
          have hcv0 : ctrlIsVal.eval env = 0 := by
            rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
              valTags_sum_eq_ite, ht]
            simp [nonVal_tag_not_mem_valTags Tag.lookupCtrl (by simp)]
          have : selVal.eval env = 0 := by simp [hselVal, hcv0]
          exact absurd (this.symm.trans h1) zero_ne_one
        | expr e =>
          cases e with
          | val v =>
            have hvr : ValContStoreReady (proj h) co v st.cont := by
              simpa [StepStoreReady, hstop.1, hstop.2, hstCtrl] using hready
            have hstEq : st = ⟨.expr (.val v), st.env, st.cont⟩ := by
              cases st; simp only at hstCtrl; subst hstCtrl; rfl
            have hwfV : Lang.Val.WellFormed v := by
              have h := hwf.1; rw [hstCtrl] at h; exact h
            have hssV : Val.ShortSyms v := by
              have h := hss.1; rw [hstCtrl] at h; exact h
            have ⟨hcV, hbV⟩ := stepValCont_complete_active proj _ h env selVal ⟨zIn[0], zIn[1]⟩
              ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ co hCoWF.1 v st.env st.cont
              hwfV hssV hwf.2.2 hss.2.2 hstop
              (by simpa [hstCtrl, Lang.encodeControl, Lang.encodeExpr] using hctrl) henv hcont h1 hvr hhVal
            refine ⟨hcV, fun _ => ?_, fun h0 => absurd (h0.symm.trans h1) zero_ne_one⟩
            dsimp only at hbV
            rw [← hvalResEq, evalShape_stepOut_single] at hbV
            dsimp only at hbV
            rw [hstEq]
            exact ⟨hbV.1, hbV.2.1, hbV.2.2.1, hbV.2.2.2.1, hbV.2.2.2.2⟩
          | var _ | lam _ | letrec _ _ | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
            have hcv0 : ctrlIsVal.eval env = 0 := by
              rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
                valTags_sum_eq_ite, hctrlTag, hstCtrl]
              exact ite_eq_right (nonVal_tag_not_mem_valTags _ (by simp [Lang.encodeControl, Lang.encodeExpr]))
            have : selVal.eval env = 0 := by simp [hselVal, hcv0]
            exact absurd (this.symm.trans h1) zero_ne_one
    · have h0 : selVal.eval env = 0 := by
        rw [hselVal] at h1 ⊢; split_ifs at h1 ⊢; exact absurd rfl h1; rfl
      have ⟨hcV, hsec0⟩ := stepValCont_complete_inactive proj _ h env selVal ⟨zIn[0], zIn[1]⟩
        ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ h0 hhVal
      exact ⟨hcV, fun h1' => absurd h1' h1, fun _ => by rw [hvalResEq]; exact hsec0⟩
  refine ⟨hcValBoth.1, ?_⟩
  have hValProp_of_active := hcValBoth.2.1
  have hValSec0_of_inactive := hcValBoth.2.2
  -- stepVarLookup
  refine bind_opaque_honest_both (P := P) hh fun varLkOut nComp hvarLkOutEq hhVarLk hh => ?_
  have hcVarLkBoth :
      ConstraintsHold env
        ((stepVarLookup proj selVar selLookup ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩).ops nVarLk) ∧
      (selVar.eval env = 1 →
        (∃ st', Lang.CEK.step? co st = some st' ∧
          stepOutMatchesState (evalShape (In := StepOut) env varLkOut.1) st') ∧
        IsBool (varLkOut.1.isErr.eval env) ∧
        (varLkOut.1.isErr.eval env = 0 → Ptr.WellFormedCanon (evalShape (In := Ptr) env varLkOut.1.ctrl))) ∧
      (selLookup.eval env = 1 →
        (∃ st', Lang.CEK.step? co st = some st' ∧
          stepOutMatchesState (evalShape (In := StepOut) env varLkOut.2) st') ∧
        IsBool (varLkOut.2.isErr.eval env) ∧
        (varLkOut.2.isErr.eval env = 0 → Ptr.WellFormedCanon (evalShape (In := Ptr) env varLkOut.2.ctrl))) := by
    have extractWF : ∀ (o : StepOut VestaFp) (st' : Lang.State),
        stepOutMatchesState o st' →
        IsBool o.isErr ∧ (o.isErr = 0 → Ptr.WellFormedCanon o.ctrl) := by
      intro o st' hm
      refine ⟨hm.1, fun h0 => ?_⟩
      have hbody := hm.2
      simp only [h0, zero_ne_one, ↓reduceIte] at hbody
      rw [hbody.1]
      exact encodeControl_wellFormedCanon st'.control
    rcases hStutCases with ⟨hst1, _⟩ | ⟨hst0, hstop⟩
    · have hv0 : selVar.eval env = 0 := by simp [hselVar, hst1]
      have hl0 : selLookup.eval env = 0 := by simp [hselLookup, hst1]
      exact ⟨stepVarLookup_complete_inactive proj _ h env selVar selLookup
        ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ hv0 hl0 hhVarLk,
        fun h1 => absurd (hv0.symm.trans h1) zero_ne_one,
        fun h1 => absurd (hl0.symm.trans h1) zero_ne_one⟩
    · have hrun1 : 1 - (isTerminal.eval env + isError.eval env) = 1 := by rw [hst0, sub_zero]
      cases hstCtrl : st.control with
      | lookup idx =>
        have ht : zIn[0].eval env = Tag.lookupCtrl := by rw [hctrlTag, hstCtrl]; rfl
        have hv0 : selVar.eval env = 0 := by simp [hselVar, hctrlIsVar, ht, tag_ne_of_toNat_ne]
        have hl1 : selLookup.eval env = 1 := by simp [hselLookup, hrun1, hctrlIsLookup, ht]
        have ⟨hcVL, st', hst', hm⟩ := stepVarLookup_complete_active proj _ h env selVar selLookup
          ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ co st hwf hstop hctrl henv hcont
          (Or.inr ⟨hv0, hl1, by rw [hstCtrl]; rfl⟩)
          (by simpa [StepStoreReady, hstop.1, hstop.2, hstCtrl] using hready) hhVarLk
        simp only [hv0, zero_ne_one, ↓reduceIte] at hm
        rw [← hvarLkOutEq] at hm
        exact ⟨hcVL, fun h1 => absurd (hv0.symm.trans h1) zero_ne_one,
          fun _ => ⟨⟨st', hst', hm⟩, extractWF _ st' hm⟩⟩
      | expr e =>
        cases e with
        | var idx =>
          have ht : zIn[0].eval env = Tag.var := by rw [hctrlTag, hstCtrl]; rfl
          have hv1 : selVar.eval env = 1 := by simp [hselVar, hrun1, hctrlIsVar, ht]
          have hl0 : selLookup.eval env = 0 := by simp [hselLookup, hctrlIsLookup, ht, tag_ne_of_toNat_ne]
          have ⟨hcVL, st', hst', hm⟩ := stepVarLookup_complete_active proj _ h env selVar selLookup
            ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ co st hwf hstop hctrl henv hcont
            (Or.inl ⟨hv1, hl0, by rw [hstCtrl]; rfl⟩)
            (by simpa [StepStoreReady, hstop.1, hstop.2, hstCtrl] using hready) hhVarLk
          simp only [hv1, ↓reduceIte] at hm
          rw [← hvarLkOutEq] at hm
          exact ⟨hcVL, fun _ => ⟨⟨st', hst', hm⟩, extractWF _ st' hm⟩,
            fun h1 => absurd (hl0.symm.trans h1) zero_ne_one⟩
        | val v =>
          have hne1 : zIn[0].eval env ≠ Tag.var := by
            rw [hctrlTag, hstCtrl]; exact encodeVal_tag_ne_nonVal v Tag.var (by simp)
          have hne2 : zIn[0].eval env ≠ Tag.lookupCtrl := by
            rw [hctrlTag, hstCtrl]; exact encodeVal_tag_ne_nonVal v Tag.lookupCtrl (by simp)
          have hv0 : selVar.eval env = 0 := by simp [hselVar, hctrlIsVar, hne1]
          have hl0 : selLookup.eval env = 0 := by simp [hselLookup, hctrlIsLookup, hne2]
          exact ⟨stepVarLookup_complete_inactive proj _ h env selVar selLookup
            ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ hv0 hl0 hhVarLk,
            fun h1 => absurd (hv0.symm.trans h1) zero_ne_one,
            fun h1 => absurd (hl0.symm.trans h1) zero_ne_one⟩
        | lam _ | letrec _ _ | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
          have hv0 : selVar.eval env = 0 := by
            simp [hselVar, hctrlIsVar, hctrlTag, hstCtrl, Lang.encodeControl, Lang.encodeExpr,
              tag_ne_of_toNat_ne]
          have hl0 : selLookup.eval env = 0 := by
            simp [hselLookup, hctrlIsLookup, hctrlTag, hstCtrl, Lang.encodeControl, Lang.encodeExpr,
              tag_ne_of_toNat_ne]
          exact ⟨stepVarLookup_complete_inactive proj _ h env selVar selLookup
            ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ hv0 hl0 hhVarLk,
            fun h1 => absurd (hv0.symm.trans h1) zero_ne_one,
            fun h1 => absurd (hl0.symm.trans h1) zero_ne_one⟩
  have hcVarLk := hcVarLkBoth.1
  have hVarProp := hcVarLkBoth.2.1
  have hLkProp := hcVarLkBoth.2.2
  refine ⟨hcVarLk, ?_⟩
  -- stepCompoundExpr
  refine bind_opaque_honest_both (P := P) hh fun compOut _ hcompOutEq hhComp hh => ?_
  have hcCompBoth :
      ConstraintsHold env
        ((stepCompoundExpr proj selLam selLetrec selApp selLet selIf selUnop selBinop
          ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩).ops nComp) ∧
      (∀ e : Lang.Expr, st.control = .expr e →
        CompoundSelActive (selLam.eval env) (selLetrec.eval env) (selApp.eval env)
          (selLet.eval env) (selIf.eval env) (selUnop.eval env) (selBinop.eval env) e →
        let o := evalShape (In := StepOut) env (compoundOutForExpr compOut e)
        (∃ st', Lang.CEK.step? co st = some st' ∧ stepOutMatchesState o st') ∧
        o.isErr = 0 ∧ Ptr.WellFormedCanon o.ctrl) := by
    have hCompInact :
        (selLam.eval env = 0 ∧ selLetrec.eval env = 0 ∧ selApp.eval env = 0 ∧
         selLet.eval env = 0 ∧ selIf.eval env = 0 ∧ selUnop.eval env = 0 ∧ selBinop.eval env = 0) →
        ConstraintsHold env
          ((stepCompoundExpr proj selLam selLetrec selApp selLet selIf selUnop selBinop
            ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩).ops nComp) ∧
        (∀ e : Lang.Expr,
          CompoundSelActive (selLam.eval env) (selLetrec.eval env) (selApp.eval env)
            (selLet.eval env) (selIf.eval env) (selUnop.eval env) (selBinop.eval env) e →
          let o := evalShape (In := StepOut) env (compoundOutForExpr compOut e)
          (∃ st', Lang.CEK.step? co st = some st' ∧ stepOutMatchesState o st') ∧
          o.isErr = 0 ∧ Ptr.WellFormedCanon o.ctrl) := by
      intro h0s
      refine ⟨stepCompoundExpr_complete_inactive proj nComp h env selLam selLetrec selApp selLet selIf
        selUnop selBinop ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ h0s hhComp,
        fun e hsel => ?_⟩
      cases e <;> simp [CompoundSelActive, h0s.1, h0s.2.1, h0s.2.2.1, h0s.2.2.2.1,
        h0s.2.2.2.2.1, h0s.2.2.2.2.2.1, h0s.2.2.2.2.2.2] at hsel
    have mkInact :
        (selLam.eval env = 0 ∧ selLetrec.eval env = 0 ∧ selApp.eval env = 0 ∧
         selLet.eval env = 0 ∧ selIf.eval env = 0 ∧ selUnop.eval env = 0 ∧ selBinop.eval env = 0) →
        ∀ (c : Lang.Control),
        ConstraintsHold env
          ((stepCompoundExpr proj selLam selLetrec selApp selLet selIf selUnop selBinop
            ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩).ops nComp) ∧
        (∀ e : Lang.Expr, c = .expr e →
          CompoundSelActive (selLam.eval env) (selLetrec.eval env) (selApp.eval env)
            (selLet.eval env) (selIf.eval env) (selUnop.eval env) (selBinop.eval env) e →
          let o := evalShape (In := StepOut) env (compoundOutForExpr compOut e)
          (∃ st', Lang.CEK.step? co st = some st' ∧ stepOutMatchesState o st') ∧
          o.isErr = 0 ∧ Ptr.WellFormedCanon o.ctrl) := fun h0s _ =>
      let r := hCompInact h0s; ⟨r.1, fun e _ hsel => r.2 e hsel⟩
    rcases hStutCases with ⟨hst1, _⟩ | ⟨hst0, hstop⟩
    · exact mkInact (by simp [hselLam, hselLetrec, hselApp, hselLet, hselIf, hselUnop, hselBinop, hst1]) _
    · have hrun1 : 1 - (isTerminal.eval env + isError.eval env) = 1 := by rw [hst0, sub_zero]
      cases hstCtrl : st.control with
      | lookup idx =>
        exact mkInact (by
          simp [hselLam, hselLetrec, hselApp, hselLet, hselIf, hselUnop, hselBinop,
            hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf, hctrlIsUnop, hctrlIsBinop,
            hctrlTag, hstCtrl, Lang.encodeControl, tag_ne_of_toNat_ne]) _
      | expr e =>
        cases e with
        | val v =>
          have hne : ∀ t : VestaFp, 8 ≤ t.toNat → zIn[0].eval env ≠ t := fun t ht => by
            rw [hctrlTag, hstCtrl]; exact encodeVal_tag_ne_nonVal v t ht
          exact mkInact (by
            simp [hselLam, hselLetrec, hselApp, hselLet, hselIf, hselUnop, hselBinop,
              hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf, hctrlIsUnop, hctrlIsBinop,
              hne Tag.lam (by simp), hne Tag.letrec (by simp), hne Tag.app (by simp),
              hne Tag.let_ (by simp), hne Tag.ifExpr (by simp), hne Tag.unopExpr (by simp),
              hne Tag.binopExpr (by simp)]) _
        | var idx =>
          exact mkInact (by
            simp [hselLam, hselLetrec, hselApp, hselLet, hselIf, hselUnop, hselBinop,
              hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf, hctrlIsUnop, hctrlIsBinop,
              hctrlTag, hstCtrl, Lang.encodeControl, Lang.encodeExpr, tag_ne_of_toNat_ne]) _
        | lam _ | letrec _ _ | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
          have ⟨hcC, st', hst', hzero, hm⟩ := stepCompoundExpr_complete_active proj nComp h env
            selLam selLetrec selApp selLet selIf selUnop selBinop
            ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ co st _ hstCtrl hstop
            hctrl henv hcont
            (by simp [CompoundSelActive, hselLam, hselLetrec, hselApp, hselLet, hselIf, hselUnop,
              hselBinop, hrun1, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, hctrlTag, hstCtrl, Lang.encodeControl, Lang.encodeExpr,
              tag_ne_of_toNat_ne])
            (by simpa [StepStoreReady, hstop.1, hstop.2, hstCtrl] using hready) hhComp
          refine ⟨hcC, fun e' he' _ => ?_⟩
          cases he'
          rw [← hcompOutEq] at hzero hm
          have hbody := hm.2
          simp only [hzero, zero_ne_one, ↓reduceIte] at hbody
          exact ⟨⟨st', hst', hm⟩, hzero, by
            have hwf' := encodeControl_wellFormedCanon st'.control
            rw [← hbody.1] at hwf'
            exact hwf'⟩
  have hcComp := hcCompBoth.1
  have hCompProp := hcCompBoth.2
  refine ⟨hcComp, ?_⟩
  -- caseSelectOneHotStepOut
  have hSumOne : (caseSelectOneHotStepOutSpec (H := H)).pre
      (evalShape (In := ListOf (Both Single StepOut)) env [
        (isTerminal + isError, ⟨⟨zIn[0], zIn[1]⟩, ⟨zIn[2], zIn[3]⟩, ⟨zIn[4], zIn[5]⟩, 0⟩),
        (selVal, valRes.1), (selVar, varLkOut.1), (selLookup, varLkOut.2),
        (selLam, compOut.lam), (selLetrec, compOut.letrec), (selApp, compOut.app),
        (selLet, compOut.let_), (selIf, compOut.ifExpr), (selUnop, compOut.unopExpr),
        (selBinop, compOut.binopExpr), (selUnknown, errorStepOut)]) := by
    right
    rw [list_sum_map_fst_evalShape_eq]
    exact hOneHotProp.2.1
  refine bind_honest_both (P := P) (caseSelectOneHotStepOut_implements (H := H)) hh hSumOne trivial
    fun chosen _ hchosen hh => ?_
  simp only [caseSelectOneHotStepOutSpec, evalShape_listOf_both_stepOut_cons,
    evalShape_listOf_both_stepOut_nil, Lin.eval_add] at hchosen
  -- Prove honest output match + `IsBool chosen.isErr` + canonical `chosen.ctrl` + `secU64Hash` bounds.
  have hChosenProp :
      (HasLane1Collision (eqStepQueries st) ∨
        ∃ st', Lang.CEK.step? co st = some st' ∧
          stepOutMatchesState (evalShape (In := StepOut) env chosen) st') ∧
      IsBool (chosen.isErr.eval env) ∧
      ((1 - (isTerminal + isError)).eval env = 1 → chosen.isErr.eval env = 0 →
        Ptr.WellFormedCanon (evalShape (In := Ptr) env chosen.ctrl)) ∧
      (valRes.2.eval env).toNat < 2 ^ 64 ∧
      (valRes.2.eval env ≠ 0 →
        chosen.isErr.eval env = 0 ∧ chosen.ctrl.tag.eval env = Tag.num) := by
    have hsec0_pack : valRes.2.eval env = 0 →
        (valRes.2.eval env).toNat < 2 ^ 64 ∧
        (valRes.2.eval env ≠ 0 → chosen.isErr.eval env = 0 ∧ chosen.ctrl.tag.eval env = Tag.num) := by
      intro h0; rw [h0]; exact ⟨by decide, fun h => absurd rfl h⟩
    rcases hStutCases with ⟨hst1, hstop⟩ | ⟨hst0, hstop⟩
    · have hrun0 : 1 - (isTerminal.eval env + isError.eval env) = 0 := by rw [hst1, sub_self]
      have hselV0 : selVal.eval env = 0 := by simp [hselVal, hrun0]
      have hchEq : evalShape (In := StepOut) env chosen =
          evalShape (In := StepOut) env ⟨⟨zIn[0], zIn[1]⟩, ⟨zIn[2], zIn[3]⟩, ⟨zIn[4], zIn[5]⟩, 0⟩ := by
        rw [hchosen, hst1]
        simp only [hselVal, hselVar, hselLookup, hselLam, hselLetrec, hselApp, hselLet, hselIf,
          hselUnop, hselBinop, hselUnknown, hrun0, zero_ne_one, false_and, ↓reduceIte]
        exact weightedSumStepOut_cons_one _ _ (by simp)
      have herrEq : chosen.isErr.eval env = 0 := by
        simpa [evalShape_stepOut] using congrArg StepOut.isErr hchEq
      refine ⟨Or.inr ⟨st, ?_, ?_⟩, Or.inl herrEq,
        fun h1 _ => by simp only [Lin.eval_sub, Lin.eval_add, Lin.eval_one] at h1; exact absurd (hrun0.symm.trans h1) zero_ne_one,
        hsec0_pack (hValSec0_of_inactive hselV0)⟩
      · rcases st with ⟨c, e, k⟩; simp only at hstop
        rcases hstop with rfl | rfl <;> rfl
      · rw [hchEq]
        refine ⟨Or.inl (by simp [evalShape_stepOut]), ?_⟩
        simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ↓reduceIte]
        exact ⟨hctrl, henv, hcont⟩
    · have hrun1 : 1 - (isTerminal.eval env + isError.eval env) = 1 := by rw [hst0, sub_zero]
      cases hstCtrl : st.control with
      | lookup idx =>
        have ht : zIn[0].eval env = Tag.lookupCtrl := by rw [hctrlTag, hstCtrl]; rfl
        have hcv0 : ctrlIsVal.eval env = 0 := by
          rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
            valTags_sum_eq_ite, ht]
          simp [nonVal_tag_not_mem_valTags Tag.lookupCtrl (by simp)]
        have hselV0 : selVal.eval env = 0 := by simp [hselVal, hcv0]
        have hselLk1 : selLookup.eval env = 1 := by simp [hselLookup, hrun1, hctrlIsLookup, ht]
        have hchEq : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env varLkOut.2 := by
          rw [hchosen, hst0, hselVal, hselVar, hselLookup, hselLam, hselLetrec, hselApp, hselLet,
            hselIf, hselUnop, hselBinop, hselUnknown, hknownCtrl, hrun1, hcv0, hctrlIsVar,
            hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
            hctrlIsUnop, hctrlIsBinop, ht]
          simp [tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
          exact weightedSumStepOut_cons_one _ _ (by simp)
        have ⟨hmatchLk, hb, hwfC⟩ := hLkProp hselLk1
        have herrEq : chosen.isErr.eval env = varLkOut.2.isErr.eval env := congrArg StepOut.isErr hchEq
        refine ⟨Or.inr (by rw [hchEq]; exact hmatchLk), herrEq ▸ hb,
          fun _ he0 => by
            have he0' : varLkOut.2.isErr.eval env = 0 := herrEq.symm.trans he0
            rw [show evalShape (In := Ptr) env chosen.ctrl = (evalShape (In := StepOut) env chosen).ctrl from rfl,
              hchEq]
            exact hwfC he0',
          hsec0_pack (hValSec0_of_inactive hselV0)⟩
      | expr e =>
        cases e with
        | val v =>
          have hcv1 : ctrlIsVal.eval env = 1 := by
            rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
              valTags_sum_eq_ite, hctrlTag, hstCtrl]
            simp [Lang.encodeControl, Lang.encodeExpr, encodeVal_tag_mem_valTags v]
          have hne_nv : ∀ t : VestaFp, 8 ≤ t.toNat → zIn[0].eval env ≠ t := fun t ht => by
            rw [hctrlTag, hstCtrl]; exact encodeVal_tag_ne_nonVal v t ht
          have hselVal1 : selVal.eval env = 1 := by simp [hselVal, hrun1, hcv1]
          have hchEq : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env valRes.1 := by
            rw [hchosen, hst0, hselVal, hselVar, hselLookup, hselLam, hselLetrec, hselApp, hselLet,
              hselIf, hselUnop, hselBinop, hselUnknown, hknownCtrl, hrun1, hcv1, hctrlIsVar,
              hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop]
            simp only [hne_nv Tag.var (by simp), hne_nv Tag.lookupCtrl (by simp), hne_nv Tag.lam (by simp),
              hne_nv Tag.letrec (by simp), hne_nv Tag.app (by simp), hne_nv Tag.let_ (by simp),
              hne_nv Tag.ifExpr (by simp), hne_nv Tag.unopExpr (by simp), hne_nv Tag.binopExpr (by simp),
              ↓reduceIte, add_zero, sub_self, and_true, weightedSumStepOut_cons_zero]
            exact weightedSumStepOut_cons_one _ _ (by simp)
          have ⟨hmatchV, hb, hwfC, hsecLt, hsecNum⟩ := hValProp_of_active hselVal1
          have herrEq : chosen.isErr.eval env = valRes.1.isErr.eval env := congrArg StepOut.isErr hchEq
          have hctrlEq : evalShape (In := Ptr) env chosen.ctrl = evalShape (In := Ptr) env valRes.1.ctrl :=
            congrArg StepOut.ctrl hchEq
          refine ⟨by rw [hchEq]; exact hmatchV, herrEq ▸ hb, fun _ he0 => hctrlEq ▸ hwfC (herrEq ▸ he0), hsecLt, fun hne => ?_⟩
          have ⟨he0, htn⟩ := hsecNum hne
          exact ⟨herrEq.trans he0, (congrArg Ptr.tag hctrlEq).trans htn⟩
        | var idx =>
          have ht : zIn[0].eval env = Tag.var := by rw [hctrlTag, hstCtrl]; rfl
          have hcv0 : ctrlIsVal.eval env = 0 := by
            rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
              valTags_sum_eq_ite, ht]
            simp [nonVal_tag_not_mem_valTags Tag.var (by simp)]
          have hselV0 : selVal.eval env = 0 := by simp [hselVal, hcv0]
          have hselVar1 : selVar.eval env = 1 := by simp [hselVar, hrun1, hctrlIsVar, ht]
          have hchEq : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env varLkOut.1 := by
            rw [hchosen, hst0, hselVal, hselVar, hselLookup, hselLam, hselLetrec, hselApp, hselLet,
              hselIf, hselUnop, hselBinop, hselUnknown, hknownCtrl, hrun1, hcv0, hctrlIsVar,
              hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, ht]
            simp [tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
            exact weightedSumStepOut_cons_one _ _ (by simp)
          have ⟨hmatchVar, hb, hwfC⟩ := hVarProp hselVar1
          have herrEq : chosen.isErr.eval env = varLkOut.1.isErr.eval env := congrArg StepOut.isErr hchEq
          refine ⟨Or.inr (by rw [hchEq]; exact hmatchVar), herrEq ▸ hb,
            fun _ he0 => by
              have he0' : varLkOut.1.isErr.eval env = 0 := herrEq.symm.trans he0
              rw [show evalShape (In := Ptr) env chosen.ctrl = (evalShape (In := StepOut) env chosen).ctrl from rfl,
                hchEq]
              exact hwfC he0',
            hsec0_pack (hValSec0_of_inactive hselV0)⟩
        | lam _ | letrec _ _ | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
          have hcv0 : ctrlIsVal.eval env = 0 := by
            rw [hctrlIsVal, hcNil, hcCons, hcSym, hcNum, hcU64, hcComm, hcClos, hcRecClos,
              valTags_sum_eq_ite, hctrlTag, hstCtrl]
            exact ite_eq_right (nonVal_tag_not_mem_valTags _ (by simp [Lang.encodeControl, Lang.encodeExpr]))
          have hselV0 : selVal.eval env = 0 := by simp [hselVal, hcv0]
          have ⟨hmatchC, hzero, hwfC⟩ := hCompProp _ hstCtrl (by
            simp [CompoundSelActive, hselLam, hselLetrec, hselApp, hselLet, hselIf, hselUnop,
              hselBinop, hrun1, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, hctrlTag, hstCtrl, Lang.encodeControl, Lang.encodeExpr,
              tag_ne_of_toNat_ne])
          have hchEq : ∀ e0, st.control = .expr e0 →
              evalShape (In := StepOut) env chosen =
                evalShape (In := StepOut) env (compoundOutForExpr compOut e0) := by
            intro e0 he0
            rw [hstCtrl] at he0; cases he0
            rw [hchosen, hst0, hselVal, hselVar, hselLookup, hselLam, hselLetrec, hselApp, hselLet,
              hselIf, hselUnop, hselBinop, hselUnknown, hknownCtrl, hrun1, hcv0, hctrlIsVar,
              hctrlIsLookup, hctrlIsLam, hctrlIsLetrec, hctrlIsApp, hctrlIsLet, hctrlIsIf,
              hctrlIsUnop, hctrlIsBinop, hctrlTag, hstCtrl]
            simp [Lang.encodeControl, Lang.encodeExpr, compoundOutForExpr, tag_ne_of_toNat_ne,
              weightedSumStepOut_cons_zero]
            exact weightedSumStepOut_cons_one _ _ (by simp)
          have hchEq' := hchEq _ hstCtrl
          have herrEq := congrArg StepOut.isErr hchEq'
          refine ⟨Or.inr (by rw [hchEq']; exact hmatchC), Or.inl (herrEq.trans hzero),
            fun _ _ => by
              rw [show evalShape (In := Ptr) env chosen.ctrl = (evalShape (In := StepOut) env chosen).ctrl from rfl,
                hchEq']
              exact hwfC,
            hsec0_pack (hValSec0_of_inactive hselV0)⟩
  have hChosenMatch := hChosenProp.1
  have hChosenErrB : IsBool (chosen.isErr.eval env) := hChosenProp.2.1
  refine bind_honest_both (P := P) (x := (chosen.isErr, nilPtrLin, chosen.ctrl))
    (selectPtr_implements (H := H)) hh hChosenErrB trivial fun outCtrl _ houtCtrl hh => ?_
  simp only [selectPtrSpec, evalShape_both, evalShape_single, evalShape_nilPtrLin] at houtCtrl
  refine bind_honest_both (P := P) (x := (chosen.isErr, envEmptyPtrLin, chosen.env))
    (selectPtr_implements (H := H)) hh hChosenErrB trivial fun outEnv _ houtEnv hh => ?_
  simp only [selectPtrSpec, evalShape_both, evalShape_single, evalShape_envEmptyPtrLin] at houtEnv
  refine bind_honest_both (P := P) (x := (chosen.isErr, errorContPtrLin, chosen.cont))
    (selectPtr_implements (H := H)) hh hChosenErrB trivial fun outCont _ houtCont hh => ?_
  simp only [selectPtrSpec, evalShape_both, evalShape_single, evalShape_errorContPtrLin] at houtCont
  -- AUD-26 tail: condAssertNilCanon, condU64HashGate, pooled toBits 64
  have houtCtrlWF : (1 - (isTerminal + isError)).eval env = 1 →
      Ptr.WellFormedCanon (evalShape (In := Ptr) env outCtrl) := by
    intro hrun1
    rw [houtCtrl]
    rcases hChosenErrB with he0 | he1
    · simp only [he0, zero_ne_one, ↓reduceIte]
      exact hChosenProp.2.2.1 hrun1 he0
    · simp only [he1, ↓reduceIte]
      exact ⟨fun _ => rfl, fun h => absurd h (by decide : Tag.nil ≠ Tag.u64)⟩
  refine bind_honest_both (P := P) (x := (1 - (isTerminal + isError), outCtrl))
    (condAssertNilCanon_implements (F := VestaFp) (H := H)) hh hRunB
    (fun hrun1 hnil => (houtCtrlWF hrun1).1 hnil) fun _ _ _ hh => ?_
  refine bind_honest_both (P := P) (x := (1 - (isTerminal + isError), outCtrl))
    (condU64HashGate_implements (F := VestaFp) (H := H) Tag.u64) hh hRunB trivial
    fun outU64Hash _ houtU64Hash hh => ?_
  simp only [condU64HashGateSpec, evalShape_both, evalShape_single, evalShape_ptr] at houtU64Hash
  have hPoolLt : FieldModel.toNat ((outU64Hash + valRes.2).eval env) < 2 ^ 64 := by
    rw [Lin.eval_add, vestaFp_toNat_eq]
    by_cases hsec0 : valRes.2.eval env = 0
    · rw [hsec0, add_zero, houtU64Hash]
      split_ifs with hc'
      · exact (houtCtrlWF hc'.1).2 hc'.2
      · decide
    · have ⟨he0, hnum⟩ := hChosenProp.2.2.2.2 hsec0
      have houtT : outCtrl.tag.eval env = Tag.num := by
        have := congrArg Ptr.tag houtCtrl
        simpa [he0, hnum] using this
      have hout0 : outU64Hash.eval env = 0 := by
        rw [houtU64Hash, houtT]; simp [(by decide : Tag.num ≠ Tag.u64)]
      rw [hout0, zero_add]
      exact hChosenProp.2.2.2.1
  rw [Circuit.honest_bind_eq] at hh
  simp only [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, constraintsHold_nil, and_true,
    Circuit.output_bind_eq, Circuit.output_pure]
  refine ⟨toBits_complete (F := VestaFp) (H := H) 64 vestaFp_mod_ge_64 _ h env
    (outU64Hash + valRes.2) trivial (by simpa [toBitsSpec, evalShape_single] using hPoolLt) hh.1, ?_⟩
  dsimp only [P]
  rcases hChosenMatch with hcol | ⟨st', hst', hmatch⟩
  · exact Or.inl hcol
  · have ⟨hwf', hss'⟩ := cek_step?_preserves_wf_shortSyms hCoWF hwf hss hst'
    exact Or.inr ⟨st', hwf', hss', hst',
      finish_stepOut_route env chosen outCtrl outEnv outCont st' hmatch houtCtrl houtEnv houtCont⟩

/-- Completeness of `lurkStepBody proj`: on any encoded well-formed short-symbol state `st` whose
required store preimages are present (`StepStoreReady`), an honest witness ALWAYS satisfies all
constraints of `lurkStepBody proj` (unconditionally, with no collision assumption). -/
theorem lurkStepBody_complete (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co) :
    (lurkStepBodySpec (H := H) proj co).Complete (lurkStepBody proj) := by
  intro n h env zIn _ hadv hh
  obtain ⟨st, hwf, hss, hzIn, hready⟩ := hadv
  exact (lurkStepBody_complete_exact proj co hCoWF n h env zIn st hwf hss hzIn hready hh).1

/-- `Spec.Implements` for `lurkStepBody proj`. -/
theorem lurkStepBody_implements (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co) :
    (lurkStepBodySpec (H := H) proj co).Implements (lurkStepBody proj) :=
  ⟨lurkStepBody_sound proj co, lurkStepBody_complete proj co hCoWF⟩

set_option maxHeartbeats 800000 in
/-- Witness causality (`GadgetCausal`) for `lurkStepBody proj`. -/
theorem lurkStepBody_causal (proj : H → Store) :
    GadgetCausal (F := VestaFp) (H := H) (In := Vec 6) (Out := Vec 6) (lurkStepBody proj) := by
  intro n zIn hzIn
  simp only [lurkStepBody, allWires_vecOf, allWires_single, opsCausal_scope, output_scope,
    size_scope] at hzIn ⊢
  have hz0 : zIn[0].auxBelow n := hzIn 0 (by omega)
  have hz1 : zIn[1].auxBelow n := hzIn 1 (by omega)
  have hz2 : zIn[2].auxBelow n := hzIn 2 (by omega)
  have hz3 : zIn[3].auxBelow n := hzIn 3 (by omega)
  have hz4 : zIn[4].auxBelow n := hzIn 4 (by omega)
  have hz5 : zIn[5].auxBelow n := hzIn 5 (by omega)
  let Qout : Nat → Vector (Lin VestaFp) 6 → Prop := fun m v =>
    ∀ i (hi : i < 6), v[i].auxBelow m
  have hisEq := isEqual_causal (F := VestaFp) (H := H)
  have hAnd := boolAnd_causal (F := VestaFp) (H := H)
  -- Stutter
  refine causal_bind_lin (Q := Qout) (hisEq n (zIn[4], .const Tag.terminal) ⟨hz4, trivial⟩) fun m1 isTerminal h1 hisTerminal => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m1 (zIn[4], .const Tag.error) ⟨hz4.mono (by omega), trivial⟩) fun m2 isError h2 hisError => ?_
  -- Control tags
  refine causal_bind_lin (Q := Qout) (hisEq m2 (zIn[0], .const Tag.nil) ⟨hz0.mono (by omega), trivial⟩) fun m3 cNil h3 hcNil => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m3 (zIn[0], .const Tag.cons) ⟨hz0.mono (by omega), trivial⟩) fun m4 cCons h4 hcCons => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m4 (zIn[0], .const Tag.sym) ⟨hz0.mono (by omega), trivial⟩) fun m5 cSym h5 hcSym => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m5 (zIn[0], .const Tag.num) ⟨hz0.mono (by omega), trivial⟩) fun m6 cNum h6 hcNum => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m6 (zIn[0], .const Tag.u64) ⟨hz0.mono (by omega), trivial⟩) fun m7 cU64 h7 hcU64 => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m7 (zIn[0], .const Tag.comm) ⟨hz0.mono (by omega), trivial⟩) fun m8 cComm h8 hcComm => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m8 (zIn[0], .const Tag.closure) ⟨hz0.mono (by omega), trivial⟩) fun m9 cClos h9 hcClos => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m9 (zIn[0], .const Tag.recClosure) ⟨hz0.mono (by omega), trivial⟩) fun m10 cRecClos h10 hcRecClos => ?_
  refine causal_bind_lin (Q := Qout) (materialize_causal (F := VestaFp) (H := H) "ctrlIsVal" m10 _
    ⟨⟨⟨⟨⟨⟨⟨hcNil.mono (by omega), hcCons.mono (by omega)⟩, hcSym.mono (by omega)⟩,
      hcNum.mono (by omega)⟩, hcU64.mono (by omega)⟩, hcComm.mono (by omega)⟩,
      hcClos.mono (by omega)⟩, hcRecClos⟩) fun m11 ctrlIsVal h11 hctrlIsVal => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m11 (zIn[0], .const Tag.var) ⟨hz0.mono (by omega), trivial⟩) fun m12 ctrlIsVar h12 hctrlIsVar => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m12 (zIn[0], .const Tag.lookupCtrl) ⟨hz0.mono (by omega), trivial⟩) fun m13 ctrlIsLookup h13 hctrlIsLookup => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m13 (zIn[0], .const Tag.lam) ⟨hz0.mono (by omega), trivial⟩) fun m14 ctrlIsLam h14 hctrlIsLam => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m14 (zIn[0], .const Tag.letrec) ⟨hz0.mono (by omega), trivial⟩) fun m15 ctrlIsLetrec h15 hctrlIsLetrec => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m15 (zIn[0], .const Tag.app) ⟨hz0.mono (by omega), trivial⟩) fun m16 ctrlIsApp h16 hctrlIsApp => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m16 (zIn[0], .const Tag.let_) ⟨hz0.mono (by omega), trivial⟩) fun m17 ctrlIsLet h17 hctrlIsLet => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m17 (zIn[0], .const Tag.ifExpr) ⟨hz0.mono (by omega), trivial⟩) fun m18 ctrlIsIf h18 hctrlIsIf => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m18 (zIn[0], .const Tag.unopExpr) ⟨hz0.mono (by omega), trivial⟩) fun m19 ctrlIsUnop h19 hctrlIsUnop => ?_
  refine causal_bind_lin (Q := Qout) (hisEq m19 (zIn[0], .const Tag.binopExpr) ⟨hz0.mono (by omega), trivial⟩) fun m20 ctrlIsBinop h20 hctrlIsBinop => ?_
  refine causal_bind_lin (Q := Qout) (materialize_causal (F := VestaFp) (H := H) "knownCtrl" m20 _
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨hctrlIsVal.mono (by omega), hctrlIsVar.mono (by omega)⟩, hctrlIsLookup.mono (by omega)⟩,
      hctrlIsLam.mono (by omega)⟩, hctrlIsLetrec.mono (by omega)⟩, hctrlIsApp.mono (by omega)⟩,
      hctrlIsLet.mono (by omega)⟩, hctrlIsIf.mono (by omega)⟩, hctrlIsUnop.mono (by omega)⟩,
      hctrlIsBinop⟩) fun m21 knownCtrl h21 hknownCtrl => ?_
  -- Active rule selectors
  refine causal_bind_lin (Q := Qout) (hAnd m21 (1 - (isTerminal + isError), ctrlIsVal) ⟨⟨trivial, hisTerminal.mono (by omega), hisError.mono (by omega)⟩, hctrlIsVal.mono (by omega)⟩) fun m22 selVal h22 hselVal => ?_
  refine causal_bind_lin (Q := Qout) (hAnd m22 (1 - (isTerminal + isError), ctrlIsVar) ⟨⟨trivial, hisTerminal.mono (by omega), hisError.mono (by omega)⟩, hctrlIsVar.mono (by omega)⟩) fun m23 selVar h23 hselVar => ?_
  refine causal_bind_lin (Q := Qout) (hAnd m23 (1 - (isTerminal + isError), ctrlIsLookup) ⟨⟨trivial, hisTerminal.mono (by omega), hisError.mono (by omega)⟩, hctrlIsLookup.mono (by omega)⟩) fun m24 selLookup h24 hselLookup => ?_
  refine causal_bind_lin (Q := Qout) (hAnd m24 (1 - (isTerminal + isError), ctrlIsLam) ⟨⟨trivial, hisTerminal.mono (by omega), hisError.mono (by omega)⟩, hctrlIsLam.mono (by omega)⟩) fun m25 selLam h25 hselLam => ?_
  refine causal_bind_lin (Q := Qout) (hAnd m25 (1 - (isTerminal + isError), ctrlIsLetrec) ⟨⟨trivial, hisTerminal.mono (by omega), hisError.mono (by omega)⟩, hctrlIsLetrec.mono (by omega)⟩) fun m26 selLetrec h26 hselLetrec => ?_
  refine causal_bind_lin (Q := Qout) (hAnd m26 (1 - (isTerminal + isError), ctrlIsApp) ⟨⟨trivial, hisTerminal.mono (by omega), hisError.mono (by omega)⟩, hctrlIsApp.mono (by omega)⟩) fun m27 selApp h27 hselApp => ?_
  refine causal_bind_lin (Q := Qout) (hAnd m27 (1 - (isTerminal + isError), ctrlIsLet) ⟨⟨trivial, hisTerminal.mono (by omega), hisError.mono (by omega)⟩, hctrlIsLet.mono (by omega)⟩) fun m28 selLet h28 hselLet => ?_
  refine causal_bind_lin (Q := Qout) (hAnd m28 (1 - (isTerminal + isError), ctrlIsIf) ⟨⟨trivial, hisTerminal.mono (by omega), hisError.mono (by omega)⟩, hctrlIsIf.mono (by omega)⟩) fun m29 selIf h29 hselIf => ?_
  refine causal_bind_lin (Q := Qout) (hAnd m29 (1 - (isTerminal + isError), ctrlIsUnop) ⟨⟨trivial, hisTerminal.mono (by omega), hisError.mono (by omega)⟩, hctrlIsUnop.mono (by omega)⟩) fun m30 selUnop h30 hselUnop => ?_
  refine causal_bind_lin (Q := Qout) (hAnd m30 (1 - (isTerminal + isError), ctrlIsBinop) ⟨⟨trivial, hisTerminal.mono (by omega), hisError.mono (by omega)⟩, hctrlIsBinop.mono (by omega)⟩) fun m31 selBinop h31 hselBinop => ?_
  refine causal_bind_lin (Q := Qout) (hAnd m31 (1 - (isTerminal + isError), 1 - knownCtrl) ⟨⟨trivial, hisTerminal.mono (by omega), hisError.mono (by omega)⟩, ⟨trivial, hknownCtrl.mono (by omega)⟩⟩) fun m32 selUnknown h32 hselUnknown => ?_
  -- assertOneHotStrict
  refine causal_bind (P := fun _ (_ : Unit) => True) (Q := Qout)
    (assertOneHotStrict_causal (F := VestaFp) (H := H) m32 _ (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hisTerminal.mono (by omega), hisError.mono (by omega)⟩
      · exact hselVal.mono (by omega)
      · exact hselVar.mono (by omega)
      · exact hselLookup.mono (by omega)
      · exact hselLam.mono (by omega)
      · exact hselLetrec.mono (by omega)
      · exact hselApp.mono (by omega)
      · exact hselLet.mono (by omega)
      · exact hselIf.mono (by omega)
      · exact hselUnop.mono (by omega)
      · exact hselBinop.mono (by omega)
      · exact hselUnknown))
    fun m33 _ h33 _ => ?_
  -- stepValCont
  refine causal_bind (P := fun m o => AllWires.all (T := Both StepOut Single) (Lin.auxBelow m) o) (Q := Qout)
    (stepValCont_causal proj m33 (selVal, ⟨zIn[0], zIn[1]⟩, ⟨zIn[2], zIn[3]⟩, ⟨zIn[4], zIn[5]⟩)
      ⟨hselVal.mono (by omega), ⟨hz0.mono (by omega), hz1.mono (by omega)⟩,
        ⟨hz2.mono (by omega), hz3.mono (by omega)⟩, ⟨hz4.mono (by omega), hz5.mono (by omega)⟩⟩)
    fun m34 valRes h34 hvalRes => ?_
  -- stepVarLookup
  refine causal_bind (P := fun m o => AllWires.all (T := Both StepOut StepOut) (Lin.auxBelow m) o) (Q := Qout)
    (stepVarLookup_causal proj m34 ((selVar, selLookup), ⟨zIn[0], zIn[1]⟩, ⟨zIn[2], zIn[3]⟩, ⟨zIn[4], zIn[5]⟩)
      ⟨⟨hselVar.mono (by omega), hselLookup.mono (by omega)⟩,
        ⟨hz0.mono (by omega), hz1.mono (by omega)⟩,
        ⟨hz2.mono (by omega), hz3.mono (by omega)⟩, ⟨hz4.mono (by omega), hz5.mono (by omega)⟩⟩)
    fun m35 varLkOut h35 hvarLkOut => ?_
  -- stepCompoundExpr
  refine causal_bind (P := fun m o => AllWires.all (T := CompoundOuts) (Lin.auxBelow m) o) (Q := Qout)
    (stepCompoundExpr_causal proj m35
      (#v[selLam, selLetrec, selApp, selLet, selIf, selUnop, selBinop],
        ⟨zIn[0], zIn[1]⟩, ⟨zIn[2], zIn[3]⟩, ⟨zIn[4], zIn[5]⟩)
      ⟨by
        intro i hi
        match i with
        | 0 => exact hselLam.mono (by omega)
        | 1 => exact hselLetrec.mono (by omega)
        | 2 => exact hselApp.mono (by omega)
        | 3 => exact hselLet.mono (by omega)
        | 4 => exact hselIf.mono (by omega)
        | 5 => exact hselUnop.mono (by omega)
        | 6 => exact hselBinop.mono (by omega),
       ⟨hz0.mono (by omega), hz1.mono (by omega)⟩,
       ⟨hz2.mono (by omega), hz3.mono (by omega)⟩, ⟨hz4.mono (by omega), hz5.mono (by omega)⟩⟩)
    fun m36 compOut h36 hcompOut => ?_
  have stepOut_mono : ∀ {a b : Nat} {o : StepOut (Lin VestaFp)},
      AllWires.all (T := StepOut) (Lin.auxBelow a) o → a ≤ b →
      AllWires.all (T := StepOut) (Lin.auxBelow b) o := fun ho hab =>
    ⟨⟨ho.1.1.mono hab, ho.1.2.mono hab⟩, ⟨ho.2.1.1.mono hab, ho.2.1.2.mono hab⟩,
     ⟨ho.2.2.1.1.mono hab, ho.2.2.1.2.mono hab⟩, ho.2.2.2.mono hab⟩
  -- caseSelectOneHotStepOut
  refine causal_bind (P := fun m o => AllWires.all (T := StepOut) (Lin.auxBelow m) o) (Q := Qout)
    (caseSelectOneHotStepOut_causal (H := H) m36 _ (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨hisTerminal.mono (by omega), hisError.mono (by omega)⟩,
          ⟨⟨hz0.mono (by omega), hz1.mono (by omega)⟩, ⟨hz2.mono (by omega), hz3.mono (by omega)⟩,
           ⟨hz4.mono (by omega), hz5.mono (by omega)⟩, trivial⟩⟩
      · exact ⟨hselVal.mono (by omega), stepOut_mono hvalRes.1 (by omega)⟩
      · exact ⟨hselVar.mono (by omega), stepOut_mono hvarLkOut.1 (by omega)⟩
      · exact ⟨hselLookup.mono (by omega), stepOut_mono hvarLkOut.2 (by omega)⟩
      · exact ⟨hselLam.mono (by omega), hcompOut.1⟩
      · exact ⟨hselLetrec.mono (by omega), hcompOut.2.1⟩
      · exact ⟨hselApp.mono (by omega), hcompOut.2.2.1⟩
      · exact ⟨hselLet.mono (by omega), hcompOut.2.2.2.1⟩
      · exact ⟨hselIf.mono (by omega), hcompOut.2.2.2.2.1⟩
      · exact ⟨hselUnop.mono (by omega), hcompOut.2.2.2.2.2.1⟩
      · exact ⟨hselBinop.mono (by omega), hcompOut.2.2.2.2.2.2⟩
      · exact ⟨hselUnknown.mono (by omega),
          ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩⟩))
    fun m37 chosen h37 hchosen => ?_
  -- Final 3 selectPtr calls
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m37 (chosen.isErr, nilPtrLin, chosen.ctrl)
      ⟨hchosen.2.2.2, ⟨trivial, trivial⟩, hchosen.1⟩)
    fun m38 outCtrl h38 houtCtrl => ?_
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m38 (chosen.isErr, envEmptyPtrLin, chosen.env)
      ⟨hchosen.2.2.2.mono (by omega), ⟨trivial, trivial⟩,
        hchosen.2.1.1.mono (by omega), hchosen.2.1.2.mono (by omega)⟩)
    fun m39 outEnv h39 houtEnv => ?_
  refine causal_bind_ptr (Q := Qout)
    (selectPtr_causal (H := H) m39 (chosen.isErr, errorContPtrLin, chosen.cont)
      ⟨hchosen.2.2.2.mono (by omega), ⟨trivial, trivial⟩,
        hchosen.2.2.1.1.mono (by omega), hchosen.2.2.1.2.mono (by omega)⟩)
    fun m40 outCont h40 houtCont => ?_
  -- AUD-26 tail: condAssertNilCanon, condU64HashGate, pooled toBits 64
  refine causal_bind (P := fun _ _ => True) (Q := Qout)
    (condAssertNilCanon_causal (F := VestaFp) (H := H) m40 (1 - (isTerminal + isError), outCtrl)
      ⟨⟨trivial, hisTerminal.mono (by omega), hisError.mono (by omega)⟩,
        ⟨houtCtrl.1.mono (by omega), houtCtrl.2.mono (by omega)⟩⟩)
    fun m41 _ h41 _ => ?_
  refine causal_bind_lin (Q := Qout)
    (condU64HashGate_causal (F := VestaFp) (H := H) Tag.u64 m41 (1 - (isTerminal + isError), outCtrl)
      ⟨⟨trivial, hisTerminal.mono (by omega), hisError.mono (by omega)⟩,
        ⟨houtCtrl.1.mono (by omega), houtCtrl.2.mono (by omega)⟩⟩)
    fun m42 outU64Hash h42 houtU64Hash => ?_
  refine causal_bind (P := fun m v => AllWires.all (T := Vec 64) (Lin.auxBelow m) v) (Q := Qout)
    (toBits_causal (F := VestaFp) (H := H) 64 m42 (outU64Hash + valRes.2)
      ⟨houtU64Hash, hvalRes.2.mono (by omega)⟩)
    fun m43 _ h43 _ => ?_
  refine ⟨by simp, ?_⟩
  intro i hi
  simp only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero]
  match i with
  | 0 => exact houtCtrl.1.mono (by omega)
  | 1 => exact houtCtrl.2.mono (by omega)
  | 2 => exact houtEnv.1.mono (by omega)
  | 3 => exact houtEnv.2.mono (by omega)
  | 4 => exact houtCont.1.mono (by omega)
  | 5 => exact houtCont.2.mono (by omega)

/-- Full `Spec.Verified` bundle (`Implements ∧ GadgetCausal`) for `lurkStepBody proj`. -/
theorem lurkStepBody_verified (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co) :
    (lurkStepBodySpec (H := H) proj co).Verified (lurkStepBody proj) :=
  ⟨lurkStepBody_implements proj co hCoWF, lurkStepBody_causal proj⟩

end LurkStepBody

/-! ## Section 4: Compiled `R1CS.isSat` End-to-End Theorems & Multi-Step `BigStep` Bridge -/

section CompiledAndBigStep

theorem encodePub_vec6 (v : Vector VestaFp 6) :
    PubShape.encodePub (T := Vec 6) v = v.toArray := by
  have hsz : (PubShape.encodePub (T := Vec 6) v).size = 6 :=
    LawfulPubShape.encodePub_size (T := Vec 6) v
  apply Array.ext
  · simp [hsz]
  · intro i hi1 hi2
    have hi6 : i < 6 := by omega
    have hdec := LawfulPubShape.decodePub_encodePub (T := Vec 6) v
    have hget := congrArg (fun w : Vector VestaFp 6 => w[i]'hi6) hdec
    simp only [decodePub_vecOf, decodePub_single, pubWidth_single, Vector.getElem_ofFn,
      Nat.zero_add, Nat.mul_one, Array.getD, hi1, ↓reduceDIte] at hget
    exact hget

variable {H : Type}

theorem not_stepOpensOpaqueCompound_of_step? {co : Lang.CommOracle} {st st' : Lang.State}
    (hstep : Lang.CEK.step? co st = some st') : ¬ StepOpensOpaqueCompound co st := by
  intro hop
  rcases st with ⟨ctrl, sEnv, k⟩
  cases ctrl with
  | lookup _ => exact hop
  | expr e =>
    cases e with
    | val v =>
      cases k with
      | unop op k' =>
        cases op <;> cases v <;> simp only [StepOpensOpaqueCompound, UncoveredOpaqueOpening] at hop
        all_goals
          simp only [Lang.CEK.step?, Lang.evalOp1, hop.1] at hstep
          cases hstep
      | _ => simp only [StepOpensOpaqueCompound] at hop
    | _ => simp only [StepOpensOpaqueCompound] at hop

theorem not_stepOpensOpaqueCompound_of_storeReady {store : Store} {co : Lang.CommOracle}
    {st : Lang.State} (hready : StepStoreReady store co st) :
    ¬ StepOpensOpaqueCompound co st := by
  intro hop
  rcases st with ⟨ctrl, sEnv, k⟩
  cases ctrl with
  | lookup _ => exact hop
  | expr e =>
    cases e with
    | val v =>
      cases k with
      | unop op k' =>
        simp only [StepStoreReady, reduceCtorEq, or_self, ↓reduceIte, ValContStoreReady] at hready
        cases op with
        | open_ =>
          cases v with
          | comm d =>
            obtain ⟨s, v', hco, _⟩ := hready.2.2 (Or.inl rfl) d (Or.inl rfl)
            simp only [StepOpensOpaqueCompound, UncoveredOpaqueOpening, hco] at hop
            cases hop.1
          | num d =>
            obtain ⟨s, v', hco, _⟩ := hready.2.2 (Or.inl rfl) d (Or.inr rfl)
            simp only [StepOpensOpaqueCompound, UncoveredOpaqueOpening, hco] at hop
            cases hop.1
          | _ => simp only [StepOpensOpaqueCompound] at hop
        | secret =>
          cases v with
          | comm d =>
            obtain ⟨s, v', hco, _⟩ := hready.2.2 (Or.inr rfl) d (Or.inl rfl)
            simp only [StepOpensOpaqueCompound, UncoveredOpaqueOpening, hco] at hop
            cases hop.1
          | num d =>
            obtain ⟨s, v', hco, _⟩ := hready.2.2 (Or.inr rfl) d (Or.inr rfl)
            simp only [StepOpensOpaqueCompound, UncoveredOpaqueOpening, hco] at hop
            cases hop.1
          | _ => simp only [StepOpensOpaqueCompound] at hop
        | _ => simp only [StepOpensOpaqueCompound] at hop
      | _ => simp only [StepOpensOpaqueCompound] at hop
    | _ => simp only [StepOpensOpaqueCompound] at hop

theorem cek_step?_of_extends_of_storeReady {store : Store} {co co' : Lang.CommOracle}
    {st st' : Lang.State}
    (hready : StepStoreReady store co st)
    (hext : LurkProofs.Lang.OracleExtends co co')
    (hstep : Lang.CEK.step? co' st = some st') :
    Lang.CEK.step? co st = some st' := by
  rcases st with ⟨ctrl, sEnv, k⟩
  cases k with
  | terminal => exact hstep
  | error => exact hstep
  | unop op k' =>
    cases ctrl with
    | lookup _ => exact hstep
    | expr e =>
      cases e with
      | val v =>
        simp only [StepStoreReady, reduceCtorEq, or_self, ↓reduceIte, ValContStoreReady] at hready
        simp only [Lang.CEK.step?] at hstep ⊢
        cases op with
        | open_ =>
          cases v with
          | comm d =>
            obtain ⟨s, v', hco, _⟩ := hready.2.2 (Or.inl rfl) d (Or.inl rfl)
            simpa [Lang.evalOp1, hco, hext d (s, v') hco] using hstep
          | num d =>
            obtain ⟨s, v', hco, _⟩ := hready.2.2 (Or.inl rfl) d (Or.inr rfl)
            simpa [Lang.evalOp1, hco, hext d (s, v') hco] using hstep
          | _ => exact hstep
        | secret =>
          cases v with
          | comm d =>
            obtain ⟨s, v', hco, _⟩ := hready.2.2 (Or.inr rfl) d (Or.inl rfl)
            simpa [Lang.evalOp1, hco, hext d (s, v') hco] using hstep
          | num d =>
            obtain ⟨s, v', hco, _⟩ := hready.2.2 (Or.inr rfl) d (Or.inr rfl)
            simpa [Lang.evalOp1, hco, hext d (s, v') hco] using hstep
          | _ => exact hstep
        | _ => exact hstep
      | _ => exact hstep
  | func fnVal k' =>
    cases ctrl with
    | lookup _ => exact hstep
    | expr e =>
      cases e with
      | val _ => cases fnVal <;> simpa only [Lang.CEK.step?] using hstep
      | _ => simpa only [Lang.CEK.step?] using hstep
  | _ =>
    cases ctrl with
    | lookup _ => simpa only [Lang.CEK.step?] using hstep
    | expr e =>
      cases e <;> simpa only [Lang.CEK.step?] using hstep

/-- Unconditional inversion of `encodeState State.errorState` (zero collision disjuncts needed:
all three pointers carry unique tags `Tag.nil`, `Tag.envEmpty`, `Tag.error` with fixed hashes). -/
theorem encodeState_eq_errorState {st : Lang.State}
    (h : Lang.encodeState st = Lang.encodeState Lang.State.errorState) :
    st = Lang.State.errorState := by
  have hcontEq : Lang.encodeCont st.cont = ⟨Tag.error, 0⟩ := by
    have h4 := congrArg (fun v : Vector VestaFp 6 => v[4]) h
    have h5 := congrArg (fun v : Vector VestaFp 6 => v[5]) h
    cases hk : Lang.encodeCont st.cont
    simp only [Lang.encodeState, Lang.State.errorState, Lang.encodeCont, errorContPtr, hk] at h4 h5
    congr
  have henvEq : Lang.encodeEnv st.env = ⟨Tag.envEmpty, 0⟩ := by
    have h2 := congrArg (fun v : Vector VestaFp 6 => v[2]) h
    have h3 := congrArg (fun v : Vector VestaFp 6 => v[3]) h
    cases he : Lang.encodeEnv st.env
    simp only [Lang.encodeState, Lang.State.errorState, Lang.encodeEnv, envEmptyPtr, he] at h2 h3
    congr
  have hctrlTag : (Lang.encodeControl st.control).tag = Tag.nil := by
    have h0 := congrArg (fun v : Vector VestaFp 6 => v[0]) h
    simpa [Lang.encodeState, Lang.State.errorState, Lang.encodeControl, Lang.encodeExpr,
      Lang.encodeVal, nilPtr] using h0
  have hctrlNil : st.control = .expr (.val .nil) := by
    cases hc : st.control with
    | lookup _ =>
      rw [hc] at hctrlTag; exact absurd hctrlTag (tag_ne_of_toNat_ne (by simp [Lang.encodeControl]))
    | expr e =>
      rw [hc] at hctrlTag
      cases e with
      | val v =>
        have hv : v = .nil := (val_tag_eq_nil_iff v).mp hctrlTag
        subst hv; rfl
      | var _ | lam _ | letrec _ _ | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
        exact absurd hctrlTag (tag_ne_of_toNat_ne (by simp [Lang.encodeControl, Lang.encodeExpr]))
  have hkErr : st.cont = .error := (encodeCont_eq_error hcontEq).1
  have henvNil : st.env = [] := (encodeEnv_eq_empty henvEq).1
  cases st
  simp only at hctrlNil henvNil hkErr
  subst hctrlNil henvNil hkErr
  rfl

/-- **Theorem 1 — Single-Step Soundness without `CommOracleCoversStep` (`AUD-26`, `AUD-27`)**:
For any compiled `lurkStepBody proj`, well-formed commitment oracle `co` (which need NOT cover
`st`), well-formed short-symbol state `st`, and ANY R1CS witness `aux` satisfying
`c.shape.isSat (R1CS.assemble aux (encodeState st).toArray) = true`, either:
1. `HasLane1Collision` holds on the explicit finite query list `lurkStepQueries` of `st`, `co`,
   and the live Poseidon calls under `(encodeState st, aux)`, OR
2. `co` extends monotonically to a well-formed oracle `co'` (`OracleExtends co co'`) under which
   there exists a well-formed short-symbol next state `st'` with `CEK.step? co' st = some st'`
   matching the evaluated output wires, OR
3. `StepOpensOpaqueCompound co st` holds (the prover opened an uncovered digest to a well-formed
   opaque compound/symbol pointer outside the image of `encodeVal`; non-value tags, non-canonical
   `nil`, and non-canonical `u64` are unconditionally ruled out). -/
theorem lurkStep_compile_sound (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co)
    {c : Compiled VestaFp H}
    (hcomp : compileWithPubShape (In := Vec 6) (lurkStepBody proj) = .ok c)
    {st : Lang.State} (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    {aux : Array VestaFp} (haux : aux.size = c.shape.numAux)
    (hsat : c.shape.isSat (R1CS.assemble aux (Lang.encodeState st).toArray) = true) :
    HasLane1Collision
      (lurkStepQueries proj co st 0
        (Env.ofArrays (Lang.encodeState st).toArray aux) (PubShape.pubWires (T := Vec 6) 0)) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
        CommOracle.WellFormed co' ∧
        ∃ st' : Lang.State, State.WellFormed st' ∧ State.ShortSyms st' ∧
          Lang.CEK.step? co' st = some st' ∧
          evalShape (In := Vec 6) (Env.ofArrays (Lang.encodeState st).toArray aux)
            ((lurkStepBody proj (PubShape.pubWires (T := Vec 6) 0)).output 0) =
          Lang.encodeState st') ∨
      StepOpensOpaqueCompound co st := by
  have hpub : (Lang.encodeState st).toArray.size = PubShape.pubWidth (T := Vec 6) := by simp
  have hc : ConstraintsHold (Env.ofArrays (Lang.encodeState st).toArray aux)
      ((lurkStepBody proj (PubShape.pubWires (T := Vec 6) 0)).ops 0) :=
    (compileOps_isSat_iff_constraintsHold hcomp haux hpub).mp hsat
  have hzIn : evalShape (In := Vec 6) (Env.ofArrays (Lang.encodeState st).toArray aux)
      (PubShape.pubWires (T := Vec 6) 0) = Lang.encodeState st := by
    rw [← encodePub_vec6]
    exact LawfulPubShape.evalShape_pubWires_encodePub (T := Vec 6) (Lang.encodeState st) aux
  exact lurkStepBody_sound_queries proj co hCoWF 0
    (Env.ofArrays (Lang.encodeState st).toArray aux) (PubShape.pubWires (T := Vec 6) 0)
    st hwf hss hzIn hc

/-- **Theorem 2 — Single-Step Completeness (`R10`, `AUD-27`)**:
For any compiled `lurkStepBody proj`, well-formed commitment oracle `co`, well-formed short-symbol
state `st`, and advice `h` with `StepStoreReady (proj h) co st`:
1. The executable witness generator `c.witgen h (encodeState st).toArray` unconditionally satisfies
   the compiled R1CS (`c.isSat h (encodeState st).toArray = true`), AND
2. Whenever `CEK.step? co st = some st'`, either `HasLane1Collision (eqStepQueries st)` (which is
   `False` for every state except `binop2 .eq` on distinct values) or the evaluated output wires
   equal `encodeState st'`. -/
theorem lurkStep_compile_complete (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co)
    {c : Compiled VestaFp H}
    (hcomp : compileWithPubShape (In := Vec 6) (lurkStepBody proj) = .ok c)
    {h : H} {st st' : Lang.State}
    (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hready : StepStoreReady (proj h) co st)
    (hstep : Lang.CEK.step? co st = some st') :
    c.isSat h (Lang.encodeState st).toArray = true ∧
      (HasLane1Collision (eqStepQueries st) ∨
        evalShape (In := Vec 6)
          (Env.ofArrays (Lang.encodeState st).toArray (c.witgen h (Lang.encodeState st).toArray))
          ((lurkStepBody proj (PubShape.pubWires (T := Vec 6) 0)).output 0) =
        Lang.encodeState st') := by
  have hpub : (Lang.encodeState st).toArray.size = PubShape.pubWidth (T := Vec 6) := by simp
  have hcausal : OpsCausal 0 ((lurkStepBody proj (PubShape.pubWires (T := Vec 6) 0)).ops 0) :=
    (lurkStepBody_causal proj 0 (PubShape.pubWires (T := Vec 6) 0)
      (LawfulPubShape.pubWires_auxBelow (T := Vec 6) 0)).1
  have hhonest := compileOps_witgen_honest hcomp hcausal h (Lang.encodeState st).toArray
  have hzIn : evalShape (In := Vec 6)
      (Env.ofArrays (Lang.encodeState st).toArray (c.witgen h (Lang.encodeState st).toArray))
      (PubShape.pubWires (T := Vec 6) 0) = Lang.encodeState st := by
    rw [← encodePub_vec6]
    exact LawfulPubShape.evalShape_pubWires_encodePub (T := Vec 6) (Lang.encodeState st) _
  obtain ⟨hc, hres⟩ := lurkStepBody_complete_exact proj co hCoWF 0 h
    (Env.ofArrays (Lang.encodeState st).toArray (c.witgen h (Lang.encodeState st).toArray))
    (PubShape.pubWires (T := Vec 6) 0) st hwf hss hzIn hready hhonest
  have haux : (c.witgen h (Lang.encodeState st).toArray).size = c.shape.numAux :=
    compileOps_witgen_size hcomp h (Lang.encodeState st).toArray
  refine ⟨(compileOps_isSat_iff_constraintsHold hcomp haux hpub).mpr hc, ?_⟩
  rcases hres with hcol | ⟨st'', _, _, hstep'', hout⟩
  · exact Or.inl hcol
  · rw [hstep] at hstep''
    cases hstep''
    exact Or.inr hout

/-- **Multi-Step CEK Soundness Lemma without `CommOracleCoversStep` (`AUD-26`, `AUD-27`)**:
chaining `N` satisfied compiled R1CS steps starting from `z 0 = encodeState st0` implies either:
1. a concrete finite-query `HasLane1Collision` at some reachable step `k : Fin N` under witness
   `(z k.castSucc, aux k)`, OR
2. a valid monotonic oracle extension `co'` and `N`-step CEK trace `CEK.Steps co' N st0 stN`
   ending at `z (Fin.last N) = encodeState stN`, OR
3. a valid monotonic oracle extension `co'` reaching some step `k < N` where
   `StepOpensOpaqueCompound co' stK` holds. -/
theorem lurkStep_multistep_cek (proj : H → Store)
    {c : Compiled VestaFp H}
    (hcomp : compileWithPubShape (In := Vec 6) (lurkStepBody proj) = .ok c) :
    ∀ (N : Nat) (co : Lang.CommOracle),
      CommOracle.WellFormed co →
      ∀ (st0 : Lang.State)
        (z : Fin (N + 1) → Vector VestaFp 6)
        (aux : Fin N → Array VestaFp),
        State.WellFormed st0 →
        State.ShortSyms st0 →
        z 0 = Lang.encodeState st0 →
        (∀ i : Fin N, (aux i).size = c.shape.numAux) →
        (∀ i : Fin N, c.shape.isSat (R1CS.assemble (aux i) (z i.castSucc).toArray) = true) →
        (∀ i : Fin N, z i.succ =
          evalShape (In := Vec 6) (Env.ofArrays (z i.castSucc).toArray (aux i))
            ((lurkStepBody proj (PubShape.pubWires (T := Vec 6) 0)).output 0)) →
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
          CommOracle.WellFormed co' ∧
          ∃ (k : Fin N) (stK : Lang.State), State.WellFormed stK ∧ State.ShortSyms stK ∧
            Lang.CEK.Steps co' k.val st0 stK ∧ z k.castSucc = Lang.encodeState stK ∧
            HasLane1Collision
              (lurkStepQueries proj co' stK 0
                (Env.ofArrays (z k.castSucc).toArray (aux k))
                (PubShape.pubWires (T := Vec 6) 0))) ∨
          (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
            CommOracle.WellFormed co' ∧
            ∃ stN, State.WellFormed stN ∧ State.ShortSyms stN ∧
              Lang.CEK.Steps co' N st0 stN ∧ z (Fin.last N) = Lang.encodeState stN) ∨
          (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
            CommOracle.WellFormed co' ∧
            ∃ k < N, ∃ stK, State.WellFormed stK ∧ State.ShortSyms stK ∧
              Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK)
  | 0, co, hCoWF, st0, z, _, hwf0, hss0, hz0, _, _, _ =>
      Or.inr (Or.inl ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF,
        st0, hwf0, hss0, Lang.CEK.Steps.refl st0, hz0⟩)
  | N + 1, co, hCoWF, st0, z, aux, hwf0, hss0, hz0, haux, hsat, hnext => by
      have hsat0 : c.shape.isSat (R1CS.assemble (aux 0) (Lang.encodeState st0).toArray) = true := by
        rw [← hz0]; exact hsat 0
      rcases lurkStep_compile_sound proj co hCoWF hcomp hwf0 hss0 (haux 0) hsat0 with
        hcol | ⟨co1, hext01, hCoWF1, st1, hwf1, hss1, hstep1, hout1⟩ | hopaque0
      · exact Or.inl ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF,
          0, st0, hwf0, hss0, Lang.CEK.Steps.refl st0, hz0, by rwa [Fin.castSucc_zero, hz0]⟩
      · have hz1 : z ⟨1, by omega⟩ = Lang.encodeState st1 := by
          have hn := hnext 0
          simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, hz0] at hn
          exact hn.trans hout1
        let z' : Fin (N + 1) → Vector VestaFp 6 := fun j => z j.succ
        let aux' : Fin N → Array VestaFp := fun j => aux j.succ
        rcases lurkStep_multistep_cek proj hcomp N co1 hCoWF1 st1 z' aux' hwf1 hss1 hz1
            (fun i => haux i.succ)
            (fun i => by simpa [z', aux', Fin.castSucc_succ] using hsat i.succ)
            (fun i => by simpa [z', aux', Fin.castSucc_succ] using hnext i.succ)
          with ⟨co2, hext12, hCoWF2, k, stK, hwfK, hssK, hstepsK, hzK, hcolK⟩ |
            ⟨co2, hext12, hCoWF2, stN, hwfN, hssN, hsteps, hzN⟩ |
            ⟨co2, hext12, hCoWF2, k, hk, stK, hwfK, hssK, hstepsK, hopaqueK⟩
        · exact Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2,
            k.succ, stK, hwfK, hssK,
            Lang.CEK.Steps.step (LurkProofs.Lang.CEK.step?_mono hext12 hstep1) hstepsK,
            by simpa [z', Fin.castSucc_succ] using hzK,
            by simpa [z', aux', Fin.castSucc_succ] using hcolK⟩
        · exact Or.inr (Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2,
            stN, hwfN, hssN,
            Lang.CEK.Steps.step (LurkProofs.Lang.CEK.step?_mono hext12 hstep1) hsteps,
            by simpa [z', Fin.succ_last] using hzN⟩)
        · exact Or.inr (Or.inr ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2,
            k + 1, Nat.succ_lt_succ hk, stK, hwfK, hssK,
            Lang.CEK.Steps.step (LurkProofs.Lang.CEK.step?_mono hext12 hstep1) hstepsK, hopaqueK⟩)
      · exact Or.inr (Or.inr ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF,
          0, Nat.zero_lt_succ N, st0, hwf0, hss0, Lang.CEK.Steps.refl st0, hopaque0⟩)

private theorem cek_steps_terminal_has_val {co : Lang.CommOracle} {N : Nat} {s1 s2 : Lang.State}
    (hvalid : LurkProofs.Lang.ContValid s1.cont)
    (hTerm : s1.cont = .terminal → ∃ v, s1.control = .expr (.val v))
    (hsteps : Lang.CEK.Steps co N s1 s2) :
    s2.cont = .terminal → ∃ v, s2.control = .expr (.val v) := by
  induction hsteps with
  | refl => exact hTerm
  | @step n sa sb sc hstep _ ih =>
    have hvalid' : LurkProofs.Lang.ContValid sb.cont := by
      rcases sa with ⟨ctrl, sEnv, k⟩
      rcases hvalid with rfl | rfl | hinner
      · simp [Lang.CEK.step?] at hstep; subst hstep; exact Or.inl rfl
      · simp [Lang.CEK.step?] at hstep; subst hstep; exact Or.inr (Or.inl rfl)
      · cases ctrl with
        | expr e =>
          cases e with
          | val v =>
            cases k with
            | terminal => cases hinner
            | error => cases hinner
            | outermost => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inl rfl
            | arg _ _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inr hinner)
            | func fv _ =>
              cases fv <;> simp only [Lang.CEK.step?] at hstep <;> cases hstep <;>
                first | exact Or.inr (Or.inr hinner) | exact Or.inr (Or.inl rfl)
            | let_ _ _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inr hinner)
            | if_ _ _ _ _ =>
              simp only [Lang.CEK.step?] at hstep; split at hstep <;> cases hstep <;> exact Or.inr (Or.inr hinner)
            | unop op _ =>
              simp only [Lang.CEK.step?] at hstep
              cases hop : Lang.evalOp1 co op v <;> rw [hop] at hstep <;> cases hstep
              · exact Or.inr (Or.inr hinner)
              · exact Or.inr (Or.inl rfl)
            | binop1 _ _ _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inr hinner)
            | binop2 op v1 _ =>
              simp only [Lang.CEK.step?] at hstep
              cases hop : Lang.evalOp2 op v1 v <;> rw [hop] at hstep <;> cases hstep
              · exact Or.inr (Or.inr hinner)
              · exact Or.inr (Or.inl rfl)
            | lookup _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inl rfl)
          | var idx =>
            cases k with
            | terminal => cases hinner
            | error => cases hinner
            | _ =>
              simp only [Lang.CEK.step?] at hstep
              split at hstep <;> cases hstep <;>
                first | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr hinner)
          | lam _ | letrec _ _ | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
            cases k with
            | terminal => cases hinner
            | error => cases hinner
            | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inr hinner)
        | lookup idx =>
          cases k with
          | terminal => cases hinner
          | error => cases hinner
          | lookup _ _ =>
            simp only [Lang.CEK.step?] at hstep
            split at hstep <;> cases hstep <;>
              first | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr hinner)
          | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inl rfl)
    have hTerm' : sb.cont = .terminal → ∃ v, sb.control = .expr (.val v) := by
      intro hbt
      rcases sa with ⟨ctrl, sEnv, k⟩
      rcases hvalid with rfl | rfl | hinner
      · simp [Lang.CEK.step?] at hstep; subst hstep; exact hTerm rfl
      · simp [Lang.CEK.step?] at hstep; subst hstep; cases hbt
      · cases ctrl with
        | expr e =>
          cases e with
          | val v =>
            cases k with
            | terminal => cases hinner
            | error => cases hinner
            | outermost => simp only [Lang.CEK.step?] at hstep; cases hstep; exact ⟨v, rfl⟩
            | arg _ _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hbt
            | func fv k' =>
              cases fv with
              | closure _ _ | recClosure _ _ =>
                simp only [Lang.CEK.step?] at hstep; cases hstep; dsimp only at hbt; cases hbt; simp [Lang.ContIsInner] at hinner
              | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hbt
            | let_ _ _ k' =>
              simp only [Lang.CEK.step?] at hstep; cases hstep; dsimp only at hbt; cases hbt; simp [Lang.ContIsInner] at hinner
            | if_ _ _ _ k' =>
              simp only [Lang.CEK.step?] at hstep; split at hstep <;> cases hstep <;>
                (dsimp only at hbt; cases hbt; simp [Lang.ContIsInner] at hinner)
            | unop op k' =>
              simp only [Lang.CEK.step?] at hstep
              cases hop : Lang.evalOp1 co op v with
              | ok _ => rw [hop] at hstep; cases hstep; dsimp only at hbt; cases hbt; simp [Lang.ContIsInner] at hinner
              | typeError => rw [hop] at hstep; cases hstep; cases hbt
              | missingPreimage => rw [hop] at hstep; cases hstep
            | binop1 _ _ _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hbt
            | binop2 op v1 k' =>
              simp only [Lang.CEK.step?] at hstep
              cases hop : Lang.evalOp2 op v1 v with
              | ok _ => rw [hop] at hstep; cases hstep; dsimp only at hbt; cases hbt; simp [Lang.ContIsInner] at hinner
              | error => rw [hop] at hstep; cases hstep; cases hbt
            | lookup _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hbt
          | var idx =>
            cases k with
            | terminal => cases hinner
            | error => cases hinner
            | _ =>
              simp only [Lang.CEK.step?] at hstep
              split at hstep <;> cases hstep <;> ((try dsimp only at hbt); cases hbt)
          | lam _ | letrec _ _ | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
            cases k with
            | terminal => cases hinner
            | error => cases hinner
            | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; dsimp only at hbt; cases hbt
        | lookup idx =>
          cases k with
          | terminal => cases hinner
          | error => cases hinner
          | lookup _ k' =>
            simp only [Lang.CEK.step?] at hstep
            split at hstep <;> cases hstep <;>
              first
                | (dsimp only at hbt; cases hbt; simp [Lang.ContIsInner] at hinner)
                | cases hbt
          | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hbt
    exact ih hvalid' hTerm'

/-- **Theorem 3a — Multi-Step `BigStep` Bridge (Terminating Value, `AUD-26`, `AUD-27`)**:
Chaining `N` satisfied compiled R1CS steps starting from `z 0 = encodeState (State.init e)`
(`e.WellFormed ∧ e.ShortSyms`) and ending at
`#v[vPtr.tag, vPtr.hash, Tag.envEmpty, 0, Tag.terminal, 0]` implies either a concrete finite-query
`HasLane1Collision` at some reachable step `k : Fin N`, or a valid monotonic oracle extension `co'`
and well-formed short-symbol value `v` such that `BigStep co' [] e (.val v)` and `vPtr = encodeVal v`,
or an uncovered lazy opaque compound opening at some reachable step `k < N`. -/
theorem lurkStep_multistep_bigStep_val (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co)
    {c : Compiled VestaFp H}
    (hcomp : compileWithPubShape (In := Vec 6) (lurkStepBody proj) = .ok c)
    {N : Nat} {e : Lang.Expr} {vPtr : Ptr VestaFp}
    (hwf : Lang.Expr.WellFormed e) (hss : Expr.ShortSyms e)
    (z : Fin (N + 1) → Vector VestaFp 6)
    (aux : Fin N → Array VestaFp)
    (hz0 : z 0 = Lang.encodeState (Lang.State.init e))
    (hzEnd : z (Fin.last N) = #v[vPtr.tag, vPtr.hash, Tag.envEmpty, 0, Tag.terminal, 0])
    (haux : ∀ i : Fin N, (aux i).size = c.shape.numAux)
    (hsat : ∀ i : Fin N, c.shape.isSat (R1CS.assemble (aux i) (z i.castSucc).toArray) = true)
    (hnext : ∀ i : Fin N, z i.succ =
      evalShape (In := Vec 6) (Env.ofArrays (z i.castSucc).toArray (aux i))
        ((lurkStepBody proj (PubShape.pubWires (T := Vec 6) 0)).output 0)) :
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ (k : Fin N) (stK : Lang.State), State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k.val (Lang.State.init e) stK ∧ z k.castSucc = Lang.encodeState stK ∧
        HasLane1Collision
          (lurkStepQueries proj co' stK 0
            (Env.ofArrays (z k.castSucc).toArray (aux k))
            (PubShape.pubWires (T := Vec 6) 0))) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
        CommOracle.WellFormed co' ∧
        ∃ v : Lang.Val, Lang.Val.WellFormed v ∧ Val.ShortSyms v ∧
          LurkProofs.Lang.BigStep co' [] e (.val v) ∧ vPtr = Lang.encodeVal v) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
        CommOracle.WellFormed co' ∧
        ∃ k < N, ∃ stK, State.WellFormed stK ∧ State.ShortSyms stK ∧
          Lang.CEK.Steps co' k (Lang.State.init e) stK ∧ StepOpensOpaqueCompound co' stK) := by
  have hwf0 : State.WellFormed (Lang.State.init e) := ⟨hwf, trivial, trivial⟩
  have hss0 : State.ShortSyms (Lang.State.init e) := ⟨hss, trivial, trivial⟩
  rcases lurkStep_multistep_cek proj hcomp N co hCoWF (Lang.State.init e) z aux hwf0 hss0 hz0
      haux hsat hnext with hcol | ⟨co', hext, hCoWF', stN, hwfN, hssN, hsteps, hzN⟩ | hopaque
  · exact Or.inl hcol
  · have heqVec : Lang.encodeState stN =
        #v[vPtr.tag, vPtr.hash, Tag.envEmpty, 0, Tag.terminal, 0] := hzN.symm.trans hzEnd
    have hcontEq : Lang.encodeCont stN.cont = ⟨Tag.terminal, 0⟩ := by
      have h4 := congrArg (fun v : Vector VestaFp 6 => v[4]) heqVec
      have h5 := congrArg (fun v : Vector VestaFp 6 => v[5]) heqVec
      cases hk : Lang.encodeCont stN.cont
      simp only [Lang.encodeState, hk] at h4 h5
      congr
    have henvEq : Lang.encodeEnv stN.env = ⟨Tag.envEmpty, 0⟩ := by
      have h2 := congrArg (fun v : Vector VestaFp 6 => v[2]) heqVec
      have h3 := congrArg (fun v : Vector VestaFp 6 => v[3]) heqVec
      cases he : Lang.encodeEnv stN.env
      simp only [Lang.encodeState, he] at h2 h3
      congr
    have hkTerm : stN.cont = .terminal := (encodeCont_eq_terminal hcontEq).1
    have henvNil : stN.env = [] := (encodeEnv_eq_empty henvEq).1
    obtain ⟨v, hvCtrl⟩ := cek_steps_terminal_has_val (s1 := Lang.State.init e)
      (Or.inr (Or.inr trivial)) (fun h => by cases h) hsteps hkTerm
    have hstN_eq : stN = ⟨.expr (.val v), [], .terminal⟩ := by
      cases stN; simp only at hvCtrl henvNil hkTerm; subst hvCtrl henvNil hkTerm; rfl
    subst hstN_eq
    have hvPtrEq : vPtr = Lang.encodeVal v := by
      have h0 := congrArg (fun w : Vector VestaFp 6 => w[0]) heqVec
      have h1 := congrArg (fun w : Vector VestaFp 6 => w[1]) heqVec
      cases vPtr; cases hv' : Lang.encodeVal v
      simp only [Lang.encodeState, Lang.encodeControl, Lang.encodeExpr, hv'] at h0 h1
      congr <;> exact Eq.symm (by assumption)
    exact Or.inr (Or.inl ⟨co', hext, hCoWF', v, hwfN.1, hssN.1, LurkProofs.Lang.BigStep.ofCEK_val hsteps, hvPtrEq⟩)
  · exact Or.inr (Or.inr hopaque)

/-- **Theorem 3b — Multi-Step `BigStep` Bridge (Deterministic Error, `AUD-26`, `AUD-27`)**:
Chaining `N` satisfied compiled R1CS steps starting from `z 0 = encodeState (State.init e)`
(`e.WellFormed ∧ e.ShortSyms`) and ending at `encodeState State.errorState` implies either a
concrete finite-query `HasLane1Collision` at some reachable step `k : Fin N`, or a valid monotonic
oracle extension `co'` with `BigStep co' [] e .err`, or an uncovered lazy opaque compound opening
at some reachable step `k < N`. -/
theorem lurkStep_multistep_bigStep_err (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co)
    {c : Compiled VestaFp H}
    (hcomp : compileWithPubShape (In := Vec 6) (lurkStepBody proj) = .ok c)
    {N : Nat} {e : Lang.Expr}
    (hwf : Lang.Expr.WellFormed e) (hss : Expr.ShortSyms e)
    (z : Fin (N + 1) → Vector VestaFp 6)
    (aux : Fin N → Array VestaFp)
    (hz0 : z 0 = Lang.encodeState (Lang.State.init e))
    (hzEnd : z (Fin.last N) = Lang.encodeState Lang.State.errorState)
    (haux : ∀ i : Fin N, (aux i).size = c.shape.numAux)
    (hsat : ∀ i : Fin N, c.shape.isSat (R1CS.assemble (aux i) (z i.castSucc).toArray) = true)
    (hnext : ∀ i : Fin N, z i.succ =
      evalShape (In := Vec 6) (Env.ofArrays (z i.castSucc).toArray (aux i))
        ((lurkStepBody proj (PubShape.pubWires (T := Vec 6) 0)).output 0)) :
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ (k : Fin N) (stK : Lang.State), State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k.val (Lang.State.init e) stK ∧ z k.castSucc = Lang.encodeState stK ∧
        HasLane1Collision
          (lurkStepQueries proj co' stK 0
            (Env.ofArrays (z k.castSucc).toArray (aux k))
            (PubShape.pubWires (T := Vec 6) 0))) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
        CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] e .err) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
        CommOracle.WellFormed co' ∧
        ∃ k < N, ∃ stK, State.WellFormed stK ∧ State.ShortSyms stK ∧
          Lang.CEK.Steps co' k (Lang.State.init e) stK ∧ StepOpensOpaqueCompound co' stK) := by
  have hwf0 : State.WellFormed (Lang.State.init e) := ⟨hwf, trivial, trivial⟩
  have hss0 : State.ShortSyms (Lang.State.init e) := ⟨hss, trivial, trivial⟩
  rcases lurkStep_multistep_cek proj hcomp N co hCoWF (Lang.State.init e) z aux hwf0 hss0 hz0
      haux hsat hnext with hcol | ⟨co', hext, hCoWF', stN, _, _, hsteps, hzN⟩ | hopaque
  · exact Or.inl hcol
  · have hstN : stN = Lang.State.errorState := encodeState_eq_errorState (hzN.symm.trans hzEnd)
    subst hstN
    exact Or.inr (Or.inl ⟨co', hext, hCoWF', LurkProofs.Lang.BigStep.ofCEK_err hsteps⟩)
  · exact Or.inr (Or.inr hopaque)

end CompiledAndBigStep

/-! ## Section 5: Multi-Frame Batching (`lurkMultiStepBody`, `rc` steps/cycle, F4) -/

section MultiFrameBatching

variable {H : Type}

/-- Compose two CEK multi-step traces (`CEK.Steps co m s1 s2` and `CEK.Steps co n s2 s3`) into
`CEK.Steps co (m + n) s1 s3`. -/
theorem cek_steps_trans {co : Lang.CommOracle} {m n : Nat} {s1 s2 s3 : Lang.State}
    (h1 : Lang.CEK.Steps co m s1 s2) (h2 : Lang.CEK.Steps co n s2 s3) :
    Lang.CEK.Steps co (m + n) s1 s3 := by
  induction h1 with
  | refl => simpa using h2
  | @step k a b c hstep _ ih =>
    simpa [Nat.succ_add] using Lang.CEK.Steps.step hstep (ih h2)

/-- Non-vacuous relational postcondition for `lurkMultiStepBody rc` (`AUD-27`, `AUD-31`):
there exists a concrete witness assignment `env` satisfying the `rc`-frame batch constraints on
an input wire vector evaluating to `zIn` whose output wire vector evaluates to `zOut`. -/
def LurkMultiStepBodyRel (rc : Nat) (zIn zOut : Vector VestaFp 6) : Prop :=
  ∃ (H' : Type) (proj' : H' → Store) (n : Nat) (zInW : Vector (Lin VestaFp) 6) (env : Env VestaFp),
    evalShape (In := Vec 6) env zInW = zIn ∧
    ConstraintsHold env ((lurkMultiStepBody proj' rc zInW).ops n) ∧
    evalShape (In := Vec 6) env ((lurkMultiStepBody proj' rc zInW).output n) = zOut

/-- Specification of `lurkMultiStepBody proj rc` (`rc` sequential CEK frames per Nova IVC cycle,
without `CommOracleCoversStep`, `AUD-26`; explicit finite-query collision avoidance for `eq` in
`advice` and non-vacuous `LurkMultiStepBodyRel` in `post`, `AUD-27`).
For `rc ≤ 1`, `cekEqTraceQueries co (rc - 1) st = []` so `¬ HasLane1Collision []` holds
unconditionally (`not_hasLane1Collision_cekEqTraceQueries_zero`). -/
def lurkMultiStepBodySpec (proj : H → Store) (co : Lang.CommOracle) (rc : Nat) :
    Spec VestaFp H (Vec 6) (Vec 6) where
  pre _ := True
  advice h zIn :=
    ∃ st : Lang.State, State.WellFormed st ∧ State.ShortSyms st ∧
      zIn = Lang.encodeState st ∧
      ¬ HasLane1Collision (cekEqTraceQueries co (rc - 1) st) ∧
      ∀ (k : Nat) (st' : Lang.State), k < rc → Lang.CEK.Steps co k st st' →
        StepStoreReady (proj h) co st'
  post := LurkMultiStepBodyRel rc

/-- Semantic soundness of `lurkMultiStepBody proj rc` with explicit finite-query collision
extraction (`AUD-27`): any witness `env` satisfying `lurkMultiStepBody proj rc zIn` on an encoded
well-formed short-symbol state `st` yields either:
1. a concrete finite-query `HasLane1Collision` at some reachable intermediate state `stK`
   (`k < rc`) over `stateQueries stK ++ oracleStepQueries co' stK ++ circuitPoseidonQueries env ...`, OR
2. a valid monotonic oracle extension `co'` and `rc`-step trace `CEK.Steps co' rc st st'` ending
   at the evaluated output wires, OR
3. an uncovered lazy opaque compound opening at some reachable step `k < rc`. -/
theorem lurkMultiStepBody_sound_queries (proj : H → Store) :
    ∀ (rc : Nat) (co : Lang.CommOracle), CommOracle.WellFormed co →
      ∀ (n : Nat) (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6) (st : Lang.State),
        State.WellFormed st → State.ShortSyms st →
        evalShape (In := Vec 6) env zIn = Lang.encodeState st →
        ConstraintsHold env ((lurkMultiStepBody proj rc zIn).ops n) →
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
          CommOracle.WellFormed co' ∧
          ∃ k < rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
            Lang.CEK.Steps co' k st stK ∧
            HasLane1Collision
              (stateQueries stK ++ oracleStepQueries co' stK ++
                circuitPoseidonQueries env ((lurkMultiStepBody proj rc zIn).ops n))) ∨
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
          CommOracle.WellFormed co' ∧
          ∃ st' : Lang.State, State.WellFormed st' ∧ State.ShortSyms st' ∧
            Lang.CEK.Steps co' rc st st' ∧
            evalShape (In := Vec 6) env ((lurkMultiStepBody proj rc zIn).output n) =
              Lang.encodeState st') ∨
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
          CommOracle.WellFormed co' ∧
          ∃ k < rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
            Lang.CEK.Steps co' k st stK ∧ StepOpensOpaqueCompound co' stK)
  | 0, co, hCoWF => by
    intro n env zIn st hwf hss hz _
    exact Or.inr (Or.inl ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF,
      st, hwf, hss, Lang.CEK.Steps.refl st, by simpa [lurkMultiStepBody] using hz⟩)
  | k + 1, co, hCoWF => by
    intro n env zIn st hwf hss hz hc
    have hqLeft : ∀ q ∈ circuitPoseidonQueries env ((lurkStepBody proj zIn).ops n),
        q ∈ circuitPoseidonQueries env ((lurkMultiStepBody proj (k + 1) zIn).ops n) := by
      intro q hq
      dsimp only [lurkMultiStepBody]
      rw [Circuit.ops_bind]
      exact mem_circuitPoseidonQueries_append_left (mem_circuitPoseidonQueries_scope hq)
    have hqRight : ∀ q ∈ circuitPoseidonQueries env
          ((lurkMultiStepBody proj k ((lurkStepBody proj zIn).output n)).ops
            (n + (lurkStepBody proj zIn).size n)),
        q ∈ circuitPoseidonQueries env ((lurkMultiStepBody proj (k + 1) zIn).ops n) := by
      intro q hq
      dsimp only [lurkMultiStepBody]
      rw [Circuit.ops_bind, size_scope, output_scope]
      exact mem_circuitPoseidonQueries_append_right hq
    dsimp only [lurkMultiStepBody] at hc ⊢
    rw [Circuit.constraintsHold_bind_eq, constraintsHold_scope, size_scope, output_scope] at hc
    rw [Circuit.output_bind_eq, output_scope, size_scope]
    have hstep1 := lurkStepBody_sound_queries proj co hCoWF n env zIn st hwf hss hz hc.1
    rcases hstep1 with hcol | ⟨co1, hext01, hCoWF1, st1, hwf1, hss1, hs1, hz1⟩ | hopaque0
    · refine Or.inl ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF,
        0, Nat.zero_lt_succ k, st, hwf, hss, Lang.CEK.Steps.refl st, ?_⟩
      exact hcol.mono fun q hq => by
        rcases List.mem_append.mp hq with hq1 | hq2
        · exact List.mem_append_left _ hq1
        · exact List.mem_append_right _ (hqLeft q hq2)
    · rcases lurkMultiStepBody_sound_queries proj k co1 hCoWF1
          (n + (lurkStepBody proj zIn).size n) env ((lurkStepBody proj zIn).output n)
          st1 hwf1 hss1 hz1 hc.2 with
        ⟨co2, hext12, hCoWF2, j, hj, stJ, hwfJ, hssJ, hstepsJ, hcolJ⟩ |
        ⟨co2, hext12, hCoWF2, stEnd, hwfE, hssE, hstepsE, hzE⟩ |
        ⟨co2, hext12, hCoWF2, j, hj, stJ, hwfJ, hssJ, hstepsJ, hopaqueJ⟩
      · refine Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2,
          j + 1, Nat.succ_lt_succ hj, stJ, hwfJ, hssJ,
          Lang.CEK.Steps.step (LurkProofs.Lang.CEK.step?_mono hext12 hs1) hstepsJ, ?_⟩
        exact hcolJ.mono fun q hq => by
          rcases List.mem_append.mp hq with hq1 | hq2
          · exact List.mem_append_left _ hq1
          · exact List.mem_append_right _ (hqRight q hq2)
      · exact Or.inr (Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2,
          stEnd, hwfE, hssE,
          Lang.CEK.Steps.step (LurkProofs.Lang.CEK.step?_mono hext12 hs1) hstepsE, hzE⟩)
      · exact Or.inr (Or.inr ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2,
          j + 1, Nat.succ_lt_succ hj, stJ, hwfJ, hssJ,
          Lang.CEK.Steps.step (LurkProofs.Lang.CEK.step?_mono hext12 hs1) hstepsJ, hopaqueJ⟩)
    · exact Or.inr (Or.inr ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF,
        0, Nat.zero_lt_succ k, st, hwf, hss, Lang.CEK.Steps.refl st, hopaque0⟩)

/-- `Spec.Sound` for `lurkMultiStepBody proj rc` against the non-vacuous `LurkMultiStepBodyRel rc`
postcondition. -/
theorem lurkMultiStepBody_sound (proj : H → Store) (rc : Nat) (co : Lang.CommOracle) :
    (lurkMultiStepBodySpec (H := H) proj co rc).Sound (lurkMultiStepBody proj rc) := by
  intro n env zIn _ hc
  exact ⟨H, proj, n, zIn, env, rfl, hc, rfl⟩

/-- Exact honest completeness of `lurkMultiStepBody proj rc` (`AUD-27`): removes the false
`rc ≤ 1 ∨ ¬ PoseidonCollision` hypothesis from `lurkMultiStepBodySpec.advice`, requiring only
`¬ HasLane1Collision (cekEqTraceQueries co (rc - 1) st)` (which is `¬ HasLane1Collision []` for
`rc ≤ 1`, unconditionally true, and finite/explicit for `rc > 1`). Returns both `ConstraintsHold`
and the exact `rc`-step CEK output (up to `HasLane1Collision (cekEqTraceQueries co rc st)`). -/
theorem lurkMultiStepBody_complete_exact (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co) :
    ∀ (rc : Nat) (n : Nat) (h : H) (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6)
      (st : Lang.State),
      State.WellFormed st → State.ShortSyms st →
      evalShape (In := Vec 6) env zIn = Lang.encodeState st →
      ¬ HasLane1Collision (cekEqTraceQueries co (rc - 1) st) →
      (∀ (k : Nat) (st' : Lang.State), k < rc → Lang.CEK.Steps co k st st' →
        StepStoreReady (proj h) co st') →
      Honest h env n ((lurkMultiStepBody proj rc zIn).ops n) →
      ConstraintsHold env ((lurkMultiStepBody proj rc zIn).ops n) ∧
        (HasLane1Collision (cekEqTraceQueries co rc st) ∨
          ∃ st' : Lang.State, State.WellFormed st' ∧ State.ShortSyms st' ∧
            Lang.CEK.Steps co rc st st' ∧
            evalShape (In := Vec 6) env ((lurkMultiStepBody proj rc zIn).output n) =
              Lang.encodeState st')
  | 0 => by
    intro n _ env zIn st hwf hss hz _ _ _
    exact ⟨by simp [lurkMultiStepBody, constraintsHold_nil],
      Or.inr ⟨st, hwf, hss, Lang.CEK.Steps.refl st, by simpa [lurkMultiStepBody] using hz⟩⟩
  | k + 1 => by
    intro n h env zIn st hwf hss hz hNoEq hready hh
    dsimp only [lurkMultiStepBody] at hh ⊢
    rw [Circuit.honest_bind_eq, honest_scope, size_scope, output_scope] at hh
    rw [Circuit.constraintsHold_bind_eq, constraintsHold_scope, size_scope, output_scope]
    rw [Circuit.output_bind_eq, output_scope, size_scope]
    have hst0 := hready 0 st (by omega) (Lang.CEK.Steps.refl st)
    obtain ⟨hc1, hres1⟩ := lurkStepBody_complete_exact proj co hCoWF n h env zIn st
      hwf hss hz hst0 hh.1
    cases k with
    | zero =>
      refine ⟨⟨hc1, by simp [lurkMultiStepBody, constraintsHold_nil]⟩, ?_⟩
      rcases hres1 with hcol | ⟨st1, hwf1, hss1, hstep1, hz1⟩
      · left
        have hsub : ∀ q ∈ eqStepQueries st, q ∈ cekEqTraceQueries co 1 st := fun q hq => by
          unfold cekEqTraceQueries
          exact List.mem_append_left _ hq
        exact hcol.mono hsub
      · right
        exact ⟨st1, hwf1, hss1,
          Lang.CEK.Steps.step hstep1 (Lang.CEK.Steps.refl st1),
          by simpa [lurkMultiStepBody] using hz1⟩
    | succ k' =>
      have hNoEq' : ¬ HasLane1Collision (cekEqTraceQueries co (k' + 1) st) := by
        simpa using hNoEq
      have hres1_ok : ∃ st1 : Lang.State, State.WellFormed st1 ∧ State.ShortSyms st1 ∧
          Lang.CEK.step? co st = some st1 ∧
          evalShape (In := Vec 6) env ((lurkStepBody proj zIn).output n) =
            Lang.encodeState st1 := by
        rcases hres1 with hcol | hok
        · exfalso
          apply hNoEq'
          refine hcol.mono fun q hq => ?_
          unfold cekEqTraceQueries
          exact List.mem_append_left _ hq
        · exact hok
      obtain ⟨st1, hwf1, hss1, hstep1, hz1⟩ := hres1_ok
      have hNoEq1 : ¬ HasLane1Collision (cekEqTraceQueries co k' st1) := by
        intro hcol
        apply hNoEq'
        have heq : cekEqTraceQueries co (k' + 1) st =
            eqStepQueries st ++ cekEqTraceQueries co k' st1 := by
          simp [cekEqTraceQueries, hstep1]
        rw [heq]
        exact hcol.append_right
      have hready1 : ∀ (j : Nat) (st' : Lang.State), j < k' + 1 → Lang.CEK.Steps co j st1 st' →
          StepStoreReady (proj h) co st' :=
        fun j st' hj hsteps => hready (j + 1) st' (by omega) (Lang.CEK.Steps.step hstep1 hsteps)
      obtain ⟨hc2, hres2⟩ := lurkMultiStepBody_complete_exact proj co hCoWF (k' + 1)
        (n + (lurkStepBody proj zIn).size n) h env ((lurkStepBody proj zIn).output n)
        st1 hwf1 hss1 hz1 (by simpa using hNoEq1) hready1 hh.2
      refine ⟨⟨hc1, hc2⟩, ?_⟩
      rcases hres2 with hcol2 | ⟨stEnd, hwfE, hssE, hstepsE, hzE⟩
      · left
        have heq : cekEqTraceQueries co (k' + 2) st =
            eqStepQueries st ++ cekEqTraceQueries co (k' + 1) st1 := by
          simp [cekEqTraceQueries, hstep1]
        rw [heq]
        exact hcol2.append_right
      · right
        exact ⟨stEnd, hwfE, hssE, Lang.CEK.Steps.step hstep1 hstepsE, hzE⟩

theorem lurkMultiStepBody_complete (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co) (rc : Nat) :
    (lurkMultiStepBodySpec (H := H) proj co rc).Complete (lurkMultiStepBody proj rc) := by
  intro n h env zIn _ hadv hh
  obtain ⟨st, hwf, hss, hz, hNoEq, hready⟩ := hadv
  exact (lurkMultiStepBody_complete_exact proj co hCoWF rc n h env zIn st
    hwf hss hz hNoEq hready hh).1

theorem lurkMultiStepBody_causal (proj : H → Store) :
    ∀ rc : Nat, GadgetCausal (F := VestaFp) (H := H) (In := Vec 6) (Out := Vec 6)
      (lurkMultiStepBody proj rc)
  | 0 => by
    intro n zIn hzIn
    simpa [lurkMultiStepBody] using hzIn
  | k + 1 => by
    intro n zIn hzIn
    dsimp only [lurkMultiStepBody]
    have h1 := lurkStepBody_causal proj n zIn hzIn
    have h1s : OpsCausal n ((scope s!"frame_{k}" (lurkStepBody proj zIn)).ops n) ∧
        AllWires.all (T := Vec 6)
          (Lin.auxBelow (n + (scope s!"frame_{k}" (lurkStepBody proj zIn)).size n))
          ((scope s!"frame_{k}" (lurkStepBody proj zIn)).output n) := by
      rw [opsCausal_scope, size_scope, output_scope]
      exact h1
    refine causal_bind (P := fun m z => AllWires.all (T := Vec 6) (Lin.auxBelow m) z)
      (Q := fun m z => AllWires.all (T := Vec 6) (Lin.auxBelow m) z) h1s
      fun m zNext _ hzNext => ?_
    exact lurkMultiStepBody_causal proj k m zNext hzNext

/-- Full `Spec.Verified` bundle (`Implements ∧ GadgetCausal`) for `lurkMultiStepBody proj rc`. -/
theorem lurkMultiStepBody_verified (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co) (rc : Nat) :
    (lurkMultiStepBodySpec (H := H) proj co rc).Verified (lurkMultiStepBody proj rc) :=
  ⟨⟨lurkMultiStepBody_sound proj rc co, lurkMultiStepBody_complete proj co hCoWF rc⟩,
   lurkMultiStepBody_causal proj rc⟩

/-- **Compiled Multi-Frame Soundness (`AUD-26`, `AUD-27`)**: a single satisfied `rc`-frame
compiled R1CS cycle starting from `encodeState st` implies either a concrete finite-query
`HasLane1Collision` at some reachable intermediate state `stK` (`k < rc`), or a valid monotonic
oracle extension `co'` and `rc`-step CEK trace `CEK.Steps co' rc st st'` ending at `encodeState st'`,
or an uncovered lazy opaque compound opening at some step `k < rc`. -/
theorem lurkMultiStep_compile_sound (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co) (rc : Nat)
    {c : Compiled VestaFp H}
    (hcomp : compileWithPubShape (In := Vec 6) (lurkMultiStepBody proj rc) = .ok c)
    {st : Lang.State} (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    {aux : Array VestaFp} (haux : aux.size = c.shape.numAux)
    (hsat : c.shape.isSat (R1CS.assemble aux (Lang.encodeState st).toArray) = true) :
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st stK ∧
        HasLane1Collision
          (stateQueries stK ++ oracleStepQueries co' stK ++
            circuitPoseidonQueries (Env.ofArrays (Lang.encodeState st).toArray aux)
              ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).ops 0))) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
        CommOracle.WellFormed co' ∧
        ∃ st', State.WellFormed st' ∧ State.ShortSyms st' ∧
          Lang.CEK.Steps co' rc st st' ∧
          evalShape (In := Vec 6) (Env.ofArrays (Lang.encodeState st).toArray aux)
            ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).output 0) =
          Lang.encodeState st') ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
        CommOracle.WellFormed co' ∧
        ∃ k < rc, ∃ stK, State.WellFormed stK ∧ State.ShortSyms stK ∧
          Lang.CEK.Steps co' k st stK ∧ StepOpensOpaqueCompound co' stK) := by
  have hpub : (Lang.encodeState st).toArray.size = PubShape.pubWidth (T := Vec 6) := by simp
  have hc : ConstraintsHold (Env.ofArrays (Lang.encodeState st).toArray aux)
      ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).ops 0) :=
    (compileOps_isSat_iff_constraintsHold hcomp haux hpub).mp hsat
  have hzIn : evalShape (In := Vec 6) (Env.ofArrays (Lang.encodeState st).toArray aux)
      (PubShape.pubWires (T := Vec 6) 0) = Lang.encodeState st := by
    rw [← encodePub_vec6]
    exact LawfulPubShape.evalShape_pubWires_encodePub (T := Vec 6) (Lang.encodeState st) aux
  exact lurkMultiStepBody_sound_queries proj rc co hCoWF 0
    (Env.ofArrays (Lang.encodeState st).toArray aux) (PubShape.pubWires (T := Vec 6) 0)
    st hwf hss hzIn hc

/-- **Compiled Multi-Frame Completeness (`AUD-27`)**: on a store ready for all `< rc`-step
intermediate states with no finite `eq` collision along `cekEqTraceQueries co (rc - 1) st`
(automatically true for `rc ≤ 1` via `not_hasLane1Collision_cekEqTraceQueries_zero`), `c.witgen`
unconditionally satisfies the compiled `rc`-frame R1CS. -/
theorem lurkMultiStep_compile_complete (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co) (rc : Nat)
    {c : Compiled VestaFp H}
    (hcomp : compileWithPubShape (In := Vec 6) (lurkMultiStepBody proj rc) = .ok c)
    {h : H} {st : Lang.State}
    (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hNoEq : ¬ HasLane1Collision (cekEqTraceQueries co (rc - 1) st))
    (hready : ∀ (k : Nat) (st' : Lang.State), k < rc → Lang.CEK.Steps co k st st' →
      StepStoreReady (proj h) co st') :
    c.isSat h (Lang.encodeState st).toArray = true := by
  have hsat' := (lurkMultiStepBody_verified proj co hCoWF rc).compilePub_complete_isSat
    hcomp (h := h) (x := Lang.encodeState st)
    trivial ⟨st, hwf, hss, rfl, hNoEq, hready⟩
  rwa [encodePub_vec6] at hsat'

/-- **Multi-Cycle CEK Soundness (`rc` frames/cycle, `AUD-26`, `AUD-27`)**: chaining `C`
satisfied `rc`-frame cycles yields either a concrete finite-query `HasLane1Collision` at some
reachable cycle `i : Fin C` and frame `j < rc`, or a valid monotonic oracle extension `co'` with
`CEK.Steps co' (C * rc) st0 stEnd`, or an uncovered lazy opaque compound opening at some reachable
step `k < C * rc`. -/
theorem lurkMultiStep_multistep_cek (proj : H → Store) (rc : Nat)
    {c : Compiled VestaFp H}
    (hcomp : compileWithPubShape (In := Vec 6) (lurkMultiStepBody proj rc) = .ok c) :
    ∀ (C : Nat) (co : Lang.CommOracle),
      CommOracle.WellFormed co →
      ∀ (st0 : Lang.State)
        (z : Fin (C + 1) → Vector VestaFp 6)
        (aux : Fin C → Array VestaFp),
        State.WellFormed st0 →
        State.ShortSyms st0 →
        z 0 = Lang.encodeState st0 →
        (∀ i : Fin C, (aux i).size = c.shape.numAux) →
        (∀ i : Fin C, c.shape.isSat (R1CS.assemble (aux i) (z i.castSucc).toArray) = true) →
        (∀ i : Fin C, z i.succ =
          evalShape (In := Vec 6) (Env.ofArrays (z i.castSucc).toArray (aux i))
            ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).output 0)) →
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
          CommOracle.WellFormed co' ∧
          ∃ (i : Fin C) (j : Nat), j < rc ∧ ∃ stK : Lang.State,
            State.WellFormed stK ∧ State.ShortSyms stK ∧
            Lang.CEK.Steps co' (i.val * rc + j) st0 stK ∧
            HasLane1Collision
              (stateQueries stK ++ oracleStepQueries co' stK ++
                circuitPoseidonQueries (Env.ofArrays (z i.castSucc).toArray (aux i))
                  ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).ops 0))) ∨
          (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
            CommOracle.WellFormed co' ∧
            ∃ stEnd, State.WellFormed stEnd ∧ State.ShortSyms stEnd ∧
              Lang.CEK.Steps co' (C * rc) st0 stEnd ∧ z (Fin.last C) = Lang.encodeState stEnd) ∨
          (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
            CommOracle.WellFormed co' ∧
            ∃ k < C * rc, ∃ stK, State.WellFormed stK ∧ State.ShortSyms stK ∧
              Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK)
  | 0, co, hCoWF, st0, z, _, hwf0, hss0, hz0, _, _, _ =>
      Or.inr (Or.inl ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF,
        st0, hwf0, hss0, by simpa using Lang.CEK.Steps.refl st0, hz0⟩)
  | C + 1, co, hCoWF, st0, z, aux, hwf0, hss0, hz0, haux, hsat, hnext => by
      have hsat0 : c.shape.isSat (R1CS.assemble (aux 0) (Lang.encodeState st0).toArray) = true := by
        rw [← hz0]; exact hsat 0
      rcases lurkMultiStep_compile_sound proj co hCoWF rc hcomp hwf0 hss0 (haux 0) hsat0 with
        ⟨co1, hext01, hCoWF1, j, hj, stK, hwfK, hssK, hstepsK, hcolK⟩ |
        ⟨co1, hext01, hCoWF1, st1, hwf1, hss1, hsteps1, hout1⟩ |
        ⟨co1, hext01, hCoWF1, k, hk, stK, hwfK, hssK, hstepsK, hopaqueK⟩
      · exact Or.inl ⟨co1, hext01, hCoWF1, 0, j, hj, stK, hwfK, hssK, by simpa using hstepsK,
          by rwa [Fin.castSucc_zero, hz0]⟩
      · have hz1 : z ⟨1, by omega⟩ = Lang.encodeState st1 := by
          have hn := hnext 0
          simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, hz0] at hn
          exact hn.trans hout1
        let z' : Fin (C + 1) → Vector VestaFp 6 := fun j => z j.succ
        let aux' : Fin C → Array VestaFp := fun j => aux j.succ
        rcases lurkMultiStep_multistep_cek proj rc hcomp C co1 hCoWF1 st1 z' aux' hwf1 hss1 hz1
            (fun i => haux i.succ)
            (fun i => by simpa [z', aux', Fin.castSucc_succ] using hsat i.succ)
            (fun i => by simpa [z', aux', Fin.castSucc_succ] using hnext i.succ)
          with ⟨co2, hext12, hCoWF2, i, j, hj, stK, hwfK, hssK, hstepsK, hcolK⟩ |
            ⟨co2, hext12, hCoWF2, stEnd, hwfE, hssE, hstepsE, hzE⟩ |
            ⟨co2, hext12, hCoWF2, k, hk, stK, hwfK, hssK, hstepsK, hopaqueK⟩
        · refine Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2,
            i.succ, j, hj, stK, hwfK, hssK, ?_, by simpa [z', aux', Fin.castSucc_succ] using hcolK⟩
          have hadd : rc + (i.val * rc + j) = i.succ.val * rc + j := by
            simp only [Fin.val_succ]; ring
          rw [← hadd]
          exact cek_steps_trans (LurkProofs.Lang.CEK.Steps.mono hext12 hsteps1) hstepsK
        · refine Or.inr (Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2,
            stEnd, hwfE, hssE, ?_, by simpa [z', Fin.succ_last] using hzE⟩)
          have hadd : rc + C * rc = (C + 1) * rc := by ring
          rw [← hadd]
          exact cek_steps_trans (LurkProofs.Lang.CEK.Steps.mono hext12 hsteps1) hstepsE
        · refine Or.inr (Or.inr ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2,
            rc + k, ?_, stK, hwfK, hssK,
            cek_steps_trans (LurkProofs.Lang.CEK.Steps.mono hext12 hsteps1) hstepsK, hopaqueK⟩)
          have hadd : rc + C * rc = (C + 1) * rc := by ring
          omega
      · refine Or.inr (Or.inr ⟨co1, hext01, hCoWF1, k, ?_, stK, hwfK, hssK, hstepsK, hopaqueK⟩)
        have hadd : rc + C * rc = (C + 1) * rc := by ring
        omega

/-- **Multi-Frame `BigStep` Bridge (Terminating Value, `rc` frames/cycle, `AUD-26`, `AUD-27`)**:
Chaining `C` satisfied `rc`-frame compiled R1CS cycles from `State.init e` to a terminal value
state implies either a concrete finite-query `HasLane1Collision` at some reachable cycle `i : Fin C`
and frame `j < rc`, or a valid monotonic oracle extension `co'` with `BigStep co' [] e (.val v)`
and `vPtr = encodeVal v`, or an uncovered lazy opaque compound opening at some reachable step
`k < C * rc`. -/
theorem lurkMultiStep_bigStep_val (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co) (rc : Nat)
    {c : Compiled VestaFp H}
    (hcomp : compileWithPubShape (In := Vec 6) (lurkMultiStepBody proj rc) = .ok c)
    {C : Nat} {e : Lang.Expr} {vPtr : Ptr VestaFp}
    (hwf : Lang.Expr.WellFormed e) (hss : Expr.ShortSyms e)
    (z : Fin (C + 1) → Vector VestaFp 6)
    (aux : Fin C → Array VestaFp)
    (hz0 : z 0 = Lang.encodeState (Lang.State.init e))
    (hzEnd : z (Fin.last C) = #v[vPtr.tag, vPtr.hash, Tag.envEmpty, 0, Tag.terminal, 0])
    (haux : ∀ i : Fin C, (aux i).size = c.shape.numAux)
    (hsat : ∀ i : Fin C, c.shape.isSat (R1CS.assemble (aux i) (z i.castSucc).toArray) = true)
    (hnext : ∀ i : Fin C, z i.succ =
      evalShape (In := Vec 6) (Env.ofArrays (z i.castSucc).toArray (aux i))
        ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).output 0)) :
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ (i : Fin C) (j : Nat), j < rc ∧ ∃ stK : Lang.State,
        State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' (i.val * rc + j) (Lang.State.init e) stK ∧
        HasLane1Collision
          (stateQueries stK ++ oracleStepQueries co' stK ++
            circuitPoseidonQueries (Env.ofArrays (z i.castSucc).toArray (aux i))
              ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).ops 0))) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
        CommOracle.WellFormed co' ∧
        ∃ v : Lang.Val, Lang.Val.WellFormed v ∧ Val.ShortSyms v ∧
          LurkProofs.Lang.BigStep co' [] e (.val v) ∧ vPtr = Lang.encodeVal v) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
        CommOracle.WellFormed co' ∧
        ∃ k < C * rc, ∃ stK, State.WellFormed stK ∧ State.ShortSyms stK ∧
          Lang.CEK.Steps co' k (Lang.State.init e) stK ∧ StepOpensOpaqueCompound co' stK) := by
  have hwf0 : State.WellFormed (Lang.State.init e) := ⟨hwf, trivial, trivial⟩
  have hss0 : State.ShortSyms (Lang.State.init e) := ⟨hss, trivial, trivial⟩
  rcases lurkMultiStep_multistep_cek proj rc hcomp C co hCoWF (Lang.State.init e) z aux
      hwf0 hss0 hz0 haux hsat hnext with hcol | ⟨co', hext, hCoWF', stN, hwfN, hssN, hsteps, hzN⟩ | hopaque
  · exact Or.inl hcol
  · have heqVec : Lang.encodeState stN =
        #v[vPtr.tag, vPtr.hash, Tag.envEmpty, 0, Tag.terminal, 0] := hzN.symm.trans hzEnd
    have hcontEq : Lang.encodeCont stN.cont = ⟨Tag.terminal, 0⟩ := by
      have h4 := congrArg (fun v : Vector VestaFp 6 => v[4]) heqVec
      have h5 := congrArg (fun v : Vector VestaFp 6 => v[5]) heqVec
      cases hk : Lang.encodeCont stN.cont
      simp only [Lang.encodeState, hk] at h4 h5
      congr
    have henvEq : Lang.encodeEnv stN.env = ⟨Tag.envEmpty, 0⟩ := by
      have h2 := congrArg (fun v : Vector VestaFp 6 => v[2]) heqVec
      have h3 := congrArg (fun v : Vector VestaFp 6 => v[3]) heqVec
      cases he : Lang.encodeEnv stN.env
      simp only [Lang.encodeState, he] at h2 h3
      congr
    have hkTerm : stN.cont = .terminal := (encodeCont_eq_terminal hcontEq).1
    have henvNil : stN.env = [] := (encodeEnv_eq_empty henvEq).1
    obtain ⟨v, hvCtrl⟩ := cek_steps_terminal_has_val (s1 := Lang.State.init e)
      (Or.inr (Or.inr trivial)) (fun h => by cases h) hsteps hkTerm
    have hstN_eq : stN = ⟨.expr (.val v), [], .terminal⟩ := by
      cases stN; simp only at hvCtrl henvNil hkTerm; subst hvCtrl henvNil hkTerm; rfl
    subst hstN_eq
    have hvPtrEq : vPtr = Lang.encodeVal v := by
      have h0 := congrArg (fun w : Vector VestaFp 6 => w[0]) heqVec
      have h1 := congrArg (fun w : Vector VestaFp 6 => w[1]) heqVec
      cases vPtr; cases hv' : Lang.encodeVal v
      simp only [Lang.encodeState, Lang.encodeControl, Lang.encodeExpr, hv'] at h0 h1
      congr <;> exact Eq.symm (by assumption)
    exact Or.inr (Or.inl ⟨co', hext, hCoWF', v, hwfN.1, hssN.1, LurkProofs.Lang.BigStep.ofCEK_val hsteps, hvPtrEq⟩)
  · exact Or.inr (Or.inr hopaque)

/-- **Multi-Frame `BigStep` Bridge (Deterministic Error, `rc` frames/cycle, `AUD-26`, `AUD-27`)**:
Chaining `C` satisfied `rc`-frame compiled R1CS cycles from `State.init e` to `State.errorState`
implies either a concrete finite-query `HasLane1Collision` at some reachable cycle `i : Fin C` and
frame `j < rc`, or a valid monotonic oracle extension `co'` with `BigStep co' [] e .err`, or an
uncovered lazy opaque compound opening at some step `k < C * rc`. -/
theorem lurkMultiStep_bigStep_err (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co) (rc : Nat)
    {c : Compiled VestaFp H}
    (hcomp : compileWithPubShape (In := Vec 6) (lurkMultiStepBody proj rc) = .ok c)
    {C : Nat} {e : Lang.Expr}
    (hwf : Lang.Expr.WellFormed e) (hss : Expr.ShortSyms e)
    (z : Fin (C + 1) → Vector VestaFp 6)
    (aux : Fin C → Array VestaFp)
    (hz0 : z 0 = Lang.encodeState (Lang.State.init e))
    (hzEnd : z (Fin.last C) = Lang.encodeState Lang.State.errorState)
    (haux : ∀ i : Fin C, (aux i).size = c.shape.numAux)
    (hsat : ∀ i : Fin C, c.shape.isSat (R1CS.assemble (aux i) (z i.castSucc).toArray) = true)
    (hnext : ∀ i : Fin C, z i.succ =
      evalShape (In := Vec 6) (Env.ofArrays (z i.castSucc).toArray (aux i))
        ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).output 0)) :
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ (i : Fin C) (j : Nat), j < rc ∧ ∃ stK : Lang.State,
        State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' (i.val * rc + j) (Lang.State.init e) stK ∧
        HasLane1Collision
          (stateQueries stK ++ oracleStepQueries co' stK ++
            circuitPoseidonQueries (Env.ofArrays (z i.castSucc).toArray (aux i))
              ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).ops 0))) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
        CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] e .err) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
        CommOracle.WellFormed co' ∧
        ∃ k < C * rc, ∃ stK, State.WellFormed stK ∧ State.ShortSyms stK ∧
          Lang.CEK.Steps co' k (Lang.State.init e) stK ∧ StepOpensOpaqueCompound co' stK) := by
  have hwf0 : State.WellFormed (Lang.State.init e) := ⟨hwf, trivial, trivial⟩
  have hss0 : State.ShortSyms (Lang.State.init e) := ⟨hss, trivial, trivial⟩
  rcases lurkMultiStep_multistep_cek proj rc hcomp C co hCoWF (Lang.State.init e) z aux
      hwf0 hss0 hz0 haux hsat hnext with hcol | ⟨co', hext, hCoWF', stN, _, _, hsteps, hzN⟩ | hopaque
  · exact Or.inl hcol
  · have hstN : stN = Lang.State.errorState := encodeState_eq_errorState (hzN.symm.trans hzEnd)
    subst hstN
    exact Or.inr (Or.inl ⟨co', hext, hCoWF', LurkProofs.Lang.BigStep.ofCEK_err hsteps⟩)
  · exact Or.inr (Or.inr hopaque)

end MultiFrameBatching

end LurkProofs.VM
