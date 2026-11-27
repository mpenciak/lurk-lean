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

set_option experimental.vcgen true

@[expose] public section

namespace LurkProofs.VM

open Lurk Lurk.VM
open scoped Std.WP VMWP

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

variable {H : Type}

private theorem evalShape_stepOut_single (env : Env VestaFp)
    (x : StepOut (Lin VestaFp) × Lin VestaFp) :
    evalShape (In := Both StepOut Single) env x =
      (evalShape (In := StepOut) env x.1, x.2.eval env) := rfl

private theorem evalShape_listOf_stepOutCase (env : Env VestaFp)
    (cases : List (Lin VestaFp × StepOut (Lin VestaFp))) :
    evalShape (In := ListOf (Both Single StepOut)) env cases =
      cases.map fun p => (p.1.eval env, evalShape (In := StepOut) env p.2) := rfl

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


/-! ### Single-Pass `VMMode` `vcgen` Verification of `stepValCont` -/

/-- Active-branch semantic precondition for `stepValCont` on value `v`, environment `sEnv`, and
non-stutter continuation `k`. -/
def StepValContActivePre (env : Env VestaFp)
    (active : Lin VestaFp) (vPtr envPtr cont : Ptr (Lin VestaFp))
    (v : Lang.Val) (sEnv : Lang.Env) (k : Lang.Cont) : Prop :=
  Lang.Val.WellFormed v ∧ Val.ShortSyms v ∧
  Cont.WellFormed k ∧ Cont.ShortSyms k ∧
  (k ≠ .terminal ∧ k ≠ .error) ∧
  evalShape (In := Ptr) env vPtr = Lang.encodeVal v ∧
  evalShape (In := Ptr) env envPtr = Lang.encodeEnv sEnv ∧
  evalShape (In := Ptr) env cont = Lang.encodeCont k ∧
  active.eval env = 1

/-- Complete-mode precondition for `stepValCont`: either inactive (`active = 0`) or active on an
encoded non-stutter value/continuation state with valid oracle `co` and `ValContStoreReady`. -/
def StepValContCompletePre (proj : H → Store) (h : H) (env : Env VestaFp)
    (active : Lin VestaFp) (vPtr envPtr cont : Ptr (Lin VestaFp)) : Prop :=
  active.eval env = 0 ∨
  ∃ co v sEnv k, co.Valid ∧
    StepValContActivePre env active vPtr envPtr cont v sEnv k ∧
    ValContStoreReady (proj h) co v k

/-- Sound-mode postcondition for `stepValCont` (`AUD-26`, `AUD-27`). -/
def StepValContSoundPost (env : Env VestaFp) (qs : List (Vector VestaFp 5))
    (active : Lin VestaFp) (vPtr envPtr cont : Ptr (Lin VestaFp))
    (out : StepOut (Lin VestaFp) × Lin VestaFp) : Prop :=
  ∀ (co : Lang.CommOracle), CommOracle.WellFormed co →
    ∀ (st : Lang.State) (v : Lang.Val),
      st.control = .expr (.val v) →
      State.WellFormed st → State.ShortSyms st →
      (st.cont ≠ .terminal ∧ st.cont ≠ .error) →
      evalShape (In := Ptr) env vPtr = Lang.encodeVal v →
      evalShape (In := Ptr) env envPtr = Lang.encodeEnv st.env →
      evalShape (In := Ptr) env cont = Lang.encodeCont st.cont →
      active.eval env = 1 →
      QuerySub (stateQueries st) qs →
      QuerySub (oracleStepQueries co st) qs →
      let outV := evalShape (In := Both StepOut Single) env out
      HasLane1Collision qs ∨
        (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
          Lang.CEK.step? co' st = some st' ∧ stepOutMatchesState outV.1 st') ∨
        (outV.1.isErr = 0 ∧
          (((if outV.1.ctrl.tag = Tag.u64 then outV.1.ctrl.hash else 0) + outV.2).toNat < 2 ^ 64 →
            (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
              Lang.CEK.step? co' st = some st' ∧ stepOutMatchesState outV.1 st') ∨
            StepOpensOpaqueCompound co st))

/-- Complete-mode postcondition for `stepValCont` (`AUD-26`, `AUD-27`). -/
def StepValContCompletePost (proj : H → Store) (h : H) (env : Env VestaFp)
    (active : Lin VestaFp) (vPtr envPtr cont : Ptr (Lin VestaFp))
    (out : StepOut (Lin VestaFp) × Lin VestaFp) : Prop :=
  (active.eval env = 0 → out.2.eval env = 0) ∧
  ∀ (co : Lang.CommOracle) (v : Lang.Val) (sEnv : Lang.Env) (k : Lang.Cont),
    co.Valid →
    StepValContActivePre env active vPtr envPtr cont v sEnv k →
    ValContStoreReady (proj h) co v k →
    let outV := evalShape (In := Both StepOut Single) env out
    (HasLane1Collision (eqStepQueries ⟨.expr (.val v), sEnv, k⟩) ∨
      ∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, k⟩ = some st' ∧
        stepOutMatchesState outV.1 st') ∧
    IsBool outV.1.isErr ∧
    (outV.1.isErr = 0 → Ptr.WellFormedCanon outV.1.ctrl) ∧
    outV.2.toNat < 2 ^ 64 ∧
    (outV.2 ≠ 0 → outV.1.isErr = 0 ∧ outV.1.ctrl.tag = Tag.num)

private theorem stepValContCompletePre_isBool {proj : H → Store} {h : H} {env : Env VestaFp}
    {active : Lin VestaFp} {vPtr envPtr cont : Ptr (Lin VestaFp)}
    (hpre : StepValContCompletePre proj h env active vPtr envPtr cont) :
    IsBool (active.eval env) := by
  rcases hpre with h0 | ⟨_, _, _, _, _, hact, _⟩
  · exact Or.inl h0
  · exact Or.inr hact.2.2.2.2.2.2.2.2

/-- Conditional `.sound`-mode wrapper for `stepOp2_vmTriple`: in `.sound` mode, defers
`stepOp2PtrPre` into an implication in the postcondition so `stepValCont` can discharge `u2B`'s
64-bit bound only after ruling out lane-1 collisions on `k1` / `u2`. -/
private theorem stepOp2_vmTriple_cond {H : Type} (active : Lin VestaFp)
    (opPtr v1 v2 : Ptr (Lin VestaFp))
    (post : (Ptr (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp2 (H := H) active opPtr v1 v2)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete _ env =>
              stepOp2PtrPre
                (active.eval env, evalShape (In := Ptr) env opPtr,
                 evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2)
          | .causal b' =>
              active.wfBelow b' n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) opPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) v1 ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) v2) ∧
        ∀ out k, n ≤ k →
          (match mode with
            | .sound env _ =>
                stepOp2PtrPre
                  (active.eval env, evalShape (In := Ptr) env opPtr,
                   evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2) →
                stepOp2PtrPost
                  (active.eval env, evalShape (In := Ptr) env opPtr,
                   evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2)
                  (evalShape (In := Both Ptr Single) env out)
            | .complete _ env =>
                stepOp2PtrPost
                  (active.eval env, evalShape (In := Ptr) env opPtr,
                   evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2)
                  (evalShape (In := Both Ptr Single) env out)
            | .causal b' =>
                AllWires.all (T := Both Ptr Single) (Lin.wfBelow b' k) out) →
          post out mode k)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound env qs =>
    intro hc hqs
    by_cases hp : stepOp2PtrPre
        (active.eval env, evalShape (In := Ptr) env opPtr,
         evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2)
    · exact (stepOp2_vmTriple active opPtr v1 v2 post eposts).1 (.sound env qs) n
        ⟨hp, fun out k hle hpost => hcont out k hle (fun _ => hpost)⟩ hc hqs
    · exact hcont _ _ (Nat.le_add_right _ _) (fun h => absurd h hp)
  | complete h env =>
    exact (stepOp2_vmTriple active opPtr v1 v2 post eposts).1 (.complete h env) n ⟨hpre, hcont⟩
  | causal b' =>
    exact (stepOp2_vmTriple active opPtr v1 v2 post eposts).1 (.causal b') n ⟨hpre, hcont⟩

private structure ValContP1 where
  isOutermost      : Lin VestaFp
  isArgCont        : Lin VestaFp
  isFuncCont       : Lin VestaFp
  isLetCont        : Lin VestaFp
  isIfCont         : Lin VestaFp
  isUnopCont       : Lin VestaFp
  isBinop1Cont     : Lin VestaFp
  isBinop2Cont     : Lin VestaFp
  knownCont        : Lin VestaFp
  activeUnconsCont : Lin VestaFp
  k1               : Ptr (Lin VestaFp)
  k2               : Ptr (Lin VestaFp)

private def ValContP1.Wf (b : Bool) (m : Nat) (p : ValContP1) : Prop :=
  p.isOutermost.wfBelow b m ∧ p.isArgCont.wfBelow b m ∧ p.isFuncCont.wfBelow b m ∧
  p.isLetCont.wfBelow b m ∧ p.isIfCont.wfBelow b m ∧ p.isUnopCont.wfBelow b m ∧
  p.isBinop1Cont.wfBelow b m ∧ p.isBinop2Cont.wfBelow b m ∧ p.knownCont.wfBelow b m ∧
  p.activeUnconsCont.wfBelow b m ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) p.k1 ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) p.k2

private def ValContP1.Eval (env : Env VestaFp) (active : Lin VestaFp) (cont : Ptr (Lin VestaFp))
    (p : ValContP1) : Prop :=
  p.isOutermost.eval env = (if cont.tag.eval env = Tag.outermost then 1 else 0) ∧
  p.isArgCont.eval env = (if cont.tag.eval env = Tag.argCont then 1 else 0) ∧
  p.isFuncCont.eval env = (if cont.tag.eval env = Tag.funcCont then 1 else 0) ∧
  p.isLetCont.eval env = (if cont.tag.eval env = Tag.letCont then 1 else 0) ∧
  p.isIfCont.eval env = (if cont.tag.eval env = Tag.ifCont then 1 else 0) ∧
  p.isUnopCont.eval env = (if cont.tag.eval env = Tag.unopCont then 1 else 0) ∧
  p.isBinop1Cont.eval env = (if cont.tag.eval env = Tag.binop1Cont then 1 else 0) ∧
  p.isBinop2Cont.eval env = (if cont.tag.eval env = Tag.binop2Cont then 1 else 0) ∧
  p.knownCont.eval env =
    p.isOutermost.eval env + p.isArgCont.eval env + p.isFuncCont.eval env +
    p.isLetCont.eval env + p.isIfCont.eval env + p.isUnopCont.eval env +
    p.isBinop1Cont.eval env + p.isBinop2Cont.eval env ∧
  p.activeUnconsCont.eval env =
    (if active.eval env = 1 ∧ p.knownCont.eval env - p.isOutermost.eval env = 1 then 1 else 0)

private def ValContP1.Sound (env : Env VestaFp) (qs : List (Vector VestaFp 5))
    (cont : Ptr (Lin VestaFp)) (p : ValContP1) : Prop :=
  (p.activeUnconsCont.eval env = 1 →
    Lang.hashPair (evalShape (In := Ptr) env p.k1) (evalShape (In := Ptr) env p.k2) =
      cont.hash.eval env) ∧
  (p.activeUnconsCont.eval env = 1 →
    pairPermInput (evalShape (In := Ptr) env p.k1) (evalShape (In := Ptr) env p.k2) ∈ qs)

private def ValContP1.Honest (store : Store) (env : Env VestaFp)
    (cont : Ptr (Lin VestaFp)) (p : ValContP1) : Prop :=
  ∀ a b, p.activeUnconsCont.eval env = 1 → store.pairs[cont.hash.eval env]? = some (a, b) →
    evalShape (In := Ptr) env p.k1 = a ∧ evalShape (In := Ptr) env p.k2 = b

private theorem isBool_of_ite {x : VestaFp} {P : Prop} [Decidable P]
    (h : x = if P then 1 else 0) : IsBool x := by
  rw [h]; split_ifs <;> simp [IsBool]

private theorem eq_ite_const {env : Env VestaFp} {y x c : VestaFp}
    {d1 : Decidable (x = (Lin.const c).eval env)} {d2 : Decidable (x = c)}
    (h : y = @ite VestaFp (x = (Lin.const c).eval env) d1 1 0) :
    y = @ite VestaFp (x = c) d2 1 0 := by
  rw [h]; cases d1 <;> cases d2 <;> simp_all [Lin.eval_const]

private theorem eq_ite_and {y a₁ b₁ a₂ b₂ : VestaFp}
    {d1 : Decidable (a₁ = 1 ∧ b₁ = 1)} {d2 : Decidable (a₂ = 1 ∧ b₂ = 1)}
    (h : y = @ite VestaFp (a₁ = 1 ∧ b₁ = 1) d1 1 0)
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    y = @ite VestaFp (a₂ = 1 ∧ b₂ = 1) d2 1 0 := by
  rw [h]; subst ha; subst hb; cases d1 <;> cases d2 <;> simp_all

private theorem encodeCont_tag_eq_terminal (k : Lang.Cont)
    (h : (Lang.encodeCont k).tag = Tag.terminal) : k = .terminal := by
  cases k <;> simp [Lang.encodeCont, outermostPtr, terminalPtr, errorContPtr, tag_ne_of_toNat_ne] at h ⊢

private theorem encodeCont_tag_eq_error (k : Lang.Cont)
    (h : (Lang.encodeCont k).tag = Tag.error) : k = .error := by
  cases k <;> simp [Lang.encodeCont, outermostPtr, terminalPtr, errorContPtr, tag_ne_of_toNat_ne] at h ⊢

private structure ValContP2 where
  fnIsClos      : Lin VestaFp
  fnIsRecClos   : Lin VestaFp
  funcClosOrRec : Lin VestaFp
  activeU2      : Lin VestaFp
  u2A           : Ptr (Lin VestaFp)
  u2B           : Ptr (Lin VestaFp)
  activeU3      : Lin VestaFp
  u3Target      : Ptr (Lin VestaFp)
  u3A           : Ptr (Lin VestaFp)
  u3B           : Ptr (Lin VestaFp)
  vIsNil        : Lin VestaFp
  branch        : Ptr (Lin VestaFp)

private def ValContP2.Wf (b : Bool) (m : Nat) (p : ValContP2) : Prop :=
  p.fnIsClos.wfBelow b m ∧ p.fnIsRecClos.wfBelow b m ∧ p.funcClosOrRec.wfBelow b m ∧
  p.activeU2.wfBelow b m ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) p.u2A ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) p.u2B ∧
  p.activeU3.wfBelow b m ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) p.u3Target ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) p.u3A ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) p.u3B ∧
  p.vIsNil.wfBelow b m ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) p.branch

private def ValContP2.Eval (env : Env VestaFp) (active : Lin VestaFp) (vPtr : Ptr (Lin VestaFp))
    (p1 : ValContP1) (p2 : ValContP2) : Prop :=
  p2.fnIsClos.eval env = (if p1.k1.tag.eval env = Tag.closure then 1 else 0) ∧
  p2.fnIsRecClos.eval env = (if p1.k1.tag.eval env = Tag.recClosure then 1 else 0) ∧
  p2.funcClosOrRec.eval env =
    (if p1.isFuncCont.eval env = 1 ∧ p2.fnIsClos.eval env + p2.fnIsRecClos.eval env = 1 then 1 else 0) ∧
  p2.activeU2.eval env =
    (if active.eval env = 1 ∧
        p1.isArgCont.eval env + p1.isLetCont.eval env + p1.isIfCont.eval env +
        p1.isBinop1Cont.eval env + p1.isBinop2Cont.eval env + p2.funcClosOrRec.eval env = 1
     then 1 else 0) ∧
  p2.activeU3.eval env =
    (if active.eval env = 1 ∧ p1.isIfCont.eval env + p1.isBinop1Cont.eval env = 1 then 1 else 0) ∧
  evalShape (In := Ptr) env p2.u3Target =
    (if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env p1.k2
     else evalShape (In := Ptr) env p2.u2A) ∧
  p2.vIsNil.eval env = (if vPtr.tag.eval env = Tag.nil then 1 else 0) ∧
  evalShape (In := Ptr) env p2.branch =
    (if p2.vIsNil.eval env = 1 then evalShape (In := Ptr) env p2.u3B
     else evalShape (In := Ptr) env p2.u3A)

private def ValContP2.Sound (env : Env VestaFp) (qs : List (Vector VestaFp 5))
    (p1 : ValContP1) (p2 : ValContP2) : Prop :=
  (p2.activeU2.eval env = 1 →
    Lang.hashPair (evalShape (In := Ptr) env p2.u2A) (evalShape (In := Ptr) env p2.u2B) =
      p1.k1.hash.eval env) ∧
  (p2.activeU2.eval env = 1 →
    pairPermInput (evalShape (In := Ptr) env p2.u2A) (evalShape (In := Ptr) env p2.u2B) ∈ qs) ∧
  (p2.activeU3.eval env = 1 →
    Lang.hashPair (evalShape (In := Ptr) env p2.u3A) (evalShape (In := Ptr) env p2.u3B) =
      p2.u3Target.hash.eval env) ∧
  (p2.activeU3.eval env = 1 →
    pairPermInput (evalShape (In := Ptr) env p2.u3A) (evalShape (In := Ptr) env p2.u3B) ∈ qs)

private def ValContP2.Honest (store : Store) (env : Env VestaFp)
    (p1 : ValContP1) (p2 : ValContP2) : Prop :=
  (∀ a b, p2.activeU2.eval env = 1 → store.pairs[p1.k1.hash.eval env]? = some (a, b) →
    evalShape (In := Ptr) env p2.u2A = a ∧ evalShape (In := Ptr) env p2.u2B = b) ∧
  (∀ a b, p2.activeU3.eval env = 1 → store.pairs[p2.u3Target.hash.eval env]? = some (a, b) →
    evalShape (In := Ptr) env p2.u3A = a ∧ evalShape (In := Ptr) env p2.u3B = b)

private structure ValContOps where
  activeUnop : Lin VestaFp
  op1Val     : Ptr (Lin VestaFp)
  op1Err     : Lin VestaFp
  secU64Hash : Lin VestaFp
  activeB2   : Lin VestaFp
  op2Val     : Ptr (Lin VestaFp)
  op2Err     : Lin VestaFp

private def ValContOps.Wf (b : Bool) (m : Nat) (o : ValContOps) : Prop :=
  o.activeUnop.wfBelow b m ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) o.op1Val ∧
  o.op1Err.wfBelow b m ∧ o.secU64Hash.wfBelow b m ∧ o.activeB2.wfBelow b m ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) o.op2Val ∧
  o.op2Err.wfBelow b m

private def ValContOps.Eval (env : Env VestaFp) (active : Lin VestaFp) (p1 : ValContP1)
    (o : ValContOps) : Prop :=
  o.activeUnop.eval env = (if active.eval env = 1 ∧ p1.isUnopCont.eval env = 1 then 1 else 0) ∧
  o.activeB2.eval env = (if active.eval env = 1 ∧ p1.isBinop2Cont.eval env = 1 then 1 else 0)

private def ValContOps.Sound (env : Env VestaFp) (qs : List (Vector VestaFp 5))
    (vPtr : Ptr (Lin VestaFp)) (p1 : ValContP1) (p2 : ValContP2) (o : ValContOps) : Prop :=
  stepOp1PtrPostWithQueries qs
    (o.activeUnop.eval env, evalShape (In := Ptr) env p1.k1, evalShape (In := Ptr) env vPtr)
    ((evalShape (In := Ptr) env o.op1Val, o.op1Err.eval env), o.secU64Hash.eval env) ∧
  (stepOp2PtrPre
      (o.activeB2.eval env, evalShape (In := Ptr) env p2.u2A,
       evalShape (In := Ptr) env p2.u2B, evalShape (In := Ptr) env vPtr) →
    stepOp2PtrPost
      (o.activeB2.eval env, evalShape (In := Ptr) env p2.u2A,
       evalShape (In := Ptr) env p2.u2B, evalShape (In := Ptr) env vPtr)
      (evalShape (In := Ptr) env o.op2Val, o.op2Err.eval env))

private def ValContOps.Complete (store : Store) (env : Env VestaFp)
    (vPtr : Ptr (Lin VestaFp)) (p1 : ValContP1) (p2 : ValContP2) (o : ValContOps) : Prop :=
  stepOp1PtrPost
    (o.activeUnop.eval env, evalShape (In := Ptr) env p1.k1, evalShape (In := Ptr) env vPtr)
    ((evalShape (In := Ptr) env o.op1Val, o.op1Err.eval env), o.secU64Hash.eval env) ∧
  ((o.activeUnop.eval env = 1 →
      match evalPtrOp1 store (evalShape (In := Ptr) env p1.k1) (evalShape (In := Ptr) env vPtr) with
      | .ok (some (res', _)) => o.op1Err.eval env = 0 ∧ evalShape (In := Ptr) env o.op1Val = res'
      | .ok none => o.op1Err.eval env = 1
      | .error _ => False) ∧
   ((o.secU64Hash.eval env).toNat < 2 ^ 64 ∧
     (o.secU64Hash.eval env ≠ 0 → o.op1Err.eval env = 0 ∧ o.op1Val.tag.eval env = Tag.num))) ∧
  stepOp2PtrPre
    (o.activeB2.eval env, evalShape (In := Ptr) env p2.u2A,
     evalShape (In := Ptr) env p2.u2B, evalShape (In := Ptr) env vPtr) ∧
  stepOp2PtrPost
    (o.activeB2.eval env, evalShape (In := Ptr) env p2.u2A,
     evalShape (In := Ptr) env p2.u2B, evalShape (In := Ptr) env vPtr)
    (evalShape (In := Ptr) env o.op2Val, o.op2Err.eval env)

private structure ValContP2a where
  fnIsClos      : Lin VestaFp
  fnIsRecClos   : Lin VestaFp
  funcClosOrRec : Lin VestaFp
  activeU2      : Lin VestaFp
  u2A           : Ptr (Lin VestaFp)
  u2B           : Ptr (Lin VestaFp)

private def ValContP2a.Wf (b : Bool) (m : Nat) (p : ValContP2a) : Prop :=
  p.fnIsClos.wfBelow b m ∧ p.fnIsRecClos.wfBelow b m ∧ p.funcClosOrRec.wfBelow b m ∧
  p.activeU2.wfBelow b m ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) p.u2A ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) p.u2B

private def ValContP2a.Eval (env : Env VestaFp) (active : Lin VestaFp) (p1 : ValContP1)
    (p : ValContP2a) : Prop :=
  p.fnIsClos.eval env = (if p1.k1.tag.eval env = Tag.closure then 1 else 0) ∧
  p.fnIsRecClos.eval env = (if p1.k1.tag.eval env = Tag.recClosure then 1 else 0) ∧
  p.funcClosOrRec.eval env =
    (if p1.isFuncCont.eval env = 1 ∧ p.fnIsClos.eval env + p.fnIsRecClos.eval env = 1 then 1 else 0) ∧
  p.activeU2.eval env =
    (if active.eval env = 1 ∧
        p1.isArgCont.eval env + p1.isLetCont.eval env + p1.isIfCont.eval env +
        p1.isBinop1Cont.eval env + p1.isBinop2Cont.eval env + p.funcClosOrRec.eval env = 1
     then 1 else 0)

private def ValContP2a.Sound (env : Env VestaFp) (qs : List (Vector VestaFp 5))
    (p1 : ValContP1) (p : ValContP2a) : Prop :=
  (p.activeU2.eval env = 1 →
    Lang.hashPair (evalShape (In := Ptr) env p.u2A) (evalShape (In := Ptr) env p.u2B) =
      p1.k1.hash.eval env) ∧
  (p.activeU2.eval env = 1 →
    pairPermInput (evalShape (In := Ptr) env p.u2A) (evalShape (In := Ptr) env p.u2B) ∈ qs)

private def ValContP2a.Honest (store : Store) (env : Env VestaFp)
    (p1 : ValContP1) (p : ValContP2a) : Prop :=
  ∀ a b, p.activeU2.eval env = 1 → store.pairs[p1.k1.hash.eval env]? = some (a, b) →
    evalShape (In := Ptr) env p.u2A = a ∧ evalShape (In := Ptr) env p.u2B = b

private structure ValContT1 where
  funcRecClos : Lin VestaFp
  h1A0        : Ptr (Lin VestaFp)
  h1A         : Ptr (Lin VestaFp)
  h1B0        : Ptr (Lin VestaFp)
  h1B         : Ptr (Lin VestaFp)
  h1          : Lin VestaFp

private def ValContT1.Wf (b : Bool) (m : Nat) (t : ValContT1) : Prop :=
  t.funcRecClos.wfBelow b m ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) t.h1A0 ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) t.h1A ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) t.h1B0 ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) t.h1B ∧
  t.h1.wfBelow b m

private def ValContT1.Eval (env : Env VestaFp) (vPtr : Ptr (Lin VestaFp))
    (p1 : ValContP1) (p2 : ValContP2) (t : ValContT1) : Prop :=
  t.funcRecClos.eval env = (if p1.isFuncCont.eval env = 1 ∧ p2.fnIsRecClos.eval env = 1 then 1 else 0) ∧
  evalShape (In := Ptr) env t.h1A0 =
    (if t.funcRecClos.eval env = 1 then evalShape (In := Ptr) env p1.k1 else evalShape (In := Ptr) env vPtr) ∧
  evalShape (In := Ptr) env t.h1A =
    (if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env p2.u2A else evalShape (In := Ptr) env t.h1A0) ∧
  evalShape (In := Ptr) env t.h1B0 =
    (if p1.isArgCont.eval env = 1 then evalShape (In := Ptr) env p1.k2 else evalShape (In := Ptr) env p2.u2B) ∧
  evalShape (In := Ptr) env t.h1B =
    (if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env vPtr else evalShape (In := Ptr) env t.h1B0) ∧
  t.h1.eval env = Lang.hashPair (evalShape (In := Ptr) env t.h1A) (evalShape (In := Ptr) env t.h1B)

private theorem valCont_known_sub_outer_isBool {env : Env VestaFp} {cont : Ptr (Lin VestaFp)}
    {isOutermost isArgCont isFuncCont isLetCont isIfCont isUnopCont isBinop1Cont isBinop2Cont
     knownCont : Lin VestaFp}
    (hk : knownCont.eval env =
      (isOutermost + isArgCont + isFuncCont + isLetCont +
       isIfCont + isUnopCont + isBinop1Cont + isBinop2Cont).eval env)
    (h0 : isOutermost.eval env = if cont.tag.eval env = (Lin.const Tag.outermost).eval env then 1 else 0)
    (h1 : isArgCont.eval env = if cont.tag.eval env = (Lin.const Tag.argCont).eval env then 1 else 0)
    (h2 : isFuncCont.eval env = if cont.tag.eval env = (Lin.const Tag.funcCont).eval env then 1 else 0)
    (h3 : isLetCont.eval env = if cont.tag.eval env = (Lin.const Tag.letCont).eval env then 1 else 0)
    (h4 : isIfCont.eval env = if cont.tag.eval env = (Lin.const Tag.ifCont).eval env then 1 else 0)
    (h5 : isUnopCont.eval env = if cont.tag.eval env = (Lin.const Tag.unopCont).eval env then 1 else 0)
    (h6 : isBinop1Cont.eval env = if cont.tag.eval env = (Lin.const Tag.binop1Cont).eval env then 1 else 0)
    (h7 : isBinop2Cont.eval env = if cont.tag.eval env = (Lin.const Tag.binop2Cont).eval env then 1 else 0) :
    IsBool ((knownCont - isOutermost).eval env) := by
  simp only [Lin.eval_sub, hk, Lin.eval_add, h0, h1, h2, h3, h4, h5, h6, h7, Lin.eval_const]
  exact isBool_valCont_sub_outermost _

private theorem valCont_closSum_isBool {env : Env VestaFp} {k1 : Ptr (Lin VestaFp)}
    {fnIsClos fnIsRecClos : Lin VestaFp}
    (hfc : fnIsClos.eval env = if k1.tag.eval env = (Lin.const Tag.closure).eval env then 1 else 0)
    (hfr : fnIsRecClos.eval env = if k1.tag.eval env = (Lin.const Tag.recClosure).eval env then 1 else 0) :
    IsBool ((fnIsClos + fnIsRecClos).eval env) := by
  simp only [Lin.eval_add, hfc, hfr, Lin.eval_const]
  exact isBool_closSum _

private theorem valCont_pairK1_isBool {env : Env VestaFp} {active : Lin VestaFp}
    {cont : Ptr (Lin VestaFp)} {p1 : ValContP1}
    {fnIsClos fnIsRecClos funcClosOrRec : Lin VestaFp}
    (hp1E : p1.Eval env active cont)
    (hfc : fnIsClos.eval env = if p1.k1.tag.eval env = (Lin.const Tag.closure).eval env then 1 else 0)
    (hfr : fnIsRecClos.eval env = if p1.k1.tag.eval env = (Lin.const Tag.recClosure).eval env then 1 else 0)
    (hfcr : funcClosOrRec.eval env =
      if p1.isFuncCont.eval env = 1 ∧ (fnIsClos + fnIsRecClos).eval env = 1 then 1 else 0) :
    IsBool (((p1.isArgCont + p1.isLetCont + p1.isIfCont + p1.isBinop1Cont + p1.isBinop2Cont) +
      funcClosOrRec).eval env) := by
  have hcs := valCont_closSum_isBool hfc hfr
  simp only [Lin.eval_add, hp1E.2.1, hp1E.2.2.2.1, hp1E.2.2.2.2.1,
    hp1E.2.2.2.2.2.2.1, hp1E.2.2.2.2.2.2.2.1, hfcr, hp1E.2.2.1]
  exact isBool_valCont_pairK1_add_func _ (by simpa [Lin.eval_add] using hcs)

private def stepValContTail2 (v env : Ptr (Lin VestaFp))
    (p1 : ValContP1) (p2 : ValContP2) (o : ValContOps) (t1 : ValContT1) :
    Circuit VestaFp H (StepOut (Lin VestaFp) × Lin VestaFp) := do
  let params := Lang.poseidonT5Params
  let isOtherCont := 1 - p1.knownCont
  let h2A ← Lurk.VM.selectPtr p1.isBinop1Cont ⟨.const Tag.pair, t1.h1⟩ v
  let h2B ← Lurk.VM.selectPtr p1.isBinop1Cont p2.u3B ⟨.const Tag.envCons, t1.h1⟩
  let h2 ← poseidonHashPtrsCompact params h2A h2B
  let fnNewEnvH ← select p2.fnIsClos t1.h1 h2
  let outermostOut : StepOut (Lin VestaFp) := ⟨v, envEmptyPtrLin, terminalPtrLin, 0⟩
  let argOut : StepOut (Lin VestaFp) := ⟨p2.u2A, p2.u2B, ⟨.const Tag.funcCont, t1.h1⟩, 0⟩
  let funcOut : StepOut (Lin VestaFp) :=
    ⟨p2.u2A, ⟨.const Tag.envCons, fnNewEnvH⟩, p1.k2, 1 - (p2.fnIsClos + p2.fnIsRecClos)⟩
  let letOut : StepOut (Lin VestaFp) := ⟨p2.u2A, ⟨.const Tag.envCons, t1.h1⟩, p1.k2, 0⟩
  let ifOut : StepOut (Lin VestaFp) := ⟨p2.branch, p2.u2B, p1.k2, 0⟩
  let unopOut : StepOut (Lin VestaFp) := ⟨o.op1Val, env, p1.k2, o.op1Err⟩
  let b1Out : StepOut (Lin VestaFp) := ⟨p2.u2B, p2.u3A, ⟨.const Tag.binop2Cont, h2⟩, 0⟩
  let b2Out : StepOut (Lin VestaFp) := ⟨o.op2Val, env, p1.k2, o.op2Err⟩
  let out ← caseSelectOneHotStepOut [
    (p1.isOutermost, outermostOut),
    (p1.isArgCont, argOut),
    (p1.isFuncCont, funcOut),
    (p1.isLetCont, letOut),
    (p1.isIfCont, ifOut),
    (p1.isUnopCont, unopOut),
    (p1.isBinop1Cont, b1Out),
    (p1.isBinop2Cont, b2Out),
    (isOtherCont, errorStepOut)
  ]
  pure (out, o.secU64Hash)

private def stepValContTail1 (v env : Ptr (Lin VestaFp))
    (p1 : ValContP1) (p2 : ValContP2) (o : ValContOps) :
    Circuit VestaFp H (StepOut (Lin VestaFp) × Lin VestaFp) := do
  let params := Lang.poseidonT5Params
  let funcRecClos ← boolAnd p1.isFuncCont p2.fnIsRecClos
  let h1A0 ← Lurk.VM.selectPtr funcRecClos p1.k1 v
  let h1A ← Lurk.VM.selectPtr p1.isBinop1Cont p2.u2A h1A0
  let h1B0 ← Lurk.VM.selectPtr p1.isArgCont p1.k2 p2.u2B
  let h1B ← Lurk.VM.selectPtr p1.isBinop1Cont v h1B0
  let h1 ← poseidonHashPtrsCompact params h1A h1B
  stepValContTail2 v env p1 p2 o ⟨funcRecClos, h1A0, h1A, h1B0, h1B, h1⟩

private def stepValContOps (proj : H → Store) (active : Lin VestaFp) (v env : Ptr (Lin VestaFp))
    (p1 : ValContP1) (p2 : ValContP2) :
    Circuit VestaFp H (StepOut (Lin VestaFp) × Lin VestaFp) := do
  let activeUnop ← boolAnd active p1.isUnopCont
  let ((op1Val, op1Err), secU64Hash) ← stepOp1 proj activeUnop p1.k1 v
  let activeB2 ← boolAnd active p1.isBinop2Cont
  let (op2Val, op2Err) ← stepOp2 activeB2 p2.u2A p2.u2B v
  stepValContTail1 v env p1 p2 ⟨activeUnop, op1Val, op1Err, secU64Hash, activeB2, op2Val, op2Err⟩

private def stepValContP2b (proj : H → Store) (active : Lin VestaFp) (v env : Ptr (Lin VestaFp))
    (p1 : ValContP1) (p2a : ValContP2a) :
    Circuit VestaFp H (StepOut (Lin VestaFp) × Lin VestaFp) := do
  let params := Lang.poseidonT5Params
  let activeU3 ← boolAnd active (p1.isIfCont + p1.isBinop1Cont)
  let u3Target ← Lurk.VM.selectPtr p1.isBinop1Cont p1.k2 p2a.u2A
  let (u3A, u3B) ← condUnconsHash proj params activeU3 u3Target.hash
  let vIsNil ← isEqual v.tag (.const Tag.nil)
  let branch ← Lurk.VM.selectPtr vIsNil u3B u3A
  stepValContOps proj active v env p1
    ⟨p2a.fnIsClos, p2a.fnIsRecClos, p2a.funcClosOrRec, p2a.activeU2, p2a.u2A, p2a.u2B,
     activeU3, u3Target, u3A, u3B, vIsNil, branch⟩

private def stepValContP2a (proj : H → Store) (active : Lin VestaFp) (v env : Ptr (Lin VestaFp))
    (p1 : ValContP1) :
    Circuit VestaFp H (StepOut (Lin VestaFp) × Lin VestaFp) := do
  let params := Lang.poseidonT5Params
  let fnIsClos ← isEqual p1.k1.tag (.const Tag.closure)
  let fnIsRecClos ← isEqual p1.k1.tag (.const Tag.recClosure)
  let funcClosOrRec ← boolAnd p1.isFuncCont (fnIsClos + fnIsRecClos)
  let pairK1Sel := p1.isArgCont + p1.isLetCont + p1.isIfCont + p1.isBinop1Cont + p1.isBinop2Cont
  let activeU2 ← boolAnd active (pairK1Sel + funcClosOrRec)
  let (u2A, u2B) ← condUnconsHash proj params activeU2 p1.k1.hash
  stepValContP2b proj active v env p1 ⟨fnIsClos, fnIsRecClos, funcClosOrRec, activeU2, u2A, u2B⟩

private def stepValContP1 (proj : H → Store) (active : Lin VestaFp) (v env cont : Ptr (Lin VestaFp)) :
    Circuit VestaFp H (StepOut (Lin VestaFp) × Lin VestaFp) := do
  let params := Lang.poseidonT5Params
  let isOutermost  ← isEqual cont.tag (.const Tag.outermost)
  let isArgCont    ← isEqual cont.tag (.const Tag.argCont)
  let isFuncCont   ← isEqual cont.tag (.const Tag.funcCont)
  let isLetCont    ← isEqual cont.tag (.const Tag.letCont)
  let isIfCont     ← isEqual cont.tag (.const Tag.ifCont)
  let isUnopCont   ← isEqual cont.tag (.const Tag.unopCont)
  let isBinop1Cont ← isEqual cont.tag (.const Tag.binop1Cont)
  let isBinop2Cont ← isEqual cont.tag (.const Tag.binop2Cont)
  let knownCont ← materialize
    (isOutermost + isArgCont + isFuncCont + isLetCont +
     isIfCont + isUnopCont + isBinop1Cont + isBinop2Cont) "knownValCont"
  let activeUnconsCont ← boolAnd active (knownCont - isOutermost)
  let (k1, k2) ← condUnconsHash proj params activeUnconsCont cont.hash
  stepValContP2a proj active v env
    ⟨isOutermost, isArgCont, isFuncCont, isLetCont, isIfCont, isUnopCont, isBinop1Cont, isBinop2Cont,
     knownCont, activeUnconsCont, k1, k2⟩

private theorem stepValCont_eq_split (proj : H → Store) (active : Lin VestaFp)
    (v env cont : Ptr (Lin VestaFp)) :
    stepValCont proj active v env cont =
      scope "stepValCont" (stepValContP1 proj active v env cont) := rfl

private theorem valCont_u1_adv {proj : H → Store} {h : H} {env : Env VestaFp}
    {active : Lin VestaFp} {vPtr envPtr cont : Ptr (Lin VestaFp)}
    (hpre : StepValContCompletePre proj h env active vPtr envPtr cont)
    {isOutermost isArgCont isFuncCont isLetCont isIfCont isUnopCont isBinop1Cont isBinop2Cont
     knownCont activeUnconsCont : Lin VestaFp}
    (h0 : isOutermost.eval env = if cont.tag.eval env = Tag.outermost then 1 else 0)
    (h1 : isArgCont.eval env = if cont.tag.eval env = Tag.argCont then 1 else 0)
    (h2 : isFuncCont.eval env = if cont.tag.eval env = Tag.funcCont then 1 else 0)
    (h3 : isLetCont.eval env = if cont.tag.eval env = Tag.letCont then 1 else 0)
    (h4 : isIfCont.eval env = if cont.tag.eval env = Tag.ifCont then 1 else 0)
    (h5 : isUnopCont.eval env = if cont.tag.eval env = Tag.unopCont then 1 else 0)
    (h6 : isBinop1Cont.eval env = if cont.tag.eval env = Tag.binop1Cont then 1 else 0)
    (h7 : isBinop2Cont.eval env = if cont.tag.eval env = Tag.binop2Cont then 1 else 0)
    (hk : knownCont.eval env =
      isOutermost.eval env + isArgCont.eval env + isFuncCont.eval env + isLetCont.eval env +
      isIfCont.eval env + isUnopCont.eval env + isBinop1Cont.eval env + isBinop2Cont.eval env)
    (hactU : activeUnconsCont.eval env =
      if active.eval env = 1 ∧ knownCont.eval env - isOutermost.eval env = 1 then 1 else 0) :
    activeUnconsCont.eval env = 0 ∨
      (activeUnconsCont.eval env = 1 ∧
        ∃ a b, (proj h).pairs[cont.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = cont.hash.eval env) := by
  rcases hpre with hact0 | ⟨co, v, sEnv, k, _, hact, hstore⟩
  · left; simp [hactU, hact0]
  · obtain ⟨_, _, _, _, hk_ne, _, _, hcont, hact1⟩ := hact
    have hcontTag : cont.tag.eval env = (Lang.encodeCont k).tag := congrArg Ptr.tag hcont
    have hcontHash : cont.hash.eval env = (Lang.encodeCont k).hash := congrArg Ptr.hash hcont
    cases k with
    | terminal => exact absurd rfl hk_ne.1
    | error => exact absurd rfl hk_ne.2
    | outermost =>
      left
      have ht : cont.tag.eval env = Tag.outermost := by simpa [Lang.encodeCont, outermostPtr] using hcontTag
      simp [hactU, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne]
    | lookup _ _ =>
      left
      have ht : cont.tag.eval env = Tag.lookupCont := by simpa [Lang.encodeCont] using hcontTag
      simp [hactU, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne]
    | arg argE savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.argCont := by simpa [Lang.encodeCont] using hcontTag
      exact ⟨by simp [hactU, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne],
        Lang.mkPair (Lang.encodeExpr argE) (Lang.encodeEnv savedEnv), Lang.encodeCont k',
        by rw [hcontHash]; exact hstore.1, by rw [hcontHash]; rfl⟩
    | func fnVal k' =>
      right
      have ht : cont.tag.eval env = Tag.funcCont := by simpa [Lang.encodeCont] using hcontTag
      exact ⟨by simp [hactU, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne],
        Lang.encodeVal fnVal, Lang.encodeCont k',
        by rw [hcontHash]; exact hstore.1, by rw [hcontHash]; rfl⟩
    | let_ body savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.letCont := by simpa [Lang.encodeCont] using hcontTag
      exact ⟨by simp [hactU, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne],
        Lang.mkPair (Lang.encodeExpr body) (Lang.encodeEnv savedEnv), Lang.encodeCont k',
        by rw [hcontHash]; exact hstore.1, by rw [hcontHash]; rfl⟩
    | if_ t e savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.ifCont := by simpa [Lang.encodeCont] using hcontTag
      exact ⟨by simp [hactU, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne],
        Lang.mkPair (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e)) (Lang.encodeEnv savedEnv),
        Lang.encodeCont k', by rw [hcontHash]; exact hstore.1, by rw [hcontHash]; rfl⟩
    | unop op k' =>
      right
      have ht : cont.tag.eval env = Tag.unopCont := by simpa [Lang.encodeCont] using hcontTag
      exact ⟨by simp [hactU, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne],
        op1Ptr op, Lang.encodeCont k',
        by rw [hcontHash]; exact hstore.1, by rw [hcontHash]; rfl⟩
    | binop1 op a2 savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.binop1Cont := by simpa [Lang.encodeCont] using hcontTag
      exact ⟨by simp [hactU, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne],
        Lang.mkPair (op2Ptr op) (Lang.encodeExpr a2),
        Lang.mkPair (Lang.encodeEnv savedEnv) (Lang.encodeCont k'),
        by rw [hcontHash]; exact hstore.1, by rw [hcontHash]; rfl⟩
    | binop2 op v1 k' =>
      right
      have ht : cont.tag.eval env = Tag.binop2Cont := by simpa [Lang.encodeCont] using hcontTag
      exact ⟨by simp [hactU, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne],
        Lang.mkPair (op2Ptr op) (Lang.encodeVal v1), Lang.encodeCont k',
        by rw [hcontHash]; exact hstore.1, by rw [hcontHash]; rfl⟩

private theorem valCont_u2_adv {proj : H → Store} {h : H} {env : Env VestaFp}
    {active : Lin VestaFp} {vPtr envPtr cont : Ptr (Lin VestaFp)} {p1 : ValContP1}
    (hpre : StepValContCompletePre proj h env active vPtr envPtr cont)
    (hp1E : p1.Eval env active cont)
    (hp1H : p1.Honest (proj h) env cont)
    {fnIsClos fnIsRecClos funcClosOrRec activeU2 : Lin VestaFp}
    (hfc : fnIsClos.eval env = if p1.k1.tag.eval env = Tag.closure then 1 else 0)
    (hfr : fnIsRecClos.eval env = if p1.k1.tag.eval env = Tag.recClosure then 1 else 0)
    (hfcr : funcClosOrRec.eval env =
      if p1.isFuncCont.eval env = 1 ∧ fnIsClos.eval env + fnIsRecClos.eval env = 1 then 1 else 0)
    (hactU2 : activeU2.eval env =
      if active.eval env = 1 ∧
        p1.isArgCont.eval env + p1.isLetCont.eval env + p1.isIfCont.eval env +
        p1.isBinop1Cont.eval env + p1.isBinop2Cont.eval env + funcClosOrRec.eval env = 1
      then 1 else 0) :
    activeU2.eval env = 0 ∨
      (activeU2.eval env = 1 ∧
        ∃ a b, (proj h).pairs[p1.k1.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = p1.k1.hash.eval env) := by
  rcases hpre with hact0 | ⟨co, v, sEnv, k, _, hact, hstore⟩
  · left; simp [hactU2, hact0]
  · obtain ⟨_, _, _, _, hk_ne, _, _, hcont, hact1⟩ := hact
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hk, hu1Eq⟩ := hp1E
    have hcontTag : cont.tag.eval env = (Lang.encodeCont k).tag := congrArg Ptr.tag hcont
    have hcontHash : cont.hash.eval env = (Lang.encodeCont k).hash := congrArg Ptr.hash hcont
    cases k with
    | terminal => exact absurd rfl hk_ne.1
    | error => exact absurd rfl hk_ne.2
    | outermost =>
      left
      have ht : cont.tag.eval env = Tag.outermost := by simpa [Lang.encodeCont, outermostPtr] using hcontTag
      simp [hactU2, hfcr, h1, h2, h3, h4, h6, h7, ht, tag_ne_of_toNat_ne]
    | lookup _ _ =>
      left
      have ht : cont.tag.eval env = Tag.lookupCont := by simpa [Lang.encodeCont] using hcontTag
      simp [hactU2, hfcr, h1, h2, h3, h4, h6, h7, ht, tag_ne_of_toNat_ne]
    | unop _ _ =>
      left
      have ht : cont.tag.eval env = Tag.unopCont := by simpa [Lang.encodeCont] using hcontTag
      simp [hactU2, hfcr, h1, h2, h3, h4, h6, h7, ht, tag_ne_of_toNat_ne]
    | arg argE savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.argCont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hu1Eq, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne]
      obtain ⟨hp1, _⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : p1.k1.hash.eval env = Lang.hashPair (Lang.encodeExpr argE) (Lang.encodeEnv savedEnv) :=
        congrArg Ptr.hash hp1
      exact ⟨by simp [hactU2, hact1, hfcr, h1, h2, h3, h4, h6, h7, ht, tag_ne_of_toNat_ne],
        Lang.encodeExpr argE, Lang.encodeEnv savedEnv, by rw [hp1h]; exact hstore.2, hp1h.symm⟩
    | func fnVal k' =>
      have ht : cont.tag.eval env = Tag.funcCont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hu1Eq, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne]
      obtain ⟨hfnEq, _⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hft : p1.k1.tag.eval env = (Lang.encodeVal fnVal).tag := congrArg Ptr.tag hfnEq
      have hfh : p1.k1.hash.eval env = (Lang.encodeVal fnVal).hash := congrArg Ptr.hash hfnEq
      cases fnVal with
      | closure body cEnv =>
        right
        exact ⟨by simp [hactU2, hact1, hfcr, h1, h2, h3, h4, h6, h7, hfc, hfr, ht, hft,
            Lang.encodeVal, tag_ne_of_toNat_ne],
          Lang.encodeExpr body, Lang.encodeEnv cEnv,
          by rw [hfh]; exact hstore.2.1 body cEnv rfl, by rw [hfh]; rfl⟩
      | recClosure fnBody cEnv =>
        right
        exact ⟨by simp [hactU2, hact1, hfcr, h1, h2, h3, h4, h6, h7, hfc, hfr, ht, hft,
            Lang.encodeVal, tag_ne_of_toNat_ne, tag_closure_ne_recClosure.symm],
          Lang.encodeExpr fnBody, Lang.encodeEnv cEnv,
          by rw [hfh]; exact hstore.2.2 fnBody cEnv rfl, by rw [hfh]; rfl⟩
      | nil | cons _ _ | sym _ | num _ | u64 _ | comm _ =>
        left
        have hnc : p1.k1.tag.eval env ≠ Tag.closure := by
          rw [hft]; simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne]
        have hnr : p1.k1.tag.eval env ≠ Tag.recClosure := by
          rw [hft]; simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne]
        simp [hactU2, hfcr, h1, h2, h3, h4, h6, h7, hfc, hfr, ht, hnc, hnr, tag_ne_of_toNat_ne]
    | let_ body savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.letCont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hu1Eq, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne]
      obtain ⟨hp1, _⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : p1.k1.hash.eval env = Lang.hashPair (Lang.encodeExpr body) (Lang.encodeEnv savedEnv) :=
        congrArg Ptr.hash hp1
      exact ⟨by simp [hactU2, hact1, hfcr, h1, h2, h3, h4, h6, h7, ht, tag_ne_of_toNat_ne],
        Lang.encodeExpr body, Lang.encodeEnv savedEnv, by rw [hp1h]; exact hstore.2, hp1h.symm⟩
    | if_ t e savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.ifCont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hu1Eq, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne]
      obtain ⟨hp1, _⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : p1.k1.hash.eval env =
          Lang.hashPair (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e)) (Lang.encodeEnv savedEnv) :=
        congrArg Ptr.hash hp1
      exact ⟨by simp [hactU2, hact1, hfcr, h1, h2, h3, h4, h6, h7, ht, tag_ne_of_toNat_ne],
        Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e), Lang.encodeEnv savedEnv,
        by rw [hp1h]; exact hstore.2.1, hp1h.symm⟩
    | binop1 op a2 savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.binop1Cont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hu1Eq, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne]
      obtain ⟨hp1, _⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : p1.k1.hash.eval env = Lang.hashPair (op2Ptr op) (Lang.encodeExpr a2) :=
        congrArg Ptr.hash hp1
      exact ⟨by simp [hactU2, hact1, hfcr, h1, h2, h3, h4, h6, h7, ht, tag_ne_of_toNat_ne],
        op2Ptr op, Lang.encodeExpr a2, by rw [hp1h]; exact hstore.2.1, hp1h.symm⟩
    | binop2 op v1 k' =>
      right
      have ht : cont.tag.eval env = Tag.binop2Cont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hu1Eq, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne]
      obtain ⟨hp1, _⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : p1.k1.hash.eval env = Lang.hashPair (op2Ptr op) (Lang.encodeVal v1) :=
        congrArg Ptr.hash hp1
      exact ⟨by simp [hactU2, hact1, hfcr, h1, h2, h3, h4, h6, h7, ht, tag_ne_of_toNat_ne],
        op2Ptr op, Lang.encodeVal v1, by rw [hp1h]; exact hstore.2, hp1h.symm⟩

private theorem valCont_u3_adv {proj : H → Store} {h : H} {env : Env VestaFp}
    {active : Lin VestaFp} {vPtr envPtr cont : Ptr (Lin VestaFp)} {p1 : ValContP1}
    (hpre : StepValContCompletePre proj h env active vPtr envPtr cont)
    (hp1E : p1.Eval env active cont) (hp1H : p1.Honest (proj h) env cont)
    {fnIsClos fnIsRecClos funcClosOrRec activeU2 activeU3 : Lin VestaFp}
    {u2A u2B u3Target : Ptr (Lin VestaFp)}
    (hfcr : funcClosOrRec.eval env =
      if p1.isFuncCont.eval env = 1 ∧ fnIsClos.eval env + fnIsRecClos.eval env = 1 then 1 else 0)
    (hactU2 : activeU2.eval env =
      if active.eval env = 1 ∧
        p1.isArgCont.eval env + p1.isLetCont.eval env + p1.isIfCont.eval env +
        p1.isBinop1Cont.eval env + p1.isBinop2Cont.eval env + funcClosOrRec.eval env = 1
      then 1 else 0)
    (hu2H : ∀ a b, activeU2.eval env = 1 → (proj h).pairs[p1.k1.hash.eval env]? = some (a, b) →
      evalShape (In := Ptr) env u2A = a ∧ evalShape (In := Ptr) env u2B = b)
    (hactU3 : activeU3.eval env =
      if active.eval env = 1 ∧ p1.isIfCont.eval env + p1.isBinop1Cont.eval env = 1 then 1 else 0)
    (hu3T : evalShape (In := Ptr) env u3Target =
      if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env p1.k2
      else evalShape (In := Ptr) env u2A) :
    activeU3.eval env = 0 ∨
      (activeU3.eval env = 1 ∧
        ∃ a b, (proj h).pairs[u3Target.hash.eval env]? = some (a, b) ∧
          Lang.hashPair a b = u3Target.hash.eval env) := by
  rcases hpre with hact0 | ⟨co, v, sEnv, k, _, hact, hstore⟩
  · left; simp [hactU3, hact0]
  · obtain ⟨_, _, _, _, hk_ne, _, _, hcont, hact1⟩ := hact
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hk, hu1Eq⟩ := hp1E
    have hcontTag : cont.tag.eval env = (Lang.encodeCont k).tag := congrArg Ptr.tag hcont
    have hcontHash : cont.hash.eval env = (Lang.encodeCont k).hash := congrArg Ptr.hash hcont
    cases k with
    | if_ t e savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.ifCont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hu1Eq, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne]
      have hu2 : activeU2.eval env = 1 := by
        simp [hactU2, hact1, hfcr, h1, h2, h3, h4, h6, h7, ht, tag_ne_of_toNat_ne]
      obtain ⟨hp1, _⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : p1.k1.hash.eval env =
          Lang.hashPair (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e)) (Lang.encodeEnv savedEnv) :=
        congrArg Ptr.hash hp1
      obtain ⟨hp2, _⟩ := hu2H _ _ hu2 (by rw [hp1h]; exact hstore.2.1)
      have hb10 : p1.isBinop1Cont.eval env = 0 := by simp [h6, ht, tag_ne_of_toNat_ne]
      have hu3h : u3Target.hash.eval env = Lang.hashPair (Lang.encodeExpr t) (Lang.encodeExpr e) := by
        have := congrArg Ptr.hash hu3T
        rw [evalShape_ptr] at this
        simp only [hb10, zero_ne_one, ↓reduceIte] at this
        rw [this]; exact congrArg Ptr.hash hp2
      exact ⟨by simp [hactU3, hact1, h4, h6, ht, tag_ne_of_toNat_ne],
        Lang.encodeExpr t, Lang.encodeExpr e, by rw [hu3h]; exact hstore.2.2, hu3h.symm⟩
    | binop1 op a2 savedEnv k' =>
      right
      have ht : cont.tag.eval env = Tag.binop1Cont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hu1Eq, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne]
      obtain ⟨_, hp2⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hb11 : p1.isBinop1Cont.eval env = 1 := by simp [h6, ht]
      have hu3h : u3Target.hash.eval env = Lang.hashPair (Lang.encodeEnv savedEnv) (Lang.encodeCont k') := by
        have := congrArg Ptr.hash hu3T
        rw [evalShape_ptr] at this
        simp only [hb11, ↓reduceIte] at this
        rw [this]; exact congrArg Ptr.hash hp2
      exact ⟨by simp [hactU3, hact1, h4, h6, ht, tag_ne_of_toNat_ne],
        Lang.encodeEnv savedEnv, Lang.encodeCont k', by rw [hu3h]; exact hstore.2.2, hu3h.symm⟩
    | _ =>
      left
      have hni : cont.tag.eval env ≠ Tag.ifCont := by
        rw [hcontTag]; simp [Lang.encodeCont, outermostPtr, terminalPtr, errorContPtr, tag_ne_of_toNat_ne]
      have hnb : cont.tag.eval env ≠ Tag.binop1Cont := by
        rw [hcontTag]; simp [Lang.encodeCont, outermostPtr, terminalPtr, errorContPtr, tag_ne_of_toNat_ne]
      simp [hactU3, h4, h6, hni, hnb]

private theorem valCont_op1_adv {proj : H → Store} {h : H} {env : Env VestaFp}
    {active : Lin VestaFp} {vPtr envPtr cont : Ptr (Lin VestaFp)} {p1 : ValContP1}
    (hpre : StepValContCompletePre proj h env active vPtr envPtr cont)
    (hp1E : p1.Eval env active cont) (hp1H : p1.Honest (proj h) env cont)
    {activeUnop : Lin VestaFp}
    (hactU : activeUnop.eval env = if active.eval env = 1 ∧ p1.isUnopCont.eval env = 1 then 1 else 0) :
    stepOp1PtrAdvice proj h
      (activeUnop.eval env, evalShape (In := Ptr) env p1.k1, evalShape (In := Ptr) env vPtr) := by
  rcases hpre with hact0 | ⟨co, v, sEnv, k, hCoValid, hact, hstore⟩
  · left; simp [hactU, hact0]
  · obtain ⟨_, _, _, _, _, hv, _, hcont, hact1⟩ := hact
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hk, hu1Eq⟩ := hp1E
    have hcontTag : cont.tag.eval env = (Lang.encodeCont k).tag := congrArg Ptr.tag hcont
    have hcontHash : cont.hash.eval env = (Lang.encodeCont k).hash := congrArg Ptr.hash hcont
    cases k with
    | unop op k' =>
      right
      have ht : cont.tag.eval env = Tag.unopCont := by simpa [Lang.encodeCont] using hcontTag
      have h1' : activeUnop.eval env = 1 := by simp [hactU, hact1, h5, ht]
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hu1Eq, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne]
      obtain ⟨hopEq, _⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      rw [hopEq, hv]
      refine ⟨h1', ?_, ?_⟩
      · intro _ h01 hvcons
        have hop_or : op = .car ∨ op = .cdr := by
          cases op with
          | car => exact Or.inl rfl
          | cdr => exact Or.inr rfl
          | _ =>
            rcases h01 with h0' | h1''
            · exact absurd h0' (vestaFp_ofNat_ne_of_lt_100 (by decide) (by decide) (by decide))
            · exact absurd h1'' (vestaFp_ofNat_ne_of_lt_100 (by decide) (by decide) (by decide))
        cases v with
        | cons a d =>
          exact ⟨Lang.encodeVal a, Lang.encodeVal d, hstore.2.1 hop_or a d rfl, rfl,
            encodeVal_wellFormedVal a, encodeVal_wellFormedVal d⟩
        | _ =>
          have := congrArg VestaFp.toNat hvcons
          simp [Lang.encodeVal, nilPtr] at this
      · intro _ h45 hvcn
        have hop_or : op = .open_ ∨ op = .secret := by
          cases op with
          | open_ => exact Or.inl rfl
          | secret => exact Or.inr rfl
          | _ =>
            rcases h45 with h4' | h5'
            · exact absurd h4' (vestaFp_ofNat_ne_of_lt_100 (by decide) (by decide) (by decide))
            · exact absurd h5' (vestaFp_ofNat_ne_of_lt_100 (by decide) (by decide) (by decide))
        cases v with
        | comm d =>
          obtain ⟨s, v', hco, hst⟩ := hstore.2.2 hop_or d (Or.inl rfl)
          exact ⟨s, Lang.encodeVal v', hst, hCoValid d s v' hco, encodeVal_wellFormedVal v'⟩
        | num d =>
          obtain ⟨s, v', hco, hst⟩ := hstore.2.2 hop_or d (Or.inr rfl)
          exact ⟨s, Lang.encodeVal v', hst, hCoValid d s v' hco, encodeVal_wellFormedVal v'⟩
        | _ =>
          rcases hvcn with hc' | hn'
          · have := congrArg VestaFp.toNat hc'; simp [Lang.encodeVal, nilPtr] at this
          · have := congrArg VestaFp.toNat hn'; simp [Lang.encodeVal, nilPtr] at this
    | _ =>
      left
      have hnu : cont.tag.eval env ≠ Tag.unopCont := by
        rw [hcontTag]; simp [Lang.encodeCont, outermostPtr, terminalPtr, errorContPtr, tag_ne_of_toNat_ne]
      simp [hactU, h5, hnu]

private theorem valCont_op2_pre {proj : H → Store} {h : H} {env : Env VestaFp}
    {active : Lin VestaFp} {vPtr envPtr cont : Ptr (Lin VestaFp)}
    {p1 : ValContP1} {p2 : ValContP2}
    (hpre : StepValContCompletePre proj h env active vPtr envPtr cont)
    (hp1E : p1.Eval env active cont) (hp1H : p1.Honest (proj h) env cont)
    (hp2E : p2.Eval env active vPtr p1) (hp2H : p2.Honest (proj h) env p1)
    {activeB2 : Lin VestaFp}
    (hactB2 : activeB2.eval env = if active.eval env = 1 ∧ p1.isBinop2Cont.eval env = 1 then 1 else 0) :
    stepOp2PtrPre
      (activeB2.eval env, evalShape (In := Ptr) env p2.u2A,
       evalShape (In := Ptr) env p2.u2B, evalShape (In := Ptr) env vPtr) := by
  refine ⟨by rw [hactB2]; split_ifs <;> simp [IsBool], fun h1 => ?_⟩
  rcases hpre with hact0 | ⟨co, v, sEnv, k, _, hact, hstore⟩
  · simp [hactB2, hact0] at h1
  · obtain ⟨_, _, _, _, _, hv, _, hcont, hact1⟩ := hact
    obtain ⟨h0, h1', h2, h3, h4, h5, h6, h7, hk, hu1Eq⟩ := hp1E
    obtain ⟨_, _, hfcr, hactU2, _, _, _, _⟩ := hp2E
    have hcontTag : cont.tag.eval env = (Lang.encodeCont k).tag := congrArg Ptr.tag hcont
    have hcontHash : cont.hash.eval env = (Lang.encodeCont k).hash := congrArg Ptr.hash hcont
    cases k with
    | binop2 op v1 k' =>
      have ht : cont.tag.eval env = Tag.binop2Cont := by simpa [Lang.encodeCont] using hcontTag
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hu1Eq, hact1, hk, h0, h1', h2, h3, h4, h5, h6, h7, ht, tag_ne_of_toNat_ne]
      have hu2 : p2.activeU2.eval env = 1 := by
        simp [hactU2, hact1, hfcr, h1', h2, h3, h4, h6, h7, ht, tag_ne_of_toNat_ne]
      obtain ⟨hp1, _⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : p1.k1.hash.eval env = Lang.hashPair (op2Ptr op) (Lang.encodeVal v1) :=
        congrArg Ptr.hash hp1
      obtain ⟨_, hv1⟩ := hp2H.1 _ _ hu2 (by rw [hp1h]; exact hstore.2)
      rw [hv1, hv]
      exact ⟨encodeVal_u64_bound' v1, encodeVal_u64_bound' v⟩
    | _ =>
      have hnb : cont.tag.eval env ≠ Tag.binop2Cont := by
        rw [hcontTag]; simp [Lang.encodeCont, outermostPtr, terminalPtr, errorContPtr, tag_ne_of_toNat_ne]
      simp [hactB2, h7, hnb] at h1

/-- Pure CEK resolution for `stepValCont` in `.sound` mode (`AUD-26`, `AUD-27`). -/
private theorem stepValCont_sound_resolve {env : Env VestaFp} {qs : List (Vector VestaFp 5)}
    {active : Lin VestaFp} {vPtr envPtr cont : Ptr (Lin VestaFp)}
    {p1 : ValContP1} {p2 : ValContP2} {o : ValContOps}
    (hp1E : p1.Eval env active cont) (hp1S : p1.Sound env qs cont)
    (hp2E : p2.Eval env active vPtr p1) (hp2S : p2.Sound env qs p1)
    (hoE : o.Eval env active p1) (hoS : o.Sound env qs vPtr p1 p2)
    {funcRecClos h1 h2 fnNewEnvH : Lin VestaFp}
    {h1A0 h1A h1B0 h1B h2A h2B : Ptr (Lin VestaFp)}
    {out : StepOut (Lin VestaFp)}
    (hfuncRecClos : funcRecClos.eval env = if p1.isFuncCont.eval env = 1 ∧ p2.fnIsRecClos.eval env = 1 then 1 else 0)
    (hh1A0 : evalShape (In := Ptr) env h1A0 = if funcRecClos.eval env = 1 then evalShape (In := Ptr) env p1.k1 else evalShape (In := Ptr) env vPtr)
    (hh1A : evalShape (In := Ptr) env h1A = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env p2.u2A else evalShape (In := Ptr) env h1A0)
    (hh1B0 : evalShape (In := Ptr) env h1B0 = if p1.isArgCont.eval env = 1 then evalShape (In := Ptr) env p1.k2 else evalShape (In := Ptr) env p2.u2B)
    (hh1B : evalShape (In := Ptr) env h1B = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env vPtr else evalShape (In := Ptr) env h1B0)
    (hh1 : h1.eval env = Lang.hashPair (evalShape (In := Ptr) env h1A) (evalShape (In := Ptr) env h1B))
    (hh2A : evalShape (In := Ptr) env h2A = if p1.isBinop1Cont.eval env = 1 then ⟨Tag.pair, h1.eval env⟩ else evalShape (In := Ptr) env vPtr)
    (hh2B : evalShape (In := Ptr) env h2B = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env p2.u3B else ⟨Tag.envCons, h1.eval env⟩)
    (hh2 : h2.eval env = Lang.hashPair (evalShape (In := Ptr) env h2A) (evalShape (In := Ptr) env h2B))
    (hfnNewEnvH : fnNewEnvH.eval env = if p2.fnIsClos.eval env = 1 then h1.eval env else h2.eval env)
    (hsel : evalShape (In := StepOut) env out = weightedSumStepOut [
      (p1.isOutermost.eval env, evalShape (In := StepOut) env ⟨vPtr, envEmptyPtrLin, terminalPtrLin, 0⟩),
      (p1.isArgCont.eval env, evalShape (In := StepOut) env ⟨p2.u2A, p2.u2B, ⟨.const Tag.funcCont, h1⟩, 0⟩),
      (p1.isFuncCont.eval env, evalShape (In := StepOut) env ⟨p2.u2A, ⟨.const Tag.envCons, fnNewEnvH⟩, p1.k2, 1 - (p2.fnIsClos + p2.fnIsRecClos)⟩),
      (p1.isLetCont.eval env, evalShape (In := StepOut) env ⟨p2.u2A, ⟨.const Tag.envCons, h1⟩, p1.k2, 0⟩),
      (p1.isIfCont.eval env, evalShape (In := StepOut) env ⟨p2.branch, p2.u2B, p1.k2, 0⟩),
      (p1.isUnopCont.eval env, evalShape (In := StepOut) env ⟨o.op1Val, envPtr, p1.k2, o.op1Err⟩),
      (p1.isBinop1Cont.eval env, evalShape (In := StepOut) env ⟨p2.u2B, p2.u3A, ⟨.const Tag.binop2Cont, h2⟩, 0⟩),
      (p1.isBinop2Cont.eval env, evalShape (In := StepOut) env ⟨o.op2Val, envPtr, p1.k2, o.op2Err⟩),
      (1 - p1.knownCont.eval env, evalShape (In := StepOut) env errorStepOut)]) :
    StepValContSoundPost env qs active vPtr envPtr cont (out, o.secU64Hash) := by
  intro co hCoWF st v hctrl_v hwf hss hcont_ne hv henv hcont hact hstQs horQs
  dsimp only
  rw [evalShape_stepOut_single, hsel]
  obtain ⟨hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
    hisBinop1Cont, hisBinop2Cont, hknownCont, hactiveUnconsCont⟩ := hp1E
  obtain ⟨hkPair, hkPairMem⟩ := hp1S
  obtain ⟨hfnIsClos, hfnIsRecClos, hfuncClosOrRec, hactiveU2, hactiveU3, hu3Target, hvIsNil, hbranch⟩ := hp2E
  obtain ⟨hu2Pair, hu2PairMem, hu3Pair, hu3PairMem⟩ := hp2S
  obtain ⟨hactiveUnop, hactiveB2⟩ := hoE
  obtain ⟨hop1Post, hop2Post⟩ := hoS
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
    have h0 : p1.isOutermost.eval env = 1 := by simp [hisOutermost, htag]
    have h1' : p1.isArgCont.eval env = 0 := by simp [hisArgCont, htag, tag_ne_of_toNat_ne]
    have h2' : p1.isFuncCont.eval env = 0 := by simp [hisFuncCont, htag, tag_ne_of_toNat_ne]
    have h3 : p1.isLetCont.eval env = 0 := by simp [hisLetCont, htag, tag_ne_of_toNat_ne]
    have h4 : p1.isIfCont.eval env = 0 := by simp [hisIfCont, htag, tag_ne_of_toNat_ne]
    have h5 : p1.isUnopCont.eval env = 0 := by simp [hisUnopCont, htag, tag_ne_of_toNat_ne]
    have h6 : p1.isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, htag, tag_ne_of_toNat_ne]
    have h7 : p1.isBinop2Cont.eval env = 0 := by simp [hisBinop2Cont, htag, tag_ne_of_toNat_ne]
    have hk : p1.knownCont.eval env = 1 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self, weightedSumStepOut_cons_one _ _ (by simp)]
    refine Or.inr ⟨⟨.expr (.val v), [], .terminal⟩, rfl, Or.inl (by simp), ?_⟩
    simp only [evalShape_stepOut, evalShape_envEmptyPtrLin, evalShape_terminalPtrLin,
      Lin.eval_zero, zero_ne_one, ↓reduceIte, Lang.encodeControl, Lang.encodeExpr,
      Lang.encodeEnv, Lang.encodeCont]
    exact ⟨hv, trivial, trivial⟩
  | lookup _ _ =>
    apply liftSame
    have htag : cont.tag.eval env = Tag.lookupCont := by simpa [Lang.encodeCont] using hcontTag
    have h0 : p1.isOutermost.eval env = 0 := by simp [hisOutermost, htag, tag_ne_of_toNat_ne]
    have h1' : p1.isArgCont.eval env = 0 := by simp [hisArgCont, htag, tag_ne_of_toNat_ne]
    have h2' : p1.isFuncCont.eval env = 0 := by simp [hisFuncCont, htag, tag_ne_of_toNat_ne]
    have h3 : p1.isLetCont.eval env = 0 := by simp [hisLetCont, htag, tag_ne_of_toNat_ne]
    have h4 : p1.isIfCont.eval env = 0 := by simp [hisIfCont, htag, tag_ne_of_toNat_ne]
    have h5 : p1.isUnopCont.eval env = 0 := by simp [hisUnopCont, htag, tag_ne_of_toNat_ne]
    have h6 : p1.isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, htag, tag_ne_of_toNat_ne]
    have h7 : p1.isBinop2Cont.eval env = 0 := by simp [hisBinop2Cont, htag, tag_ne_of_toNat_ne]
    have hk : p1.knownCont.eval env = 0 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_zero]
    simp only [weightedSumStepOut_cons_zero]
    rw [weightedSumStepOut_cons_one _ _ (by simp)]
    refine Or.inr ⟨Lang.State.errorState, rfl, ?_⟩
    simp [stepOutMatchesState, errorStepOut, IsBool]
  | arg argE savedEnv k' =>
    apply liftSame
    have htag : cont.tag.eval env = Tag.argCont := by simpa [Lang.encodeCont] using hcontTag
    have h0 : p1.isOutermost.eval env = 0 := by simp [hisOutermost, htag, tag_ne_of_toNat_ne]
    have h1' : p1.isArgCont.eval env = 1 := by simp [hisArgCont, htag]
    have h2' : p1.isFuncCont.eval env = 0 := by simp [hisFuncCont, htag, tag_ne_of_toNat_ne]
    have h3 : p1.isLetCont.eval env = 0 := by simp [hisLetCont, htag, tag_ne_of_toNat_ne]
    have h4 : p1.isIfCont.eval env = 0 := by simp [hisIfCont, htag, tag_ne_of_toNat_ne]
    have h5 : p1.isUnopCont.eval env = 0 := by simp [hisUnopCont, htag, tag_ne_of_toNat_ne]
    have h6 : p1.isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, htag, tag_ne_of_toNat_ne]
    have h7 : p1.isBinop2Cont.eval env = 0 := by simp [hisBinop2Cont, htag, tag_ne_of_toNat_ne]
    have hk : p1.knownCont.eval env = 1 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    have hactU1 : p1.activeUnconsCont.eval env = 1 := by simp [hactiveUnconsCont, hact, hk, h0]
    have hfc0 : p2.funcClosOrRec.eval env = 0 := by simp [hfuncClosOrRec, h2']
    have hactU2 : p2.activeU2.eval env = 1 := by simp [hactiveU2, hact, h1', h3, h4, h6, h7, hfc0]
    have hfr0 : funcRecClos.eval env = 0 := by simp [hfuncRecClos, h2']
    have hp1 := hkPair hactU1
    rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hpArgEnv, hk'⟩ | hcol
    · have hp2 := hu2Pair hactU2
      have hp2h : p1.k1.hash.eval env = Lang.hashPair (Lang.encodeExpr argE) (Lang.encodeEnv savedEnv) := by
        simpa [Lang.mkPair] using congrArg Ptr.hash hpArgEnv
      rw [hp2h] at hp2
      rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hargE, hsaved⟩ | hcol
      · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]
        simp only [weightedSumStepOut_cons_zero]
        rw [weightedSumStepOut_cons_one _ _ (by simp)]
        refine Or.inr ⟨⟨.expr argE, savedEnv, .func v k'⟩, rfl, Or.inl (by simp), ?_⟩
        simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ↓reduceIte,
          Lang.encodeControl, Lang.encodeCont]
        refine ⟨hargE, hsaved, ?_⟩
        rw [evalShape_ptr]
        simp only [Lin.eval_const, hh1, hh1A, hh1A0, hh1B, hh1B0, hfr0, h1', h6, zero_ne_one,
          ↓reduceIte, hv, hk']
      · exact Or.inl (HasLane1Collision.of_two (hu2PairMem hactU2) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
    · exact Or.inl (HasLane1Collision.of_two (hkPairMem hactU1) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | func fnVal k' =>
    apply liftSame
    have htag : cont.tag.eval env = Tag.funcCont := by simpa [Lang.encodeCont] using hcontTag
    have h0 : p1.isOutermost.eval env = 0 := by simp [hisOutermost, htag, tag_ne_of_toNat_ne]
    have h1' : p1.isArgCont.eval env = 0 := by simp [hisArgCont, htag, tag_ne_of_toNat_ne]
    have h2' : p1.isFuncCont.eval env = 1 := by simp [hisFuncCont, htag]
    have h3 : p1.isLetCont.eval env = 0 := by simp [hisLetCont, htag, tag_ne_of_toNat_ne]
    have h4 : p1.isIfCont.eval env = 0 := by simp [hisIfCont, htag, tag_ne_of_toNat_ne]
    have h5 : p1.isUnopCont.eval env = 0 := by simp [hisUnopCont, htag, tag_ne_of_toNat_ne]
    have h6 : p1.isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, htag, tag_ne_of_toNat_ne]
    have h7 : p1.isBinop2Cont.eval env = 0 := by simp [hisBinop2Cont, htag, tag_ne_of_toNat_ne]
    have hk : p1.knownCont.eval env = 1 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    have hactU1 : p1.activeUnconsCont.eval env = 1 := by simp [hactiveUnconsCont, hact, hk, h0]
    have hp1 := hkPair hactU1
    rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hfnEq, hk'⟩ | hcol
    · have hfnTag : p1.k1.tag.eval env = (Lang.encodeVal fnVal).tag := congrArg Ptr.tag hfnEq
      have hfnHash : p1.k1.hash.eval env = (Lang.encodeVal fnVal).hash := congrArg Ptr.hash hfnEq
      rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]
      simp only [weightedSumStepOut_cons_zero]
      rw [weightedSumStepOut_cons_one _ _ (by simp)]
      cases fnVal with
      | closure body cEnv =>
        have hc1 : p2.fnIsClos.eval env = 1 := by simp [hfnIsClos, hfnTag, Lang.encodeVal]
        have hr0 : p2.fnIsRecClos.eval env = 0 := by simp [hfnIsRecClos, hfnTag, Lang.encodeVal, tag_closure_ne_recClosure]
        have hfc1 : p2.funcClosOrRec.eval env = 1 := by simp [hfuncClosOrRec, h2', hc1, hr0]
        have hactU2 : p2.activeU2.eval env = 1 := by simp [hactiveU2, hact, h1', h3, h4, h6, h7, hfc1]
        have hfr0 : funcRecClos.eval env = 0 := by simp [hfuncRecClos, hr0]
        have hcp := hu2Pair hactU2
        rw [hfnHash] at hcp; simp only [Lang.encodeVal] at hcp
        rcases hashPair_eq_imp_eq_or_collision hcp with ⟨hbody, hcenv⟩ | hcol
        · refine Or.inr ⟨⟨.expr body, v :: cEnv, k'⟩, rfl, by simp [hc1, hr0, IsBool], ?_⟩
          simp only [evalShape_stepOut, Lin.eval_sub, Lin.eval_add, Lin.eval_one,
            hc1, hr0, add_zero, sub_self, zero_ne_one, ↓reduceIte,
            Lang.encodeControl, Lang.encodeEnv]
          refine ⟨hbody, ?_, hk'⟩
          rw [evalShape_ptr]
          simp only [Lin.eval_const, hfnNewEnvH, hc1, ↓reduceIte, hh1, hh1A, hh1A0, hh1B, hh1B0,
            hfr0, h1', h6, zero_ne_one, hv, hcenv]
        · exact Or.inl (HasLane1Collision.of_two (hu2PairMem hactU2)
            (hstQs _ (by simp [stateQueries, contQueries, valQueries])) hcol)
      | recClosure fnBody cEnv =>
        have hc0 : p2.fnIsClos.eval env = 0 := by simp [hfnIsClos, hfnTag, Lang.encodeVal, tag_closure_ne_recClosure.symm]
        have hr1 : p2.fnIsRecClos.eval env = 1 := by simp [hfnIsRecClos, hfnTag, Lang.encodeVal]
        have hfc1 : p2.funcClosOrRec.eval env = 1 := by simp [hfuncClosOrRec, h2', hc0, hr1]
        have hactU2 : p2.activeU2.eval env = 1 := by simp [hactiveU2, hact, h1', h3, h4, h6, h7, hfc1]
        have hfr1 : funcRecClos.eval env = 1 := by simp [hfuncRecClos, h2', hr1]
        have hrp := hu2Pair hactU2
        rw [hfnHash] at hrp; simp only [Lang.encodeVal] at hrp
        rcases hashPair_eq_imp_eq_or_collision hrp with ⟨hbody, hrenv⟩ | hcol
        · refine Or.inr ⟨⟨.expr fnBody, v :: .recClosure fnBody cEnv :: cEnv, k'⟩, rfl,
            by simp [hc0, hr1, IsBool], ?_⟩
          simp only [evalShape_stepOut, Lin.eval_sub, Lin.eval_add, Lin.eval_one,
            hc0, hr1, zero_add, sub_self, zero_ne_one, ↓reduceIte,
            Lang.encodeControl, Lang.encodeEnv]
          refine ⟨hbody, ?_, hk'⟩
          rw [evalShape_ptr]
          simp only [Lin.eval_const, hfnNewEnvH, hc0, zero_ne_one, ↓reduceIte, hh2, hh2A, hh2B,
            hh1, hh1A, hh1A0, hh1B, hh1B0, hfr1, h1', h6, hv, hfnEq, hrenv]
        · exact Or.inl (HasLane1Collision.of_two (hu2PairMem hactU2)
            (hstQs _ (by simp [stateQueries, contQueries, valQueries])) hcol)
      | nil | cons _ _ | sym _ | num _ | u64 _ | comm _ =>
        have hc0 : p2.fnIsClos.eval env = 0 := by
          rw [hfnIsClos, hfnTag]; simp [tag_ne_of_toNat_ne, Lang.encodeVal, nilPtr]
        have hr0 : p2.fnIsRecClos.eval env = 0 := by
          rw [hfnIsRecClos, hfnTag]; simp [tag_ne_of_toNat_ne, Lang.encodeVal, nilPtr]
        refine Or.inr ⟨Lang.State.errorState, rfl, ?_⟩
        simp [stepOutMatchesState, hc0, hr0, IsBool]
    · exact Or.inl (HasLane1Collision.of_two (hkPairMem hactU1) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | let_ body savedEnv k' =>
    apply liftSame
    have htag : cont.tag.eval env = Tag.letCont := by simpa [Lang.encodeCont] using hcontTag
    have h0 : p1.isOutermost.eval env = 0 := by simp [hisOutermost, htag, tag_ne_of_toNat_ne]
    have h1' : p1.isArgCont.eval env = 0 := by simp [hisArgCont, htag, tag_ne_of_toNat_ne]
    have h2' : p1.isFuncCont.eval env = 0 := by simp [hisFuncCont, htag, tag_ne_of_toNat_ne]
    have h3 : p1.isLetCont.eval env = 1 := by simp [hisLetCont, htag]
    have h4 : p1.isIfCont.eval env = 0 := by simp [hisIfCont, htag, tag_ne_of_toNat_ne]
    have h5 : p1.isUnopCont.eval env = 0 := by simp [hisUnopCont, htag, tag_ne_of_toNat_ne]
    have h6 : p1.isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, htag, tag_ne_of_toNat_ne]
    have h7 : p1.isBinop2Cont.eval env = 0 := by simp [hisBinop2Cont, htag, tag_ne_of_toNat_ne]
    have hk : p1.knownCont.eval env = 1 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    have hactU1 : p1.activeUnconsCont.eval env = 1 := by simp [hactiveUnconsCont, hact, hk, h0]
    have hfc0 : p2.funcClosOrRec.eval env = 0 := by simp [hfuncClosOrRec, h2']
    have hactU2 : p2.activeU2.eval env = 1 := by simp [hactiveU2, hact, h1', h3, h4, h6, h7, hfc0]
    have hfr0 : funcRecClos.eval env = 0 := by simp [hfuncRecClos, h2']
    have hp1 := hkPair hactU1
    rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hpBodyEnv, hk'⟩ | hcol
    · have hp2 := hu2Pair hactU2
      have hp2h : p1.k1.hash.eval env = Lang.hashPair (Lang.encodeExpr body) (Lang.encodeEnv savedEnv) := by
        simpa [Lang.mkPair] using congrArg Ptr.hash hpBodyEnv
      rw [hp2h] at hp2
      rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hbody, hsaved⟩ | hcol
      · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]
        simp only [weightedSumStepOut_cons_zero]
        rw [weightedSumStepOut_cons_one _ _ (by simp)]
        refine Or.inr ⟨⟨.expr body, v :: savedEnv, k'⟩, rfl, Or.inl (by simp), ?_⟩
        simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ↓reduceIte,
          Lang.encodeControl, Lang.encodeEnv]
        refine ⟨hbody, ?_, hk'⟩
        rw [evalShape_ptr]
        simp only [Lin.eval_const, hh1, hh1A, hh1A0, hh1B, hh1B0, hfr0, h1', h6, zero_ne_one,
          ↓reduceIte, hv, hsaved]
      · exact Or.inl (HasLane1Collision.of_two (hu2PairMem hactU2) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
    · exact Or.inl (HasLane1Collision.of_two (hkPairMem hactU1) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | if_ thenE elseE savedEnv k' =>
    apply liftSame
    have htag : cont.tag.eval env = Tag.ifCont := by simpa [Lang.encodeCont] using hcontTag
    have h0 : p1.isOutermost.eval env = 0 := by simp [hisOutermost, htag, tag_ne_of_toNat_ne]
    have h1' : p1.isArgCont.eval env = 0 := by simp [hisArgCont, htag, tag_ne_of_toNat_ne]
    have h2' : p1.isFuncCont.eval env = 0 := by simp [hisFuncCont, htag, tag_ne_of_toNat_ne]
    have h3 : p1.isLetCont.eval env = 0 := by simp [hisLetCont, htag, tag_ne_of_toNat_ne]
    have h4 : p1.isIfCont.eval env = 1 := by simp [hisIfCont, htag]
    have h5 : p1.isUnopCont.eval env = 0 := by simp [hisUnopCont, htag, tag_ne_of_toNat_ne]
    have h6 : p1.isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, htag, tag_ne_of_toNat_ne]
    have h7 : p1.isBinop2Cont.eval env = 0 := by simp [hisBinop2Cont, htag, tag_ne_of_toNat_ne]
    have hk : p1.knownCont.eval env = 1 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    have hactU1 : p1.activeUnconsCont.eval env = 1 := by simp [hactiveUnconsCont, hact, hk, h0]
    have hfc0 : p2.funcClosOrRec.eval env = 0 := by simp [hfuncClosOrRec, h2']
    have hactU2 : p2.activeU2.eval env = 1 := by simp [hactiveU2, hact, h1', h3, h4, h6, h7, hfc0]
    have hactU3 : p2.activeU3.eval env = 1 := by simp [hactiveU3, hact, h4, h6]
    have hp1 := hkPair hactU1
    rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hpBEnv, hk'⟩ | hcol
    · have hp2 := hu2Pair hactU2
      have hp2h : p1.k1.hash.eval env =
          Lang.hashPair (Lang.mkPair (Lang.encodeExpr thenE) (Lang.encodeExpr elseE))
            (Lang.encodeEnv savedEnv) := by
        simpa [Lang.mkPair] using congrArg Ptr.hash hpBEnv
      rw [hp2h] at hp2
      rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hpBr, hsaved⟩ | hcol
      · have hp3 := hu3Pair hactU3
        have hu3h : p2.u3Target.hash.eval env = p2.u2A.hash.eval env := by
          have := congrArg Ptr.hash hu3Target; simpa [h6] using this
        have hp3h : p2.u3Target.hash.eval env =
            Lang.hashPair (Lang.encodeExpr thenE) (Lang.encodeExpr elseE) := by
          rw [hu3h]; simpa [Lang.mkPair] using congrArg Ptr.hash hpBr
        rw [hp3h] at hp3
        rcases hashPair_eq_imp_eq_or_collision hp3 with ⟨hthen, helse⟩ | hcol
        · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]
          simp only [weightedSumStepOut_cons_zero]
          rw [weightedSumStepOut_cons_one _ _ (by simp)]
          by_cases hvnil : v = .nil
          · subst hvnil
            have hn1 : p2.vIsNil.eval env = 1 := by simp [hvIsNil, hvTag, Lang.encodeVal, nilPtr]
            refine Or.inr ⟨⟨.expr elseE, savedEnv, k'⟩, by simp [Lang.CEK.step?], Or.inl (by simp), ?_⟩
            simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ↓reduceIte,
              hbranch, hn1, Lang.encodeControl]
            exact ⟨helse, hsaved, hk'⟩
          · have htagNe : (Lang.encodeVal v).tag ≠ Tag.nil := fun h => hvnil ((val_tag_eq_nil_iff v).mp h)
            have hn0 : p2.vIsNil.eval env = 0 := by simp [hvIsNil, hvTag, htagNe]
            have hbeq : (v == .nil) = false := beq_false_of_ne hvnil
            refine Or.inr ⟨⟨.expr thenE, savedEnv, k'⟩, by simp [Lang.CEK.step?, hbeq], Or.inl (by simp), ?_⟩
            simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ↓reduceIte,
              hbranch, hn0, Lang.encodeControl]
            exact ⟨hthen, hsaved, hk'⟩
        · exact Or.inl (HasLane1Collision.of_two (hu3PairMem hactU3) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
      · exact Or.inl (HasLane1Collision.of_two (hu2PairMem hactU2) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
    · exact Or.inl (HasLane1Collision.of_two (hkPairMem hactU1) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | unop op k' =>
    have htag : cont.tag.eval env = Tag.unopCont := by simpa [Lang.encodeCont] using hcontTag
    have h0 : p1.isOutermost.eval env = 0 := by simp [hisOutermost, htag, tag_ne_of_toNat_ne]
    have h1' : p1.isArgCont.eval env = 0 := by simp [hisArgCont, htag, tag_ne_of_toNat_ne]
    have h2' : p1.isFuncCont.eval env = 0 := by simp [hisFuncCont, htag, tag_ne_of_toNat_ne]
    have h3 : p1.isLetCont.eval env = 0 := by simp [hisLetCont, htag, tag_ne_of_toNat_ne]
    have h4 : p1.isIfCont.eval env = 0 := by simp [hisIfCont, htag, tag_ne_of_toNat_ne]
    have h5 : p1.isUnopCont.eval env = 1 := by simp [hisUnopCont, htag]
    have h6 : p1.isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, htag, tag_ne_of_toNat_ne]
    have h7 : p1.isBinop2Cont.eval env = 0 := by simp [hisBinop2Cont, htag, tag_ne_of_toNat_ne]
    have hk : p1.knownCont.eval env = 1 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    have hactU1 : p1.activeUnconsCont.eval env = 1 := by simp [hactiveUnconsCont, hact, hk, h0]
    have hact1 : o.activeUnop.eval env = 1 := by simp [hactiveUnop, hact, h5]
    have hp1 := hkPair hactU1
    rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hopEq, hk'⟩ | hcol
    · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]
      simp only [weightedSumStepOut_cons_zero]
      rw [weightedSumStepOut_cons_one _ _ (by simp)]
      rw [hact1, hopEq, hv] at hop1Post
      have hrel : StepOp1SoundRel qs op v
          (evalShape (In := Ptr) env o.op1Val) (o.op1Err.eval env) (o.secU64Hash.eval env) :=
        stepOp1_sound_of_ptrPost hop1Post
          (fun _ hq => hstQs _ (by simp [stateQueries, controlQueries, exprQueries, hq]))
      have finishOk : ∀ v' : Lang.Val, Lang.evalOp1 co op v = .ok v' →
          o.op1Err.eval env = 0 ∧ evalShape (In := Ptr) env o.op1Val = Lang.encodeVal v' →
          HasLane1Collision qs ∨
            ∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, .unop op k'⟩ = some st' ∧
              stepOutMatchesState
                (evalShape (In := StepOut) env ⟨o.op1Val, envPtr, p1.k2, o.op1Err⟩) st' := by
        intro v' hop ⟨he0, hr⟩
        refine Or.inr ⟨⟨.expr (.val v'), sEnv, k'⟩, by simp [Lang.CEK.step?, hop], Or.inl he0, ?_⟩
        simp only [evalShape_stepOut, he0, zero_ne_one, ↓reduceIte, Lang.encodeControl, Lang.encodeExpr]
        exact ⟨hr, henv, hk'⟩
      have finishErr : Lang.evalOp1 co op v = .typeError → o.op1Err.eval env = 1 →
          HasLane1Collision qs ∨
            ∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, .unop op k'⟩ = some st' ∧
              stepOutMatchesState
                (evalShape (In := StepOut) env ⟨o.op1Val, envPtr, p1.k2, o.op1Err⟩) st' := by
        intro hop he1
        refine Or.inr ⟨Lang.State.errorState, by simp [Lang.CEK.step?, hop], ?_⟩
        simp [stepOutMatchesState, he1, IsBool]
      cases op with
      | car =>
        apply liftSame
        cases v with
        | cons a d =>
          rcases hrel with hcol | hok
          · exact Or.inl hcol
          · exact finishOk a rfl hok
        | nil => exact finishOk .nil rfl hrel
        | _ => exact finishErr rfl hrel
      | cdr =>
        apply liftSame
        cases v with
        | cons a d =>
          rcases hrel with hcol | hok
          · exact Or.inl hcol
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
            have heqH : Lang.poseidonCommHash sec (evalShape (In := Ptr) env o.op1Val) =
                Lang.poseidonCommHash s' (Lang.encodeVal v') := hcomm.trans hvalid.symm
            rcases poseidonCommHash_eq_imp_eq_or_collision heqH with ⟨_, hp⟩ | hcol
            · exact finishOk v' (by simp [Lang.evalOp1, hco]) ⟨he0, hp⟩
            · exact Or.inl (HasLane1Collision.of_two hcommMem
                (horQs _ (by simp [oracleStepQueries, hco])) hcol)
          | none =>
            refine Or.inr (Or.inr ⟨he0, fun hPool => ?_⟩)
            have hu64B : (evalShape (In := Ptr) env o.op1Val).tag = Tag.u64 →
                (evalShape (In := Ptr) env o.op1Val).hash.toNat < 2 ^ 64 := by
              intro hu
              have hu' : o.op1Val.tag.eval env = Tag.u64 := hu
              simpa only [evalShape_stepOut, evalShape_ptr, hu', ↓reduceIte, hsec0, add_zero] using hPool
            have hwfP : Ptr.WellFormedVal (evalShape (In := Ptr) env o.op1Val) :=
              ⟨hvt, hnc, hu64B⟩
            rcases wellFormedVal_decodes_or_undecodedCompound hwfP with
              ⟨v', hwfV', hssV', hvEq⟩ | hundec
            · let co' := CommOracle.extendAt co d sec v'
              have hext : LurkProofs.Lang.OracleExtends co co' := CommOracle.extendAt_extends hco
              have hCoWF' : CommOracle.WellFormed co' :=
                CommOracle.extendAt_wellFormed hCoWF hwfV' hssV'
                  (by unfold Lang.commitHash; rw [hvEq]; exact hcomm)
              have hco' : co' d = some (sec, v') := by simp [co', CommOracle.extendAt]
              refine Or.inl ⟨co', ⟨.expr (.val v'), sEnv, k'⟩, hext, hCoWF',
                by simp [Lang.CEK.step?, Lang.evalOp1, hco'], Or.inl he0, ?_⟩
              simp only [evalShape_stepOut, he0, zero_ne_one, ↓reduceIte, Lang.encodeControl,
                Lang.encodeExpr]
              exact ⟨hvEq.symm, henv, hk'⟩
            · exact Or.inr ⟨hco, sec, evalShape (In := Ptr) env o.op1Val, hcomm, hwfP, hundec⟩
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
            · exact Or.inl (HasLane1Collision.of_two hcommMem
                (horQs _ (by simp [oracleStepQueries, hco])) hcol)
          | none =>
            refine Or.inr (Or.inr ⟨he0, fun hPool => ?_⟩)
            have hctrlTag : o.op1Val.tag.eval env = Tag.num := congrArg Ptr.tag hres
            have hu64B : payload.tag = Tag.u64 → payload.hash.toNat < 2 ^ 64 := by
              intro hu
              have hne : Tag.num ≠ Tag.u64 := by decide
              simpa only [evalShape_stepOut, evalShape_ptr, hctrlTag, hne, ↓reduceIte,
                hsecEq, hu, zero_add] using hPool
            have hwfP : Ptr.WellFormedVal payload := ⟨hvt, hnc, hu64B⟩
            rcases wellFormedVal_decodes_or_undecodedCompound hwfP with
              ⟨v', hwfV', hssV', hvEq⟩ | hundec
            · let co' := CommOracle.extendAt co d sec v'
              have hext : LurkProofs.Lang.OracleExtends co co' := CommOracle.extendAt_extends hco
              have hCoWF' : CommOracle.WellFormed co' :=
                CommOracle.extendAt_wellFormed hCoWF hwfV' hssV'
                  (by unfold Lang.commitHash; rw [hvEq]; exact hcomm)
              have hco' : co' d = some (sec, v') := by simp [co', CommOracle.extendAt]
              refine Or.inl ⟨co', ⟨.expr (.val (.num sec)), sEnv, k'⟩, hext, hCoWF',
                by simp [Lang.CEK.step?, Lang.evalOp1, hco'], Or.inl he0, ?_⟩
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
    · exact Or.inl (HasLane1Collision.of_two (hkPairMem hactU1) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | binop1 op a2 savedEnv k' =>
    apply liftSame
    have htag : cont.tag.eval env = Tag.binop1Cont := by simpa [Lang.encodeCont] using hcontTag
    have h0 : p1.isOutermost.eval env = 0 := by simp [hisOutermost, htag, tag_ne_of_toNat_ne]
    have h1' : p1.isArgCont.eval env = 0 := by simp [hisArgCont, htag, tag_ne_of_toNat_ne]
    have h2' : p1.isFuncCont.eval env = 0 := by simp [hisFuncCont, htag, tag_ne_of_toNat_ne]
    have h3 : p1.isLetCont.eval env = 0 := by simp [hisLetCont, htag, tag_ne_of_toNat_ne]
    have h4 : p1.isIfCont.eval env = 0 := by simp [hisIfCont, htag, tag_ne_of_toNat_ne]
    have h5 : p1.isUnopCont.eval env = 0 := by simp [hisUnopCont, htag, tag_ne_of_toNat_ne]
    have h6 : p1.isBinop1Cont.eval env = 1 := by simp [hisBinop1Cont, htag]
    have h7 : p1.isBinop2Cont.eval env = 0 := by simp [hisBinop2Cont, htag, tag_ne_of_toNat_ne]
    have hk : p1.knownCont.eval env = 1 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    have hactU1 : p1.activeUnconsCont.eval env = 1 := by simp [hactiveUnconsCont, hact, hk, h0]
    have hfc0 : p2.funcClosOrRec.eval env = 0 := by simp [hfuncClosOrRec, h2']
    have hactU2 : p2.activeU2.eval env = 1 := by simp [hactiveU2, hact, h1', h3, h4, h6, h7, hfc0]
    have hactU3 : p2.activeU3.eval env = 1 := by simp [hactiveU3, hact, h4, h6]
    have hp1 := hkPair hactU1
    rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hpOpA2, hpEnvK⟩ | hcol
    · have hp2 := hu2Pair hactU2
      have hp2h : p1.k1.hash.eval env = Lang.hashPair (op2Ptr op) (Lang.encodeExpr a2) := by
        simpa [Lang.mkPair] using congrArg Ptr.hash hpOpA2
      rw [hp2h] at hp2
      rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hopEq, ha2⟩ | hcol
      · have hp3 := hu3Pair hactU3
        have hu3h : p2.u3Target.hash.eval env = p1.k2.hash.eval env := by
          have := congrArg Ptr.hash hu3Target; simpa [h6] using this
        have hp3h : p2.u3Target.hash.eval env = Lang.hashPair (Lang.encodeEnv savedEnv) (Lang.encodeCont k') := by
          rw [hu3h]; simpa [Lang.mkPair] using congrArg Ptr.hash hpEnvK
        rw [hp3h] at hp3
        rcases hashPair_eq_imp_eq_or_collision hp3 with ⟨hsaved, hk'⟩ | hcol
        · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]
          simp only [weightedSumStepOut_cons_zero]
          rw [weightedSumStepOut_cons_one _ _ (by simp)]
          refine Or.inr ⟨⟨.expr a2, savedEnv, .binop2 op v k'⟩, rfl, Or.inl (by simp), ?_⟩
          simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ↓reduceIte,
            Lang.encodeControl, Lang.encodeCont, Lang.mkPair]
          refine ⟨ha2, hsaved, ?_⟩
          rw [evalShape_ptr]
          simp only [Lin.eval_const, hh2, hh2A, hh2B, hh1, hh1A, hh1B, h6, ↓reduceIte, hopEq, hv, hk']
        · exact Or.inl (HasLane1Collision.of_two (hu3PairMem hactU3) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
      · exact Or.inl (HasLane1Collision.of_two (hu2PairMem hactU2) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
    · exact Or.inl (HasLane1Collision.of_two (hkPairMem hactU1) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | binop2 op v1 k' =>
    apply liftSame
    have htag : cont.tag.eval env = Tag.binop2Cont := by simpa [Lang.encodeCont] using hcontTag
    have h0 : p1.isOutermost.eval env = 0 := by simp [hisOutermost, htag, tag_ne_of_toNat_ne]
    have h1' : p1.isArgCont.eval env = 0 := by simp [hisArgCont, htag, tag_ne_of_toNat_ne]
    have h2' : p1.isFuncCont.eval env = 0 := by simp [hisFuncCont, htag, tag_ne_of_toNat_ne]
    have h3 : p1.isLetCont.eval env = 0 := by simp [hisLetCont, htag, tag_ne_of_toNat_ne]
    have h4 : p1.isIfCont.eval env = 0 := by simp [hisIfCont, htag, tag_ne_of_toNat_ne]
    have h5 : p1.isUnopCont.eval env = 0 := by simp [hisUnopCont, htag, tag_ne_of_toNat_ne]
    have h6 : p1.isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, htag, tag_ne_of_toNat_ne]
    have h7 : p1.isBinop2Cont.eval env = 1 := by simp [hisBinop2Cont, htag]
    have hk : p1.knownCont.eval env = 1 := by simp [hknownCont, h0, h1', h2', h3, h4, h5, h6, h7]
    have hactU1 : p1.activeUnconsCont.eval env = 1 := by simp [hactiveUnconsCont, hact, hk, h0]
    have hfc0 : p2.funcClosOrRec.eval env = 0 := by simp [hfuncClosOrRec, h2']
    have hactU2 : p2.activeU2.eval env = 1 := by simp [hactiveU2, hact, h1', h3, h4, h6, h7, hfc0]
    have hact1 : o.activeB2.eval env = 1 := by simp [hactiveB2, hact, h7]
    have hp1 := hkPair hactU1
    rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hpOpV1, hk'⟩ | hcol
    · have hp2 := hu2Pair hactU2
      have hp2h : p1.k1.hash.eval env = Lang.hashPair (op2Ptr op) (Lang.encodeVal v1) := by
        simpa [Lang.mkPair] using congrArg Ptr.hash hpOpV1
      rw [hp2h] at hp2
      rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hopEq, hv1⟩ | hcol
      · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]
        simp only [weightedSumStepOut_cons_zero]
        rw [weightedSumStepOut_cons_one _ _ (by simp)]
        rw [hact1, hopEq, hv1, hv] at hop2Post
        have hop2Pre : stepOp2PtrPre (1, op2Ptr op, Lang.encodeVal v1, Lang.encodeVal v) :=
          ⟨IsBool.one, fun _ => ⟨encodeVal_u64_bound' v1, encodeVal_u64_bound' v⟩⟩
        have hrel := stepOp2_sound_of_ptrPost hwf.2.2.1 hwf.1 hss.2.2.1 hss.1 (hop2Post hop2Pre)
        cases hop : Lang.evalOp2 op v1 v with
        | ok v' =>
          rw [hop] at hrel
          rcases hrel with ⟨he0, hr⟩ | hcol
          · have he0' : o.op2Err.eval env = 0 := he0
            have hr' : evalShape (In := Ptr) env o.op2Val = Lang.encodeVal v' := hr
            refine Or.inr ⟨⟨.expr (.val v'), sEnv, k'⟩, by simp [Lang.CEK.step?, hop], Or.inl he0', ?_⟩
            simp only [evalShape_stepOut, he0', zero_ne_one, ↓reduceIte, Lang.encodeControl, Lang.encodeExpr]
            exact ⟨hr', henv, hk'⟩
          · exact Or.inl (hcol.mono fun q hq => hstQs _ <| by
              rcases List.mem_append.mp hq with hq1 | hq2
              · simp [stateQueries, contQueries, hq1]
              · simp [stateQueries, controlQueries, exprQueries, hq2])
        | error =>
          rw [hop] at hrel
          have he1 : o.op2Err.eval env = 1 := hrel
          refine Or.inr ⟨Lang.State.errorState, by simp [Lang.CEK.step?, hop], ?_⟩
          simp [stepOutMatchesState, he1, IsBool]
      · exact Or.inl (HasLane1Collision.of_two (hu2PairMem hactU2) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
    · exact Or.inl (HasLane1Collision.of_two (hkPairMem hactU1) (hstQs _ (by simp [stateQueries, contQueries])) hcol)

/-- Pure CEK resolution for `stepValCont` in `.complete` mode (`AUD-26`, `AUD-27`). -/
private theorem stepValCont_complete_resolve {proj : H → Store} {h : H} {env : Env VestaFp}
    {active : Lin VestaFp} {vPtr envPtr cont : Ptr (Lin VestaFp)}
    {p1 : ValContP1} {p2 : ValContP2} {o : ValContOps}
    (hp1E : p1.Eval env active cont) (hp1H : p1.Honest (proj h) env cont)
    (hp2E : p2.Eval env active vPtr p1) (hp2H : p2.Honest (proj h) env p1)
    (hoE : o.Eval env active p1) (hoC : o.Complete (proj h) env vPtr p1 p2)
    {funcRecClos h1 h2 fnNewEnvH : Lin VestaFp}
    {h1A0 h1A h1B0 h1B h2A h2B : Ptr (Lin VestaFp)}
    {out : StepOut (Lin VestaFp)}
    (hfuncRecClos : funcRecClos.eval env = if p1.isFuncCont.eval env = 1 ∧ p2.fnIsRecClos.eval env = 1 then 1 else 0)
    (hh1A0 : evalShape (In := Ptr) env h1A0 = if funcRecClos.eval env = 1 then evalShape (In := Ptr) env p1.k1 else evalShape (In := Ptr) env vPtr)
    (hh1A : evalShape (In := Ptr) env h1A = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env p2.u2A else evalShape (In := Ptr) env h1A0)
    (hh1B0 : evalShape (In := Ptr) env h1B0 = if p1.isArgCont.eval env = 1 then evalShape (In := Ptr) env p1.k2 else evalShape (In := Ptr) env p2.u2B)
    (hh1B : evalShape (In := Ptr) env h1B = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env vPtr else evalShape (In := Ptr) env h1B0)
    (hh1 : h1.eval env = Lang.hashPair (evalShape (In := Ptr) env h1A) (evalShape (In := Ptr) env h1B))
    (hh2A : evalShape (In := Ptr) env h2A = if p1.isBinop1Cont.eval env = 1 then ⟨Tag.pair, h1.eval env⟩ else evalShape (In := Ptr) env vPtr)
    (hh2B : evalShape (In := Ptr) env h2B = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env p2.u3B else ⟨Tag.envCons, h1.eval env⟩)
    (hh2 : h2.eval env = Lang.hashPair (evalShape (In := Ptr) env h2A) (evalShape (In := Ptr) env h2B))
    (hfnNewEnvH : fnNewEnvH.eval env = if p2.fnIsClos.eval env = 1 then h1.eval env else h2.eval env)
    (hsel : evalShape (In := StepOut) env out = weightedSumStepOut [
      (p1.isOutermost.eval env, evalShape (In := StepOut) env ⟨vPtr, envEmptyPtrLin, terminalPtrLin, 0⟩),
      (p1.isArgCont.eval env, evalShape (In := StepOut) env ⟨p2.u2A, p2.u2B, ⟨.const Tag.funcCont, h1⟩, 0⟩),
      (p1.isFuncCont.eval env, evalShape (In := StepOut) env ⟨p2.u2A, ⟨.const Tag.envCons, fnNewEnvH⟩, p1.k2, 1 - (p2.fnIsClos + p2.fnIsRecClos)⟩),
      (p1.isLetCont.eval env, evalShape (In := StepOut) env ⟨p2.u2A, ⟨.const Tag.envCons, h1⟩, p1.k2, 0⟩),
      (p1.isIfCont.eval env, evalShape (In := StepOut) env ⟨p2.branch, p2.u2B, p1.k2, 0⟩),
      (p1.isUnopCont.eval env, evalShape (In := StepOut) env ⟨o.op1Val, envPtr, p1.k2, o.op1Err⟩),
      (p1.isBinop1Cont.eval env, evalShape (In := StepOut) env ⟨p2.u2B, p2.u3A, ⟨.const Tag.binop2Cont, h2⟩, 0⟩),
      (p1.isBinop2Cont.eval env, evalShape (In := StepOut) env ⟨o.op2Val, envPtr, p1.k2, o.op2Err⟩),
      (1 - p1.knownCont.eval env, evalShape (In := StepOut) env errorStepOut)]) :
    StepValContCompletePost proj h env active vPtr envPtr cont (out, o.secU64Hash) := by
  obtain ⟨hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
    hisBinop1Cont, hisBinop2Cont, hknownCont, hactiveUnconsCont⟩ := hp1E
  obtain ⟨hfnIsClos, hfnIsRecClos, hfuncClosOrRec, hactiveU2, hactiveU3, hu3Target, hvIsNil, hbranch⟩ := hp2E
  obtain ⟨hactiveUnop, hactiveB2⟩ := hoE
  obtain ⟨hop1PtrPost, hop1Honest, hop2Pre, hop2Post⟩ := hoC
  refine ⟨fun hact0 => ?_, fun co v sEnv k hCoValid hact hstore => ?_⟩
  · have hactU0 : o.activeUnop.eval env = 0 := by simp [hactiveUnop, hact0]
    exact hop1PtrPost.2.1 hactU0
  · obtain ⟨hwfV, hssV, hwfK, hssK, hk_ne, hv, henv, hcont, hact1⟩ := hact
    have hvTag : vPtr.tag.eval env = (Lang.encodeVal v).tag := congrArg Ptr.tag hv
    have hcontTag : cont.tag.eval env = (Lang.encodeCont k).tag := congrArg Ptr.tag hcont
    have hcontHash : cont.hash.eval env = (Lang.encodeCont k).hash := congrArg Ptr.hash hcont
    have hnotUnopSec0 : cont.tag.eval env ≠ Tag.unopCont → o.secU64Hash.eval env = 0 := fun hne =>
      hop1PtrPost.2.1 (by simp [hactiveUnop, hisUnopCont, hne])
    have hfnErrB : IsBool (evalShape (In := StepOut) env
        ⟨p2.u2A, ⟨.const Tag.envCons, fnNewEnvH⟩, p1.k2, 1 - (p2.fnIsClos + p2.fnIsRecClos)⟩).isErr := by
      simp only [evalShape_stepOut, Lin.eval_sub, Lin.eval_add, Lin.eval_one, hfnIsClos, hfnIsRecClos]
      exact isBool_one_sub (isBool_closSum _)
    have hop1ErrB : IsBool (evalShape (In := StepOut) env ⟨o.op1Val, envPtr, p1.k2, o.op1Err⟩).isErr :=
      hop1PtrPost.1
    have hop2ErrB : IsBool (evalShape (In := StepOut) env ⟨o.op2Val, envPtr, p1.k2, o.op2Err⟩).isErr :=
      hop2Post.1
    dsimp only
    rw [evalShape_stepOut_single]
    cases k with
    | terminal => exact absurd rfl hk_ne.1
    | error => exact absurd rfl hk_ne.2
    | outermost =>
      have ht : cont.tag.eval env = Tag.outermost := by simpa [Lang.encodeCont, outermostPtr] using hcontTag
      have hsec0 : o.secU64Hash.eval env = 0 := hnotUnopSec0 (by rw [ht]; exact tag_ne_of_toNat_ne (by decide))
      have hsel' : evalShape (In := StepOut) env out =
          evalShape (In := StepOut) env ⟨vPtr, envEmptyPtrLin, terminalPtrLin, 0⟩ := by
        rw [hsel]
        simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
          hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne]
        exact weightedSumStepOut_cons_one _ _ (by simp)
      rw [hsel', hsec0]
      refine ⟨Or.inr ⟨⟨.expr (.val v), [], .terminal⟩, rfl, Or.inl (by simp [evalShape_stepOut]), ?_⟩,
        IsBool.zero, fun _ => ?_, by show (0 : VestaFp).toNat < 2 ^ 64; decide, fun h => absurd rfl h⟩
      · simp only [evalShape_stepOut, evalShape_envEmptyPtrLin, evalShape_terminalPtrLin,
          Lin.eval_zero, zero_ne_one, ↓reduceIte, Lang.encodeControl, Lang.encodeExpr,
          Lang.encodeEnv, Lang.encodeCont]
        exact ⟨hv, trivial, trivial⟩
      · simp only [evalShape_stepOut]; rw [hv]; exact (encodeVal_wellFormedVal v).2
    | lookup _ _ =>
      have ht : cont.tag.eval env = Tag.lookupCont := by simpa [Lang.encodeCont] using hcontTag
      have hsec0 : o.secU64Hash.eval env = 0 := hnotUnopSec0 (by rw [ht]; exact tag_ne_of_toNat_ne (by decide))
      have hsel' : evalShape (In := StepOut) env out = evalShape (In := StepOut) env errorStepOut := by
        rw [hsel]
        simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
          hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
        exact weightedSumStepOut_cons_one _ _ (by simp)
      rw [hsel', hsec0]
      refine ⟨Or.inr ⟨Lang.State.errorState, rfl, ?_⟩, IsBool.one, fun h => absurd h one_ne_zero,
        by show (0 : VestaFp).toNat < 2 ^ 64; decide, fun h => absurd rfl h⟩
      simp [stepOutMatchesState, errorStepOut, IsBool]
    | arg argE savedEnv k' =>
      have ht : cont.tag.eval env = Tag.argCont := by simpa [Lang.encodeCont] using hcontTag
      have hsec0 : o.secU64Hash.eval env = 0 := hnotUnopSec0 (by rw [ht]; exact tag_ne_of_toNat_ne (by decide))
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have hu2 : p2.activeU2.eval env = 1 := by
        simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
          hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have h1' : p1.isArgCont.eval env = 1 := by simp [hisArgCont, ht]
      have h2' : p1.isFuncCont.eval env = 0 := by simp [hisFuncCont, ht, tag_ne_of_toNat_ne]
      have h6 : p1.isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, ht, tag_ne_of_toNat_ne]
      have hfr0 : funcRecClos.eval env = 0 := by simp [hfuncRecClos, h2']
      obtain ⟨hp1, hk'⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : p1.k1.hash.eval env = Lang.hashPair (Lang.encodeExpr argE) (Lang.encodeEnv savedEnv) :=
        congrArg Ptr.hash hp1
      obtain ⟨harg, hsaved⟩ := hp2H.1 _ _ hu2 (by rw [hp1h]; exact hstore.2)
      have hsel' : evalShape (In := StepOut) env out =
          evalShape (In := StepOut) env ⟨p2.u2A, p2.u2B, ⟨.const Tag.funcCont, h1⟩, 0⟩ := by
        rw [hsel]
        simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
          hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
        exact weightedSumStepOut_cons_one _ _ (by simp)
      rw [hsel', hsec0]
      refine ⟨Or.inr ⟨⟨.expr argE, savedEnv, .func v k'⟩, rfl, Or.inl (by simp [evalShape_stepOut]), ?_⟩,
        IsBool.zero, fun _ => ?_, by show (0 : VestaFp).toNat < 2 ^ 64; decide, fun h => absurd rfl h⟩
      · simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ↓reduceIte,
          Lang.encodeControl, Lang.encodeCont]
        refine ⟨harg, hsaved, ?_⟩
        rw [evalShape_ptr]
        simp only [Lin.eval_const, hh1, hh1A, hh1A0, hh1B, hh1B0, hfr0, h1', h6, zero_ne_one,
          ↓reduceIte, hv, hk']
      · simp only [evalShape_stepOut]; rw [harg]; exact encodeControl_wellFormedCanon (.expr argE)
    | func fnVal k' =>
      have ht : cont.tag.eval env = Tag.funcCont := by simpa [Lang.encodeCont] using hcontTag
      have hsec0 : o.secU64Hash.eval env = 0 := hnotUnopSec0 (by rw [ht]; exact tag_ne_of_toNat_ne (by decide))
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have h1' : p1.isArgCont.eval env = 0 := by simp [hisArgCont, ht, tag_ne_of_toNat_ne]
      have h2' : p1.isFuncCont.eval env = 1 := by simp [hisFuncCont, ht]
      have h6 : p1.isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, ht, tag_ne_of_toNat_ne]
      obtain ⟨hfnEq, hk'⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hft : p1.k1.tag.eval env = (Lang.encodeVal fnVal).tag := congrArg Ptr.tag hfnEq
      have hfh : p1.k1.hash.eval env = (Lang.encodeVal fnVal).hash := congrArg Ptr.hash hfnEq
      have hsel' : evalShape (In := StepOut) env out =
          evalShape (In := StepOut) env
            ⟨p2.u2A, ⟨.const Tag.envCons, fnNewEnvH⟩, p1.k2, 1 - (p2.fnIsClos + p2.fnIsRecClos)⟩ := by
        rw [hsel]
        simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
          hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
        exact weightedSumStepOut_cons_one _ _ (by simp)
      rw [hsel', hsec0]
      refine ⟨Or.inr ?_, hfnErrB, fun herr0 => ?_, by show (0 : VestaFp).toNat < 2 ^ 64; decide, fun h => absurd rfl h⟩
      · cases fnVal with
        | closure body cEnv =>
          have hc1 : p2.fnIsClos.eval env = 1 := by simp [hfnIsClos, hft, Lang.encodeVal]
          have hr0 : p2.fnIsRecClos.eval env = 0 := by simp [hfnIsRecClos, hft, Lang.encodeVal, tag_closure_ne_recClosure]
          have hu2 : p2.activeU2.eval env = 1 := by
            simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
              hisIfCont, hisBinop1Cont, hisBinop2Cont, hfnIsClos, hfnIsRecClos, ht, hft,
              Lang.encodeVal, tag_ne_of_toNat_ne]
          have hfr0 : funcRecClos.eval env = 0 := by simp [hfuncRecClos, hr0]
          obtain ⟨hbody, hcenv⟩ := hp2H.1 _ _ hu2 (by rw [hfh]; exact hstore.2.1 body cEnv rfl)
          refine ⟨⟨.expr body, v :: cEnv, k'⟩, rfl, by simp [evalShape_stepOut, hc1, hr0, IsBool], ?_⟩
          simp only [evalShape_stepOut, Lin.eval_sub, Lin.eval_add, Lin.eval_one,
            hc1, hr0, add_zero, sub_self, zero_ne_one, ↓reduceIte,
            Lang.encodeControl, Lang.encodeEnv]
          refine ⟨hbody, ?_, hk'⟩
          rw [evalShape_ptr]
          simp only [Lin.eval_const, hfnNewEnvH, hc1, ↓reduceIte, hh1, hh1A, hh1A0, hh1B, hh1B0,
            hfr0, h1', h6, zero_ne_one, hv, hcenv]
        | recClosure fnBody cEnv =>
          have hc0 : p2.fnIsClos.eval env = 0 := by simp [hfnIsClos, hft, Lang.encodeVal, tag_closure_ne_recClosure.symm]
          have hr1 : p2.fnIsRecClos.eval env = 1 := by simp [hfnIsRecClos, hft, Lang.encodeVal]
          have hu2 : p2.activeU2.eval env = 1 := by
            simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
              hisIfCont, hisBinop1Cont, hisBinop2Cont, hfnIsClos, hfnIsRecClos, ht, hft,
              Lang.encodeVal, tag_ne_of_toNat_ne, tag_closure_ne_recClosure.symm]
          have hfr1 : funcRecClos.eval env = 1 := by simp [hfuncRecClos, h2', hr1]
          obtain ⟨hbody, hrenv⟩ := hp2H.1 _ _ hu2 (by rw [hfh]; exact hstore.2.2 fnBody cEnv rfl)
          refine ⟨⟨.expr fnBody, v :: .recClosure fnBody cEnv :: cEnv, k'⟩, rfl,
            by simp [evalShape_stepOut, hc0, hr1, IsBool], ?_⟩
          simp only [evalShape_stepOut, Lin.eval_sub, Lin.eval_add, Lin.eval_one,
            hc0, hr1, zero_add, sub_self, zero_ne_one, ↓reduceIte,
            Lang.encodeControl, Lang.encodeEnv]
          refine ⟨hbody, ?_, hk'⟩
          rw [evalShape_ptr]
          simp only [Lin.eval_const, hfnNewEnvH, hc0, zero_ne_one, ↓reduceIte, hh2, hh2A, hh2B,
            hh1, hh1A, hh1A0, hh1B, hh1B0, hfr1, h1', h6, hv, hfnEq, hrenv]
        | nil | cons _ _ | sym _ | num _ | u64 _ | comm _ =>
          have hc0 : p2.fnIsClos.eval env = 0 := by
            rw [hfnIsClos, hft]; simp [tag_ne_of_toNat_ne, Lang.encodeVal, nilPtr]
          have hr0 : p2.fnIsRecClos.eval env = 0 := by
            rw [hfnIsRecClos, hft]; simp [tag_ne_of_toNat_ne, Lang.encodeVal, nilPtr]
          refine ⟨Lang.State.errorState, rfl, ?_⟩
          simp [stepOutMatchesState, hc0, hr0, IsBool]
      · simp only [evalShape_stepOut, Lin.eval_sub, Lin.eval_add, Lin.eval_one] at herr0 ⊢
        cases fnVal with
        | closure body cEnv =>
          have hu2 : p2.activeU2.eval env = 1 := by
            simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
              hisIfCont, hisBinop1Cont, hisBinop2Cont, hfnIsClos, hfnIsRecClos, ht, hft,
              Lang.encodeVal, tag_ne_of_toNat_ne]
          obtain ⟨hbody, _⟩ := hp2H.1 _ _ hu2 (by rw [hfh]; exact hstore.2.1 body cEnv rfl)
          rw [hbody]; exact encodeControl_wellFormedCanon (.expr body)
        | recClosure fnBody cEnv =>
          have hu2 : p2.activeU2.eval env = 1 := by
            simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
              hisIfCont, hisBinop1Cont, hisBinop2Cont, hfnIsClos, hfnIsRecClos, ht, hft,
              Lang.encodeVal, tag_ne_of_toNat_ne, tag_closure_ne_recClosure.symm]
          obtain ⟨hbody, _⟩ := hp2H.1 _ _ hu2 (by rw [hfh]; exact hstore.2.2 fnBody cEnv rfl)
          rw [hbody]; exact encodeControl_wellFormedCanon (.expr fnBody)
        | nil | cons _ _ | sym _ | num _ | u64 _ | comm _ =>
          have hnc : p1.k1.tag.eval env ≠ Tag.closure := by
            rw [hft]; simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne]
          have hnr : p1.k1.tag.eval env ≠ Tag.recClosure := by
            rw [hft]; simp [Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne]
          simp [hfnIsClos, hfnIsRecClos, hnc, hnr] at herr0
    | let_ body savedEnv k' =>
      have ht : cont.tag.eval env = Tag.letCont := by simpa [Lang.encodeCont] using hcontTag
      have hsec0 : o.secU64Hash.eval env = 0 := hnotUnopSec0 (by rw [ht]; exact tag_ne_of_toNat_ne (by decide))
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have hu2 : p2.activeU2.eval env = 1 := by
        simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
          hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have h1' : p1.isArgCont.eval env = 0 := by simp [hisArgCont, ht, tag_ne_of_toNat_ne]
      have h2' : p1.isFuncCont.eval env = 0 := by simp [hisFuncCont, ht, tag_ne_of_toNat_ne]
      have h6 : p1.isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, ht, tag_ne_of_toNat_ne]
      have hfr0 : funcRecClos.eval env = 0 := by simp [hfuncRecClos, h2']
      obtain ⟨hp1, hk'⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : p1.k1.hash.eval env = Lang.hashPair (Lang.encodeExpr body) (Lang.encodeEnv savedEnv) :=
        congrArg Ptr.hash hp1
      obtain ⟨hbody, hsaved⟩ := hp2H.1 _ _ hu2 (by rw [hp1h]; exact hstore.2)
      have hsel' : evalShape (In := StepOut) env out =
          evalShape (In := StepOut) env ⟨p2.u2A, ⟨.const Tag.envCons, h1⟩, p1.k2, 0⟩ := by
        rw [hsel]
        simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
          hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
        exact weightedSumStepOut_cons_one _ _ (by simp)
      rw [hsel', hsec0]
      refine ⟨Or.inr ⟨⟨.expr body, v :: savedEnv, k'⟩, rfl, Or.inl (by simp [evalShape_stepOut]), ?_⟩,
        IsBool.zero, fun _ => ?_, by show (0 : VestaFp).toNat < 2 ^ 64; decide, fun h => absurd rfl h⟩
      · simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ↓reduceIte,
          Lang.encodeControl, Lang.encodeEnv]
        refine ⟨hbody, ?_, hk'⟩
        rw [evalShape_ptr]
        simp only [Lin.eval_const, hh1, hh1A, hh1A0, hh1B, hh1B0, hfr0, h1', h6, zero_ne_one,
          ↓reduceIte, hv, hsaved]
      · simp only [evalShape_stepOut]; rw [hbody]; exact encodeControl_wellFormedCanon (.expr body)
    | if_ t e savedEnv k' =>
      have ht : cont.tag.eval env = Tag.ifCont := by simpa [Lang.encodeCont] using hcontTag
      have hsec0 : o.secU64Hash.eval env = 0 := hnotUnopSec0 (by rw [ht]; exact tag_ne_of_toNat_ne (by decide))
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have hu2 : p2.activeU2.eval env = 1 := by
        simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
          hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have hu3 : p2.activeU3.eval env = 1 := by
        simp [hactiveU3, hact1, hisIfCont, hisBinop1Cont, ht, tag_ne_of_toNat_ne]
      obtain ⟨hp1, hk'⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : p1.k1.hash.eval env =
          Lang.hashPair (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e)) (Lang.encodeEnv savedEnv) :=
        congrArg Ptr.hash hp1
      obtain ⟨hp2, hsaved⟩ := hp2H.1 _ _ hu2 (by rw [hp1h]; exact hstore.2.1)
      have hb10 : p1.isBinop1Cont.eval env = 0 := by simp [hisBinop1Cont, ht, tag_ne_of_toNat_ne]
      have hu3h : p2.u3Target.hash.eval env = Lang.hashPair (Lang.encodeExpr t) (Lang.encodeExpr e) := by
        have := congrArg Ptr.hash hu3Target
        rw [evalShape_ptr] at this
        simp only [hb10, zero_ne_one, ↓reduceIte] at this
        rw [this]; exact congrArg Ptr.hash hp2
      obtain ⟨htE, heE⟩ := hp2H.2 _ _ hu3 (by rw [hu3h]; exact hstore.2.2)
      have hsel' : evalShape (In := StepOut) env out =
          evalShape (In := StepOut) env ⟨p2.branch, p2.u2B, p1.k2, 0⟩ := by
        rw [hsel]
        simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
          hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
        exact weightedSumStepOut_cons_one _ _ (by simp)
      rw [hsel', hsec0]
      refine ⟨Or.inr ?_, IsBool.zero, fun _ => ?_, by show (0 : VestaFp).toNat < 2 ^ 64; decide, fun h => absurd rfl h⟩
      · by_cases hvnil : v = .nil
        · subst hvnil
          have hn1 : p2.vIsNil.eval env = 1 := by simp [hvIsNil, hvTag, Lang.encodeVal, nilPtr]
          refine ⟨⟨.expr e, savedEnv, k'⟩, by simp [Lang.CEK.step?], Or.inl (by simp [evalShape_stepOut]), ?_⟩
          simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ↓reduceIte, Lang.encodeControl]
          rw [hbranch, hn1]
          exact ⟨by simpa using heE, hsaved, hk'⟩
        · have htagNe : (Lang.encodeVal v).tag ≠ Tag.nil := fun h => hvnil ((val_tag_eq_nil_iff v).mp h)
          have hn0 : p2.vIsNil.eval env = 0 := by simp [hvIsNil, hvTag, htagNe]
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
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      obtain ⟨hopEq, hk'⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hactU : o.activeUnop.eval env = 1 := by simp [hactiveUnop, hact1, hisUnopCont, ht]
      have hsel' : evalShape (In := StepOut) env out =
          evalShape (In := StepOut) env ⟨o.op1Val, envPtr, p1.k2, o.op1Err⟩ := by
        rw [hsel]
        simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
          hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
        exact weightedSumStepOut_cons_one _ _ (by simp)
      rw [hsel']
      obtain ⟨hop1Eval, hop1SecBound⟩ := hop1Honest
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
            have he1 : o.op1Err.eval env = 1 := heval
            refine ⟨Lang.State.errorState, by simp [Lang.CEK.step?, hmatch], ?_⟩
            simp [stepOutMatchesState, he1, IsBool]
          | some rs =>
            obtain ⟨v', hopOk, hptrEq⟩ := hmatch
            have he0 : o.op1Err.eval env = 0 := heval.1
            have hr : evalShape (In := Ptr) env o.op1Val = Lang.encodeVal v' := heval.2.trans hptrEq
            refine ⟨⟨.expr (.val v'), sEnv, k'⟩, by simp [Lang.CEK.step?, hopOk],
              Or.inl (by simpa [evalShape_stepOut] using he0), ?_⟩
            simp only [evalShape_stepOut, he0, zero_ne_one, ↓reduceIte, Lang.encodeControl,
              Lang.encodeExpr]
            exact ⟨hr, henv, hk'⟩
      · simp only [evalShape_stepOut] at herr0 ⊢
        have heval := hop1Eval hactU
        cases hres : evalPtrOp1 (proj h) (evalShape (In := Ptr) env p1.k1) (evalShape (In := Ptr) env vPtr) with
        | error e => rw [hres] at heval; exact False.elim heval
        | ok opt =>
          cases opt with
          | none =>
            rw [hres] at heval
            exact absurd (herr0.symm.trans heval) zero_ne_one
          | some rs =>
            rw [hres] at heval
            have hptrEq : evalShape (In := Ptr) env o.op1Val = rs.1 := heval.2
            rw [hptrEq]
            exact evalPtrOp1_res_wellFormedCanon (proj h) _ _ rs.1 rs.2
              (by rw [hv]; exact encodeVal_wellFormedVal v) hres
    | binop1 op a2 savedEnv k' =>
      have ht : cont.tag.eval env = Tag.binop1Cont := by simpa [Lang.encodeCont] using hcontTag
      have hsec0 : o.secU64Hash.eval env = 0 := hnotUnopSec0 (by rw [ht]; exact tag_ne_of_toNat_ne (by decide))
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have hu2 : p2.activeU2.eval env = 1 := by
        simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
          hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have hu3 : p2.activeU3.eval env = 1 := by
        simp [hactiveU3, hact1, hisIfCont, hisBinop1Cont, ht, tag_ne_of_toNat_ne]
      have h6 : p1.isBinop1Cont.eval env = 1 := by simp [hisBinop1Cont, ht]
      obtain ⟨hp1, hp2k⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : p1.k1.hash.eval env = Lang.hashPair (op2Ptr op) (Lang.encodeExpr a2) :=
        congrArg Ptr.hash hp1
      obtain ⟨hopEq, ha2⟩ := hp2H.1 _ _ hu2 (by rw [hp1h]; exact hstore.2.1)
      have hu3h : p2.u3Target.hash.eval env = Lang.hashPair (Lang.encodeEnv savedEnv) (Lang.encodeCont k') := by
        have := congrArg Ptr.hash hu3Target
        rw [evalShape_ptr] at this
        simp only [h6, ↓reduceIte] at this
        rw [this]; exact congrArg Ptr.hash hp2k
      obtain ⟨hsaved, hk'⟩ := hp2H.2 _ _ hu3 (by rw [hu3h]; exact hstore.2.2)
      have hsel' : evalShape (In := StepOut) env out =
          evalShape (In := StepOut) env ⟨p2.u2B, p2.u3A, ⟨.const Tag.binop2Cont, h2⟩, 0⟩ := by
        rw [hsel]
        simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
          hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
        exact weightedSumStepOut_cons_one _ _ (by simp)
      rw [hsel', hsec0]
      refine ⟨Or.inr ⟨⟨.expr a2, savedEnv, .binop2 op v k'⟩, rfl, Or.inl (by simp [evalShape_stepOut]), ?_⟩,
        IsBool.zero, fun _ => ?_, by show (0 : VestaFp).toNat < 2 ^ 64; decide, fun h => absurd rfl h⟩
      · simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ↓reduceIte,
          Lang.encodeControl, Lang.encodeCont, Lang.mkPair]
        refine ⟨ha2, hsaved, ?_⟩
        rw [evalShape_ptr]
        simp only [Lin.eval_const, hh2, hh2A, hh2B, hh1, hh1A, hh1B, h6, ↓reduceIte, hopEq, hv, hk']
      · simp only [evalShape_stepOut]; rw [ha2]; exact encodeControl_wellFormedCanon (.expr a2)
    | binop2 op v1 k' =>
      have ht : cont.tag.eval env = Tag.binop2Cont := by simpa [Lang.encodeCont] using hcontTag
      have hsec0 : o.secU64Hash.eval env = 0 := hnotUnopSec0 (by rw [ht]; exact tag_ne_of_toNat_ne (by decide))
      have hu1 : p1.activeUnconsCont.eval env = 1 := by
        simp [hactiveUnconsCont, hact1, hknownCont, hisOutermost, hisArgCont, hisFuncCont,
          hisLetCont, hisIfCont, hisUnopCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      have hu2 : p2.activeU2.eval env = 1 := by
        simp [hactiveU2, hact1, hfuncClosOrRec, hisArgCont, hisFuncCont, hisLetCont,
          hisIfCont, hisBinop1Cont, hisBinop2Cont, ht, tag_ne_of_toNat_ne]
      obtain ⟨hp1, hk'⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h : p1.k1.hash.eval env = Lang.hashPair (op2Ptr op) (Lang.encodeVal v1) :=
        congrArg Ptr.hash hp1
      obtain ⟨hopEq, hv1⟩ := hp2H.1 _ _ hu2 (by rw [hp1h]; exact hstore.2)
      have hactB2 : o.activeB2.eval env = 1 := by simp [hactiveB2, hact1, hisBinop2Cont, ht]
      have hsel' : evalShape (In := StepOut) env out =
          evalShape (In := StepOut) env ⟨o.op2Val, envPtr, p1.k2, o.op2Err⟩ := by
        rw [hsel]
        simp [hisOutermost, hisArgCont, hisFuncCont, hisLetCont, hisIfCont, hisUnopCont,
          hisBinop1Cont, hisBinop2Cont, hknownCont, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
        exact weightedSumStepOut_cons_one _ _ (by simp)
      rw [hsel', hsec0]
      refine ⟨?_, hop2ErrB, fun herr0 => ?_, by show (0 : VestaFp).toNat < 2 ^ 64; decide, fun h => absurd rfl h⟩
      · by_cases hNoEq : op = .eq → v1 ≠ v → Lang.encodeVal v1 ≠ Lang.encodeVal v
        · right
          have hop2Post' : stepOp2PtrPost (1, op2Ptr op, Lang.encodeVal v1, Lang.encodeVal v)
              (evalShape (In := Ptr) env o.op2Val, o.op2Err.eval env) := by
            rw [hactB2, hopEq, hv1, hv] at hop2Post
            exact hop2Post
          have hrel := stepOp2_sound_of_ptrPost_exact hNoEq hop2Post'
          cases hop : Lang.evalOp2 op v1 v with
          | ok v' =>
            rw [hop] at hrel
            have he0 : o.op2Err.eval env = 0 := hrel.1
            have hr : evalShape (In := Ptr) env o.op2Val = Lang.encodeVal v' := hrel.2
            refine ⟨⟨.expr (.val v'), sEnv, k'⟩, by simp [Lang.CEK.step?, hop], Or.inl he0, ?_⟩
            simp only [evalShape_stepOut, he0, zero_ne_one, ↓reduceIte, Lang.encodeControl, Lang.encodeExpr]
            exact ⟨hr, henv, hk'⟩
          | error =>
            rw [hop] at hrel
            refine ⟨Lang.State.errorState, by simp [Lang.CEK.step?, hop], ?_⟩
            have he1 : o.op2Err.eval env = 1 := hrel
            exact ⟨Or.inr he1, by simp [evalShape_stepOut, he1]⟩
        · left
          push Not at hNoEq
          obtain ⟨rfl, hne, henc⟩ := hNoEq
          rcases encodeVal_eq_imp_eq_or_collision hwfK.1 hwfV hssK.1 hssV henc with rfl | hcol
          · exact absurd rfl hne
          · simpa [eqStepQueries, hne] using hcol
      · simp only [evalShape_stepOut] at herr0 ⊢
        rw [hactB2] at hop2Pre hop2Post
        have hpair : (evalShape (In := Ptr) env o.op2Val, o.op2Err.eval env) =
            (evalShape (In := Ptr) env o.op2Val, 0) := Prod.ext rfl herr0
        rw [hpair] at hop2Post
        exact stepOp2PtrPost_wellFormedCanon hop2Pre hop2Post

private theorem stepValContTail2_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (vPtr envPtr cont : Ptr (Lin VestaFp))
    (p1 : ValContP1) (p2 : ValContP2) (o : ValContOps) (t1 : ValContT1)
    (post : (StepOut (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepValContTail2 (H := H) vPtr envPtr p1 p2 o t1)
      (fun mode n =>
        (match mode with
          | .sound env qs =>
              p1.Eval env active cont ∧ p1.Sound env qs cont ∧
              p2.Eval env active vPtr p1 ∧ p2.Sound env qs p1 ∧
              o.Eval env active p1 ∧ o.Sound env qs vPtr p1 p2 ∧
              t1.Eval env vPtr p1 p2
          | .complete h env =>
              p1.Eval env active cont ∧ p1.Honest (proj h) env cont ∧
              p2.Eval env active vPtr p1 ∧ p2.Honest (proj h) env p1 ∧
              o.Eval env active p1 ∧ o.Complete (proj h) env vPtr p1 p2 ∧
              t1.Eval env vPtr p1 p2
          | .causal b =>
              AllWires.all (T := Ptr) (Lin.wfBelow b n) vPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧
              p1.Wf b n ∧ p2.Wf b n ∧ o.Wf b n ∧ t1.Wf b n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs => StepValContSoundPost env qs active vPtr envPtr cont out
            | .complete h env => StepValContCompletePost proj h env active vPtr envPtr cont out
            | .causal b => AllWires.all (T := Both StepOut Single) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold stepValContTail2
  sym =>
    vcgen
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (try (apply hcont_in _ _ (by omega))
           try dsimp only [outermostOut]
           try dsimp only [argOut]
           try dsimp only [funcOut]
           try dsimp only [letOut]
           try dsimp only [ifOut]
           try dsimp only [unopOut]
           try dsimp only [b1Out]
           try dsimp only [b2Out]
           try dsimp only [isOtherCont]
           try simp only [ValContP1.Wf, ValContP2.Wf, ValContOps.Wf, ValContT1.Wf,
             List.mem_cons, List.mem_nil_iff, or_false] at *
           try dsimp only [AllWires.all] at *
           first
           | (intro _ hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (dsimp only [AllWires.all]; destruct_wf; solve_wfBelow_atom))
           | (destruct_wf; solve_wfBelow_atom))
        | (have hS := (by assumption : p1.Eval _ active cont ∧ p1.Sound _ _ cont ∧ _)
           obtain ⟨hp1E, hp1S, hp2E, hp2S, hoE, hoS, ht1E⟩ := hS
           first
           | exact isBool_of_ite hp1E.2.2.2.2.2.2.1
           | exact isBool_of_ite hp2E.1
           | exact valCont_cases_sum_one (H := H) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1E.2.2.2.2.2.2.2.2.1
           | (apply hcont_in _ _ (by omega)
              have hh2H := (by assumption : h2.eval _ = _ ∧ _)
              exact stepValCont_sound_resolve hp1E hp1S hp2E hp2S hoE hoS
                ht1E.1 ht1E.2.1 ht1E.2.2.1 ht1E.2.2.2.1 ht1E.2.2.2.2.1 ht1E.2.2.2.2.2
                (by simpa [evalShape_ptr, Lin.eval_const] using (by assumption : evalShape (In := Ptr) _ h2A = _))
                (by simpa [evalShape_ptr, Lin.eval_const] using (by assumption : evalShape (In := Ptr) _ h2B = _))
                (by simpa [evalShape_ptr] using hh2H.1)
                (by assumption)
                (by simpa [evalShape_stepOut, evalShape_listOf_stepOutCase, isOtherCont,
                  Lin.eval_sub, Lin.eval_one] using (by assumption : evalShape (In := StepOut) _ out = _))))
        | (have hC := (by assumption : p1.Eval _ active cont ∧ p1.Honest (proj _) _ cont ∧ _)
           obtain ⟨hp1E, hp1H, hp2E, hp2H, hoE, hoC, ht1E⟩ := hC
           first
           | exact ⟨isBool_of_ite hp1E.2.2.2.2.2.2.1, trivial⟩
           | exact isBool_of_ite hp2E.1
           | exact ⟨valCont_cases_sum_one (H := H) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1E.2.2.2.2.2.2.2.2.1, trivial⟩
           | (apply hcont_in _ _ (by omega)
              exact stepValCont_complete_resolve hp1E hp1H hp2E hp2H hoE hoC
                ht1E.1 ht1E.2.1 ht1E.2.2.1 ht1E.2.2.2.1 ht1E.2.2.2.2.1 ht1E.2.2.2.2.2
                (by simpa [evalShape_ptr, Lin.eval_const] using (by assumption : evalShape (In := Ptr) _ h2A = _))
                (by simpa [evalShape_ptr, Lin.eval_const] using (by assumption : evalShape (In := Ptr) _ h2B = _))
                (by simpa [evalShape_ptr] using (by assumption : h2.eval _ = _))
                (by assumption)
                (by simpa [evalShape_stepOut, evalShape_listOf_stepOutCase, isOtherCont,
                  Lin.eval_sub, Lin.eval_one] using (by assumption : evalShape (In := StepOut) _ out = _))))

private theorem stepValContTail1_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (vPtr envPtr cont : Ptr (Lin VestaFp))
    (p1 : ValContP1) (p2 : ValContP2) (o : ValContOps)
    (post : (StepOut (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepValContTail1 (H := H) vPtr envPtr p1 p2 o)
      (fun mode n =>
        (match mode with
          | .sound env qs =>
              p1.Eval env active cont ∧ p1.Sound env qs cont ∧
              p2.Eval env active vPtr p1 ∧ p2.Sound env qs p1 ∧
              o.Eval env active p1 ∧ o.Sound env qs vPtr p1 p2
          | .complete h env =>
              p1.Eval env active cont ∧ p1.Honest (proj h) env cont ∧
              p2.Eval env active vPtr p1 ∧ p2.Honest (proj h) env p1 ∧
              o.Eval env active p1 ∧ o.Complete (proj h) env vPtr p1 p2
          | .causal b =>
              AllWires.all (T := Ptr) (Lin.wfBelow b n) vPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧
              p1.Wf b n ∧ p2.Wf b n ∧ o.Wf b n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs => StepValContSoundPost env qs active vPtr envPtr cont out
            | .complete h env => StepValContCompletePost proj h env active vPtr envPtr cont out
            | .causal b => AllWires.all (T := Both StepOut Single) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold stepValContTail1
  sym =>
    vcgen [stepValContTail2_vmTriple proj active vPtr envPtr cont p1 p2 o]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (apply hcont_in _ _ (by omega); assumption)
        | (try simp only [ValContP1.Wf, ValContP2.Wf, ValContOps.Wf, ValContT1.Wf] at *
           try dsimp only [AllWires.all] at *
           destruct_wf; solve_wfBelow_atom)
        | (have hS := (by assumption : p1.Eval _ active cont ∧ p1.Sound _ _ cont ∧ _)
           obtain ⟨hp1E, hp1S, hp2E, hp2S, hoE, hoS⟩ := hS
           first
           | exact ⟨isBool_of_ite hp1E.2.2.1, isBool_of_ite hp2E.2.1⟩
           | exact isBool_of_ite (by assumption : funcRecClos.eval _ = _)
           | exact isBool_of_ite hp1E.2.2.2.2.2.2.1
           | exact isBool_of_ite hp1E.2.1
           | (have hh1H := (by assumption : h1.eval _ = _ ∧ _)
              exact ⟨hp1E, hp1S, hp2E, hp2S, hoE, hoS,
                by assumption,
                by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ h1A0 = _),
                by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ h1A = _),
                by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ h1B0 = _),
                by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ h1B = _),
                by simpa [evalShape_ptr] using hh1H.1⟩))
        | (have hC := (by assumption : p1.Eval _ active cont ∧ p1.Honest (proj _) _ cont ∧ _)
           obtain ⟨hp1E, hp1H, hp2E, hp2H, hoE, hoC⟩ := hC
           first
           | exact ⟨⟨isBool_of_ite hp1E.2.2.1, isBool_of_ite hp2E.2.1⟩, trivial⟩
           | exact ⟨isBool_of_ite (by assumption : funcRecClos.eval _ = _), trivial⟩
           | exact ⟨isBool_of_ite hp1E.2.2.2.2.2.2.1, trivial⟩
           | exact ⟨isBool_of_ite hp1E.2.1, trivial⟩
           | exact ⟨hp1E, hp1H, hp2E, hp2H, hoE, hoC,
               by assumption,
               by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ h1A0 = _),
               by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ h1A = _),
               by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ h1B0 = _),
               by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ h1B = _),
               by simpa [evalShape_ptr] using (by assumption : h1.eval _ = _)⟩)

private theorem stepValContOps_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (vPtr envPtr cont : Ptr (Lin VestaFp)) (p1 : ValContP1) (p2 : ValContP2)
    (post : (StepOut (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepValContOps proj active vPtr envPtr p1 p2)
      (fun mode n =>
        (match mode with
          | .sound env qs =>
              IsBool (active.eval env) ∧
              p1.Eval env active cont ∧ p1.Sound env qs cont ∧
              p2.Eval env active vPtr p1 ∧ p2.Sound env qs p1
          | .complete h env =>
              StepValContCompletePre proj h env active vPtr envPtr cont ∧
              p1.Eval env active cont ∧ p1.Honest (proj h) env cont ∧
              p2.Eval env active vPtr p1 ∧ p2.Honest (proj h) env p1
          | .causal b =>
              active.wfBelow b n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) vPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧
              p1.Wf b n ∧ p2.Wf b n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs => StepValContSoundPost env qs active vPtr envPtr cont out
            | .complete h env => StepValContCompletePost proj h env active vPtr envPtr cont out
            | .causal b => AllWires.all (T := Both StepOut Single) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold stepValContOps
  sym =>
    vcgen [stepOp2_vmTriple_cond, stepValContTail1_vmTriple proj active vPtr envPtr cont p1 p2]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (apply hcont_in _ _ (by omega); assumption)
        | (try simp only [ValContP1.Wf, ValContP2.Wf, ValContOps.Wf] at *
           try dsimp only [AllWires.all] at *
           destruct_wf; solve_wfBelow_atom)
        | (have hS := (by assumption : IsBool (active.eval _) ∧ p1.Eval _ active cont ∧ p1.Sound _ _ cont ∧ _)
           obtain ⟨hactB, hp1E, hp1S, hp2E, hp2S⟩ := hS
           first
           | exact ⟨hactB, isBool_of_ite hp1E.2.2.2.2.2.1⟩
           | exact isBool_of_ite (by assumption : activeUnop.eval _ = _)
           | exact ⟨hactB, isBool_of_ite hp1E.2.2.2.2.2.2.2.1⟩
           | exact ⟨hp1E, hp1S, hp2E, hp2S, ⟨by assumption, by assumption⟩,
               by assumption, by assumption⟩)
        | (have hC := (by assumption : StepValContCompletePre proj _ _ active vPtr envPtr cont ∧ _)
           obtain ⟨hpre, hp1E, hp1H, hp2E, hp2H⟩ := hC
           have hactB := stepValContCompletePre_isBool hpre
           first
           | exact ⟨⟨hactB, isBool_of_ite hp1E.2.2.2.2.2.1⟩, trivial⟩
           | exact ⟨isBool_of_ite (by assumption : activeUnop.eval _ = _),
               valCont_op1_adv hpre hp1E hp1H (by assumption)⟩
           | exact ⟨⟨hactB, isBool_of_ite hp1E.2.2.2.2.2.2.2.1⟩, trivial⟩
           | exact valCont_op2_pre hpre hp1E hp1H hp2E hp2H (by assumption)
           | (have hop1C := (by assumption : stepOp1PtrPost _ _ ∧ stepOp1HonestPost _ _ _ _ _)
              have hactU := (by assumption : activeUnop.eval _ = _)
              have hop1Adv := valCont_op1_adv hpre hp1E hp1H hactU
              have hop1Done := stepOp1_complete_of_post (isBool_of_ite hactU) hop1C.1
                (by simpa [stepOp1PtrAdvice] using hop1Adv) hop1C.2
              exact ⟨hp1E, hp1H, hp2E, hp2H, ⟨hactU, by assumption⟩,
                hop1C.1, ⟨hop1Done.2, hop1Done.1⟩,
                valCont_op2_pre hpre hp1E hp1H hp2E hp2H (by assumption),
                by assumption⟩))

private theorem stepValContP2b_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (vPtr envPtr cont : Ptr (Lin VestaFp)) (p1 : ValContP1) (p2a : ValContP2a)
    (post : (StepOut (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepValContP2b proj active vPtr envPtr p1 p2a)
      (fun mode n =>
        (match mode with
          | .sound env qs =>
              IsBool (active.eval env) ∧
              p1.Eval env active cont ∧ p1.Sound env qs cont ∧
              p2a.Eval env active p1 ∧ p2a.Sound env qs p1
          | .complete h env =>
              StepValContCompletePre proj h env active vPtr envPtr cont ∧
              p1.Eval env active cont ∧ p1.Honest (proj h) env cont ∧
              p2a.Eval env active p1 ∧ p2a.Honest (proj h) env p1
          | .causal b =>
              active.wfBelow b n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) vPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧
              p1.Wf b n ∧ p2a.Wf b n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs => StepValContSoundPost env qs active vPtr envPtr cont out
            | .complete h env => StepValContCompletePost proj h env active vPtr envPtr cont out
            | .causal b => AllWires.all (T := Both StepOut Single) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold stepValContP2b
  sym =>
    vcgen [stepValContOps_vmTriple proj active vPtr envPtr cont p1]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (apply hcont_in _ _ (by omega); assumption)
        | (try simp only [ValContP1.Wf, ValContP2a.Wf, ValContP2.Wf] at *
           try dsimp only [AllWires.all] at *
           destruct_wf; solve_wfBelow_atom)
        | (have hS := (by assumption : IsBool (active.eval _) ∧ p1.Eval _ active cont ∧ p1.Sound _ _ cont ∧ _)
           obtain ⟨hactB, hp1E, hp1S, hp2aE, hp2aS⟩ := hS
           first
           | (refine ⟨hactB, ?_⟩
              simp only [Lin.eval_add, hp1E.2.2.2.2.1, hp1E.2.2.2.2.2.2.1]
              exact isBool_valCont_if_or_b1 _)
           | exact isBool_of_ite hp1E.2.2.2.2.2.2.1
           | exact isBool_of_ite (by assumption : vIsNil.eval _ = _)
           | (have hU3 := (by assumption : (activeU3.eval _ = 1 → _) ∧ _)
              exact ⟨hactB, hp1E, hp1S,
                ⟨hp2aE.1, hp2aE.2.1, hp2aE.2.2.1, hp2aE.2.2.2,
                 by simpa [Lin.eval_add] using (by assumption : activeU3.eval _ = _),
                 by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ u3Target = _),
                 by simpa [Lin.eval_const] using (by assumption : vIsNil.eval _ = _),
                 by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ branch = _)⟩,
                ⟨hp2aS.1, hp2aS.2,
                 by simpa [evalShape_ptr] using hU3.1,
                 fun _ => by simpa [evalShape_ptr] using hU3.2⟩⟩))
        | (have hC := (by assumption : StepValContCompletePre proj _ _ active vPtr envPtr cont ∧ _)
           obtain ⟨hpre, hp1E, hp1H, hp2aE, hp2aH⟩ := hC
           have hactB := stepValContCompletePre_isBool hpre
           first
           | (refine ⟨⟨hactB, ?_⟩, trivial⟩
              simp only [Lin.eval_add, hp1E.2.2.2.2.1, hp1E.2.2.2.2.2.2.1]
              exact isBool_valCont_if_or_b1 _)
           | exact ⟨isBool_of_ite hp1E.2.2.2.2.2.2.1, trivial⟩
           | exact valCont_u3_adv hpre hp1E hp1H
               hp2aE.2.2.1 hp2aE.2.2.2 hp2aH
               (by simpa [Lin.eval_add] using (by assumption : activeU3.eval _ = _))
               (by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ u3Target = _))
           | exact ⟨isBool_of_ite (by assumption : vIsNil.eval _ = _), trivial⟩
           | (have hU3 := (by assumption : (activeU3.eval _ = 1 → _) ∧ _)
              exact ⟨hpre, hp1E, hp1H,
                ⟨hp2aE.1, hp2aE.2.1, hp2aE.2.2.1, hp2aE.2.2.2,
                 by simpa [Lin.eval_add] using (by assumption : activeU3.eval _ = _),
                 by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ u3Target = _),
                 by simpa [Lin.eval_const] using (by assumption : vIsNil.eval _ = _),
                 by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ branch = _)⟩,
                ⟨hp2aH, fun a b h1 hget => by simpa [evalShape_ptr] using hU3.2 a b h1 hget⟩⟩))

private theorem stepValContP2a_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (vPtr envPtr cont : Ptr (Lin VestaFp)) (p1 : ValContP1)
    (post : (StepOut (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepValContP2a proj active vPtr envPtr p1)
      (fun mode n =>
        (match mode with
          | .sound env qs =>
              IsBool (active.eval env) ∧ p1.Eval env active cont ∧ p1.Sound env qs cont
          | .complete h env =>
              StepValContCompletePre proj h env active vPtr envPtr cont ∧
              p1.Eval env active cont ∧ p1.Honest (proj h) env cont
          | .causal b =>
              active.wfBelow b n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) vPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧
              p1.Wf b n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs => StepValContSoundPost env qs active vPtr envPtr cont out
            | .complete h env => StepValContCompletePost proj h env active vPtr envPtr cont out
            | .causal b => AllWires.all (T := Both StepOut Single) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold stepValContP2a
  sym =>
    vcgen [stepValContP2b_vmTriple proj active vPtr envPtr cont p1]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (apply hcont_in _ _ (by omega); assumption)
        | (try dsimp only [pairK1Sel]
           try simp only [ValContP1.Wf] at *
           try dsimp only [AllWires.all] at *
           destruct_wf; solve_wfBelow_atom)
        | (have hS := (by assumption : IsBool (active.eval _) ∧ p1.Eval _ active cont ∧ p1.Sound _ _ cont)
           obtain ⟨hactB, hp1E, hp1S⟩ := hS
           first
           | (have hC1 := (by assumption : fnIsClos.eval _ = _)
              have hC2 := (by assumption : fnIsRecClos.eval _ = _)
              exact ⟨isBool_of_ite hp1E.2.2.1, valCont_closSum_isBool hC1 hC2⟩)
           | (have hC1 := (by assumption : fnIsClos.eval _ = _)
              have hC2 := (by assumption : fnIsRecClos.eval _ = _)
              have hFC := (by assumption : funcClosOrRec.eval _ = _)
              dsimp only [pairK1Sel]
              exact ⟨hactB, valCont_pairK1_isBool hp1E hC1 hC2 hFC⟩)
           | (have hU2 := (by assumption : (activeU2.eval _ = 1 → _) ∧ _)
              exact ⟨hactB, hp1E, hp1S,
                ⟨by simpa only [Lin.eval_const] using (by assumption : fnIsClos.eval _ = _),
                 by simpa only [Lin.eval_const] using (by assumption : fnIsRecClos.eval _ = _),
                 by simpa only [Lin.eval_add] using (by assumption : funcClosOrRec.eval _ = _),
                 by simpa only [pairK1Sel, Lin.eval_add] using (by assumption : activeU2.eval _ = _)⟩,
                ⟨by simpa only [evalShape_ptr] using hU2.1,
                 fun _ => by simpa only [evalShape_ptr] using hU2.2⟩⟩))
        | (have hC := (by assumption : StepValContCompletePre proj _ _ active vPtr envPtr cont ∧ _)
           obtain ⟨hpre, hp1E, hp1H⟩ := hC
           have hactB := stepValContCompletePre_isBool hpre
           first
           | (have hC1 := (by assumption : fnIsClos.eval _ = _)
              have hC2 := (by assumption : fnIsRecClos.eval _ = _)
              exact ⟨⟨isBool_of_ite hp1E.2.2.1, valCont_closSum_isBool hC1 hC2⟩, trivial⟩)
           | (have hC1 := (by assumption : fnIsClos.eval _ = _)
              have hC2 := (by assumption : fnIsRecClos.eval _ = _)
              have hFC := (by assumption : funcClosOrRec.eval _ = _)
              dsimp only [pairK1Sel]
              exact ⟨⟨hactB, valCont_pairK1_isBool hp1E hC1 hC2 hFC⟩, trivial⟩)
           | exact valCont_u2_adv hpre hp1E hp1H
               (by simpa only [Lin.eval_const] using (by assumption : fnIsClos.eval _ = _))
               (by simpa only [Lin.eval_const] using (by assumption : fnIsRecClos.eval _ = _))
               (by simpa only [Lin.eval_add] using (by assumption : funcClosOrRec.eval _ = _))
               (by simpa only [pairK1Sel, Lin.eval_add] using (by assumption : activeU2.eval _ = _))
           | (have hU2 := (by assumption : (activeU2.eval _ = 1 → _) ∧ _)
              exact ⟨hpre, hp1E, hp1H,
                ⟨by simpa only [Lin.eval_const] using (by assumption : fnIsClos.eval _ = _),
                 by simpa only [Lin.eval_const] using (by assumption : fnIsRecClos.eval _ = _),
                 by simpa only [Lin.eval_add] using (by assumption : funcClosOrRec.eval _ = _),
                 by simpa only [pairK1Sel, Lin.eval_add] using (by assumption : activeU2.eval _ = _)⟩,
                fun a b h1 hget => by simpa only [evalShape_ptr] using hU2.2 a b h1 hget⟩))

private theorem stepValContP1_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (vPtr envPtr cont : Ptr (Lin VestaFp))
    (post : (StepOut (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepValContP1 proj active vPtr envPtr cont)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (active.eval env)
          | .complete h env => StepValContCompletePre proj h env active vPtr envPtr cont
          | .causal b =>
              active.wfBelow b n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) vPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) cont) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs => StepValContSoundPost env qs active vPtr envPtr cont out
            | .complete h env => StepValContCompletePost proj h env active vPtr envPtr cont out
            | .causal b => AllWires.all (T := Both StepOut Single) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold stepValContP1
  sym =>
    vcgen [stepValContP2a_vmTriple proj active vPtr envPtr cont]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (apply hcont_in _ _ (by omega); assumption)
        | (try simp only [ValContP1.Wf] at *
           try dsimp only [AllWires.all] at *
           destruct_wf; solve_wfBelow_atom)
        | (have hk := (by assumption : knownCont.eval _ = _)
           have h0 := (by assumption : isOutermost.eval _ = _)
           have h1 := (by assumption : isArgCont.eval _ = _)
           have h2 := (by assumption : isFuncCont.eval _ = _)
           have h3 := (by assumption : isLetCont.eval _ = _)
           have h4 := (by assumption : isIfCont.eval _ = _)
           have h5 := (by assumption : isUnopCont.eval _ = _)
           have h6 := (by assumption : isBinop1Cont.eval _ = _)
           have h7 := (by assumption : isBinop2Cont.eval _ = _)
           have hsubB := valCont_known_sub_outer_isBool hk h0 h1 h2 h3 h4 h5 h6 h7
           first
           | exact ⟨(by assumption : IsBool (active.eval _)), hsubB⟩
           | exact ⟨⟨stepValContCompletePre_isBool (by assumption), hsubB⟩, trivial⟩
           | exact valCont_u1_adv (by assumption)
               (eq_ite_const h0) (eq_ite_const h1) (eq_ite_const h2) (eq_ite_const h3)
               (eq_ite_const h4) (eq_ite_const h5) (eq_ite_const h6) (eq_ite_const h7)
               (by simpa only [Lin.eval_add] using hk)
               (eq_ite_and (by assumption : activeUnconsCont.eval _ = _) rfl (Lin.eval_sub _ _ _))
           | (have hActB := (by assumption : IsBool (active.eval _))
              have hU1 := (by assumption : (activeUnconsCont.eval _ = 1 → _) ∧ _)
              exact ⟨hActB,
                ⟨eq_ite_const h0, eq_ite_const h1, eq_ite_const h2, eq_ite_const h3,
                 eq_ite_const h4, eq_ite_const h5, eq_ite_const h6, eq_ite_const h7,
                 by simpa only [Lin.eval_add] using hk,
                 eq_ite_and (by assumption : activeUnconsCont.eval _ = _) rfl (Lin.eval_sub _ _ _)⟩,
                ⟨by simpa only [evalShape_ptr] using hU1.1,
                 fun _ => by simpa only [evalShape_ptr] using hU1.2⟩⟩)
           | (have hPreC := (by assumption : StepValContCompletePre proj _ _ active vPtr envPtr cont)
              have hU1 := (by assumption : (activeUnconsCont.eval _ = 1 → _) ∧ _)
              exact ⟨hPreC,
                ⟨eq_ite_const h0, eq_ite_const h1, eq_ite_const h2, eq_ite_const h3,
                 eq_ite_const h4, eq_ite_const h5, eq_ite_const h6, eq_ite_const h7,
                 by simpa only [Lin.eval_add] using hk,
                 eq_ite_and (by assumption : activeUnconsCont.eval _ = _) rfl (Lin.eval_sub _ _ _)⟩,
                fun a b h1' hget => by simpa only [evalShape_ptr] using hU1.2 a b h1' hget⟩))

namespace VMWP

/-- Single-pass 4-mode `VMMode` specification of `stepValCont` (`AUD-26`, `AUD-27`):
simultaneously proves query-logged soundness, inactive + active completeness, first-order
causality, and `.pub`-free relocation causality. -/
@[scoped spec] theorem stepValCont_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (vPtr envPtr cont : Ptr (Lin VestaFp))
    (post : (StepOut (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepValCont proj active vPtr envPtr cont)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (active.eval env)
          | .complete h env => StepValContCompletePre proj h env active vPtr envPtr cont
          | .causal b =>
              active.wfBelow b n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) vPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b n) cont) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs => StepValContSoundPost env qs active vPtr envPtr cont out
            | .complete h env => StepValContCompletePost proj h env active vPtr envPtr cont out
            | .causal b => AllWires.all (T := Both StepOut Single) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  rw [stepValCont_eq_split]
  sym =>
    vcgen [stepValContP1_vmTriple proj active vPtr envPtr cont]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        first
        | exact hA.1
        | (apply hA.2 _ _ (by omega); assumption)

end VMWP

/-- Soundness of `stepValCont` without `CommOracleCoversStep` (`AUD-26`, `AUD-27`). -/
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
  have ht := (VMWP.stepValCont_vmTriple proj active vPtr envPtr cont
    (fun out mode _ => match mode with
      | .sound env' qs' => StepValContSoundPost env' qs' active vPtr envPtr cont out
      | _ => True) Std.WP.EStackEnd.mk).1 (.sound env qs) n
  rw [VMWP.wp_vm_eq] at ht
  have hpost := ht ⟨Or.inr hact, fun _ _ _ hp => hp⟩ hc (fun _ hq => List.mem_append_right _ hq)
  exact hpost co hCoWF st v hctrl_v hwf hss hcont_ne hv henv hcont hact
    (fun _ hq => List.mem_append_left _ (List.mem_append_left _ hq))
    (fun _ hq => List.mem_append_left _ (List.mem_append_right _ hq))

/-- Inactive-branch completeness of `stepValCont`: whenever `active = 0`, an honest witness ALWAYS
satisfies all constraints AND sets `secU64Hash = 0`, for arbitrary inputs and any `h : H`. -/
theorem stepValCont_complete_inactive (proj : H → Store) (n : Nat) (h : H) (env : Env VestaFp)
    (active : Lin VestaFp) (vPtr envPtr cont : Ptr (Lin VestaFp))
    (hact0 : active.eval env = 0)
    (hh : Honest h env n ((stepValCont proj active vPtr envPtr cont).ops n)) :
    ConstraintsHold env ((stepValCont proj active vPtr envPtr cont).ops n) ∧
      ((stepValCont proj active vPtr envPtr cont).output n).2.eval env = 0 := by
  have ht := (VMWP.stepValCont_vmTriple proj active vPtr envPtr cont
    (fun out mode _ => match mode with
      | .complete h' env' => StepValContCompletePost proj h' env' active vPtr envPtr cont out
      | _ => True) Std.WP.EStackEnd.mk).1 (.complete h env) n
  rw [VMWP.wp_vm_eq] at ht
  obtain ⟨hc, hpost⟩ := ht ⟨Or.inl hact0, fun _ _ _ hp => hp⟩ hh
  exact ⟨hc, hpost.1 hact0⟩

/-- Active-branch completeness of `stepValCont` (`AUD-26`, `AUD-27`). -/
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
  have hactPre : StepValContActivePre env active vPtr envPtr cont v sEnv k :=
    ⟨hwfV, hssV, hwfK, hssK, hk_ne, hv, henv, hcont, hact1⟩
  have ht := (VMWP.stepValCont_vmTriple proj active vPtr envPtr cont
    (fun out mode _ => match mode with
      | .complete h' env' => StepValContCompletePost proj h' env' active vPtr envPtr cont out
      | _ => True) Std.WP.EStackEnd.mk).1 (.complete h env) n
  rw [VMWP.wp_vm_eq] at ht
  obtain ⟨hc, hpost⟩ := ht ⟨Or.inr ⟨co, v, sEnv, k, hCoValid, hactPre, hstore⟩, fun _ _ _ hp => hp⟩ hh
  exact ⟨hc, hpost.2 co v sEnv k hCoValid hactPre hstore⟩

/-- Witness causality (`GadgetCausal`) for `stepValCont proj`. -/
theorem stepValCont_causal (proj : H → Store) :
    GadgetCausal (F := VestaFp) (H := H)
      (In := Quad Single Ptr Ptr Ptr) (Out := Both StepOut Single)
      (fun inp => stepValCont proj inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) := by
  intro n ⟨active, vPtr, envPtr, cont⟩ hinp
  have ht := (VMWP.stepValCont_vmTriple proj active vPtr envPtr cont
    (fun out mode m => match mode with
      | .causal b => AllWires.all (T := Both StepOut Single) (Lin.wfBelow b m) out
      | _ => True) Std.WP.EStackEnd.mk).1 (.causal false) n
  rw [VMWP.wp_vm_eq] at ht
  obtain ⟨hc, hout⟩ := ht ⟨⟨⟨trivial, hinp.1⟩,
    ⟨⟨trivial, hinp.2.1.1⟩, ⟨trivial, hinp.2.1.2⟩⟩,
    ⟨⟨trivial, hinp.2.2.1.1⟩, ⟨trivial, hinp.2.2.1.2⟩⟩,
    ⟨⟨trivial, hinp.2.2.2.1⟩, ⟨trivial, hinp.2.2.2.2⟩⟩⟩, fun _ _ _ hp => hp⟩
  exact ⟨hc, LawfulShape.all_wfBelow_false_iff.mp hout⟩

end StepValCont

/-! ## Section 3: Top-Level `lurkStepBody` Verification -/

section LurkStepBody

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

private theorem evalShape_listOf_both_stepOut_cons (env : Env VestaFp)
    (p : Lin VestaFp × StepOut (Lin VestaFp)) (ps : List (Lin VestaFp × StepOut (Lin VestaFp))) :
    evalShape (In := ListOf (Both Single StepOut)) env (p :: ps) =
      (p.1.eval env, evalShape (In := StepOut) env p.2) ::
        evalShape (In := ListOf (Both Single StepOut)) env ps := rfl

private theorem evalShape_listOf_both_stepOut_nil (env : Env VestaFp) :
    evalShape (In := ListOf (Both Single StepOut)) env [] = [] := rfl


/-! ### Single-Pass `VMMode` `vcgen` Verification of `lurkStepBody` -/

/-- Conditional `.sound`-mode wrapper for `selectPtr_vmSpec`: defers `IsBool (cond.eval env)`
into an implication in the `.sound` postcondition so `lurkStepTail` can handle collision/error
cases cleanly. -/
private theorem selectPtr_vmSpec_cond {H : Type}
    (cond : Lin VestaFp) (a b : Ptr (Lin VestaFp))
    (post : Ptr (Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (Lurk.VM.selectPtr (H := H) cond a b)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete _ env => IsBool (cond.eval env)
          | .causal b' =>
              cond.wfBelow b' n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) a ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) b) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ =>
                IsBool (cond.eval env) →
                evalShape (In := Ptr) env out =
                  if cond.eval env = 1 then evalShape (In := Ptr) env a else evalShape (In := Ptr) env b
            | .complete _ env =>
                evalShape (In := Ptr) env out =
                  if cond.eval env = 1 then evalShape (In := Ptr) env a else evalShape (In := Ptr) env b
            | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' m) out) →
          post out mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound env qs =>
    intro hc hqs
    by_cases hb : IsBool (cond.eval env)
    · exact (VMWP.selectPtr_vmSpec cond a b post eposts).1 (.sound env qs) n
        ⟨hb, fun out m hle hp => hcont out m hle (fun _ => hp)⟩ hc hqs
    · exact hcont _ _ (Nat.le_add_right _ _) (fun h => absurd h hb)
  | complete h env =>
    exact (VMWP.selectPtr_vmSpec cond a b post eposts).1 (.complete h env) n ⟨⟨hpre, trivial⟩, hcont⟩
  | causal b' =>
    exact (VMWP.selectPtr_vmSpec cond a b post eposts).1 (.causal b') n ⟨hpre, hcont⟩

/-- `VMMode` spec for `toBits 64` using `toBits_relocVerified_canonical`. -/
private theorem toBits64_vmSpec {H : Type} (x : Lin VestaFp)
    (post : Vector (Lin VestaFp) 64 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (toBits (F := VestaFp) (H := H) 64 x)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete _ env => (x.eval env).toNat < 2 ^ 64
          | .causal b' => x.wfBelow b' n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env => (x.eval env).toNat < 2 ^ 64
            | .causal b' => AllWires.all (T := Vec 64) (Lin.wfBelow b' m) out) →
          post out mode m)
      post eposts := by
  have h := VMWP.relocVerified_vmSpec (toBits_relocVerified_canonical (F := VestaFp) (H := H) 64 vestaFp_mod_ge_64) x post eposts
  constructor
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound env qs =>
    exact h.1 (.sound env qs) n
      ⟨trivial, fun out m hle hp => hcont out m hle (by simpa [toBitsCanonicalSpec, vestaFp_toNat_eq] using hp.2.1)⟩
  | complete adv env =>
    exact h.1 (.complete adv env) n
      ⟨⟨trivial, by simpa [toBitsCanonicalSpec, vestaFp_toNat_eq] using hpre⟩,
       fun out m hle hp => hcont out m hle (by simpa [toBitsCanonicalSpec, vestaFp_toNat_eq] using hp.2.1)⟩
  | causal b' =>
    exact h.1 (.causal b') n ⟨hpre, hcont⟩

/-- Sound-mode postcondition for `lurkStepBody` (`AUD-26`, `AUD-27`): proves BOTH
collision-free stutter uniqueness on `Tag.terminal`/`Tag.error` AND full semantic step soundness
with finite-query collision extraction. -/
def LurkStepSoundPost (env : Env VestaFp) (qs : List (Vector VestaFp 5))
    (zIn out : Vector (Lin VestaFp) 6) : Prop :=
  ((zIn[4].eval env = Tag.terminal ∨ zIn[4].eval env = Tag.error) →
    evalShape (In := Vec 6) env out = evalShape (In := Vec 6) env zIn) ∧
  ∀ (co : Lang.CommOracle), CommOracle.WellFormed co →
    ∀ (st : Lang.State), State.WellFormed st → State.ShortSyms st →
      evalShape (In := Vec 6) env zIn = Lang.encodeState st →
      QuerySub (stateQueries st) qs →
      QuerySub (oracleStepQueries co st) qs →
      HasLane1Collision qs ∨
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
          CommOracle.WellFormed co' ∧
          ∃ st' : Lang.State, State.WellFormed st' ∧ State.ShortSyms st' ∧
            Lang.CEK.step? co' st = some st' ∧
            evalShape (In := Vec 6) env out = Lang.encodeState st') ∨
        StepOpensOpaqueCompound co st

/-- Complete-mode precondition for `lurkStepBody`: `zIn` encodes a well-formed short-symbol state
`st` whose required store preimages are present (`StepStoreReady`). -/
def LurkStepCompletePre (proj : H → Store) (h : H) (env : Env VestaFp)
    (zIn : Vector (Lin VestaFp) 6) : Prop :=
  ∃ (co : Lang.CommOracle) (st : Lang.State),
    CommOracle.WellFormed co ∧ State.WellFormed st ∧ State.ShortSyms st ∧
    evalShape (In := Vec 6) env zIn = Lang.encodeState st ∧
    StepStoreReady (proj h) co st

/-- Complete-mode postcondition for `lurkStepBody` (`AUD-27`). -/
def LurkStepCompletePost (proj : H → Store) (h : H) (env : Env VestaFp)
    (zIn out : Vector (Lin VestaFp) 6) : Prop :=
  ∀ (co : Lang.CommOracle) (st : Lang.State),
    CommOracle.WellFormed co → State.WellFormed st → State.ShortSyms st →
    evalShape (In := Vec 6) env zIn = Lang.encodeState st →
    StepStoreReady (proj h) co st →
    HasLane1Collision (eqStepQueries st) ∨
      ∃ st' : Lang.State, State.WellFormed st' ∧ State.ShortSyms st' ∧
        Lang.CEK.step? co st = some st' ∧
        evalShape (In := Vec 6) env out = Lang.encodeState st'

private structure LurkStepT1 where
  isTerminal : Lin VestaFp
  isError    : Lin VestaFp
  cNil       : Lin VestaFp
  cCons      : Lin VestaFp
  cSym       : Lin VestaFp
  cNum       : Lin VestaFp
  cU64       : Lin VestaFp
  cComm      : Lin VestaFp
  cClos      : Lin VestaFp
  cRecClos   : Lin VestaFp
  ctrlIsVal  : Lin VestaFp

private def LurkStepT1.Wf (b : Bool) (m : Nat) (t : LurkStepT1) : Prop :=
  t.isTerminal.wfBelow b m ∧ t.isError.wfBelow b m ∧
  t.cNil.wfBelow b m ∧ t.cCons.wfBelow b m ∧ t.cSym.wfBelow b m ∧ t.cNum.wfBelow b m ∧
  t.cU64.wfBelow b m ∧ t.cComm.wfBelow b m ∧ t.cClos.wfBelow b m ∧ t.cRecClos.wfBelow b m ∧
  t.ctrlIsVal.wfBelow b m

private def LurkStepT1.Eval (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6) (t : LurkStepT1) : Prop :=
  t.isTerminal.eval env = (if zIn[4].eval env = Tag.terminal then 1 else 0) ∧
  t.isError.eval env = (if zIn[4].eval env = Tag.error then 1 else 0) ∧
  t.cNil.eval env = (if zIn[0].eval env = Tag.nil then 1 else 0) ∧
  t.cCons.eval env = (if zIn[0].eval env = Tag.cons then 1 else 0) ∧
  t.cSym.eval env = (if zIn[0].eval env = Tag.sym then 1 else 0) ∧
  t.cNum.eval env = (if zIn[0].eval env = Tag.num then 1 else 0) ∧
  t.cU64.eval env = (if zIn[0].eval env = Tag.u64 then 1 else 0) ∧
  t.cComm.eval env = (if zIn[0].eval env = Tag.comm then 1 else 0) ∧
  t.cClos.eval env = (if zIn[0].eval env = Tag.closure then 1 else 0) ∧
  t.cRecClos.eval env = (if zIn[0].eval env = Tag.recClosure then 1 else 0) ∧
  t.ctrlIsVal.eval env =
    t.cNil.eval env + t.cCons.eval env + t.cSym.eval env + t.cNum.eval env +
    t.cU64.eval env + t.cComm.eval env + t.cClos.eval env + t.cRecClos.eval env

private structure LurkStepT2 where
  ctrlIsVar    : Lin VestaFp
  ctrlIsLookup : Lin VestaFp
  ctrlIsLam    : Lin VestaFp
  ctrlIsLetrec : Lin VestaFp
  ctrlIsApp    : Lin VestaFp
  ctrlIsLet    : Lin VestaFp
  ctrlIsIf     : Lin VestaFp
  ctrlIsUnop   : Lin VestaFp
  ctrlIsBinop  : Lin VestaFp
  knownCtrl    : Lin VestaFp

private def LurkStepT2.Wf (b : Bool) (m : Nat) (t : LurkStepT2) : Prop :=
  t.ctrlIsVar.wfBelow b m ∧ t.ctrlIsLookup.wfBelow b m ∧ t.ctrlIsLam.wfBelow b m ∧
  t.ctrlIsLetrec.wfBelow b m ∧ t.ctrlIsApp.wfBelow b m ∧ t.ctrlIsLet.wfBelow b m ∧
  t.ctrlIsIf.wfBelow b m ∧ t.ctrlIsUnop.wfBelow b m ∧ t.ctrlIsBinop.wfBelow b m ∧
  t.knownCtrl.wfBelow b m

private def LurkStepT2.Eval (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6)
    (t1 : LurkStepT1) (t2 : LurkStepT2) : Prop :=
  t2.ctrlIsVar.eval env = (if zIn[0].eval env = Tag.var then 1 else 0) ∧
  t2.ctrlIsLookup.eval env = (if zIn[0].eval env = Tag.lookupCtrl then 1 else 0) ∧
  t2.ctrlIsLam.eval env = (if zIn[0].eval env = Tag.lam then 1 else 0) ∧
  t2.ctrlIsLetrec.eval env = (if zIn[0].eval env = Tag.letrec then 1 else 0) ∧
  t2.ctrlIsApp.eval env = (if zIn[0].eval env = Tag.app then 1 else 0) ∧
  t2.ctrlIsLet.eval env = (if zIn[0].eval env = Tag.let_ then 1 else 0) ∧
  t2.ctrlIsIf.eval env = (if zIn[0].eval env = Tag.ifExpr then 1 else 0) ∧
  t2.ctrlIsUnop.eval env = (if zIn[0].eval env = Tag.unopExpr then 1 else 0) ∧
  t2.ctrlIsBinop.eval env = (if zIn[0].eval env = Tag.binopExpr then 1 else 0) ∧
  t2.knownCtrl.eval env =
    t1.ctrlIsVal.eval env + t2.ctrlIsVar.eval env + t2.ctrlIsLookup.eval env +
    t2.ctrlIsLam.eval env + t2.ctrlIsLetrec.eval env + t2.ctrlIsApp.eval env +
    t2.ctrlIsLet.eval env + t2.ctrlIsIf.eval env + t2.ctrlIsUnop.eval env +
    t2.ctrlIsBinop.eval env

private structure LurkStepSels1 where
  selVal    : Lin VestaFp
  selVar    : Lin VestaFp
  selLookup : Lin VestaFp
  selLam    : Lin VestaFp
  selLetrec : Lin VestaFp
  selApp    : Lin VestaFp

private def LurkStepSels1.Wf (b : Bool) (m : Nat) (s : LurkStepSels1) : Prop :=
  s.selVal.wfBelow b m ∧ s.selVar.wfBelow b m ∧ s.selLookup.wfBelow b m ∧
  s.selLam.wfBelow b m ∧ s.selLetrec.wfBelow b m ∧ s.selApp.wfBelow b m

private def LurkStepSels1.Eval (env : Env VestaFp) (t1 : LurkStepT1) (t2 : LurkStepT2)
    (s : LurkStepSels1) : Prop :=
  let run := 1 - (t1.isTerminal.eval env + t1.isError.eval env)
  s.selVal.eval env = (if run = 1 ∧ t1.ctrlIsVal.eval env = 1 then 1 else 0) ∧
  s.selVar.eval env = (if run = 1 ∧ t2.ctrlIsVar.eval env = 1 then 1 else 0) ∧
  s.selLookup.eval env = (if run = 1 ∧ t2.ctrlIsLookup.eval env = 1 then 1 else 0) ∧
  s.selLam.eval env = (if run = 1 ∧ t2.ctrlIsLam.eval env = 1 then 1 else 0) ∧
  s.selLetrec.eval env = (if run = 1 ∧ t2.ctrlIsLetrec.eval env = 1 then 1 else 0) ∧
  s.selApp.eval env = (if run = 1 ∧ t2.ctrlIsApp.eval env = 1 then 1 else 0)

private structure LurkStepSels where
  selVal     : Lin VestaFp
  selVar     : Lin VestaFp
  selLookup  : Lin VestaFp
  selLam     : Lin VestaFp
  selLetrec  : Lin VestaFp
  selApp     : Lin VestaFp
  selLet     : Lin VestaFp
  selIf      : Lin VestaFp
  selUnop    : Lin VestaFp
  selBinop   : Lin VestaFp
  selUnknown : Lin VestaFp

private def LurkStepSels.Wf (b : Bool) (m : Nat) (s : LurkStepSels) : Prop :=
  s.selVal.wfBelow b m ∧ s.selVar.wfBelow b m ∧ s.selLookup.wfBelow b m ∧
  s.selLam.wfBelow b m ∧ s.selLetrec.wfBelow b m ∧ s.selApp.wfBelow b m ∧
  s.selLet.wfBelow b m ∧ s.selIf.wfBelow b m ∧ s.selUnop.wfBelow b m ∧
  s.selBinop.wfBelow b m ∧ s.selUnknown.wfBelow b m

private def LurkStepSels.Eval (env : Env VestaFp) (t1 : LurkStepT1) (t2 : LurkStepT2)
    (s : LurkStepSels) : Prop :=
  let run := 1 - (t1.isTerminal.eval env + t1.isError.eval env)
  s.selVal.eval env = (if run = 1 ∧ t1.ctrlIsVal.eval env = 1 then 1 else 0) ∧
  s.selVar.eval env = (if run = 1 ∧ t2.ctrlIsVar.eval env = 1 then 1 else 0) ∧
  s.selLookup.eval env = (if run = 1 ∧ t2.ctrlIsLookup.eval env = 1 then 1 else 0) ∧
  s.selLam.eval env = (if run = 1 ∧ t2.ctrlIsLam.eval env = 1 then 1 else 0) ∧
  s.selLetrec.eval env = (if run = 1 ∧ t2.ctrlIsLetrec.eval env = 1 then 1 else 0) ∧
  s.selApp.eval env = (if run = 1 ∧ t2.ctrlIsApp.eval env = 1 then 1 else 0) ∧
  s.selLet.eval env = (if run = 1 ∧ t2.ctrlIsLet.eval env = 1 then 1 else 0) ∧
  s.selIf.eval env = (if run = 1 ∧ t2.ctrlIsIf.eval env = 1 then 1 else 0) ∧
  s.selUnop.eval env = (if run = 1 ∧ t2.ctrlIsUnop.eval env = 1 then 1 else 0) ∧
  s.selBinop.eval env = (if run = 1 ∧ t2.ctrlIsBinop.eval env = 1 then 1 else 0) ∧
  s.selUnknown.eval env = (if run = 1 ∧ 1 - t2.knownCtrl.eval env = 1 then 1 else 0) ∧
  (t1.isTerminal.eval env + t1.isError.eval env) + s.selVal.eval env + s.selVar.eval env +
    s.selLookup.eval env + s.selLam.eval env + s.selLetrec.eval env + s.selApp.eval env +
    s.selLet.eval env + s.selIf.eval env + s.selUnop.eval env + s.selBinop.eval env +
    s.selUnknown.eval env = 1

private def LurkStepSubSound (env : Env VestaFp) (qs : List (Vector VestaFp 5))
    (zIn : Vector (Lin VestaFp) 6) (t1 : LurkStepT1) (_t2 : LurkStepT2) (_s : LurkStepSels)
    (chosen : StepOut (Lin VestaFp)) (secU64Hash : Lin VestaFp) : Prop :=
  ((zIn[4].eval env = Tag.terminal ∨ zIn[4].eval env = Tag.error) →
    evalShape (In := StepOut) env chosen =
      ⟨evalShape (In := Ptr) env ⟨zIn[0], zIn[1]⟩,
       evalShape (In := Ptr) env ⟨zIn[2], zIn[3]⟩,
       evalShape (In := Ptr) env ⟨zIn[4], zIn[5]⟩, 0⟩) ∧
  ∀ (co : Lang.CommOracle), CommOracle.WellFormed co →
    ∀ (st : Lang.State), State.WellFormed st → State.ShortSyms st →
      evalShape (In := Vec 6) env zIn = Lang.encodeState st →
      QuerySub (stateQueries st) qs →
      QuerySub (oracleStepQueries co st) qs →
      HasLane1Collision qs ∨
        (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
          Lang.CEK.step? co' st = some st' ∧
          stepOutMatchesState (evalShape (In := StepOut) env chosen) st') ∨
        ((1 - (t1.isTerminal.eval env + t1.isError.eval env) = 1) ∧
          chosen.isErr.eval env = 0 ∧
          (((if chosen.ctrl.tag.eval env = Tag.u64 then chosen.ctrl.hash.eval env else 0) +
              secU64Hash.eval env).toNat < 2 ^ 64 →
            (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
              Lang.CEK.step? co' st = some st' ∧
              stepOutMatchesState (evalShape (In := StepOut) env chosen) st') ∨
            StepOpensOpaqueCompound co st))

private def LurkStepSubComplete (proj : H → Store) (h : H) (env : Env VestaFp)
    (zIn : Vector (Lin VestaFp) 6) (t1 : LurkStepT1)
    (chosen : StepOut (Lin VestaFp)) (secU64Hash : Lin VestaFp) : Prop :=
  IsBool (chosen.isErr.eval env) ∧
  (1 - (t1.isTerminal.eval env + t1.isError.eval env) = 1 →
    chosen.isErr.eval env = 0 → Ptr.WellFormedCanon (evalShape (In := Ptr) env chosen.ctrl)) ∧
  (secU64Hash.eval env).toNat < 2 ^ 64 ∧
  (secU64Hash.eval env ≠ 0 →
    chosen.isErr.eval env = 0 ∧ chosen.ctrl.tag.eval env = Tag.num) ∧
  ∀ (co : Lang.CommOracle) (st : Lang.State),
    CommOracle.WellFormed co → State.WellFormed st → State.ShortSyms st →
    evalShape (In := Vec 6) env zIn = Lang.encodeState st →
    StepStoreReady (proj h) co st →
    HasLane1Collision (eqStepQueries st) ∨
      ∃ st', Lang.CEK.step? co st = some st' ∧
        stepOutMatchesState (evalShape (In := StepOut) env chosen) st'

private def lurkStepTail (_zIn : Vector (Lin VestaFp) 6)
    (t1 : LurkStepT1) (chosen : StepOut (Lin VestaFp)) (secU64Hash : Lin VestaFp) :
    Circuit VestaFp H (Vector (Lin VestaFp) 6) := do
  let isStutter := t1.isTerminal + t1.isError
  let isRunning := 1 - isStutter
  let outCtrl ← Lurk.VM.selectPtr chosen.isErr nilPtrLin chosen.ctrl
  let outEnv ← Lurk.VM.selectPtr chosen.isErr envEmptyPtrLin chosen.env
  let outCont ← Lurk.VM.selectPtr chosen.isErr errorContPtrLin chosen.cont
  condAssertNilCanon isRunning outCtrl
  let outU64Hash ← condU64HashGate isRunning Tag.u64 outCtrl
  let _ ← toBits 64 (outU64Hash + secU64Hash)
  pure #v[outCtrl.tag, outCtrl.hash, outEnv.tag, outEnv.hash, outCont.tag, outCont.hash]

private def lurkStepSub (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (t1 : LurkStepT1) (s : LurkStepSels) :
    Circuit VestaFp H (Vector (Lin VestaFp) 6) := do
  let ctrl : Ptr (Lin VestaFp) := ⟨zIn[0], zIn[1]⟩
  let env  : Ptr (Lin VestaFp) := ⟨zIn[2], zIn[3]⟩
  let cont : Ptr (Lin VestaFp) := ⟨zIn[4], zIn[5]⟩
  let isStutter := t1.isTerminal + t1.isError
  let stutterOut : StepOut (Lin VestaFp) := ⟨ctrl, env, cont, 0⟩
  let (valOut, secU64Hash) ← stepValCont proj s.selVal ctrl env cont
  let (varOut, lookupOut) ← stepVarLookup proj s.selVar s.selLookup ctrl env cont
  let comp ← stepCompoundExpr proj s.selLam s.selLetrec s.selApp s.selLet s.selIf s.selUnop s.selBinop
    ctrl env cont
  let chosen ← caseSelectOneHotStepOut [
    (isStutter, stutterOut),
    (s.selVal, valOut),
    (s.selVar, varOut),
    (s.selLookup, lookupOut),
    (s.selLam, comp.lam),
    (s.selLetrec, comp.letrec),
    (s.selApp, comp.app),
    (s.selLet, comp.let_),
    (s.selIf, comp.ifExpr),
    (s.selUnop, comp.unopExpr),
    (s.selBinop, comp.binopExpr),
    (s.selUnknown, errorStepOut)
  ]
  lurkStepTail zIn t1 chosen secU64Hash

private def lurkStepSels2 (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (t1 : LurkStepT1) (t2 : LurkStepT2) (s1 : LurkStepSels1) :
    Circuit VestaFp H (Vector (Lin VestaFp) 6) := do
  let isStutter := t1.isTerminal + t1.isError
  let isRunning := 1 - isStutter
  let ctrlIsUnknown := 1 - t2.knownCtrl
  let selLet     ← boolAnd isRunning t2.ctrlIsLet
  let selIf      ← boolAnd isRunning t2.ctrlIsIf
  let selUnop    ← boolAnd isRunning t2.ctrlIsUnop
  let selBinop   ← boolAnd isRunning t2.ctrlIsBinop
  let selUnknown ← boolAnd isRunning ctrlIsUnknown
  assertOneHotStrict [
    isStutter, s1.selVal, s1.selVar, s1.selLookup, s1.selLam, s1.selLetrec,
    s1.selApp, selLet, selIf, selUnop, selBinop, selUnknown
  ]
  lurkStepSub proj zIn t1
    ⟨s1.selVal, s1.selVar, s1.selLookup, s1.selLam, s1.selLetrec, s1.selApp,
     selLet, selIf, selUnop, selBinop, selUnknown⟩

private def lurkStepSels1 (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (t1 : LurkStepT1) (t2 : LurkStepT2) :
    Circuit VestaFp H (Vector (Lin VestaFp) 6) := do
  let isStutter := t1.isTerminal + t1.isError
  let isRunning := 1 - isStutter
  let selVal    ← boolAnd isRunning t1.ctrlIsVal
  let selVar    ← boolAnd isRunning t2.ctrlIsVar
  let selLookup ← boolAnd isRunning t2.ctrlIsLookup
  let selLam    ← boolAnd isRunning t2.ctrlIsLam
  let selLetrec ← boolAnd isRunning t2.ctrlIsLetrec
  let selApp    ← boolAnd isRunning t2.ctrlIsApp
  lurkStepSels2 proj zIn t1 t2 ⟨selVal, selVar, selLookup, selLam, selLetrec, selApp⟩

private def lurkStepTags2 (proj : H → Store) (zIn : Vector (Lin VestaFp) 6) (t1 : LurkStepT1) :
    Circuit VestaFp H (Vector (Lin VestaFp) 6) := do
  let ctrl : Ptr (Lin VestaFp) := ⟨zIn[0], zIn[1]⟩
  let ctrlIsVar    ← isEqual ctrl.tag (.const Tag.var)
  let ctrlIsLookup ← isEqual ctrl.tag (.const Tag.lookupCtrl)
  let ctrlIsLam    ← isEqual ctrl.tag (.const Tag.lam)
  let ctrlIsLetrec ← isEqual ctrl.tag (.const Tag.letrec)
  let ctrlIsApp    ← isEqual ctrl.tag (.const Tag.app)
  let ctrlIsLet    ← isEqual ctrl.tag (.const Tag.let_)
  let ctrlIsIf     ← isEqual ctrl.tag (.const Tag.ifExpr)
  let ctrlIsUnop   ← isEqual ctrl.tag (.const Tag.unopExpr)
  let ctrlIsBinop  ← isEqual ctrl.tag (.const Tag.binopExpr)
  let knownCtrl ← materialize
    (t1.ctrlIsVal + ctrlIsVar + ctrlIsLookup + ctrlIsLam + ctrlIsLetrec +
     ctrlIsApp + ctrlIsLet + ctrlIsIf + ctrlIsUnop + ctrlIsBinop) "knownCtrl"
  lurkStepSels1 proj zIn t1
    ⟨ctrlIsVar, ctrlIsLookup, ctrlIsLam, ctrlIsLetrec, ctrlIsApp,
     ctrlIsLet, ctrlIsIf, ctrlIsUnop, ctrlIsBinop, knownCtrl⟩

private def lurkStepTags1b (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (isTerminal isError cNil cCons cSym : Lin VestaFp) :
    Circuit VestaFp H (Vector (Lin VestaFp) 6) := do
  let ctrl : Ptr (Lin VestaFp) := ⟨zIn[0], zIn[1]⟩
  let cNum     ← isEqual ctrl.tag (.const Tag.num)
  let cU64     ← isEqual ctrl.tag (.const Tag.u64)
  let cComm    ← isEqual ctrl.tag (.const Tag.comm)
  let cClos    ← isEqual ctrl.tag (.const Tag.closure)
  let cRecClos ← isEqual ctrl.tag (.const Tag.recClosure)
  let ctrlIsVal ← materialize
    (cNil + cCons + cSym + cNum + cU64 + cComm + cClos + cRecClos) "ctrlIsVal"
  lurkStepTags2 proj zIn
    ⟨isTerminal, isError, cNil, cCons, cSym, cNum, cU64, cComm, cClos, cRecClos, ctrlIsVal⟩

private def lurkStepTags1 (proj : H → Store) (zIn : Vector (Lin VestaFp) 6) :
    Circuit VestaFp H (Vector (Lin VestaFp) 6) := do
  let ctrl : Ptr (Lin VestaFp) := ⟨zIn[0], zIn[1]⟩
  let cont : Ptr (Lin VestaFp) := ⟨zIn[4], zIn[5]⟩
  let isTerminal ← isEqual cont.tag (.const Tag.terminal)
  let isError ← isEqual cont.tag (.const Tag.error)
  let cNil     ← isEqual ctrl.tag (.const Tag.nil)
  let cCons    ← isEqual ctrl.tag (.const Tag.cons)
  let cSym     ← isEqual ctrl.tag (.const Tag.sym)
  lurkStepTags1b proj zIn isTerminal isError cNil cCons cSym

private theorem lurkStepBody_eq_split (proj : H → Store) (zIn : Vector (Lin VestaFp) 6) :
    lurkStepBody proj zIn = scope "lurkStep" (lurkStepTags1 proj zIn) := rfl

private theorem lurkStep_eval_zIn {env : Env VestaFp} {zIn : Vector (Lin VestaFp) 6}
    {st : Lang.State} (hzIn : evalShape (In := Vec 6) env zIn = Lang.encodeState st) :
    evalShape (In := Ptr) env ⟨zIn[0], zIn[1]⟩ = Lang.encodeControl st.control ∧
    evalShape (In := Ptr) env ⟨zIn[2], zIn[3]⟩ = Lang.encodeEnv st.env ∧
    evalShape (In := Ptr) env ⟨zIn[4], zIn[5]⟩ = Lang.encodeCont st.cont := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 := congrArg (fun v : Vector VestaFp 6 => v[0]) hzIn
    have h1 := congrArg (fun v : Vector VestaFp 6 => v[1]) hzIn
    cases hc' : Lang.encodeControl st.control
    simp only [evalShape_vec, Vector.getElem_map, Lang.encodeState, hc'] at h0 h1
    simp [evalShape_ptr, h0, h1]
  · have h2 := congrArg (fun v : Vector VestaFp 6 => v[2]) hzIn
    have h3 := congrArg (fun v : Vector VestaFp 6 => v[3]) hzIn
    cases he' : Lang.encodeEnv st.env
    simp only [evalShape_vec, Vector.getElem_map, Lang.encodeState, he'] at h2 h3
    simp [evalShape_ptr, h2, h3]
  · have h4 := congrArg (fun v : Vector VestaFp 6 => v[4]) hzIn
    have h5 := congrArg (fun v : Vector VestaFp 6 => v[5]) hzIn
    cases hk' : Lang.encodeCont st.cont
    simp only [evalShape_vec, Vector.getElem_map, Lang.encodeState, hk'] at h4 h5
    simp [evalShape_ptr, h4, h5]

private theorem lurkStepT1_bools {env : Env VestaFp} {zIn : Vector (Lin VestaFp) 6} {t1 : LurkStepT1}
    (ht1 : t1.Eval env zIn) :
    IsBool ((t1.isTerminal + t1.isError).eval env) ∧
    IsBool ((1 - (t1.isTerminal + t1.isError)).eval env) ∧
    IsBool (t1.ctrlIsVal.eval env) := by
  obtain ⟨hT, hE, hN, hC, hS, hNum, hU, hCm, hCl, hRc, hVal⟩ := ht1
  have hSt : IsBool ((t1.isTerminal + t1.isError).eval env) := by
    rw [Lin.eval_add, hT, hE]; exact isBool_stutterSum _
  have hRun : IsBool ((1 - (t1.isTerminal + t1.isError)).eval env) := by
    simp only [Lin.eval_sub, Lin.eval_one]; exact isBool_one_sub hSt
  have hValB : IsBool (t1.ctrlIsVal.eval env) := by
    rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite]
    split_ifs <;> simp [IsBool]
  exact ⟨hSt, hRun, hValB⟩

private theorem lurkStepT2_known_isBool {env : Env VestaFp} {zIn : Vector (Lin VestaFp) 6}
    {t1 : LurkStepT1} {t2 : LurkStepT2} (ht1 : t1.Eval env zIn) (ht2 : t2.Eval env zIn t1) :
    IsBool (t2.knownCtrl.eval env) ∧ IsBool ((1 - t2.knownCtrl).eval env) := by
  obtain ⟨_, _, hN, hC, hS, hNum, hU, hCm, hCl, hRc, hVal⟩ := ht1
  obtain ⟨hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, hKnown⟩ := ht2
  have hKB : IsBool (t2.knownCtrl.eval env) := by
    rw [hKnown, hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, hVar, hLk, hLam, hLr, hApp, hLet,
      hIf, hUn, hBin, allCtrlTags_sum_eq_ite]
    split_ifs <;> simp [IsBool]
  exact ⟨hKB, by simpa [Lin.eval_sub, Lin.eval_one] using isBool_one_sub hKB⟩

private theorem lurkStepSels_compoundSoundPre {env : Env VestaFp} {zIn : Vector (Lin VestaFp) 6}
    {t1 : LurkStepT1} {t2 : LurkStepT2} {s : LurkStepSels}
    (_ht1 : t1.Eval env zIn) (ht2 : t2.Eval env zIn t1) (hs : s.Eval env t1 t2) :
    StepCompoundSoundPre env s.selLetrec s.selApp s.selLet s.selIf s.selUnop s.selBinop := by
  obtain ⟨_, _, _, _, hLr, hApp, hLet, hIf, hUn, hBin, _, _⟩ := hs
  refine ⟨?_, isBool_of_ite hUn, isBool_of_ite hBin, isBool_of_ite hLr⟩
  have hAppB := isBool_of_ite hApp
  have hLetB := isBool_of_ite hLet
  have hIfB := isBool_of_ite hIf
  rw [Lin.eval_add, Lin.eval_add]
  have hDisj1 : ¬ (s.selApp.eval env = 1 ∧ s.selLet.eval env = 1) := by
    intro ⟨h1, h2⟩
    rw [hApp] at h1; rw [hLet] at h2
    split_ifs at h1 with ha
    · split_ifs at h2 with hl
      · rw [ht2.2.2.2.2.1] at ha; rw [ht2.2.2.2.2.2.1] at hl
        split_ifs at ha with ha'
        · split_ifs at hl with hl'
          · exact tag_ne_of_toNat_ne (by decide) (ha'.symm.trans hl')
          · exact zero_ne_one hl.2
        · exact zero_ne_one ha.2
      · exact zero_ne_one h2
    · exact zero_ne_one h1
  have hAB := isBool_add_of_disjoint hAppB hLetB hDisj1
  refine isBool_add_of_disjoint hAB hIfB fun ⟨h1, h2⟩ => ?_
  rw [hIf] at h2
  split_ifs at h2 with hi
  · rw [ht2.2.2.2.2.2.2.1] at hi
    split_ifs at hi with hi'
    · have hA0 : s.selApp.eval env = 0 := by
        rw [hApp]; simp [ht2.2.2.2.2.1, hi', tag_ne_of_toNat_ne]
      have hL0 : s.selLet.eval env = 0 := by
        rw [hLet]; simp [ht2.2.2.2.2.2.1, hi', tag_ne_of_toNat_ne]
      simp [hA0, hL0] at h1
    · exact zero_ne_one hi.2
  · exact zero_ne_one h2

private theorem lurkStepSels_dispatches {proj : H → Store} {h : H} {env : Env VestaFp}
    {zIn : Vector (Lin VestaFp) 6} {t1 : LurkStepT1} {t2 : LurkStepT2} {s : LurkStepSels}
    (hpre : LurkStepCompletePre proj h env zIn)
    (ht1 : t1.Eval env zIn) (ht2 : t2.Eval env zIn t1) (hs : s.Eval env t1 t2) :
    StepValContCompletePre proj h env s.selVal ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ ∧
    StepVarLookupCompletePre proj h env s.selVar s.selLookup ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ ∧
    StepCompoundCompletePre proj h env s.selLam s.selLetrec s.selApp s.selLet s.selIf s.selUnop s.selBinop
      ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ := by
  obtain ⟨co, st, hCoWF, hwf, hss, hzIn, hready⟩ := hpre
  obtain ⟨hctrl, henv, hcont⟩ := lurkStep_eval_zIn hzIn
  have hcontTag : zIn[4].eval env = (Lang.encodeCont st.cont).tag := congrArg Ptr.tag hcont
  have hctrlTag : zIn[0].eval env = (Lang.encodeControl st.control).tag := congrArg Ptr.tag hctrl
  obtain ⟨hT, hE, hN, hC, hS, hNum, hU, hCm, hCl, hRc, hVal⟩ := ht1
  obtain ⟨hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, hKnown⟩ := ht2
  obtain ⟨hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, _, _⟩ := hs
  by_cases hstut : st.cont = .terminal ∨ st.cont = .error
  · have hrun0 : 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 0 := by
      rcases hstut with h' | h'
      · have : zIn[4].eval env = Tag.terminal := by simpa [h', Lang.encodeCont, terminalPtr] using hcontTag
        simp [hT, hE, this, tag_terminal_ne_error]
      · have : zIn[4].eval env = Tag.error := by simpa [h', Lang.encodeCont, errorContPtr] using hcontTag
        simp [hT, hE, this, tag_terminal_ne_error.symm]
    refine ⟨Or.inl (by simp [hsVal, hrun0]),
      Or.inl ⟨by simp [hsVar, hrun0], by simp [hsLk, hrun0]⟩,
      Or.inl ⟨by simp [hsLam, hrun0], by simp [hsLr, hrun0], by simp [hsApp, hrun0],
              by simp [hsLet, hrun0], by simp [hsIf, hrun0], by simp [hsUn, hrun0],
              by simp [hsBin, hrun0]⟩⟩
  · push Not at hstut
    have hcontNeT : zIn[4].eval env ≠ Tag.terminal := by
      rw [hcontTag]; intro h'; exact hstut.1 (encodeCont_tag_eq_terminal st.cont h')
    have hcontNeE : zIn[4].eval env ≠ Tag.error := by
      rw [hcontTag]; intro h'; exact hstut.2 (encodeCont_tag_eq_error st.cont h')
    have hrun1 : 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 1 := by
      simp [hT, hE, hcontNeT, hcontNeE]
    unfold StepStoreReady at hready
    have hifF : ¬ (st.cont = .terminal ∨ st.cont = .error) := fun h' => h'.elim hstut.1 hstut.2
    simp only [hifF, ↓reduceIte] at hready
    rcases st with ⟨sCtrl, sEnv, sCont⟩
    simp only at hwf hss hctrl henv hcont hcontTag hctrlTag hstut hready
    cases sCtrl with
    | lookup idx =>
      have htLk : zIn[0].eval env = Tag.lookupCtrl := by simpa [Lang.encodeControl] using hctrlTag
      have hVal0 : t1.ctrlIsVal.eval env = 0 := by
        rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, htLk]
        simp [nonVal_tag_not_mem_valTags Tag.lookupCtrl (by decide)]
      refine ⟨Or.inl (by simp [hsVal, hVal0]),
        Or.inr ⟨⟨.lookup idx, sEnv, sCont⟩,
          ⟨hwf, hstut, hctrl, henv, hcont,
           Or.inr ⟨by simp [hsVar, hVar, htLk, tag_ne_of_toNat_ne],
                   by simp [hsLk, hLk, hrun1, htLk], rfl⟩⟩, hready⟩,
        Or.inl ⟨by simp [hsLam, hLam, htLk, tag_ne_of_toNat_ne],
                by simp [hsLr, hLr, htLk, tag_ne_of_toNat_ne],
                by simp [hsApp, hApp, htLk, tag_ne_of_toNat_ne],
                by simp [hsLet, hLet, htLk, tag_ne_of_toNat_ne],
                by simp [hsIf, hIf, htLk, tag_ne_of_toNat_ne],
                by simp [hsUn, hUn, htLk, tag_ne_of_toNat_ne],
                by simp [hsBin, hBin, htLk, tag_ne_of_toNat_ne]⟩⟩
    | expr e =>
      cases e with
      | val v =>
        have hVal1 : t1.ctrlIsVal.eval env = 1 := by
          rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, hctrlTag]
          simp [Lang.encodeControl, Lang.encodeExpr, encodeVal_tag_mem_valTags v]
        have hne : ∀ t : VestaFp, 8 ≤ t.toNat → zIn[0].eval env ≠ t := fun t ht => by
          rw [hctrlTag]; exact encodeVal_tag_ne_nonVal v t ht
        refine ⟨Or.inr ⟨co, v, sEnv, sCont, hCoWF.1,
            ⟨hwf.1, hss.1, hwf.2.2, hss.2.2, hstut, hctrl, henv, hcont, by simp [hsVal, hrun1, hVal1]⟩,
            hready⟩,
          Or.inl ⟨by simp [hsVar, hVar, hne Tag.var (by decide)],
                  by simp [hsLk, hLk, hne Tag.lookupCtrl (by decide)]⟩,
          Or.inl ⟨by simp [hsLam, hLam, hne Tag.lam (by decide)],
                  by simp [hsLr, hLr, hne Tag.letrec (by decide)],
                  by simp [hsApp, hApp, hne Tag.app (by decide)],
                  by simp [hsLet, hLet, hne Tag.let_ (by decide)],
                  by simp [hsIf, hIf, hne Tag.ifExpr (by decide)],
                  by simp [hsUn, hUn, hne Tag.unopExpr (by decide)],
                  by simp [hsBin, hBin, hne Tag.binopExpr (by decide)]⟩⟩
      | var idx =>
        have htVar : zIn[0].eval env = Tag.var := by simpa [Lang.encodeControl, Lang.encodeExpr] using hctrlTag
        have hVal0 : t1.ctrlIsVal.eval env = 0 := by
          rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, htVar]
          simp [nonVal_tag_not_mem_valTags Tag.var (by decide)]
        refine ⟨Or.inl (by simp [hsVal, hVal0]),
          Or.inr ⟨⟨.expr (.var idx), sEnv, sCont⟩,
            ⟨hwf, hstut, hctrl, henv, hcont,
             Or.inl ⟨by simp [hsVar, hVar, hrun1, htVar],
                     by simp [hsLk, hLk, htVar, tag_ne_of_toNat_ne], rfl⟩⟩, hready⟩,
          Or.inl ⟨by simp [hsLam, hLam, htVar, tag_ne_of_toNat_ne],
                  by simp [hsLr, hLr, htVar, tag_ne_of_toNat_ne],
                  by simp [hsApp, hApp, htVar, tag_ne_of_toNat_ne],
                  by simp [hsLet, hLet, htVar, tag_ne_of_toNat_ne],
                  by simp [hsIf, hIf, htVar, tag_ne_of_toNat_ne],
                  by simp [hsUn, hUn, htVar, tag_ne_of_toNat_ne],
                  by simp [hsBin, hBin, htVar, tag_ne_of_toNat_ne]⟩⟩
      | lam b =>
        have ht : zIn[0].eval env = Tag.lam := by simpa [Lang.encodeControl, Lang.encodeExpr] using hctrlTag
        have hVal0 : t1.ctrlIsVal.eval env = 0 := by
          rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, ht]
          simp [nonVal_tag_not_mem_valTags Tag.lam (by decide)]
        refine ⟨Or.inl (by simp [hsVal, hVal0]),
          Or.inl ⟨by simp [hsVar, hVar, ht, tag_ne_of_toNat_ne],
                  by simp [hsLk, hLk, ht, tag_ne_of_toNat_ne]⟩,
          Or.inr ⟨⟨.expr (.lam b), sEnv, sCont⟩, .lam b,
            ⟨rfl, hstut, hctrl, henv, hcont,
             by simp [CompoundSelActive, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin,
               hLam, hLr, hApp, hLet, hIf, hUn, hBin, hrun1, ht, tag_ne_of_toNat_ne]⟩, hready⟩⟩
      | letrec fb b =>
        have ht : zIn[0].eval env = Tag.letrec := by simpa [Lang.encodeControl, Lang.encodeExpr] using hctrlTag
        have hVal0 : t1.ctrlIsVal.eval env = 0 := by
          rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, ht]
          simp [nonVal_tag_not_mem_valTags Tag.letrec (by decide)]
        refine ⟨Or.inl (by simp [hsVal, hVal0]),
          Or.inl ⟨by simp [hsVar, hVar, ht, tag_ne_of_toNat_ne],
                  by simp [hsLk, hLk, ht, tag_ne_of_toNat_ne]⟩,
          Or.inr ⟨⟨.expr (.letrec fb b), sEnv, sCont⟩, .letrec fb b,
            ⟨rfl, hstut, hctrl, henv, hcont,
             by simp [CompoundSelActive, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin,
               hLam, hLr, hApp, hLet, hIf, hUn, hBin, hrun1, ht, tag_ne_of_toNat_ne]⟩, hready⟩⟩
      | app f a =>
        have ht : zIn[0].eval env = Tag.app := by simpa [Lang.encodeControl, Lang.encodeExpr] using hctrlTag
        have hVal0 : t1.ctrlIsVal.eval env = 0 := by
          rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, ht]
          simp [nonVal_tag_not_mem_valTags Tag.app (by decide)]
        refine ⟨Or.inl (by simp [hsVal, hVal0]),
          Or.inl ⟨by simp [hsVar, hVar, ht, tag_ne_of_toNat_ne],
                  by simp [hsLk, hLk, ht, tag_ne_of_toNat_ne]⟩,
          Or.inr ⟨⟨.expr (.app f a), sEnv, sCont⟩, .app f a,
            ⟨rfl, hstut, hctrl, henv, hcont,
             by simp [CompoundSelActive, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin,
               hLam, hLr, hApp, hLet, hIf, hUn, hBin, hrun1, ht, tag_ne_of_toNat_ne]⟩, hready⟩⟩
      | let_ r b =>
        have ht : zIn[0].eval env = Tag.let_ := by simpa [Lang.encodeControl, Lang.encodeExpr] using hctrlTag
        have hVal0 : t1.ctrlIsVal.eval env = 0 := by
          rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, ht]
          simp [nonVal_tag_not_mem_valTags Tag.let_ (by decide)]
        refine ⟨Or.inl (by simp [hsVal, hVal0]),
          Or.inl ⟨by simp [hsVar, hVar, ht, tag_ne_of_toNat_ne],
                  by simp [hsLk, hLk, ht, tag_ne_of_toNat_ne]⟩,
          Or.inr ⟨⟨.expr (.let_ r b), sEnv, sCont⟩, .let_ r b,
            ⟨rfl, hstut, hctrl, henv, hcont,
             by simp [CompoundSelActive, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin,
               hLam, hLr, hApp, hLet, hIf, hUn, hBin, hrun1, ht, tag_ne_of_toNat_ne]⟩, hready⟩⟩
      | if_ c t e' =>
        have ht : zIn[0].eval env = Tag.ifExpr := by simpa [Lang.encodeControl, Lang.encodeExpr] using hctrlTag
        have hVal0 : t1.ctrlIsVal.eval env = 0 := by
          rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, ht]
          simp [nonVal_tag_not_mem_valTags Tag.ifExpr (by decide)]
        refine ⟨Or.inl (by simp [hsVal, hVal0]),
          Or.inl ⟨by simp [hsVar, hVar, ht, tag_ne_of_toNat_ne],
                  by simp [hsLk, hLk, ht, tag_ne_of_toNat_ne]⟩,
          Or.inr ⟨⟨.expr (.if_ c t e'), sEnv, sCont⟩, .if_ c t e',
            ⟨rfl, hstut, hctrl, henv, hcont,
             by simp [CompoundSelActive, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin,
               hLam, hLr, hApp, hLet, hIf, hUn, hBin, hrun1, ht, tag_ne_of_toNat_ne]⟩, hready⟩⟩
      | unop op a =>
        have ht : zIn[0].eval env = Tag.unopExpr := by simpa [Lang.encodeControl, Lang.encodeExpr] using hctrlTag
        have hVal0 : t1.ctrlIsVal.eval env = 0 := by
          rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, ht]
          simp [nonVal_tag_not_mem_valTags Tag.unopExpr (by decide)]
        refine ⟨Or.inl (by simp [hsVal, hVal0]),
          Or.inl ⟨by simp [hsVar, hVar, ht, tag_ne_of_toNat_ne],
                  by simp [hsLk, hLk, ht, tag_ne_of_toNat_ne]⟩,
          Or.inr ⟨⟨.expr (.unop op a), sEnv, sCont⟩, .unop op a,
            ⟨rfl, hstut, hctrl, henv, hcont,
             by simp [CompoundSelActive, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin,
               hLam, hLr, hApp, hLet, hIf, hUn, hBin, hrun1, ht, tag_ne_of_toNat_ne]⟩, hready⟩⟩
      | binop op a1 a2 =>
        have ht : zIn[0].eval env = Tag.binopExpr := by simpa [Lang.encodeControl, Lang.encodeExpr] using hctrlTag
        have hVal0 : t1.ctrlIsVal.eval env = 0 := by
          rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, ht]
          simp [nonVal_tag_not_mem_valTags Tag.binopExpr (by decide)]
        refine ⟨Or.inl (by simp [hsVal, hVal0]),
          Or.inl ⟨by simp [hsVar, hVar, ht, tag_ne_of_toNat_ne],
                  by simp [hsLk, hLk, ht, tag_ne_of_toNat_ne]⟩,
          Or.inr ⟨⟨.expr (.binop op a1 a2), sEnv, sCont⟩, .binop op a1 a2,
            ⟨rfl, hstut, hctrl, henv, hcont,
             by simp [CompoundSelActive, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin,
               hLam, hLr, hApp, hLet, hIf, hUn, hBin, hrun1, ht, tag_ne_of_toNat_ne]⟩, hready⟩⟩

private theorem lurkStepSub_sound_resolve {env : Env VestaFp} {qs : List (Vector VestaFp 5)}
    {zIn : Vector (Lin VestaFp) 6} {t1 : LurkStepT1} {t2 : LurkStepT2} {s : LurkStepSels}
    {valRes : StepOut (Lin VestaFp) × Lin VestaFp}
    {varLkOut : StepOut (Lin VestaFp) × StepOut (Lin VestaFp)}
    {compOut : CompoundOuts (Lin VestaFp)}
    {chosen : StepOut (Lin VestaFp)}
    (ht1 : t1.Eval env zIn) (ht2 : t2.Eval env zIn t1) (hs : s.Eval env t1 t2)
    (hValP : StepValContSoundPost env qs s.selVal ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ valRes)
    (hVarP : StepVarLookupSoundPost env qs s.selVar s.selLookup ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ varLkOut)
    (hCompP : StepCompoundSoundPost env qs s.selLam s.selLetrec s.selApp s.selLet s.selIf s.selUnop s.selBinop
      ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ compOut)
    (hchosen : evalShape (In := StepOut) env chosen = weightedSumStepOut [
      (t1.isTerminal.eval env + t1.isError.eval env,
        evalShape (In := StepOut) env ⟨⟨zIn[0], zIn[1]⟩, ⟨zIn[2], zIn[3]⟩, ⟨zIn[4], zIn[5]⟩, 0⟩),
      (s.selVal.eval env, evalShape (In := StepOut) env valRes.1),
      (s.selVar.eval env, evalShape (In := StepOut) env varLkOut.1),
      (s.selLookup.eval env, evalShape (In := StepOut) env varLkOut.2),
      (s.selLam.eval env, evalShape (In := StepOut) env compOut.lam),
      (s.selLetrec.eval env, evalShape (In := StepOut) env compOut.letrec),
      (s.selApp.eval env, evalShape (In := StepOut) env compOut.app),
      (s.selLet.eval env, evalShape (In := StepOut) env compOut.let_),
      (s.selIf.eval env, evalShape (In := StepOut) env compOut.ifExpr),
      (s.selUnop.eval env, evalShape (In := StepOut) env compOut.unopExpr),
      (s.selBinop.eval env, evalShape (In := StepOut) env compOut.binopExpr),
      (s.selUnknown.eval env, evalShape (In := StepOut) env errorStepOut)]) :
    LurkStepSubSound env qs zIn t1 t2 s chosen valRes.2 := by
  obtain ⟨hT, hE, hN, hC, hS, hNum, hU, hCm, hCl, hRc, hVal⟩ := ht1
  obtain ⟨hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, hKnown⟩ := ht2
  obtain ⟨hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk, _⟩ := hs
  have hStutEq : (zIn[4].eval env = Tag.terminal ∨ zIn[4].eval env = Tag.error) →
      evalShape (In := StepOut) env chosen =
        ⟨evalShape (In := Ptr) env ⟨zIn[0], zIn[1]⟩,
         evalShape (In := Ptr) env ⟨zIn[2], zIn[3]⟩,
         evalShape (In := Ptr) env ⟨zIn[4], zIn[5]⟩, 0⟩ := by
    intro hte
    have hst1 : t1.isTerminal.eval env + t1.isError.eval env = 1 := by
      rcases hte with h' | h'
      · simp [hT, hE, h', tag_terminal_ne_error]
      · simp [hT, hE, h', tag_terminal_ne_error.symm]
    have hrun0 : 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 0 := by simp [hst1]
    rw [hchosen, hst1]
    simp only [hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk,
      hrun0, zero_ne_one, false_and, ↓reduceIte]
    rw [weightedSumStepOut_cons_one _ _ (by simp)]
    rfl
  refine ⟨hStutEq, fun co hCoWF st hwf hss hzIn hstQs horQs => ?_⟩
  obtain ⟨hctrl, henv, hcont⟩ := lurkStep_eval_zIn hzIn
  have hcontTag : zIn[4].eval env = (Lang.encodeCont st.cont).tag := congrArg Ptr.tag hcont
  have hctrlTag : zIn[0].eval env = (Lang.encodeControl st.control).tag := congrArg Ptr.tag hctrl
  by_cases hstut : st.cont = .terminal ∨ st.cont = .error
  · have hte : zIn[4].eval env = Tag.terminal ∨ zIn[4].eval env = Tag.error := by
      rcases hstut with h' | h'
      · left; simpa [h', Lang.encodeCont, terminalPtr] using hcontTag
      · right; simpa [h', Lang.encodeCont, errorContPtr] using hcontTag
    have hch := hStutEq hte
    refine Or.inr (Or.inl ⟨co, st, LurkProofs.Lang.OracleExtends.refl co, hCoWF, ?_, ?_⟩)
    · rcases hstut with h' | h' <;> cases st <;> simp only at h' <;> subst h' <;> rfl
    · refine ⟨by rw [hch]; exact IsBool.zero, ?_⟩
      rw [hch]; simpa [zero_ne_one] using ⟨hctrl, henv, hcont⟩
  · push Not at hstut
    have hcontNeT : zIn[4].eval env ≠ Tag.terminal := by
      rw [hcontTag]; intro h'; exact hstut.1 (encodeCont_tag_eq_terminal st.cont h')
    have hcontNeE : zIn[4].eval env ≠ Tag.error := by
      rw [hcontTag]; intro h'; exact hstut.2 (encodeCont_tag_eq_error st.cont h')
    have hst0 : t1.isTerminal.eval env + t1.isError.eval env = 0 := by
      simp [hT, hE, hcontNeT, hcontNeE]
    have hrun1 : 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 1 := by simp [hst0]
    rcases st with ⟨sCtrl, sEnv, sCont⟩
    simp only at hwf hss hctrl henv hcont hcontTag hctrlTag hstut hstQs horQs
    cases sCtrl with
    | lookup idx =>
      have ht : zIn[0].eval env = Tag.lookupCtrl := by simpa [Lang.encodeControl] using hctrlTag
      have hVal0 : t1.ctrlIsVal.eval env = 0 := by
        rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, ht]
        simp [nonVal_tag_not_mem_valTags Tag.lookupCtrl (by decide)]
      have hKnown1 : t2.knownCtrl.eval env = 1 := by
        rw [hKnown, hVal0, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, ht]
        simp [tag_ne_of_toNat_ne]
      have hch : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env varLkOut.2 := by
        rw [hchosen, hst0, hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk]
        simp [hrun1, hVal0, hKnown1, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, ht,
          tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
        exact weightedSumStepOut_cons_one _ _ (by simp)
      have hres := hVarP.2.2 co ⟨.lookup idx, sEnv, sCont⟩
        ⟨hwf, hstut, hctrl, henv, hcont,
         Or.inr ⟨by simp [hsVar, hVar, ht, tag_ne_of_toNat_ne],
                 by simp [hsLk, hLk, hrun1, ht], rfl⟩⟩ hstQs
      rw [hch]
      rcases hres with hcol | ⟨st', hstep, hm⟩
      · exact Or.inl hcol
      · have hsVar0 : s.selVar.eval env = 0 := by simp [hsVar, hVar, ht, tag_ne_of_toNat_ne]
        simp only [hsVar0, zero_ne_one, ↓reduceIte] at hm
        exact Or.inr (Or.inl ⟨co, st', LurkProofs.Lang.OracleExtends.refl co, hCoWF, hstep, hm⟩)
    | expr e =>
      cases e with
      | val v =>
        have hVal1 : t1.ctrlIsVal.eval env = 1 := by
          rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, hctrlTag]
          simp [Lang.encodeControl, Lang.encodeExpr, encodeVal_tag_mem_valTags v]
        have hne : ∀ t : VestaFp, 8 ≤ t.toNat → zIn[0].eval env ≠ t := fun t ht => by
          rw [hctrlTag]; exact encodeVal_tag_ne_nonVal v t ht
        have hKnown1 : t2.knownCtrl.eval env = 1 := by
          rw [hKnown, hVal1, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin]
          simp [hne Tag.var (by decide), hne Tag.lookupCtrl (by decide), hne Tag.lam (by decide),
            hne Tag.letrec (by decide), hne Tag.app (by decide), hne Tag.let_ (by decide),
            hne Tag.ifExpr (by decide), hne Tag.unopExpr (by decide), hne Tag.binopExpr (by decide)]
        have hch : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env valRes.1 := by
          rw [hchosen, hst0, hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk]
          simp [hrun1, hVal1, hKnown1, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin,
            hne Tag.var (by decide), hne Tag.lookupCtrl (by decide), hne Tag.lam (by decide),
            hne Tag.letrec (by decide), hne Tag.app (by decide), hne Tag.let_ (by decide),
            hne Tag.ifExpr (by decide), hne Tag.unopExpr (by decide), hne Tag.binopExpr (by decide),
            weightedSumStepOut_cons_zero]
          exact weightedSumStepOut_cons_one _ _ (by simp)
        have hres := hValP co hCoWF ⟨.expr (.val v), sEnv, sCont⟩ v rfl hwf hss hstut
          hctrl henv hcont (by simp [hsVal, hrun1, hVal1]) hstQs horQs
        dsimp only at hres
        rw [evalShape_stepOut_single] at hres
        rw [hch]
        rcases hres with hcol | hstep | ⟨he0, hPool⟩
        · exact Or.inl hcol
        · exact Or.inr (Or.inl hstep)
        · refine Or.inr (Or.inr ⟨hrun1, ?_, ?_⟩)
          · simpa [evalShape_stepOut] using (congrArg StepOut.isErr hch).trans he0
          · intro hP
            have hT' : chosen.ctrl.tag.eval env = valRes.1.ctrl.tag.eval env :=
              congrArg (fun x : StepOut VestaFp => x.ctrl.tag) hch
            have hH' : chosen.ctrl.hash.eval env = valRes.1.ctrl.hash.eval env :=
              congrArg (fun x : StepOut VestaFp => x.ctrl.hash) hch
            rw [hT', hH'] at hP
            exact hPool hP
      | var idx =>
        have ht : zIn[0].eval env = Tag.var := by simpa [Lang.encodeControl, Lang.encodeExpr] using hctrlTag
        have hVal0 : t1.ctrlIsVal.eval env = 0 := by
          rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, ht]
          simp [nonVal_tag_not_mem_valTags Tag.var (by decide)]
        have hKnown1 : t2.knownCtrl.eval env = 1 := by
          rw [hKnown, hVal0, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, ht]
          simp [tag_ne_of_toNat_ne]
        have hch : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env varLkOut.1 := by
          rw [hchosen, hst0, hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk]
          simp [hrun1, hVal0, hKnown1, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, ht,
            tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
          exact weightedSumStepOut_cons_one _ _ (by simp)
        have hres := hVarP.2.2 co ⟨.expr (.var idx), sEnv, sCont⟩
          ⟨hwf, hstut, hctrl, henv, hcont,
           Or.inl ⟨by simp [hsVar, hVar, hrun1, ht],
                   by simp [hsLk, hLk, ht, tag_ne_of_toNat_ne], rfl⟩⟩ hstQs
        rw [hch]
        rcases hres with hcol | ⟨st', hstep, hm⟩
        · exact Or.inl hcol
        · simp only [hsVar, hVar, hrun1, ht, ↓reduceIte, and_self] at hm
          exact Or.inr (Or.inl ⟨co, st', LurkProofs.Lang.OracleExtends.refl co, hCoWF, hstep, hm⟩)
      | lam b | letrec _ b | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
          have hVal0 : t1.ctrlIsVal.eval env = 0 := by
            rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, hctrlTag]
            simp only [Lang.encodeControl, Lang.encodeExpr]
            simp [tag_ne_of_toNat_ne]
          have hKnown1 : t2.knownCtrl.eval env = 1 := by
            rw [hKnown, hVal0, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, hctrlTag]
            simp [Lang.encodeControl, Lang.encodeExpr, tag_ne_of_toNat_ne]
          have hres := hCompP.2 co ⟨.expr _, sEnv, sCont⟩ _
            ⟨rfl, hstut, hctrl, henv, hcont, by
              simp [CompoundSelActive, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin,
                hLam, hLr, hApp, hLet, hIf, hUn, hBin, hrun1, hctrlTag,
                Lang.encodeControl, Lang.encodeExpr, tag_ne_of_toNat_ne]⟩ hstQs
          rcases hres with hcol | ⟨st', hstep, _, hm⟩
          · exact Or.inl hcol
          · rw [show compoundOutForExpr (evalShape (In := CompoundOuts) env compOut) _ =
                evalShape (In := StepOut) env chosen from by
              rw [hchosen, hst0, hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk]
              simp [compoundOutForExpr, evalShape_compoundOuts, hrun1, hVal0, hKnown1,
                hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, hctrlTag,
                Lang.encodeControl, Lang.encodeExpr, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
              exact (weightedSumStepOut_cons_one _ _ (by simp)).symm] at hm
            exact Or.inr (Or.inl ⟨co, st', LurkProofs.Lang.OracleExtends.refl co, hCoWF, hstep, hm⟩)

private theorem lurkStepSub_complete_resolve {proj : H → Store} {h : H} {env : Env VestaFp}
    {zIn : Vector (Lin VestaFp) 6} {t1 : LurkStepT1} {t2 : LurkStepT2} {s : LurkStepSels}
    {valRes : StepOut (Lin VestaFp) × Lin VestaFp}
    {varLkOut : StepOut (Lin VestaFp) × StepOut (Lin VestaFp)}
    {compOut : CompoundOuts (Lin VestaFp)}
    {chosen : StepOut (Lin VestaFp)}
    (hpre : LurkStepCompletePre proj h env zIn)
    (ht1 : t1.Eval env zIn) (ht2 : t2.Eval env zIn t1) (hs : s.Eval env t1 t2)
    (hValP : StepValContCompletePost proj h env s.selVal ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ valRes)
    (hVarP : StepVarLookupCompletePost proj h env s.selVar s.selLookup ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ varLkOut)
    (hCompP : StepCompoundCompletePost proj h env s.selLam s.selLetrec s.selApp s.selLet s.selIf s.selUnop s.selBinop
      ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ compOut)
    (hchosen : evalShape (In := StepOut) env chosen = weightedSumStepOut [
      (t1.isTerminal.eval env + t1.isError.eval env,
        evalShape (In := StepOut) env ⟨⟨zIn[0], zIn[1]⟩, ⟨zIn[2], zIn[3]⟩, ⟨zIn[4], zIn[5]⟩, 0⟩),
      (s.selVal.eval env, evalShape (In := StepOut) env valRes.1),
      (s.selVar.eval env, evalShape (In := StepOut) env varLkOut.1),
      (s.selLookup.eval env, evalShape (In := StepOut) env varLkOut.2),
      (s.selLam.eval env, evalShape (In := StepOut) env compOut.lam),
      (s.selLetrec.eval env, evalShape (In := StepOut) env compOut.letrec),
      (s.selApp.eval env, evalShape (In := StepOut) env compOut.app),
      (s.selLet.eval env, evalShape (In := StepOut) env compOut.let_),
      (s.selIf.eval env, evalShape (In := StepOut) env compOut.ifExpr),
      (s.selUnop.eval env, evalShape (In := StepOut) env compOut.unopExpr),
      (s.selBinop.eval env, evalShape (In := StepOut) env compOut.binopExpr),
      (s.selUnknown.eval env, evalShape (In := StepOut) env errorStepOut)]) :
    LurkStepSubComplete proj h env zIn t1 chosen valRes.2 := by
  obtain ⟨hT, hE, hN, hC, hS, hNum, hU, hCm, hCl, hRc, hVal⟩ := ht1
  obtain ⟨hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, hKnown⟩ := ht2
  obtain ⟨hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk, _⟩ := hs
  have hStep : ∀ (co : Lang.CommOracle) (st : Lang.State),
      CommOracle.WellFormed co → State.WellFormed st → State.ShortSyms st →
      evalShape (In := Vec 6) env zIn = Lang.encodeState st →
      StepStoreReady (proj h) co st →
      IsBool (chosen.isErr.eval env) ∧
      (1 - (t1.isTerminal.eval env + t1.isError.eval env) = 1 →
        chosen.isErr.eval env = 0 → Ptr.WellFormedCanon (evalShape (In := Ptr) env chosen.ctrl)) ∧
      (valRes.2.eval env).toNat < 2 ^ 64 ∧
      (valRes.2.eval env ≠ 0 →
        chosen.isErr.eval env = 0 ∧ chosen.ctrl.tag.eval env = Tag.num) ∧
      (HasLane1Collision (eqStepQueries st) ∨
        ∃ st', Lang.CEK.step? co st = some st' ∧
          stepOutMatchesState (evalShape (In := StepOut) env chosen) st') := by
    intro co st hCoWF hwf hss hzIn hready
    obtain ⟨hctrl, henv, hcont⟩ := lurkStep_eval_zIn hzIn
    have hcontTag : zIn[4].eval env = (Lang.encodeCont st.cont).tag := congrArg Ptr.tag hcont
    have hctrlTag : zIn[0].eval env = (Lang.encodeControl st.control).tag := congrArg Ptr.tag hctrl
    by_cases hstut : st.cont = .terminal ∨ st.cont = .error
    · have hst1 : t1.isTerminal.eval env + t1.isError.eval env = 1 := by
        rcases hstut with h' | h'
        · have : zIn[4].eval env = Tag.terminal := by simpa [h', Lang.encodeCont, terminalPtr] using hcontTag
          simp [hT, hE, this, tag_terminal_ne_error]
        · have : zIn[4].eval env = Tag.error := by simpa [h', Lang.encodeCont, errorContPtr] using hcontTag
          simp [hT, hE, this, tag_terminal_ne_error.symm]
      have hrun0 : 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 0 := by simp [hst1]
      have hsec0 : valRes.2.eval env = 0 := hValP.1 (by simp [hsVal, hrun0])
      have hch : evalShape (In := StepOut) env chosen =
          ⟨evalShape (In := Ptr) env ⟨zIn[0], zIn[1]⟩,
           evalShape (In := Ptr) env ⟨zIn[2], zIn[3]⟩,
           evalShape (In := Ptr) env ⟨zIn[4], zIn[5]⟩, 0⟩ := by
        rw [hchosen, hst1]
        simp only [hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk,
          hrun0, zero_ne_one, false_and, ↓reduceIte]
        rw [weightedSumStepOut_cons_one _ _ (by simp)]
        rfl
      have he0 : chosen.isErr.eval env = 0 := congrArg StepOut.isErr hch
      refine ⟨Or.inl he0, fun h1 _ => absurd (hrun0.symm.trans h1) zero_ne_one,
        by rw [hsec0]; show (0 : VestaFp).toNat < 2 ^ 64; decide,
        fun hne => absurd hsec0 hne, Or.inr ⟨st, ?_, ?_⟩⟩
      · rcases hstut with h' | h' <;> cases st <;> simp only at h' <;> subst h' <;> rfl
      · refine ⟨Or.inl (by simpa [evalShape_stepOut] using he0), ?_⟩
        rw [hch]; simpa [zero_ne_one] using ⟨hctrl, henv, hcont⟩
    · push Not at hstut
      have hcontNeT : zIn[4].eval env ≠ Tag.terminal := by
        rw [hcontTag]; intro h'; exact hstut.1 (encodeCont_tag_eq_terminal st.cont h')
      have hcontNeE : zIn[4].eval env ≠ Tag.error := by
        rw [hcontTag]; intro h'; exact hstut.2 (encodeCont_tag_eq_error st.cont h')
      have hst0 : t1.isTerminal.eval env + t1.isError.eval env = 0 := by
        simp [hT, hE, hcontNeT, hcontNeE]
      have hrun1 : 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 1 := by simp [hst0]
      unfold StepStoreReady at hready
      have hifF : ¬ (st.cont = .terminal ∨ st.cont = .error) := fun h' => h'.elim hstut.1 hstut.2
      simp only [hifF, ↓reduceIte] at hready
      rcases st with ⟨sCtrl, sEnv, sCont⟩
      simp only at hwf hss hctrl henv hcont hcontTag hctrlTag hstut hready
      cases sCtrl with
      | lookup idx =>
        have ht : zIn[0].eval env = Tag.lookupCtrl := by simpa [Lang.encodeControl] using hctrlTag
        have hVal0 : t1.ctrlIsVal.eval env = 0 := by
          rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, ht]
          simp [nonVal_tag_not_mem_valTags Tag.lookupCtrl (by decide)]
        have hKnown1 : t2.knownCtrl.eval env = 1 := by
          rw [hKnown, hVal0, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, ht]
          simp [tag_ne_of_toNat_ne]
        have hsec0 : valRes.2.eval env = 0 := hValP.1 (by simp [hsVal, hVal0])
        have hch : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env varLkOut.2 := by
          rw [hchosen, hst0, hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk]
          simp [hrun1, hVal0, hKnown1, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, ht,
            tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
          exact weightedSumStepOut_cons_one _ _ (by simp)
        obtain ⟨st', hstep, hm⟩ := hVarP.2.2 co ⟨.lookup idx, sEnv, sCont⟩
          ⟨hwf, hstut, hctrl, henv, hcont,
           Or.inr ⟨by simp [hsVar, hVar, ht, tag_ne_of_toNat_ne],
                   by simp [hsLk, hLk, hrun1, ht], rfl⟩⟩ hready
        have hsVar0 : s.selVar.eval env = 0 := by simp [hsVar, hVar, ht, tag_ne_of_toNat_ne]
        simp only [hsVar0, zero_ne_one, ↓reduceIte] at hm
        rw [← hch] at hm
        refine ⟨hm.1, fun _ he0 => ?_, by rw [hsec0]; show (0 : VestaFp).toNat < 2 ^ 64; decide,
          fun hne => absurd hsec0 hne, Or.inr ⟨st', hstep, hm⟩⟩
        have hC : evalShape (In := Ptr) env chosen.ctrl = Lang.encodeControl st'.control := by
          have hm2 := hm.2
          simp only [evalShape_stepOut, he0, zero_ne_one, ↓reduceIte] at hm2
          exact hm2.1
        rw [hC]; exact encodeControl_wellFormedCanon st'.control
      | expr e =>
        cases e with
        | val v =>
          have hVal1 : t1.ctrlIsVal.eval env = 1 := by
            rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, hctrlTag]
            simp [Lang.encodeControl, Lang.encodeExpr, encodeVal_tag_mem_valTags v]
          have hne : ∀ t : VestaFp, 8 ≤ t.toNat → zIn[0].eval env ≠ t := fun t ht => by
            rw [hctrlTag]; exact encodeVal_tag_ne_nonVal v t ht
          have hKnown1 : t2.knownCtrl.eval env = 1 := by
            rw [hKnown, hVal1, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin]
            simp [hne Tag.var (by decide), hne Tag.lookupCtrl (by decide), hne Tag.lam (by decide),
              hne Tag.letrec (by decide), hne Tag.app (by decide), hne Tag.let_ (by decide),
              hne Tag.ifExpr (by decide), hne Tag.unopExpr (by decide), hne Tag.binopExpr (by decide)]
          have hch : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env valRes.1 := by
            rw [hchosen, hst0, hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk]
            simp [hrun1, hVal1, hKnown1, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin,
              hne Tag.var (by decide), hne Tag.lookupCtrl (by decide), hne Tag.lam (by decide),
              hne Tag.letrec (by decide), hne Tag.app (by decide), hne Tag.let_ (by decide),
              hne Tag.ifExpr (by decide), hne Tag.unopExpr (by decide), hne Tag.binopExpr (by decide),
              weightedSumStepOut_cons_zero]
            exact weightedSumStepOut_cons_one _ _ (by simp)
          have hres := hValP.2 co v sEnv sCont hCoWF.1
            ⟨hwf.1, hss.1, hwf.2.2, hss.2.2, hstut, hctrl, henv, hcont, by simp [hsVal, hrun1, hVal1]⟩ hready
          dsimp only at hres
          rw [evalShape_stepOut_single] at hres
          obtain ⟨hmatch, hErrB, hCanon, hSecLt, hSecImp⟩ := hres
          have hErrEq : chosen.isErr.eval env = valRes.1.isErr.eval env := congrArg StepOut.isErr hch
          have hCtrlEq : evalShape (In := Ptr) env chosen.ctrl = evalShape (In := Ptr) env valRes.1.ctrl :=
            congrArg StepOut.ctrl hch
          refine ⟨by rw [hErrEq]; exact hErrB, fun _ he0 => by rw [hCtrlEq]; exact hCanon (hErrEq.symm.trans he0),
            hSecLt, fun hne' => ?_, by rw [hch]; exact hmatch⟩
          obtain ⟨h1, h2⟩ := hSecImp hne'
          exact ⟨hErrEq.trans h1, (congrArg Ptr.tag hCtrlEq).trans h2⟩
        | var idx =>
          have ht : zIn[0].eval env = Tag.var := by simpa [Lang.encodeControl, Lang.encodeExpr] using hctrlTag
          have hVal0 : t1.ctrlIsVal.eval env = 0 := by
            rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, ht]
            simp [nonVal_tag_not_mem_valTags Tag.var (by decide)]
          have hKnown1 : t2.knownCtrl.eval env = 1 := by
            rw [hKnown, hVal0, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, ht]
            simp [tag_ne_of_toNat_ne]
          have hsec0 : valRes.2.eval env = 0 := hValP.1 (by simp [hsVal, hVal0])
          have hch : evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env varLkOut.1 := by
            rw [hchosen, hst0, hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk]
            simp [hrun1, hVal0, hKnown1, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, ht,
              tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
            exact weightedSumStepOut_cons_one _ _ (by simp)
          obtain ⟨st', hstep, hm⟩ := hVarP.2.2 co ⟨.expr (.var idx), sEnv, sCont⟩
            ⟨hwf, hstut, hctrl, henv, hcont,
             Or.inl ⟨by simp [hsVar, hVar, hrun1, ht],
                     by simp [hsLk, hLk, ht, tag_ne_of_toNat_ne], rfl⟩⟩ hready
          have hsVar1 : s.selVar.eval env = 1 := by simp [hsVar, hVar, hrun1, ht]
          simp only [hsVar1, ↓reduceIte] at hm
          rw [← hch] at hm
          refine ⟨hm.1, fun _ he0 => ?_, by rw [hsec0]; show (0 : VestaFp).toNat < 2 ^ 64; decide,
            fun hne => absurd hsec0 hne, Or.inr ⟨st', hstep, hm⟩⟩
          have hC : evalShape (In := Ptr) env chosen.ctrl = Lang.encodeControl st'.control := by
            have hm2 := hm.2
            simp only [evalShape_stepOut, he0, zero_ne_one, ↓reduceIte] at hm2
            exact hm2.1
          rw [hC]; exact encodeControl_wellFormedCanon st'.control
        | lam b | letrec _ b | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
            have hVal0 : t1.ctrlIsVal.eval env = 0 := by
              rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, hctrlTag]
              simp only [Lang.encodeControl, Lang.encodeExpr]
              simp [tag_ne_of_toNat_ne]
            have hKnown1 : t2.knownCtrl.eval env = 1 := by
              rw [hKnown, hVal0, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, hctrlTag]
              simp [Lang.encodeControl, Lang.encodeExpr, tag_ne_of_toNat_ne]
            have hsec0 : valRes.2.eval env = 0 := hValP.1 (by simp [hsVal, hVal0])
            obtain ⟨st', hstep, _, hm⟩ := hCompP.2 co ⟨.expr _, sEnv, sCont⟩ _
              ⟨rfl, hstut, hctrl, henv, hcont, by
                simp [CompoundSelActive, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin,
                  hLam, hLr, hApp, hLet, hIf, hUn, hBin, hrun1, hctrlTag,
                  Lang.encodeControl, Lang.encodeExpr, tag_ne_of_toNat_ne]⟩ hready
            rw [show compoundOutForExpr (evalShape (In := CompoundOuts) env compOut) _ =
                evalShape (In := StepOut) env chosen from by
              rw [hchosen, hst0, hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk]
              simp [compoundOutForExpr, evalShape_compoundOuts, hrun1, hVal0, hKnown1,
                hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, hctrlTag,
                Lang.encodeControl, Lang.encodeExpr, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
              exact (weightedSumStepOut_cons_one _ _ (by simp)).symm] at hm
            refine ⟨hm.1, fun _ he0 => ?_, by rw [hsec0]; show (0 : VestaFp).toNat < 2 ^ 64; decide,
              fun hne => absurd hsec0 hne, Or.inr ⟨st', hstep, hm⟩⟩
            have hC : evalShape (In := Ptr) env chosen.ctrl = Lang.encodeControl st'.control := by
              have hm2 := hm.2
              simp only [evalShape_stepOut, he0, zero_ne_one, ↓reduceIte] at hm2
              exact hm2.1
            rw [hC]; exact encodeControl_wellFormedCanon st'.control
  obtain ⟨co0, st0, hCoWF0, hwf0, hss0, hzIn0, hready0⟩ := hpre
  obtain ⟨hErrB, hCanon, hSecLt, hSecImp, _⟩ := hStep co0 st0 hCoWF0 hwf0 hss0 hzIn0 hready0
  exact ⟨hErrB, hCanon, hSecLt, hSecImp,
    fun co st hCoWF hwf hss hzIn hready => (hStep co st hCoWF hwf hss hzIn hready).2.2.2.2⟩

private theorem lurkStepTail_sound_resolve {env : Env VestaFp} {qs : List (Vector VestaFp 5)}
    {zIn : Vector (Lin VestaFp) 6} {t1 : LurkStepT1} {t2 : LurkStepT2} {s : LurkStepSels}
    {chosen : StepOut (Lin VestaFp)} {secU64Hash : Lin VestaFp}
    {outCtrl outEnv outCont : Ptr (Lin VestaFp)} {outU64Hash : Lin VestaFp}
    (hSub : LurkStepSubSound env qs zIn t1 t2 s chosen secU64Hash)
    (hCtrl : IsBool (chosen.isErr.eval env) →
      evalShape (In := Ptr) env outCtrl =
        if chosen.isErr.eval env = 1 then nilPtr else evalShape (In := Ptr) env chosen.ctrl)
    (hEnv : IsBool (chosen.isErr.eval env) →
      evalShape (In := Ptr) env outEnv =
        if chosen.isErr.eval env = 1 then envEmptyPtr else evalShape (In := Ptr) env chosen.env)
    (hCont : IsBool (chosen.isErr.eval env) →
      evalShape (In := Ptr) env outCont =
        if chosen.isErr.eval env = 1 then errorContPtr else evalShape (In := Ptr) env chosen.cont)
    (hU64 : outU64Hash.eval env =
      if 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 1 ∧ outCtrl.tag.eval env = Tag.u64
      then outCtrl.hash.eval env else 0)
    (hBits : (outU64Hash.eval env + secU64Hash.eval env).toNat < 2 ^ 64) :
    LurkStepSoundPost env qs zIn
      #v[outCtrl.tag, outCtrl.hash, outEnv.tag, outEnv.hash, outCont.tag, outCont.hash] := by
  refine ⟨fun hte => ?_, fun co hCoWF st hwf hss hzIn hstQs horQs => ?_⟩
  · have hch := hSub.1 hte
    have he0 : chosen.isErr.eval env = 0 := congrArg StepOut.isErr hch
    have hC : evalShape (In := Ptr) env outCtrl = evalShape (In := Ptr) env ⟨zIn[0], zIn[1]⟩ := by
      have := hCtrl (Or.inl he0); simp only [he0, zero_ne_one, ↓reduceIte] at this
      exact this.trans (congrArg StepOut.ctrl hch)
    have hE : evalShape (In := Ptr) env outEnv = evalShape (In := Ptr) env ⟨zIn[2], zIn[3]⟩ := by
      have := hEnv (Or.inl he0); simp only [he0, zero_ne_one, ↓reduceIte] at this
      exact this.trans (congrArg StepOut.env hch)
    have hK : evalShape (In := Ptr) env outCont = evalShape (In := Ptr) env ⟨zIn[4], zIn[5]⟩ := by
      have := hCont (Or.inl he0); simp only [he0, zero_ne_one, ↓reduceIte] at this
      exact this.trans (congrArg StepOut.cont hch)
    ext i hi
    simp only [evalShape_vec, Vector.getElem_map]
    match i with
    | 0 => exact congrArg Ptr.tag hC
    | 1 => exact congrArg Ptr.hash hC
    | 2 => exact congrArg Ptr.tag hE
    | 3 => exact congrArg Ptr.hash hE
    | 4 => exact congrArg Ptr.tag hK
    | 5 => exact congrArg Ptr.hash hK
  · rcases hSub.2 co hCoWF st hwf hss hzIn hstQs horQs with
      hcol | ⟨co', st', hext, hCoWF', hst', hmatch⟩ | ⟨hrun1, he0, hPoolCont⟩
    · exact Or.inl hcol
    · have ⟨hwf', hss'⟩ := cek_step?_preserves_wf_shortSyms hCoWF' hwf hss hst'
      exact Or.inr (Or.inl ⟨co', hext, hCoWF', st', hwf', hss', hst',
        finish_stepOut_route env chosen outCtrl outEnv outCont st' hmatch
          (hCtrl hmatch.1) (hEnv hmatch.1) (hCont hmatch.1)⟩)
    · have houtCtrlEq : evalShape (In := Ptr) env outCtrl = evalShape (In := Ptr) env chosen.ctrl := by
        simpa [he0] using hCtrl (Or.inl he0)
      have houtCtrlT : outCtrl.tag.eval env = chosen.ctrl.tag.eval env := congrArg Ptr.tag houtCtrlEq
      have houtCtrlH : outCtrl.hash.eval env = chosen.ctrl.hash.eval env := congrArg Ptr.hash houtCtrlEq
      have hPool : ((if chosen.ctrl.tag.eval env = Tag.u64 then chosen.ctrl.hash.eval env else 0) +
          secU64Hash.eval env).toNat < 2 ^ 64 := by
        rw [hU64, hrun1, houtCtrlT, houtCtrlH] at hBits
        simpa [true_and] using hBits
      rcases hPoolCont hPool with ⟨co', st', hext, hCoWF', hst', hmatch⟩ | hopaque
      · have ⟨hwf', hss'⟩ := cek_step?_preserves_wf_shortSyms hCoWF' hwf hss hst'
        exact Or.inr (Or.inl ⟨co', hext, hCoWF', st', hwf', hss', hst',
          finish_stepOut_route env chosen outCtrl outEnv outCont st' hmatch
            (hCtrl hmatch.1) (hEnv hmatch.1) (hCont hmatch.1)⟩)
      · exact Or.inr (Or.inr hopaque)

private theorem lurkStepTail_complete_nilCanon {env : Env VestaFp}
    {t1 : LurkStepT1} {chosen : StepOut (Lin VestaFp)} {outCtrl : Ptr (Lin VestaFp)}
    (hRunB : IsBool ((1 - (t1.isTerminal + t1.isError)).eval env))
    (hErrB : IsBool (chosen.isErr.eval env))
    (hCanon : 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 1 →
      chosen.isErr.eval env = 0 → Ptr.WellFormedCanon (evalShape (In := Ptr) env chosen.ctrl))
    (hCtrl : evalShape (In := Ptr) env outCtrl =
      if chosen.isErr.eval env = 1 then evalShape (In := Ptr) env nilPtrLin
      else evalShape (In := Ptr) env chosen.ctrl) :
    IsBool ((1 - (t1.isTerminal + t1.isError)).eval env) ∧
    ((1 - (t1.isTerminal + t1.isError)).eval env = 1 →
      outCtrl.tag.eval env = 0 → outCtrl.hash.eval env = 0) := by
  refine ⟨hRunB, fun hrun1 htag0 => ?_⟩
  rw [evalShape_ptr, evalShape_nilPtrLin, evalShape_ptr] at hCtrl
  rcases hErrB with he0 | he1
  · have hne : chosen.isErr.eval env ≠ 1 := by rw [he0]; exact zero_ne_one
    simp only [hne, ↓reduceIte] at hCtrl
    injection hCtrl with hT hH
    have hWF := hCanon (by simpa only [Lin.eval_sub, Lin.eval_add, Lin.eval_one] using hrun1) he0
    rw [hH]; exact hWF.1 (hT.symm.trans htag0)
  · simp only [he1, ↓reduceIte, nilPtr] at hCtrl
    exact congrArg Ptr.hash hCtrl

private theorem lurkStepTail_complete_u64Bound {env : Env VestaFp}
    {t1 : LurkStepT1} {chosen : StepOut (Lin VestaFp)} {outCtrl : Ptr (Lin VestaFp)}
    {outU64Hash secU64Hash : Lin VestaFp}
    (hErrB : IsBool (chosen.isErr.eval env))
    (hCanon : 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 1 →
      chosen.isErr.eval env = 0 → Ptr.WellFormedCanon (evalShape (In := Ptr) env chosen.ctrl))
    (hSecLt : (secU64Hash.eval env).toNat < 2 ^ 64)
    (hSecImp : secU64Hash.eval env ≠ 0 →
      chosen.isErr.eval env = 0 ∧ chosen.ctrl.tag.eval env = Tag.num)
    (hCtrl : evalShape (In := Ptr) env outCtrl =
      if chosen.isErr.eval env = 1 then evalShape (In := Ptr) env nilPtrLin
      else evalShape (In := Ptr) env chosen.ctrl)
    (hU64 : outU64Hash.eval env =
      if (1 - (t1.isTerminal + t1.isError)).eval env = 1 ∧ outCtrl.tag.eval env = Tag.u64
      then outCtrl.hash.eval env else 0) :
    ((outU64Hash + secU64Hash).eval env).toNat < 2 ^ 64 := by
  rw [evalShape_ptr, evalShape_nilPtrLin, evalShape_ptr] at hCtrl
  rw [Lin.eval_add]
  by_cases hsec0 : secU64Hash.eval env = 0
  · rw [hsec0, add_zero, hU64]
    split_ifs with hc'
    · rcases hErrB with he0 | he1
      · have hne : chosen.isErr.eval env ≠ 1 := by rw [he0]; exact zero_ne_one
        simp only [hne, ↓reduceIte] at hCtrl
        have hT : outCtrl.tag.eval env = chosen.ctrl.tag.eval env := congrArg Ptr.tag hCtrl
        have hH : outCtrl.hash.eval env = chosen.ctrl.hash.eval env := congrArg Ptr.hash hCtrl
        have hWF := hCanon (by simpa only [Lin.eval_sub, Lin.eval_add, Lin.eval_one] using hc'.1) he0
        rw [hH]; exact hWF.2 (hT.symm.trans hc'.2)
      · simp only [he1, ↓reduceIte, nilPtr] at hCtrl
        have hT : outCtrl.tag.eval env = Tag.nil := congrArg Ptr.tag hCtrl
        exact absurd (hT.symm.trans hc'.2) (tag_ne_of_toNat_ne (by decide))
    · show (0 : VestaFp).toNat < 2 ^ 64; decide
  · obtain ⟨he0, hnum⟩ := hSecImp hsec0
    have hne : chosen.isErr.eval env ≠ 1 := by rw [he0]; exact zero_ne_one
    simp only [hne, ↓reduceIte] at hCtrl
    have hT : outCtrl.tag.eval env = chosen.ctrl.tag.eval env := congrArg Ptr.tag hCtrl
    have houtT : outCtrl.tag.eval env = Tag.num := hT.trans hnum
    have hout0 : outU64Hash.eval env = 0 := by
      rw [hU64, houtT]; simp [tag_ne_of_toNat_ne]
    rw [hout0, zero_add]; exact hSecLt

private theorem lurkStepTail_vmTriple (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (t1 : LurkStepT1) (t2 : LurkStepT2) (s : LurkStepSels)
    (chosen : StepOut (Lin VestaFp)) (secU64Hash : Lin VestaFp)
    (post : Vector (Lin VestaFp) 6 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lurkStepTail (H := H) zIn t1 chosen secU64Hash)
      (fun mode n =>
        (match mode with
          | .sound env qs =>
              t1.Eval env zIn ∧ LurkStepSubSound env qs zIn t1 t2 s chosen secU64Hash
          | .complete h env =>
              t1.Eval env zIn ∧ LurkStepSubComplete proj h env zIn t1 chosen secU64Hash
          | .causal b =>
              t1.isTerminal.wfBelow b n ∧ t1.isError.wfBelow b n ∧
              AllWires.all (T := StepOut) (Lin.wfBelow b n) chosen ∧
              secU64Hash.wfBelow b n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs => LurkStepSoundPost env qs zIn out
            | .complete h env => LurkStepCompletePost proj h env zIn out
            | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold lurkStepTail
  sym =>
    vcgen [selectPtr_vmSpec_cond, toBits64_vmSpec]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (try (apply hcont_in _ _ (by omega))
           try dsimp only [isRunning]
           try dsimp only [isStutter]
           first
           | (intro i hi; match i with | 0 | 1 | 2 | 3 | 4 | 5 => destruct_wf; solve_wfBelow_atom)
           | (destruct_wf; solve_wfBelow_atom))
        | (have hS := (by assumption : t1.Eval _ zIn ∧ LurkStepSubSound _ _ zIn t1 t2 s chosen secU64Hash)
           obtain ⟨ht1E, hSub⟩ := hS
           have ⟨_, hRunB, _⟩ := lurkStepT1_bools ht1E
           first
           | (dsimp only [isRunning, isStutter]; exact hRunB)
           | (apply hcont_in _ _ (by omega)
              exact lurkStepTail_sound_resolve hSub
                (by simpa [evalShape_nilPtrLin] using (by assumption : _ → evalShape (In := Ptr) _ outCtrl = _))
                (by simpa [evalShape_envEmptyPtrLin] using (by assumption : _ → evalShape (In := Ptr) _ outEnv = _))
                (by simpa [evalShape_errorContPtrLin] using (by assumption : _ → evalShape (In := Ptr) _ outCont = _))
                (by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : outU64Hash.eval _ = _))
                (by simpa [Lin.eval_add] using (by assumption : ((outU64Hash + secU64Hash).eval _).toNat < 2 ^ 64))))
        | (have hC := (by assumption : t1.Eval _ zIn ∧ LurkStepSubComplete proj _ _ zIn t1 chosen secU64Hash)
           obtain ⟨ht1E, hErrB, hCanon, hSecLt, hSecImp, hMatch⟩ := hC
           have ⟨_, hRunB, _⟩ := lurkStepT1_bools ht1E
           first
           | exact hErrB
           | (dsimp only [isRunning, isStutter]; exact ⟨hRunB, trivial⟩)
           | (dsimp only [isRunning, isStutter]
              have hCtrl := (by assumption : evalShape (In := Ptr) _ outCtrl = _)
              exact lurkStepTail_complete_nilCanon hRunB hErrB hCanon hCtrl)
           | (have hCtrl := (by assumption : evalShape (In := Ptr) _ outCtrl = _)
              have hU64 := (by assumption : outU64Hash.eval _ = _)
              exact lurkStepTail_complete_u64Bound hErrB hCanon hSecLt hSecImp hCtrl hU64)
           | (apply hcont_in _ _ (by omega)
              intro co st hCoWF hwf hss hzIn hready
              rcases hMatch co st hCoWF hwf hss hzIn hready with hcol | ⟨st', hst', hm⟩
              · exact Or.inl hcol
              · have ⟨hwf', hss'⟩ := cek_step?_preserves_wf_shortSyms hCoWF hwf hss hst'
                exact Or.inr ⟨st', hwf', hss', hst',
                  finish_stepOut_route _ chosen outCtrl outEnv outCont st' hm
                    (by simpa [evalShape_nilPtrLin] using (by assumption : evalShape (In := Ptr) _ outCtrl = _))
                    (by simpa [evalShape_envEmptyPtrLin] using (by assumption : evalShape (In := Ptr) _ outEnv = _))
                    (by simpa [evalShape_errorContPtrLin] using (by assumption : evalShape (In := Ptr) _ outCont = _))⟩))

private theorem lurkStepSub_cases_wf {b : Bool} {m0 m1 m2 m3 : Nat}
    (h01 : m0 ≤ m1) (h12 : m1 ≤ m2) (h23 : m2 ≤ m3)
    {zIn : Vector (Lin VestaFp) 6} {t1 : LurkStepT1} {s : LurkStepSels}
    {valOut : StepOut (Lin VestaFp)} {varOut lookupOut : StepOut (Lin VestaFp)}
    {comp : CompoundOuts (Lin VestaFp)}
    (hz : AllWires.all (T := Vec 6) (Lin.wfBelow b m0) zIn)
    (ht : t1.isTerminal.wfBelow b m0) (he : t1.isError.wfBelow b m0)
    (hs : s.Wf b m0)
    (hv : AllWires.all (T := StepOut) (Lin.wfBelow b m1) valOut)
    (hvar : AllWires.all (T := StepOut) (Lin.wfBelow b m2) varOut)
    (hlk : AllWires.all (T := StepOut) (Lin.wfBelow b m2) lookupOut)
    (hc : AllWires.all (T := CompoundOuts) (Lin.wfBelow b m3) comp) :
    AllWires.all (T := ListOf (Both Single StepOut)) (Lin.wfBelow b m3)
      [(t1.isTerminal + t1.isError, ⟨⟨zIn[0], zIn[1]⟩, ⟨zIn[2], zIn[3]⟩, ⟨zIn[4], zIn[5]⟩, 0⟩),
       (s.selVal, valOut), (s.selVar, varOut), (s.selLookup, lookupOut),
       (s.selLam, comp.lam), (s.selLetrec, comp.letrec), (s.selApp, comp.app),
       (s.selLet, comp.let_), (s.selIf, comp.ifExpr), (s.selUnop, comp.unopExpr),
       (s.selBinop, comp.binopExpr), (s.selUnknown, errorStepOut)] := by
  have hm03 : m0 ≤ m3 := by omega
  have hm13 : m1 ≤ m3 := by omega
  have hm23 : m2 ≤ m3 := by omega
  have hz' : ∀ i (hi : i < 6), zIn[i].wfBelow b m3 := fun i hi =>
    Lin.wfBelow_mono hm03 ((allWires_vecOf (S := Single) (P := Lin.wfBelow b m0) zIn).mp hz i hi)
  have hso : ∀ {k} {o : StepOut (Lin VestaFp)}, k ≤ m3 →
      AllWires.all (T := StepOut) (Lin.wfBelow b k) o →
      AllWires.all (T := StepOut) (Lin.wfBelow b m3) o := fun hk ho =>
    LawfulShape.all_mono (fun _ h => Lin.wfBelow_mono hk h) ho
  intro p hmem
  rcases (by simpa using hmem : _) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(Lin.wfBelow_add _ _ _ _).mpr ⟨Lin.wfBelow_mono hm03 ht, Lin.wfBelow_mono hm03 he⟩,
      ⟨hz' 0 (by omega), hz' 1 (by omega)⟩, ⟨hz' 2 (by omega), hz' 3 (by omega)⟩,
      ⟨hz' 4 (by omega), hz' 5 (by omega)⟩, (Lin.wfBelow_zero _ _).mpr trivial⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.1, hso hm13 hv⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.1, hso hm23 hvar⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.1, hso hm23 hlk⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.2.1, hc.1⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.2.2.1, hc.2.1⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.2.2.2.1, hc.2.2.1⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.2.2.2.2.1, hc.2.2.2.1⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.2.2.2.2.2.1, hc.2.2.2.2.1⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.1⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.2.2.2.2.2.2.2.2,
      ⟨(Lin.wfBelow_const _ _ _).mpr trivial, (Lin.wfBelow_const _ _ _).mpr trivial⟩,
      ⟨(Lin.wfBelow_const _ _ _).mpr trivial, (Lin.wfBelow_const _ _ _).mpr trivial⟩,
      ⟨(Lin.wfBelow_const _ _ _).mpr trivial, (Lin.wfBelow_const _ _ _).mpr trivial⟩,
      (Lin.wfBelow_one _ _).mpr trivial⟩

local macro "solve_wfBelow_vec" hz:ident : tactic =>
  `(tactic|
    (try simp only [Lin.wfBelow_const, Lin.wfBelow_one, Lin.wfBelow_zero, Lin.wfBelow_add,
      Lin.wfBelow_sub, Lin.wfBelow_scale, Lin.noPub_const, Lin.noPub_one, Lin.noPub_zero,
      Lin.noPub_add, Lin.noPub_sub, Lin.noPub_scale, true_and, and_true]) <;>
    (repeat' (first
      | exact trivial
      | (intro i hi; exact vm_wfBelow_mono' ($hz i hi) (by omega))
      | (change Lin.wfBelow _ _ _
         apply vm_wfBelow_mono'; assumption; omega)
      | apply And.intro)) <;> done)

private theorem lurkStepSub_vmTriple (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (t1 : LurkStepT1) (t2 : LurkStepT2) (s : LurkStepSels)
    (post : Vector (Lin VestaFp) 6 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lurkStepSub proj zIn t1 s)
      (fun mode n =>
        (match mode with
          | .sound env _ => t1.Eval env zIn ∧ t2.Eval env zIn t1 ∧ s.Eval env t1 t2
          | .complete h env =>
              LurkStepCompletePre proj h env zIn ∧
              t1.Eval env zIn ∧ t2.Eval env zIn t1 ∧ s.Eval env t1 t2
          | .causal b =>
              AllWires.all (T := Vec 6) (Lin.wfBelow b n) zIn ∧
              t1.isTerminal.wfBelow b n ∧ t1.isError.wfBelow b n ∧ s.Wf b n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs => LurkStepSoundPost env qs zIn out
            | .complete h env => LurkStepCompletePost proj h env zIn out
            | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold lurkStepSub
  sym =>
    vcgen [lurkStepTail_vmTriple proj zIn t1 t2 s]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (apply hcont_in _ _ (by omega); assumption)
        | (have hCw := (by assumption : (∀ i (hi : i < 6), zIn[i].wfBelow _ _) ∧ _)
           obtain ⟨hz, ht, he, hs⟩ := hCw
           first
           | (dsimp only [isStutter, stutterOut, ctrl, env, cont]
              exact lurkStepSub_cases_wf (by omega) (by omega) (by omega) hz ht he hs
                (by assumption : AllWires.all (T := Both StepOut Single) (Lin.wfBelow _ _) _).1
                (by assumption : AllWires.all (T := Both StepOut StepOut) (Lin.wfBelow _ _) _).1
                (by assumption : AllWires.all (T := Both StepOut StepOut) (Lin.wfBelow _ _) _).2
                (by assumption : AllWires.all (T := CompoundOuts) (Lin.wfBelow _ _) _))
           | (have hz0 := hz 0 (by omega)
              have hz1 := hz 1 (by omega)
              have hz2 := hz 2 (by omega)
              have hz3 := hz 3 (by omega)
              have hz4 := hz 4 (by omega)
              have hz5 := hz 5 (by omega)
              try dsimp only [ctrl, env, cont]
              simp only [LurkStepSels.Wf] at *
              destruct_wf; solve_wfBelow_atom))
        | (have hS := (by assumption : t1.Eval _ zIn ∧ t2.Eval _ zIn t1 ∧ s.Eval _ t1 t2)
           obtain ⟨ht1E, ht2E, hsE⟩ := hS
           first
           | exact isBool_of_ite hsE.1
           | (refine ⟨isBool_of_ite hsE.2.1, isBool_of_ite hsE.2.2.1, fun ⟨hv, hl⟩ => ?_⟩
              rw [hsE.2.1] at hv; rw [hsE.2.2.1] at hl
              split_ifs at hv with hv'
              · split_ifs at hl with hl'
                · rw [ht2E.1] at hv'; rw [ht2E.2.1] at hl'
                  split_ifs at hv' with hv''
                  · split_ifs at hl' with hl''
                    · exact tag_ne_of_toNat_ne (by decide) (hv''.symm.trans hl'')
                    · exact zero_ne_one hl'.2
                  · exact zero_ne_one hv'.2
                · exact zero_ne_one hl
              · exact zero_ne_one hv)
           | exact lurkStepSels_compoundSoundPre ht1E ht2E hsE
           | (right
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                isStutter, Lin.eval_add]
              have hsum := hsE.2.2.2.2.2.2.2.2.2.2.2
              rw [← hsum]; ring)
           | exact ⟨ht1E, lurkStepSub_sound_resolve ht1E ht2E hsE
               (by assumption) (by assumption) (by assumption)
               (by simpa [evalShape_listOf_both_stepOut_cons, evalShape_listOf_both_stepOut_nil,
                 isStutter, stutterOut, ctrl, env, cont, Lin.eval_add] using
                 (by assumption : evalShape (In := StepOut) _ chosen = _))⟩)
        | (have hC := (by assumption : LurkStepCompletePre proj _ _ zIn ∧ _)
           obtain ⟨hpre, ht1E, ht2E, hsE⟩ := hC
           have ⟨hValPre, hVarPre, hCompPre⟩ := lurkStepSels_dispatches hpre ht1E ht2E hsE
           first
           | exact hValPre
           | exact hVarPre
           | exact hCompPre
           | (refine ⟨Or.inr ?_, trivial⟩
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                isStutter, Lin.eval_add]
              have hsum := hsE.2.2.2.2.2.2.2.2.2.2.2
              rw [← hsum]; ring)
           | exact ⟨ht1E, lurkStepSub_complete_resolve hpre ht1E ht2E hsE
               (by assumption) (by assumption) (by assumption)
               (by simpa [evalShape_listOf_both_stepOut_cons, evalShape_listOf_both_stepOut_nil,
                 isStutter, stutterOut, ctrl, env, cont, Lin.eval_add] using
                 (by assumption : evalShape (In := StepOut) _ chosen = _))⟩)

private theorem lurkStepSels2_vmTriple (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (t1 : LurkStepT1) (t2 : LurkStepT2) (s1 : LurkStepSels1)
    (post : Vector (Lin VestaFp) 6 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lurkStepSels2 proj zIn t1 t2 s1)
      (fun mode n =>
        (match mode with
          | .sound env _ => t1.Eval env zIn ∧ t2.Eval env zIn t1 ∧ s1.Eval env t1 t2
          | .complete h env =>
              LurkStepCompletePre proj h env zIn ∧
              t1.Eval env zIn ∧ t2.Eval env zIn t1 ∧ s1.Eval env t1 t2
          | .causal b =>
              AllWires.all (T := Vec 6) (Lin.wfBelow b n) zIn ∧
              t1.isTerminal.wfBelow b n ∧ t1.isError.wfBelow b n ∧
              t2.Wf b n ∧ s1.Wf b n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs => LurkStepSoundPost env qs zIn out
            | .complete h env => LurkStepCompletePost proj h env zIn out
            | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold lurkStepSels2
  sym =>
    vcgen [lurkStepSub_vmTriple proj zIn t1 t2]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (apply hcont_in _ _ (by omega); assumption)
        | (have hCw := (by assumption : (∀ i (hi : i < 6), zIn[i].wfBelow _ _) ∧ _)
           obtain ⟨hzIn, hrest⟩ := hCw
           try dsimp only [ctrlIsUnknown]
           try dsimp only [isRunning]
           try dsimp only [isStutter]
           simp only [LurkStepT2.Wf, LurkStepSels1.Wf, LurkStepSels.Wf,
             List.mem_cons, List.mem_nil_iff, or_false] at *
           first
           | (intro _ hmem
              rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (destruct_wf; solve_wfBelow_atom))
           | (destruct_wf; solve_wfBelow_vec hzIn))
        | (have hC := (by assumption : LurkStepCompletePre proj _ _ zIn ∧ _)
           obtain ⟨hpre, ht1E, ht2E, hs1E⟩ := hC
           have ⟨hStB, hRunB, hValB⟩ := lurkStepT1_bools ht1E
           have ⟨hKB, hUnkB⟩ := lurkStepT2_known_isBool ht1E ht2E
           first
           | (dsimp only [isRunning, isStutter]; exact ⟨⟨hRunB, isBool_of_ite ht2E.2.2.2.2.2.1⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter]; exact ⟨⟨hRunB, isBool_of_ite ht2E.2.2.2.2.2.2.1⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter]; exact ⟨⟨hRunB, isBool_of_ite ht2E.2.2.2.2.2.2.2.1⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter]; exact ⟨⟨hRunB, isBool_of_ite ht2E.2.2.2.2.2.2.2.2.1⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter, ctrlIsUnknown]; exact ⟨⟨hRunB, hUnkB⟩, trivial⟩)
           | (have hOH := lurkStep_sels_oneHot (H := H) _ isStutter isRunning t1.ctrlIsVal t2.ctrlIsVar
                t2.ctrlIsLookup t2.ctrlIsLam t2.ctrlIsLetrec t2.ctrlIsApp t2.ctrlIsLet t2.ctrlIsIf
                t2.ctrlIsUnop t2.ctrlIsBinop t2.knownCtrl s1.selVal s1.selVar s1.selLookup
                s1.selLam s1.selLetrec s1.selApp selLet selIf selUnop selBinop selUnknown
                hStB (by simp [isRunning, Lin.eval_sub, Lin.eval_one])
                hValB (isBool_of_ite ht2E.1) (isBool_of_ite ht2E.2.1) (isBool_of_ite ht2E.2.2.1)
                (isBool_of_ite ht2E.2.2.2.1) (isBool_of_ite ht2E.2.2.2.2.1)
                (isBool_of_ite ht2E.2.2.2.2.2.1) (isBool_of_ite ht2E.2.2.2.2.2.2.1)
                (isBool_of_ite ht2E.2.2.2.2.2.2.2.1) (isBool_of_ite ht2E.2.2.2.2.2.2.2.2.1)
                hKB ht2E.2.2.2.2.2.2.2.2.2
                (eq_ite_and hs1E.1 (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl)
                (eq_ite_and hs1E.2.1 (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl)
                (eq_ite_and hs1E.2.2.1 (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl)
                (eq_ite_and hs1E.2.2.2.1 (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl)
                (eq_ite_and hs1E.2.2.2.2.1 (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl)
                (eq_ite_and hs1E.2.2.2.2.2 (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl)
                (eq_ite_and (by assumption : selLet.eval _ = _) rfl rfl)
                (eq_ite_and (by assumption : selIf.eval _ = _) rfl rfl)
                (eq_ite_and (by assumption : selUnop.eval _ = _) rfl rfl)
                (eq_ite_and (by assumption : selBinop.eval _ = _) rfl rfl)
                (eq_ite_and (by assumption : selUnknown.eval _ = _) rfl (by simp only [ctrlIsUnknown, Lin.eval_sub, Lin.eval_one]))
              simpa [assertOneHotStrictSpec, evalShape_listOf, evalShape_single] using hOH)
           | (have hOH := (by assumption :
                (∀ x ∈ List.map (Lin.eval _) [isStutter, s1.selVal, s1.selVar, s1.selLookup,
                  s1.selLam, s1.selLetrec, s1.selApp, selLet, selIf, selUnop, selBinop, selUnknown],
                  IsBool x) ∧ _ = (1 : VestaFp) ∧ _)
              exact ⟨hpre, ht1E, ht2E, hs1E.1, hs1E.2.1, hs1E.2.2.1, hs1E.2.2.2.1, hs1E.2.2.2.2.1, hs1E.2.2.2.2.2,
                eq_ite_and (by assumption : selLet.eval _ = _) (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl,
                eq_ite_and (by assumption : selIf.eval _ = _) (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl,
                eq_ite_and (by assumption : selUnop.eval _ = _) (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl,
                eq_ite_and (by assumption : selBinop.eval _ = _) (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl,
                eq_ite_and (by assumption : selUnknown.eval _ = _) (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) (by simp only [ctrlIsUnknown, Lin.eval_sub, Lin.eval_one]),
                by have hs := hOH.2.1
                   simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                     isStutter, Lin.eval_add] at hs
                   rw [← hs]; ring⟩))
        | (have hS := (by assumption : t1.Eval _ zIn ∧ t2.Eval _ zIn t1 ∧ s1.Eval _ t1 t2)
           obtain ⟨ht1E, ht2E, hs1E⟩ := hS
           have ⟨hStB, hRunB, hValB⟩ := lurkStepT1_bools ht1E
           have ⟨hKB, hUnkB⟩ := lurkStepT2_known_isBool ht1E ht2E
           first
           | (dsimp only [isRunning, isStutter]; exact ⟨hRunB, isBool_of_ite ht2E.2.2.2.2.2.1⟩)
           | (dsimp only [isRunning, isStutter]; exact ⟨hRunB, isBool_of_ite ht2E.2.2.2.2.2.2.1⟩)
           | (dsimp only [isRunning, isStutter]; exact ⟨hRunB, isBool_of_ite ht2E.2.2.2.2.2.2.2.1⟩)
           | (dsimp only [isRunning, isStutter]; exact ⟨hRunB, isBool_of_ite ht2E.2.2.2.2.2.2.2.2.1⟩)
           | (dsimp only [isRunning, isStutter, ctrlIsUnknown]; exact ⟨hRunB, hUnkB⟩)
           | (have hOH := (by assumption :
                (∀ x ∈ List.map (Lin.eval _) [isStutter, s1.selVal, s1.selVar, s1.selLookup,
                  s1.selLam, s1.selLetrec, s1.selApp, selLet, selIf, selUnop, selBinop, selUnknown],
                  IsBool x) ∧ _ = (1 : VestaFp) ∧ _)
              exact ⟨ht1E, ht2E, hs1E.1, hs1E.2.1, hs1E.2.2.1, hs1E.2.2.2.1, hs1E.2.2.2.2.1, hs1E.2.2.2.2.2,
                eq_ite_and (by assumption : selLet.eval _ = _) (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl,
                eq_ite_and (by assumption : selIf.eval _ = _) (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl,
                eq_ite_and (by assumption : selUnop.eval _ = _) (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl,
                eq_ite_and (by assumption : selBinop.eval _ = _) (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl,
                eq_ite_and (by assumption : selUnknown.eval _ = _) (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) (by simp only [ctrlIsUnknown, Lin.eval_sub, Lin.eval_one]),
                by have hs := hOH.2.1
                   simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                     isStutter, Lin.eval_add] at hs
                   rw [← hs]; ring⟩))

private theorem lurkStepSels1_vmTriple (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (t1 : LurkStepT1) (t2 : LurkStepT2)
    (post : Vector (Lin VestaFp) 6 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lurkStepSels1 proj zIn t1 t2)
      (fun mode n =>
        (match mode with
          | .sound env _ => t1.Eval env zIn ∧ t2.Eval env zIn t1
          | .complete h env =>
              LurkStepCompletePre proj h env zIn ∧ t1.Eval env zIn ∧ t2.Eval env zIn t1
          | .causal b =>
              AllWires.all (T := Vec 6) (Lin.wfBelow b n) zIn ∧
              t1.isTerminal.wfBelow b n ∧ t1.isError.wfBelow b n ∧
              t1.ctrlIsVal.wfBelow b n ∧ t2.Wf b n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs => LurkStepSoundPost env qs zIn out
            | .complete h env => LurkStepCompletePost proj h env zIn out
            | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold lurkStepSels1
  sym =>
    vcgen [lurkStepSels2_vmTriple proj zIn t1 t2]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (apply hcont_in _ _ (by omega); assumption)
        | (have hCw := (by assumption : (∀ i (hi : i < 6), zIn[i].wfBelow _ _) ∧ _)
           obtain ⟨hzIn, hrest⟩ := hCw
           try dsimp only [isRunning]
           try dsimp only [isStutter]
           simp only [LurkStepT2.Wf, LurkStepSels1.Wf] at *
           destruct_wf; solve_wfBelow_vec hzIn)
        | (have hS := (by assumption : t1.Eval _ zIn ∧ t2.Eval _ zIn t1)
           obtain ⟨ht1E, ht2E⟩ := hS
           have ⟨_, hRunB, hValB⟩ := lurkStepT1_bools ht1E
           first
           | (dsimp only [isRunning, isStutter]; exact ⟨hRunB, hValB⟩)
           | (dsimp only [isRunning, isStutter]; exact ⟨hRunB, isBool_of_ite ht2E.1⟩)
           | (dsimp only [isRunning, isStutter]; exact ⟨hRunB, isBool_of_ite ht2E.2.1⟩)
           | (dsimp only [isRunning, isStutter]; exact ⟨hRunB, isBool_of_ite ht2E.2.2.1⟩)
           | (dsimp only [isRunning, isStutter]; exact ⟨hRunB, isBool_of_ite ht2E.2.2.2.1⟩)
           | (dsimp only [isRunning, isStutter]; exact ⟨hRunB, isBool_of_ite ht2E.2.2.2.2.1⟩)
           | exact ⟨ht1E, ht2E,
               by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selVal.eval _ = _),
               by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selVar.eval _ = _),
               by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selLookup.eval _ = _),
               by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selLam.eval _ = _),
               by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selLetrec.eval _ = _),
               by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selApp.eval _ = _)⟩)
        | (have hC := (by assumption : LurkStepCompletePre proj _ _ zIn ∧ _)
           obtain ⟨hpre, ht1E, ht2E⟩ := hC
           have ⟨_, hRunB, hValB⟩ := lurkStepT1_bools ht1E
           first
           | (dsimp only [isRunning, isStutter]; exact ⟨⟨hRunB, hValB⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter]; exact ⟨⟨hRunB, isBool_of_ite ht2E.1⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter]; exact ⟨⟨hRunB, isBool_of_ite ht2E.2.1⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter]; exact ⟨⟨hRunB, isBool_of_ite ht2E.2.2.1⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter]; exact ⟨⟨hRunB, isBool_of_ite ht2E.2.2.2.1⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter]; exact ⟨⟨hRunB, isBool_of_ite ht2E.2.2.2.2.1⟩, trivial⟩)
           | exact ⟨hpre, ht1E, ht2E,
               by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selVal.eval _ = _),
               by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selVar.eval _ = _),
               by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selLookup.eval _ = _),
               by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selLam.eval _ = _),
               by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selLetrec.eval _ = _),
               by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selApp.eval _ = _)⟩)

private theorem lurkStepTags2_vmTriple (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (t1 : LurkStepT1)
    (post : Vector (Lin VestaFp) 6 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lurkStepTags2 proj zIn t1)
      (fun mode n =>
        (match mode with
          | .sound env _ => t1.Eval env zIn
          | .complete h env => LurkStepCompletePre proj h env zIn ∧ t1.Eval env zIn
          | .causal b =>
              AllWires.all (T := Vec 6) (Lin.wfBelow b n) zIn ∧
              t1.isTerminal.wfBelow b n ∧ t1.isError.wfBelow b n ∧ t1.ctrlIsVal.wfBelow b n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs => LurkStepSoundPost env qs zIn out
            | .complete h env => LurkStepCompletePost proj h env zIn out
            | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold lurkStepTags2
  sym =>
    vcgen [lurkStepSels1_vmTriple proj zIn t1]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (apply hcont_in _ _ (by omega); assumption)
        | (have hCw := (by assumption : (∀ i (hi : i < 6), zIn[i].wfBelow _ _) ∧ _)
           obtain ⟨hzIn, hrest⟩ := hCw
           have hz0 := hzIn 0 (by omega)
           try dsimp only [ctrl]
           simp only [LurkStepT2.Wf] at *
           destruct_wf; solve_wfBelow_vec hzIn)
        | exact ⟨trivial, trivial⟩
        | (have hC := (by assumption : LurkStepCompletePre proj _ _ zIn ∧ t1.Eval _ zIn)
           exact ⟨hC.1, hC.2,
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsVar.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsLookup.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsLam.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsLetrec.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsApp.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsLet.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsIf.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsUnop.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsBinop.eval _ = _),
             by simpa [Lin.eval_add] using (by assumption : knownCtrl.eval _ = _)⟩)
        | (have hS := (by assumption : t1.Eval _ zIn)
           exact ⟨hS,
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsVar.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsLookup.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsLam.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsLetrec.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsApp.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsLet.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsIf.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsUnop.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsBinop.eval _ = _),
             by simpa [Lin.eval_add] using (by assumption : knownCtrl.eval _ = _)⟩)

private def LurkStepT1aEval (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6)
    (isTerminal isError cNil cCons cSym : Lin VestaFp) : Prop :=
  isTerminal.eval env = (if zIn[4].eval env = Tag.terminal then 1 else 0) ∧
  isError.eval env = (if zIn[4].eval env = Tag.error then 1 else 0) ∧
  cNil.eval env = (if zIn[0].eval env = Tag.nil then 1 else 0) ∧
  cCons.eval env = (if zIn[0].eval env = Tag.cons then 1 else 0) ∧
  cSym.eval env = (if zIn[0].eval env = Tag.sym then 1 else 0)

private theorem lurkStepTags1b_vmTriple (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (isTerminal isError cNil cCons cSym : Lin VestaFp)
    (post : Vector (Lin VestaFp) 6 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lurkStepTags1b proj zIn isTerminal isError cNil cCons cSym)
      (fun mode n =>
        (match mode with
          | .sound env _ => LurkStepT1aEval env zIn isTerminal isError cNil cCons cSym
          | .complete h env =>
              LurkStepCompletePre proj h env zIn ∧
              LurkStepT1aEval env zIn isTerminal isError cNil cCons cSym
          | .causal b =>
              AllWires.all (T := Vec 6) (Lin.wfBelow b n) zIn ∧
              isTerminal.wfBelow b n ∧ isError.wfBelow b n ∧
              cNil.wfBelow b n ∧ cCons.wfBelow b n ∧ cSym.wfBelow b n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs => LurkStepSoundPost env qs zIn out
            | .complete h env => LurkStepCompletePost proj h env zIn out
            | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold lurkStepTags1b
  sym =>
    vcgen [lurkStepTags2_vmTriple proj zIn]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (apply hcont_in _ _ (by omega); assumption)
        | (have hCw := (by assumption : (∀ i (hi : i < 6), zIn[i].wfBelow _ _) ∧ _)
           obtain ⟨hzIn, hrest⟩ := hCw
           have hz0 := hzIn 0 (by omega)
           try dsimp only [ctrl]
           destruct_wf; solve_wfBelow_vec hzIn)
        | exact ⟨trivial, trivial⟩
        | (have hC := (by assumption : LurkStepCompletePre proj _ _ zIn ∧
             LurkStepT1aEval _ zIn isTerminal isError cNil cCons cSym)
           obtain ⟨hpre, hT, hE, hN, hCo, hSy⟩ := hC
           exact ⟨hpre, hT, hE, hN, hCo, hSy,
             by simpa [ctrl, Lin.eval_const] using (by assumption : cNum.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : cU64.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : cComm.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : cClos.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : cRecClos.eval _ = _),
             by simpa [Lin.eval_add] using (by assumption : ctrlIsVal.eval _ = _)⟩)
        | (have hS := (by assumption : LurkStepT1aEval _ zIn isTerminal isError cNil cCons cSym)
           obtain ⟨hT, hE, hN, hCo, hSy⟩ := hS
           exact ⟨hT, hE, hN, hCo, hSy,
             by simpa [ctrl, Lin.eval_const] using (by assumption : cNum.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : cU64.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : cComm.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : cClos.eval _ = _),
             by simpa [ctrl, Lin.eval_const] using (by assumption : cRecClos.eval _ = _),
             by simpa [Lin.eval_add] using (by assumption : ctrlIsVal.eval _ = _)⟩)

private theorem lurkStepTags1_vmTriple (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (post : Vector (Lin VestaFp) 6 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lurkStepTags1 proj zIn)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete h env => LurkStepCompletePre proj h env zIn
          | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b n) zIn) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs => LurkStepSoundPost env qs zIn out
            | .complete h env => LurkStepCompletePost proj h env zIn out
            | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  unfold lurkStepTags1
  sym =>
    vcgen [lurkStepTags1b_vmTriple proj zIn]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        obtain ⟨hpre_in, hcont_in⟩ := hA
        first
        | (apply hcont_in _ _ (by omega); assumption)
        | (have hzIn := (by assumption : ∀ i (hi : i < 6), zIn[i].wfBelow _ _)
           have hz0 := hzIn 0 (by omega)
           have hz4 := hzIn 4 (by omega)
           try dsimp only [ctrl]
           try dsimp only [cont]
           solve_wfBelow_vec hzIn)
        | exact ⟨trivial, trivial⟩
        | (have hC := (by assumption : LurkStepCompletePre proj _ _ zIn)
           exact ⟨hC,
             eq_ite_const (by assumption : isTerminal.eval _ = _),
             eq_ite_const (by assumption : isError.eval _ = _),
             eq_ite_const (by assumption : cNil.eval _ = _),
             eq_ite_const (by assumption : cCons.eval _ = _),
             eq_ite_const (by assumption)⟩)
        | exact ⟨eq_ite_const (by assumption : isTerminal.eval _ = _),
             eq_ite_const (by assumption : isError.eval _ = _),
             eq_ite_const (by assumption : cNil.eval _ = _),
             eq_ite_const (by assumption : cCons.eval _ = _),
             eq_ite_const (by assumption)⟩

namespace VMWP

/-- Single-pass 4-mode `VMMode` specification of `lurkStepBody` (`AUD-26`, `AUD-27`):
simultaneously proves collision-free stutter uniqueness, query-logged semantic soundness,
exact honest completeness, first-order causality, and `.pub`-free relocation causality —
with zero `maxHeartbeats` overrides. -/
@[scoped spec] theorem lurkStepBody_vmTriple (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (post : Vector (Lin VestaFp) 6 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lurkStepBody proj zIn)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete h env => LurkStepCompletePre proj h env zIn
          | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b n) zIn) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs => LurkStepSoundPost env qs zIn out
            | .complete h env => LurkStepCompletePost proj h env zIn out
            | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  rw [lurkStepBody_eq_split]
  sym =>
    vcgen [lurkStepTags1_vmTriple proj zIn]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        first
        | exact hA.1
        | (apply hA.2 _ _ (by omega); assumption)

end VMWP

/-- Semantic soundness of `lurkStepBody proj` with explicit finite-query collision extraction
(`AUD-27`, revising `D60`). -/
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
  let qs := lurkStepQueries proj co st n env zIn
  have ht := (VMWP.lurkStepBody_vmTriple proj zIn
    (fun out mode _ => match mode with
      | .sound env' qs' => LurkStepSoundPost env' qs' zIn out
      | _ => True) Std.WP.EStackEnd.mk).1 (.sound env qs) n
  rw [VMWP.wp_vm_eq] at ht
  have hpost := ht ⟨trivial, fun _ _ _ hp => hp⟩ hc (fun _ hq => List.mem_append_right _ hq)
  exact hpost.2 co hCoWF st hwf hss hzIn
    (fun _ hq => List.mem_append_left _ (List.mem_append_left _ hq))
    (fun _ hq => List.mem_append_left _ (List.mem_append_right _ hq))

/-- `Spec.Sound` for `lurkStepBody proj` against the non-vacuous `LurkStepBodyRel` postcondition. -/
theorem lurkStepBody_sound (proj : H → Store) (co : Lang.CommOracle) :
    (lurkStepBodySpec (H := H) proj co).Sound (lurkStepBody proj) := by
  intro n env zIn _ hc
  exact ⟨H, proj, n, zIn, env, rfl, hc, rfl⟩

/-- Regression check (`AUD-27`): `LurkStepBodyRel` is genuinely non-vacuous — on `State.errorState`
the stutter transition is forced uniquely with zero collision disjuncts. -/
theorem lurkStepBodyRel_errorState_unique {zOut : Vector VestaFp 6}
    (h : LurkStepBodyRel (Lang.encodeState Lang.State.errorState) zOut) :
    zOut = Lang.encodeState Lang.State.errorState := by
  obtain ⟨H', proj', n, zIn, env, hzIn, hc, hzOut⟩ := h
  subst hzOut
  have h4 : zIn[4].eval env = Tag.error := by
    have := congrArg (fun v : Vector VestaFp 6 => v[4]) hzIn
    simpa [evalShape_vecOf, evalShape_single, Lang.encodeState, Lang.State.errorState,
      Lang.encodeCont, errorContPtr] using this
  have ht := (VMWP.lurkStepBody_vmTriple proj' zIn
    (fun out mode _ => match mode with
      | .sound env' qs' => LurkStepSoundPost env' qs' zIn out
      | _ => True) Std.WP.EStackEnd.mk).1
    (.sound env (circuitPoseidonQueries env ((lurkStepBody proj' zIn).ops n))) n
  rw [VMWP.wp_vm_eq] at ht
  have hpost := ht ⟨trivial, fun _ _ _ hp => hp⟩ hc (querySub_refl _)
  exact (hpost.1 (Or.inr h4)).trans hzIn

theorem not_lurkStepBodyRel_error_to_nil :
    ¬ LurkStepBodyRel (Lang.encodeState Lang.State.errorState)
        (Lang.encodeState (Lang.State.init (.val .nil))) := by
  intro h
  have heq := congrArg (fun v : Vector VestaFp 6 => v[4]) (lurkStepBodyRel_errorState_unique h)
  have hne : Tag.outermost ≠ Tag.error := tag_ne_of_toNat_ne (by simp)
  exact hne (by simpa [Lang.encodeState, Lang.State.init, Lang.State.errorState,
    Lang.encodeCont, outermostPtr, errorContPtr] using heq)

/-- Exact honest completeness of `lurkStepBody proj` (`AUD-27`, `R10`). -/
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
  have ht := (VMWP.lurkStepBody_vmTriple proj zIn
    (fun out mode _ => match mode with
      | .complete h' env' => LurkStepCompletePost proj h' env' zIn out
      | _ => True) Std.WP.EStackEnd.mk).1 (.complete h env) n
  rw [VMWP.wp_vm_eq] at ht
  obtain ⟨hc, hpost⟩ := ht ⟨⟨co, st, hCoWF, hwf, hss, hzIn, hready⟩, fun _ _ _ hp => hp⟩ hh
  exact ⟨hc, hpost co st hCoWF hwf hss hzIn hready⟩

/-- Completeness of `lurkStepBody proj`. -/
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

/-- Witness causality (`GadgetCausal`) for `lurkStepBody proj`. -/
theorem lurkStepBody_causal (proj : H → Store) :
    GadgetCausal (F := VestaFp) (H := H) (In := Vec 6) (Out := Vec 6) (lurkStepBody proj) := by
  intro n zIn hzIn
  have ht := (VMWP.lurkStepBody_vmTriple proj zIn
    (fun out mode m => match mode with
      | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out
      | _ => True) Std.WP.EStackEnd.mk).1 (.causal false) n
  rw [VMWP.wp_vm_eq] at ht
  obtain ⟨hc, hout⟩ := ht ⟨LawfulShape.all_wfBelow_false_iff.mpr hzIn, fun _ _ _ hp => hp⟩
  exact ⟨hc, LawfulShape.all_wfBelow_false_iff.mp hout⟩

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
    obtain ⟨v, hvCtrl⟩ := LurkProofs.Lang.cek_steps_terminal_has_val (s1 := Lang.State.init e)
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
    obtain ⟨v, hvCtrl⟩ := LurkProofs.Lang.cek_steps_terminal_has_val (s1 := Lang.State.init e)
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
